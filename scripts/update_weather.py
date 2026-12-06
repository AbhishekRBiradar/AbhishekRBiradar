#!/usr/bin/env python3
"""Automated GitHub Profile Weather Dashboard updater (OpenWeatherMap).

Fetches current weather and forecast data from OpenWeatherMap APIs
(Geocoding 1.0, Current Weather 2.5, One Call 3.0 with automatic fallback
to 5-day/3-hour Forecast 2.5), renders GitHub-compatible Markdown/HTML,
and updates only the marker-delimited block inside README.md.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import html
import json
import math
import os
import re
import socket
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

DEFAULT_CITY = "Bengaluru, Karnataka, India"
DEFAULT_TIMEZONE = "Asia/Kolkata"
DEFAULT_README_PATH = Path("README.md")
DEFAULT_OWM_MODE = "auto"

OWM_GEO_URL = "https://api.openweathermap.org/geo/1.0/direct"
OWM_WEATHER_25_URL = "https://api.openweathermap.org/data/2.5/weather"
OWM_FORECAST_25_URL = "https://api.openweathermap.org/data/2.5/forecast"
OWM_ONECALL_30_URL = "https://api.openweathermap.org/data/3.0/onecall"
OWM_ICON_URL_TEMPLATE = "https://openweathermap.org/img/wn/{code}@2x.png"

REQUEST_TIMEOUT_SECONDS = 15
MAX_ERROR_BODY_BYTES = 65536
MS_TO_KPH = 3.6
FORECAST_25_INTERVAL_COUNT = 8
ONECALL_30_HOUR_COUNT = 24

WEATHER_START_MARKER = "<!-- WEATHER-START -->"
WEATHER_END_MARKER = "<!-- WEATHER-END -->"

# Standard-library fixed-offset fallbacks for environments without system tzdata (e.g., Windows).
_FALLBACK_TIMEZONES: dict[str, dt.timezone] = {
    "Asia/Kolkata": dt.timezone(dt.timedelta(hours=5, minutes=30), name="IST"),
    "Asia/Calcutta": dt.timezone(dt.timedelta(hours=5, minutes=30), name="IST"),
    "IST": dt.timezone(dt.timedelta(hours=5, minutes=30), name="IST"),
    "UTC": dt.timezone.utc,
    "Etc/UTC": dt.timezone.utc,
}

_COUNTRY_NAME_TO_ISO2: dict[str, str] = {
    "australia": "AU",
    "brazil": "BR",
    "canada": "CA",
    "china": "CN",
    "france": "FR",
    "germany": "DE",
    "india": "IN",
    "indonesia": "ID",
    "italy": "IT",
    "japan": "JP",
    "malaysia": "MY",
    "netherlands": "NL",
    "new zealand": "NZ",
    "philippines": "PH",
    "russia": "RU",
    "singapore": "SG",
    "south africa": "ZA",
    "south korea": "KR",
    "spain": "ES",
    "thailand": "TH",
    "united arab emirates": "AE",
    "uae": "AE",
    "united kingdom": "GB",
    "uk": "GB",
    "great britain": "GB",
    "united states": "US",
    "usa": "US",
    "vietnam": "VN",
}

_ISO2_TO_COUNTRY_NAME: dict[str, str] = {
    "AU": "Australia",
    "BR": "Brazil",
    "CA": "Canada",
    "CN": "China",
    "DE": "Germany",
    "ES": "Spain",
    "FR": "France",
    "GB": "United Kingdom",
    "ID": "Indonesia",
    "IN": "India",
    "IT": "Italy",
    "JP": "Japan",
    "KR": "South Korea",
    "MY": "Malaysia",
    "NL": "Netherlands",
    "NZ": "New Zealand",
    "PH": "Philippines",
    "RU": "Russia",
    "SG": "Singapore",
    "TH": "Thailand",
    "AE": "United Arab Emirates",
    "US": "United States",
    "VN": "Vietnam",
    "ZA": "South Africa",
}


class WeatherUpdateError(Exception):
    """Base exception for weather dashboard update failures."""


class ConfigurationError(WeatherUpdateError):
    """Raised when required configuration or environment variables are invalid."""


class WeatherAPIError(WeatherUpdateError):
    """Raised when OpenWeatherMap returns an error or cannot be reached."""


class WeatherDataError(WeatherUpdateError):
    """Raised when the OpenWeatherMap payload is missing required fields or malformed."""


class ReadmeMarkerError(WeatherUpdateError):
    """Raised when README weather markers are missing a pair, reversed, or duplicated."""


@dataclasses.dataclass(frozen=True)
class CurrentWeather:
    """Normalized current weather metrics for the dashboard header."""

    location_display: str
    summary_location: str
    date_str: str
    last_updated_str: str
    condition_text: str
    icon_url: str
    temp_c: float
    feelslike_c: float
    humidity: int
    wind_kph: float


@dataclasses.dataclass(frozen=True)
class HourlyForecast:
    """Normalized forecast slot entry (1h under One Call 3.0 or 3h under Forecast 2.5)."""

    hour_label: str
    condition_text: str
    icon_url: str
    temp_c: float
    wind_kph: float


@dataclasses.dataclass(frozen=True)
class WeatherForecast:
    """Complete weather payload required to render the README section."""

    current: CurrentWeather
    hourly: list[HourlyForecast]


def redact_secret(text: str, secret: str | None) -> str:
    """Scrub API keys and query-string appid/key parameters from log/error text."""
    cleaned = re.sub(
        r"([?&](?:appid|key)=)[^&\s\"']+",
        r"\1***REDACTED***",
        text,
        flags=re.IGNORECASE,
    )
    if secret:
        for candidate in {
            secret,
            urllib.parse.quote(secret, safe=""),
            urllib.parse.quote_plus(secret),
        }:
            if candidate:
                cleaned = cleaned.replace(candidate, "***REDACTED***")
    return cleaned


def resolve_timezone(
    tz_name: str,
    *,
    fallback_offset_seconds: int | None = None,
) -> dt.tzinfo:
    """Resolve an IANA timezone name or UTC offset into a tzinfo instance."""
    if not isinstance(tz_name, str) or not tz_name.strip():
        if fallback_offset_seconds is not None:
            return _offset_to_timezone(fallback_offset_seconds)
        raise ConfigurationError("Timezone name must not be empty.")
    name = tz_name.strip()

    try:
        return ZoneInfo(name)
    except ZoneInfoNotFoundError:
        if name in _FALLBACK_TIMEZONES:
            return _FALLBACK_TIMEZONES[name]
        if fallback_offset_seconds is not None:
            return _offset_to_timezone(fallback_offset_seconds)
        raise ConfigurationError(
            f"Unknown or unavailable timezone '{name}'. "
            "Use a valid IANA timezone such as 'Asia/Kolkata'."
        ) from None


def _offset_to_timezone(offset_seconds: int) -> dt.timezone:
    """Create a fixed-offset timezone, labeling +05:30 cleanly as IST."""
    if offset_seconds == 19800:
        return dt.timezone(dt.timedelta(seconds=offset_seconds), name="IST")
    if offset_seconds == 0:
        return dt.timezone.utc
    return dt.timezone(dt.timedelta(seconds=offset_seconds))


def _require_dict(mapping: Any, field_name: str) -> dict[str, Any]:
    if not isinstance(mapping, dict):
        raise WeatherDataError(f"Expected object for '{field_name}'.")
    return mapping


def _require_non_empty_str(mapping: dict[str, Any], key: str, context: str) -> str:
    value = mapping.get(key)
    if not isinstance(value, str) or not value.strip():
        raise WeatherDataError(f"Missing or empty string field '{context}.{key}'.")
    return value.strip()


def _require_number(mapping: dict[str, Any], key: str, context: str) -> float:
    value = mapping.get(key)
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise WeatherDataError(f"Missing or non-numeric field '{context}.{key}'.")
    num = float(value)
    if not math.isfinite(num):
        raise WeatherDataError(f"Non-finite numeric value for '{context}.{key}'.")
    return num


def _epoch_to_dt(epoch_val: Any, tz: dt.tzinfo, context: str) -> dt.datetime:
    """Convert a Unix epoch timestamp into a timezone-aware datetime."""
    if isinstance(epoch_val, bool) or not isinstance(epoch_val, (int, float)):
        raise WeatherDataError(f"Invalid or missing timestamp '{context}.dt'.")
    epoch_float = float(epoch_val)
    if not math.isfinite(epoch_float) or epoch_float < 0:
        raise WeatherDataError(f"Invalid timestamp value '{context}.dt'.")
    try:
        return dt.datetime.fromtimestamp(epoch_float, tz=tz)
    except (OverflowError, OSError, ValueError) as exc:
        raise WeatherDataError(f"Out-of-range timestamp '{context}.dt'.") from exc


def normalize_icon_url(raw_icon: str) -> str:
    """Convert an OpenWeatherMap icon code ('04n') or URL into a validated HTTPS URL."""
    if not isinstance(raw_icon, str) or not raw_icon.strip():
        raise WeatherDataError("Missing weather condition icon.")
    value = raw_icon.strip()

    if re.fullmatch(r"[0-9]{2}[dn]", value):
        return OWM_ICON_URL_TEMPLATE.format(code=value)

    if value.startswith("//"):
        value = f"https:{value}"
    elif value.startswith("http://"):
        value = f"https://{value[len('http://'):]}"

    parsed = urllib.parse.urlparse(value)
    if parsed.scheme != "https" or not parsed.netloc or any(ch.isspace() for ch in value):
        raise WeatherDataError(f"Invalid weather condition icon: {raw_icon!r}")
    return value


def _format_condition(weather_list: Any, context: str) -> tuple[str, str]:
    """Extract and validate OpenWeatherMap weather[0] description and icon URL."""
    if not isinstance(weather_list, list) or not weather_list:
        raise WeatherDataError(f"Missing weather condition list at '{context}.weather'.")
    entry = _require_dict(weather_list[0], f"{context}.weather[0]")
    raw_desc = entry.get("description") or entry.get("main")
    if not isinstance(raw_desc, str) or not raw_desc.strip():
        raise WeatherDataError(f"Missing weather condition description at '{context}.weather[0]'.")
    description = " ".join(raw_desc.strip().split()).title()
    icon_raw = _require_non_empty_str(entry, "icon", f"{context}.weather[0]")
    return description, normalize_icon_url(icon_raw)


def _format_tz_label(aware_dt: dt.datetime) -> str:
    """Return a concise timezone label such as 'IST' or 'UTC+05:30'."""
    tzname = aware_dt.tzname()
    if tzname and not tzname.startswith(("UTC+", "UTC-")):
        return tzname
    offset = aware_dt.utcoffset()
    if offset is None:
        return "UTC"
    total_minutes = int(offset.total_seconds() // 60)
    if total_minutes == 0:
        return "UTC"
    sign = "+" if total_minutes > 0 else "-"
    hours, minutes = divmod(abs(total_minutes), 60)
    return f"UTC{sign}{hours:02d}:{minutes:02d}"


def _build_owm_query_candidates(city_input: str) -> list[str]:
    """Convert 'City, State, Country' into OpenWeatherMap-compatible geocoding queries."""
    parts = [part.strip() for part in city_input.split(",") if part.strip()]
    if not parts:
        return []
    if len(parts) == 1:
        return [parts[0]]

    city = parts[0]
    last = parts[-1]
    iso2 = _COUNTRY_NAME_TO_ISO2.get(last.casefold())
    if iso2 is None and re.fullmatch(r"[A-Za-z]{2}", last):
        iso2 = last.upper()

    candidates: list[str] = []
    if len(parts) >= 3:
        state = parts[1]
        if iso2 == "US":
            candidates.append(f"{city},{state},US")
        elif iso2:
            candidates.append(f"{city},{iso2}")
        candidates.append(f"{city},{state},{iso2 or last}")
    elif iso2:
        candidates.append(f"{city},{iso2}")
    else:
        candidates.append(",".join(parts))

    if city not in candidates:
        candidates.append(city)

    # Deduplicate preserving order.
    seen: set[str] = set()
    unique: list[str] = []
    for cand in candidates:
        key = cand.casefold()
        if key not in seen:
            seen.add(key)
            unique.append(cand)
    return unique


def _parse_lat_lon(city_input: str) -> tuple[float, float] | None:
    """Parse explicit 'lat,lon' coordinates if provided in WEATHER_CITY."""
    match = re.fullmatch(r"\s*(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)\s*", city_input)
    if not match:
        return None
    lat = float(match.group(1))
    lon = float(match.group(2))
    if -90.0 <= lat <= 90.0 and -180.0 <= lon <= 180.0:
        return lat, lon
    raise ConfigurationError(f"Coordinates out of range in WEATHER_CITY: {city_input!r}")


def _extract_owm_error_detail(raw_body: bytes, api_key: str) -> tuple[int | str | None, str]:
    """Safely parse OpenWeatherMap JSON error payloads without exposing secrets."""
    if not raw_body:
        return None, "No error details returned by server."
    try:
        payload = json.loads(raw_body.decode("utf-8", errors="replace"))
    except json.JSONDecodeError:
        snippet = redact_secret(raw_body[:200].decode("utf-8", errors="replace").strip(), api_key)
        return None, snippet or "Non-JSON error response."

    if isinstance(payload, dict):
        cod = payload.get("cod")
        msg = payload.get("message")
        safe_msg = redact_secret(str(msg), api_key) if msg else "Unknown OpenWeatherMap error."
        return cod, safe_msg
    return None, "Unexpected OpenWeatherMap error payload."


def _classify_http_error(http_status: int, api_cod: int | str | None, api_message: str) -> WeatherAPIError:
    """Map HTTP status and OpenWeatherMap error codes to actionable, safe messages."""
    hint = f" (HTTP {http_status}, cod={api_cod})" if api_cod is not None else f" (HTTP {http_status})"
    if http_status == 401:
        return WeatherAPIError(
            f"OpenWeatherMap authentication failed{hint}: {api_message} "
            "Verify OPENWEATHER_API_KEY / WEATHER_API_KEY (note: newly created OpenWeatherMap keys "
            "can take 10-120 minutes to activate)."
        )
    if http_status in {403, 429}:
        return WeatherAPIError(f"OpenWeatherMap quota or rate limit exceeded{hint}: {api_message}")
    if http_status in {400, 404}:
        return WeatherAPIError(f"Invalid OpenWeatherMap request or location{hint}: {api_message}")
    return WeatherAPIError(f"OpenWeatherMap request failed{hint}: {api_message}")


def _http_get_json(
    base_url: str,
    params: dict[str, str],
    api_key: str,
    *,
    timeout: int = REQUEST_TIMEOUT_SECONDS,
) -> Any:
    """Perform an authenticated GET request to OpenWeatherMap and parse JSON safely."""
    query_params = dict(params)
    query_params["appid"] = api_key
    url = f"{base_url}?{urllib.parse.urlencode(query_params)}"
    request = urllib.request.Request(
        url,
        headers={
            "Accept": "application/json",
            "User-Agent": "AbhishekRBiradar-Weather/1.0",
        },
        method="GET",
    )

    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            status = getattr(response, "status", 200)
            raw_bytes = response.read()
    except urllib.error.HTTPError as exc:
        try:
            err_body = exc.read(MAX_ERROR_BODY_BYTES)
        except OSError:
            err_body = b""
        api_cod, api_msg = _extract_owm_error_detail(err_body, api_key)
        raise _classify_http_error(exc.code, api_cod, api_msg) from None
    except (TimeoutError, socket.timeout) as exc:
        safe_err = redact_secret(str(exc), api_key)
        raise WeatherAPIError(
            f"OpenWeatherMap request timed out after {timeout}s ({safe_err})."
        ) from None
    except urllib.error.URLError as exc:
        reason = redact_secret(str(exc.reason), api_key)
        raise WeatherAPIError(f"Network error contacting OpenWeatherMap: {reason}") from None
    except OSError as exc:
        safe_err = redact_secret(str(exc), api_key)
        raise WeatherAPIError(f"Unexpected network I/O error contacting OpenWeatherMap: {safe_err}") from None

    if status < 200 or status >= 300:
        raise WeatherAPIError(f"Unexpected HTTP status {status} from OpenWeatherMap.")

    try:
        return json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise WeatherAPIError(f"Invalid JSON response from OpenWeatherMap: {exc}") from None


def _resolve_location(api_key: str, city: str, *, timeout: int) -> dict[str, Any]:
    """Resolve city name or lat/lon coordinates via OpenWeatherMap Geocoding 1.0."""
    coords = _parse_lat_lon(city)
    if coords is not None:
        lat, lon = coords
        return {"name": f"{lat:.4f}, {lon:.4f}", "state": "", "country": "", "lat": lat, "lon": lon}

    candidates = _build_owm_query_candidates(city)
    for query_str in candidates:
        geo_list = _http_get_json(
            OWM_GEO_URL,
            {"q": query_str, "limit": "1"},
            api_key,
            timeout=timeout,
        )
        if isinstance(geo_list, list) and geo_list:
            first = _require_dict(geo_list[0], "geocoding[0]")
            return first

    raise WeatherAPIError(f"OpenWeatherMap could not find a location matching {city!r}.")


def fetch_forecast(
    api_key: str,
    city: str,
    *,
    mode: str = DEFAULT_OWM_MODE,
    timeout: int = REQUEST_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Fetch current weather and forecast bundle from OpenWeatherMap."""
    if not api_key or not api_key.strip():
        raise ConfigurationError("OPENWEATHER_API_KEY / WEATHER_API_KEY is missing or empty.")
    if not city or not city.strip():
        raise ConfigurationError("WEATHER_CITY is missing or empty.")

    clean_key = api_key.strip()
    clean_city = city.strip()
    clean_mode = (mode or DEFAULT_OWM_MODE).strip().lower()
    if clean_mode not in {"auto", "onecall30", "forecast25"}:
        raise ConfigurationError(
            f"Invalid WEATHER_OWM_MODE {mode!r}. Expected 'auto', 'onecall30', or 'forecast25'."
        )

    location = _resolve_location(clean_key, clean_city, timeout=timeout)
    lat = _require_number(location, "lat", "geocoding[0]")
    lon = _require_number(location, "lon", "geocoding[0]")

    current_25 = _http_get_json(
        OWM_WEATHER_25_URL,
        {"lat": str(lat), "lon": str(lon), "units": "metric"},
        clean_key,
        timeout=timeout,
    )
    if not isinstance(current_25, dict):
        raise WeatherAPIError("Unexpected non-object response from OpenWeatherMap current weather.")

    onecall_payload: dict[str, Any] | None = None
    forecast_25_payload: dict[str, Any] | None = None

    if clean_mode in {"auto", "onecall30"}:
        try:
            oc = _http_get_json(
                OWM_ONECALL_30_URL,
                {
                    "lat": str(lat),
                    "lon": str(lon),
                    "exclude": "minutely,daily,alerts",
                    "units": "metric",
                },
                clean_key,
                timeout=timeout,
            )
            if isinstance(oc, dict):
                onecall_payload = oc
        except WeatherAPIError as exc:
            if clean_mode == "onecall30":
                raise
            # Free-tier keys without a One Call 3.0 subscription return HTTP 401/403 here;
            # fall back seamlessly to the free 2.5 3-hour forecast endpoint.
            if "HTTP 401" not in str(exc) and "HTTP 403" not in str(exc):
                raise

    if onecall_payload is None:
        fc = _http_get_json(
            OWM_FORECAST_25_URL,
            {"lat": str(lat), "lon": str(lon), "units": "metric"},
            clean_key,
            timeout=timeout,
        )
        if not isinstance(fc, dict):
            raise WeatherAPIError("Unexpected non-object response from OpenWeatherMap forecast.")
        forecast_25_payload = fc

    return {
        "provider": "openweathermap",
        "location": location,
        "current": current_25,
        "onecall": onecall_payload,
        "forecast25": forecast_25_payload,
    }


def _build_location_strings(
    location: dict[str, Any],
    current_25: dict[str, Any] | None,
) -> tuple[str, str]:
    """Build full ('City, State, Country') and summary ('City, Country') strings."""
    raw_city = location.get("name") or (current_25 or {}).get("name")
    if not isinstance(raw_city, str) or not raw_city.strip():
        raise WeatherDataError("Missing city name in OpenWeatherMap response.")
    city = raw_city.strip()

    state_raw = location.get("state")
    state = state_raw.strip() if isinstance(state_raw, str) else ""

    sys_obj = (current_25 or {}).get("sys")
    sys_country = sys_obj.get("country") if isinstance(sys_obj, dict) else None
    raw_country = location.get("country") or sys_country or ""
    country_code = str(raw_country).strip()
    country_name = _ISO2_TO_COUNTRY_NAME.get(country_code.upper(), country_code)

    full_parts = [city]
    for part in (state, country_name):
        if part and part.casefold() not in {p.casefold() for p in full_parts}:
            full_parts.append(part)

    summary_parts = [city]
    if country_name and country_name.casefold() != city.casefold():
        summary_parts.append(country_name)

    return ", ".join(full_parts), ", ".join(summary_parts)


def parse_weather_payload(
    payload: dict[str, Any],
    *,
    timezone_override: str | None = None,
) -> WeatherForecast:
    """Validate and normalize an OpenWeatherMap payload bundle into domain objects."""
    if not isinstance(payload, dict):
        raise WeatherDataError("Weather payload must be a JSON object.")

    location = _require_dict(payload.get("location") or {}, "location")
    current_25 = payload.get("current")
    onecall = payload.get("onecall")
    forecast25 = payload.get("forecast25")

    if current_25 is not None:
        current_25 = _require_dict(current_25, "current")
    if onecall is not None:
        onecall = _require_dict(onecall, "onecall")
    if forecast25 is not None:
        forecast25 = _require_dict(forecast25, "forecast25")

    if current_25 is None and onecall is None:
        raise WeatherDataError("Missing OpenWeatherMap current weather data.")
    if onecall is None and forecast25 is None:
        raise WeatherDataError("Missing OpenWeatherMap forecast data ('onecall' or 'forecast25').")

    # Resolve target timezone: explicit override > One Call IANA timezone > 2.5 offset seconds > Asia/Kolkata.
    offset_raw = None
    if onecall is not None and not isinstance(onecall.get("timezone_offset"), bool) and isinstance(onecall.get("timezone_offset"), (int, float)):
        offset_raw = int(onecall["timezone_offset"])
    elif current_25 is not None and not isinstance(current_25.get("timezone"), bool) and isinstance(current_25.get("timezone"), (int, float)):
        offset_raw = int(current_25["timezone"])
    elif forecast25 is not None and isinstance(forecast25.get("city"), dict):
        city_tz = forecast25["city"].get("timezone")
        if not isinstance(city_tz, bool) and isinstance(city_tz, (int, float)):
            offset_raw = int(city_tz)

    if timezone_override and timezone_override.strip():
        tz = resolve_timezone(timezone_override.strip())
    elif onecall is not None and isinstance(onecall.get("timezone"), str) and onecall["timezone"].strip():
        tz = resolve_timezone(onecall["timezone"].strip(), fallback_offset_seconds=offset_raw)
    elif offset_raw is not None:
        # Map +05:30 to Asia/Kolkata when available so IANA DST/labels stay consistent.
        tz = resolve_timezone(DEFAULT_TIMEZONE, fallback_offset_seconds=offset_raw) if offset_raw == 19800 else _offset_to_timezone(offset_raw)
    else:
        tz = resolve_timezone(DEFAULT_TIMEZONE)

    location_display, summary_location = _build_location_strings(location, current_25)

    # Parse current conditions (prefer 2.5/weather if present; otherwise One Call current).
    if current_25 is not None:
        main_obj = _require_dict(current_25.get("main"), "current.main")
        wind_obj = _require_dict(current_25.get("wind"), "current.wind")
        temp_c = _require_number(main_obj, "temp", "current.main")
        feelslike_c = _require_number(main_obj, "feels_like", "current.main")
        humidity_val = _require_number(main_obj, "humidity", "current.main")
        wind_ms = _require_number(wind_obj, "speed", "current.wind")
        cond_text, icon_url = _format_condition(current_25.get("weather"), "current")
        updated_dt = _epoch_to_dt(current_25.get("dt"), tz, "current")
    else:
        oc_cur = _require_dict(onecall.get("current"), "onecall.current")  # type: ignore[union-attr]
        temp_c = _require_number(oc_cur, "temp", "onecall.current")
        feelslike_c = _require_number(oc_cur, "feels_like", "onecall.current")
        humidity_val = _require_number(oc_cur, "humidity", "onecall.current")
        wind_ms = _require_number(oc_cur, "wind_speed", "onecall.current")
        cond_text, icon_url = _format_condition(oc_cur.get("weather"), "onecall.current")
        updated_dt = _epoch_to_dt(oc_cur.get("dt"), tz, "onecall.current")

    if not (0 <= humidity_val <= 100):
        raise WeatherDataError(f"Humidity out of valid range [0, 100]: {humidity_val}")

    tz_label = _format_tz_label(updated_dt)
    current = CurrentWeather(
        location_display=location_display,
        summary_location=summary_location,
        date_str=updated_dt.strftime("%d/%m/%Y"),
        last_updated_str=f"{updated_dt.strftime('%d/%m/%Y %H:%M')} {tz_label}",
        condition_text=cond_text,
        icon_url=icon_url,
        temp_c=temp_c,
        feelslike_c=feelslike_c,
        humidity=int(round(humidity_val)),
        wind_kph=wind_ms * MS_TO_KPH,
    )

    hourly_items: list[tuple[dt.datetime, HourlyForecast]] = []
    if onecall is not None and onecall.get("hourly") is not None:
        raw_hours = onecall.get("hourly")
        if not isinstance(raw_hours, list) or len(raw_hours) < ONECALL_30_HOUR_COUNT:
            actual = len(raw_hours) if isinstance(raw_hours, list) else 0
            raise WeatherDataError(
                f"Incomplete One Call hourly forecast: expected at least {ONECALL_30_HOUR_COUNT}, got {actual}."
            )
        for idx, item in enumerate(raw_hours[:ONECALL_30_HOUR_COUNT]):
            ctx = f"onecall.hourly[{idx}]"
            entry = _require_dict(item, ctx)
            item_dt = _epoch_to_dt(entry.get("dt"), tz, ctx)
            item_temp = _require_number(entry, "temp", ctx)
            item_wind_ms = _require_number(entry, "wind_speed", ctx)
            item_cond, item_icon = _format_condition(entry.get("weather"), ctx)
            hourly_items.append(
                (
                    item_dt,
                    HourlyForecast(
                        hour_label=item_dt.strftime("%H:%M"),
                        condition_text=item_cond,
                        icon_url=item_icon,
                        temp_c=item_temp,
                        wind_kph=item_wind_ms * MS_TO_KPH,
                    ),
                )
            )
    else:
        assert forecast25 is not None
        raw_list = forecast25.get("list")
        if not isinstance(raw_list, list) or not raw_list:
            raise WeatherDataError("Missing 'forecast25.list' entries in OpenWeatherMap response.")
        for idx, item in enumerate(raw_list[:FORECAST_25_INTERVAL_COUNT]):
            ctx = f"forecast25.list[{idx}]"
            entry = _require_dict(item, ctx)
            item_dt = _epoch_to_dt(entry.get("dt"), tz, ctx)
            main_obj = _require_dict(entry.get("main"), f"{ctx}.main")
            wind_obj = _require_dict(entry.get("wind"), f"{ctx}.wind")
            item_temp = _require_number(main_obj, "temp", f"{ctx}.main")
            item_wind_ms = _require_number(wind_obj, "speed", f"{ctx}.wind")
            item_cond, item_icon = _format_condition(entry.get("weather"), ctx)
            hourly_items.append(
                (
                    item_dt,
                    HourlyForecast(
                        hour_label=item_dt.strftime("%H:%M"),
                        condition_text=item_cond,
                        icon_url=item_icon,
                        temp_c=item_temp,
                        wind_kph=item_wind_ms * MS_TO_KPH,
                    ),
                )
            )

    hourly_items.sort(key=lambda pair: pair[0])
    return WeatherForecast(current=current, hourly=[entry for _, entry in hourly_items])


def render_weather_section(forecast: WeatherForecast) -> str:
    """Render GitHub-compatible Markdown and HTML matching the reference dashboard."""
    cur = forecast.current

    esc_summary_loc = html.escape(cur.summary_location, quote=True)
    esc_date = html.escape(cur.date_str, quote=True)
    esc_cond = html.escape(cur.condition_text, quote=True)
    esc_icon = html.escape(cur.icon_url, quote=True)
    esc_updated = html.escape(cur.last_updated_str, quote=True)

    hour_cells = "\n".join(
        f'<td align="center">{html.escape(h.hour_label, quote=True)}</td>'
        for h in forecast.hourly
    )
    weather_cells = "\n".join(
        f'<td align="center"><img src="{html.escape(h.icon_url, quote=True)}" width="40" height="40" alt="{html.escape(h.condition_text, quote=True)}" /></td>'
        for h in forecast.hourly
    )
    condition_cells = "\n".join(
        f'<td align="center">{html.escape(h.condition_text, quote=True)}</td>'
        for h in forecast.hourly
    )
    temp_cells = "\n".join(
        f'<td align="center">{h.temp_c:.1f} °C</td>'
        for h in forecast.hourly
    )
    wind_cells = "\n".join(
        f'<td align="center">{h.wind_kph:.1f} kph</td>'
        for h in forecast.hourly
    )

    lines = [
        "## #Today's Weather Forecast in My Hometown",
        "",
        "<p>",
        (
            f"<sub><b>Now:</b> {cur.temp_c:.1f} °C (Feels like {cur.feelslike_c:.1f} °C) "
            f"&middot; <b>Humidity:</b> {cur.humidity}% "
            f"&middot; <b>Wind:</b> {cur.wind_kph:.1f} km/h "
            f"&middot; Last updated: {esc_updated}</sub>"
        ),
        "</p>",
        "",
        "<details open>",
        (
            f'<summary><b>{esc_summary_loc} - {esc_date} '
            f'(<img src="{esc_icon}" width="25" height="25" alt="{esc_cond}" /> '
            f"{esc_cond})</b></summary>"
        ),
        "<table>",
        "<tr>",
        "<th>Hour</th>",
        hour_cells,
        "</tr>",
        "<tr>",
        "<th>Weather</th>",
        weather_cells,
        "</tr>",
        "<tr>",
        "<th>Condition</th>",
        condition_cells,
        "</tr>",
        "<tr>",
        "<th>Temperature</th>",
        temp_cells,
        "</tr>",
        "<tr>",
        "<th>Wind</th>",
        wind_cells,
        "</tr>",
        "</table>",
        f'<div align="right"><sub>Updated at: {esc_updated} - by <a href="https://github.com/AbhishekRBiradar/Weather">AbhishekRBiradar/Weather</a></sub></div>',
        "</details>",
    ]
    return "\n".join(lines)


def update_readme_content(existing_content: str, weather_section: str) -> str:
    """Insert or replace the marker-delimited weather block while preserving other content."""
    start_count = existing_content.count(WEATHER_START_MARKER)
    end_count = existing_content.count(WEATHER_END_MARKER)

    wrapped_block = f"{WEATHER_START_MARKER}\n{weather_section.strip()}\n{WEATHER_END_MARKER}"

    if start_count == 0 and end_count == 0:
        stripped = existing_content.rstrip("\r\n")
        if not stripped:
            return f"{wrapped_block}\n"
        return f"{stripped}\n\n{wrapped_block}\n"

    if start_count != 1 or end_count != 1:
        raise ReadmeMarkerError(
            f"Invalid weather markers in README: found {start_count} '{WEATHER_START_MARKER}' "
            f"and {end_count} '{WEATHER_END_MARKER}'. Expected either both or neither."
        )

    start_idx = existing_content.index(WEATHER_START_MARKER)
    end_idx = existing_content.index(WEATHER_END_MARKER)
    if start_idx > end_idx:
        raise ReadmeMarkerError(
            f"Invalid weather marker order in README: '{WEATHER_END_MARKER}' appears before '{WEATHER_START_MARKER}'."
        )

    before = existing_content[:start_idx]
    after = existing_content[end_idx + len(WEATHER_END_MARKER):]
    return f"{before}{wrapped_block}{after}"


def write_text_atomic(path: Path, content: str) -> None:
    """Atomically write UTF-8 text using LF newlines to avoid partial README corruption."""
    parent = path.parent
    if not parent.exists():
        raise WeatherUpdateError(f"Target README directory does not exist: {parent}")

    fd, tmp_name = tempfile.mkstemp(prefix=".readme_weather_", suffix=".tmp", dir=str(parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
        os.replace(tmp_path, path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink(missing_ok=True)
        raise


def update_readme_file(readme_path: Path, weather_section: str, *, dry_run: bool = False) -> bool:
    """Update README.md on disk if content changed. Returns True if changed."""
    if readme_path.exists():
        existing_content = readme_path.read_text(encoding="utf-8")
    else:
        existing_content = ""

    updated_content = update_readme_content(existing_content, weather_section)
    if updated_content == existing_content:
        return False

    if not dry_run:
        write_text_atomic(readme_path, updated_content)
    return True


def _build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Update a GitHub profile README.md with an OpenWeatherMap forecast."
    )
    parser.add_argument(
        "--readme",
        type=Path,
        default=None,
        help="Path to README.md (defaults to README_PATH env var or 'README.md').",
    )
    parser.add_argument(
        "--city",
        default=None,
        help=f"Location query for OpenWeatherMap (defaults to WEATHER_CITY env var or {DEFAULT_CITY!r}).",
    )
    parser.add_argument(
        "--timezone",
        default=None,
        help="Optional IANA timezone override (defaults to WEATHER_TIMEZONE or API timezone).",
    )
    parser.add_argument(
        "--mode",
        default=None,
        help="OpenWeatherMap forecast mode: 'auto', 'onecall30', or 'forecast25'.",
    )
    parser.add_argument(
        "--mock-file",
        type=Path,
        default=None,
        help="Optional path to a local OpenWeatherMap JSON file for offline testing.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Render and validate output without writing changes to README.md.",
    )
    return parser


def _configure_stdio() -> None:
    """Ensure stdout/stderr handle UTF-8 safely across Windows and Linux."""
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except OSError:
                pass


def run(argv: list[str] | None = None) -> int:
    """CLI entrypoint returning process exit code."""
    _configure_stdio()
    parser = _build_arg_parser()
    args = parser.parse_args(argv)

    api_key = (
        os.environ.get("OPENWEATHER_API_KEY", "").strip()
        or os.environ.get("WEATHER_API_KEY", "").strip()
    )
    city = (args.city or os.environ.get("WEATHER_CITY") or "").strip() or DEFAULT_CITY
    tz_override = (args.timezone or os.environ.get("WEATHER_TIMEZONE") or "").strip() or None
    mode = (args.mode or os.environ.get("WEATHER_OWM_MODE") or DEFAULT_OWM_MODE).strip()
    readme_env = os.environ.get("README_PATH", "").strip()
    readme_path = args.readme if args.readme is not None else (Path(readme_env) if readme_env else DEFAULT_README_PATH)

    try:
        if args.mock_file is not None:
            if not args.mock_file.exists():
                raise ConfigurationError(f"Mock JSON file not found: {args.mock_file}")
            try:
                payload = json.loads(args.mock_file.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                raise WeatherDataError(f"Failed to read mock JSON file: {exc}") from None
        else:
            payload = fetch_forecast(api_key=api_key, city=city, mode=mode)

        forecast = parse_weather_payload(payload, timezone_override=tz_override)
        rendered_section = render_weather_section(forecast)
        changed = update_readme_file(readme_path, rendered_section, dry_run=args.dry_run)

        if args.dry_run:
            status_msg = "would update" if changed else "already up to date"
            print(
                f"[DRY-RUN] Rendered forecast for {forecast.current.location_display} "
                f"({forecast.current.date_str}) - {readme_path} {status_msg}."
            )
        elif changed:
            print(
                f"[OK] Updated {readme_path} with weather forecast for "
                f"{forecast.current.location_display} ({forecast.current.date_str}, "
                f"{forecast.current.temp_c:.1f} °C, {forecast.current.condition_text})."
            )
        else:
            print(
                f"[OK] {readme_path} is already up to date for "
                f"{forecast.current.location_display} ({forecast.current.date_str})."
            )
        return 0
    except WeatherUpdateError as exc:
        safe_msg = redact_secret(str(exc), api_key)
        if os.environ.get("GITHUB_ACTIONS") == "true":
            print(f"::error::{safe_msg}")
        print(f"[ERROR] {safe_msg}", file=sys.stderr)
        return 1
    except Exception as exc:
        safe_msg = redact_secret(str(exc), api_key)
        if os.environ.get("GITHUB_ACTIONS") == "true":
            print(f"::error::Unexpected failure: {type(exc).__name__}: {safe_msg}")
        print(f"[ERROR] Unexpected failure: {type(exc).__name__}: {safe_msg}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(run())

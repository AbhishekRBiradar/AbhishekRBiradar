#!/usr/bin/env python3
"""Automated GitHub Profile Weather Dashboard updater.

Fetches current weather and 24-hour forecast data from WeatherAPI.com,
formats a GitHub-compatible Markdown/HTML weather section, and updates
only the marker-delimited block inside README.md.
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
WEATHER_API_URL = "https://api.weatherapi.com/v1/forecast.json"
REQUEST_TIMEOUT_SECONDS = 15
MAX_ERROR_BODY_BYTES = 65536
EXPECTED_HOURLY_COUNT = 24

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


class WeatherUpdateError(Exception):
    """Base exception for weather dashboard update failures."""


class ConfigurationError(WeatherUpdateError):
    """Raised when required configuration or environment variables are invalid."""


class WeatherAPIError(WeatherUpdateError):
    """Raised when WeatherAPI returns an error or cannot be reached."""


class WeatherDataError(WeatherUpdateError):
    """Raised when the WeatherAPI payload is missing required fields or malformed."""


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
    """Normalized single-hour forecast entry."""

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
    """Scrub API keys and query-string key parameters from log/error text."""
    cleaned = re.sub(r"([?&]key=)[^&\s\"']+", r"\1***REDACTED***", text, flags=re.IGNORECASE)
    if secret:
        for candidate in {
            secret,
            urllib.parse.quote(secret, safe=""),
            urllib.parse.quote_plus(secret),
        }:
            if candidate:
                cleaned = cleaned.replace(candidate, "***REDACTED***")
    return cleaned


def _parse_local_datetime(value: str, field_name: str) -> dt.datetime:
    """Parse a WeatherAPI local datetime string ('YYYY-MM-DD HH:MM')."""
    if not isinstance(value, str) or not value.strip():
        raise WeatherDataError(f"Missing or empty datetime field '{field_name}'.")
    text = value.strip()
    for fmt in ("%Y-%m-%d %H:%M", "%Y-%m-%d %H:%M:%S"):
        try:
            return dt.datetime.strptime(text, fmt)
        except ValueError:
            continue
    raise WeatherDataError(f"Invalid datetime format for '{field_name}': {text!r}")


def _compute_location_offset_seconds(location: dict[str, Any]) -> int | None:
    """Derive a UTC offset in seconds from WeatherAPI localtime and epoch, if available."""
    localtime_raw = location.get("localtime")
    epoch_raw = location.get("localtime_epoch")
    if not isinstance(localtime_raw, str) or isinstance(epoch_raw, bool) or not isinstance(epoch_raw, (int, float)):
        return None
    try:
        naive_local = _parse_local_datetime(localtime_raw, "location.localtime")
        utc_dt = dt.datetime.fromtimestamp(float(epoch_raw), tz=dt.timezone.utc).replace(tzinfo=None)
    except (WeatherDataError, OverflowError, OSError, ValueError):
        return None
    offset_seconds = int(round((naive_local - utc_dt).total_seconds()))
    # Valid Earth timezone offsets fall within [-12h, +14h].
    if -43200 <= offset_seconds <= 50400:
        return offset_seconds
    return None


def resolve_timezone(
    tz_name: str,
    *,
    allow_offset_fallback: bool = False,
    fallback_offset_seconds: int | None = None,
) -> dt.tzinfo:
    """Resolve an IANA timezone name, falling back cleanly when system tzdata is absent."""
    if not isinstance(tz_name, str) or not tz_name.strip():
        raise ConfigurationError("Timezone name must not be empty.")
    name = tz_name.strip()

    try:
        return ZoneInfo(name)
    except ZoneInfoNotFoundError:
        if name in _FALLBACK_TIMEZONES:
            return _FALLBACK_TIMEZONES[name]
        if allow_offset_fallback and fallback_offset_seconds is not None:
            return dt.timezone(dt.timedelta(seconds=fallback_offset_seconds))
        raise ConfigurationError(
            f"Unknown or unavailable timezone '{name}'. "
            "Use a valid IANA timezone such as 'Asia/Kolkata'."
        ) from None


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


def normalize_icon_url(raw_url: str) -> str:
    """Normalize and validate a WeatherAPI condition icon URL."""
    if not isinstance(raw_url, str) or not raw_url.strip():
        raise WeatherDataError("Missing weather condition icon URL.")
    url = raw_url.strip()
    if url.startswith("//"):
        url = f"https:{url}"
    elif url.startswith("http://"):
        url = f"https://{url[len('http://'):]}"

    parsed = urllib.parse.urlparse(url)
    if parsed.scheme != "https" or not parsed.netloc or any(ch.isspace() for ch in url):
        raise WeatherDataError(f"Invalid weather condition icon URL: {raw_url!r}")
    return url


def _epoch_or_local_to_dt(
    mapping: dict[str, Any],
    epoch_key: str,
    local_key: str,
    tz: dt.tzinfo,
    context: str,
) -> dt.datetime:
    """Convert an epoch timestamp or local datetime string into a timezone-aware datetime."""
    epoch_val = mapping.get(epoch_key)
    if epoch_val is not None:
        if isinstance(epoch_val, bool) or not isinstance(epoch_val, (int, float)):
            raise WeatherDataError(f"Invalid timestamp '{context}.{epoch_key}'.")
        epoch_float = float(epoch_val)
        if not math.isfinite(epoch_float) or epoch_float < 0:
            raise WeatherDataError(f"Invalid timestamp value '{context}.{epoch_key}'.")
        try:
            return dt.datetime.fromtimestamp(epoch_float, tz=tz)
        except (OverflowError, OSError, ValueError) as exc:
            raise WeatherDataError(f"Out-of-range timestamp '{context}.{epoch_key}'.") from exc

    local_val = mapping.get(local_key)
    if isinstance(local_val, str) and local_val.strip():
        naive = _parse_local_datetime(local_val, f"{context}.{local_key}")
        return naive.replace(tzinfo=tz)

    raise WeatherDataError(f"Missing timestamp fields '{context}.{epoch_key}' and '{context}.{local_key}'.")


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


def _build_location_strings(location: dict[str, Any]) -> tuple[str, str]:
    """Build full ('City, State, Country') and summary ('City, Country') location strings."""
    city = _require_non_empty_str(location, "name", "location")
    region_raw = location.get("region")
    region = region_raw.strip() if isinstance(region_raw, str) else ""
    country = _require_non_empty_str(location, "country", "location")

    full_parts: list[str] = [city]
    for part in (region, country):
        if part and part.casefold() not in {existing.casefold() for existing in full_parts}:
            full_parts.append(part)

    summary_parts: list[str] = [city]
    if country.casefold() != city.casefold():
        summary_parts.append(country)

    return ", ".join(full_parts), ", ".join(summary_parts)


def _extract_api_error_detail(raw_body: bytes, api_key: str) -> tuple[int | None, str]:
    """Safely extract WeatherAPI JSON error code and message without exposing secrets."""
    if not raw_body:
        return None, "No error details returned by server."
    try:
        decoded = raw_body.decode("utf-8", errors="replace")
        payload = json.loads(decoded)
    except json.JSONDecodeError:
        snippet = redact_secret(raw_body[:200].decode("utf-8", errors="replace").strip(), api_key)
        return None, snippet or "Non-JSON error response."

    if isinstance(payload, dict) and isinstance(payload.get("error"), dict):
        err = payload["error"]
        code = err.get("code") if isinstance(err.get("code"), int) else None
        msg = err.get("message")
        safe_msg = redact_secret(str(msg), api_key) if msg else "Unknown API error."
        return code, safe_msg
    return None, "Unexpected error response format."


def _classify_http_error(http_status: int, api_code: int | None, api_message: str) -> WeatherAPIError:
    """Map HTTP status and WeatherAPI error codes to actionable, safe messages."""
    code_hint = f" (HTTP {http_status}, API code {api_code})" if api_code is not None else f" (HTTP {http_status})"
    if http_status == 401 or api_code in {1002, 2006, 2008}:
        return WeatherAPIError(
            f"Authentication failed{code_hint}: {api_message} "
            "Check that WEATHER_API_KEY is valid and active."
        )
    if http_status in {403, 429} or api_code in {2007, 2009}:
        return WeatherAPIError(
            f"WeatherAPI quota, access, or rate limit error{code_hint}: {api_message}"
        )
    if http_status == 400 or api_code in {1003, 1005, 1006}:
        return WeatherAPIError(
            f"Invalid WeatherAPI request or location{code_hint}: {api_message}"
        )
    return WeatherAPIError(f"WeatherAPI request failed{code_hint}: {api_message}")


def fetch_forecast(
    api_key: str,
    city: str,
    *,
    timeout: int = REQUEST_TIMEOUT_SECONDS,
) -> dict[str, Any]:
    """Fetch 24-hour forecast JSON from WeatherAPI.com."""
    if not api_key or not api_key.strip():
        raise ConfigurationError("WEATHER_API_KEY is missing or empty.")
    if not city or not city.strip():
        raise ConfigurationError("WEATHER_CITY is missing or empty.")

    clean_key = api_key.strip()
    clean_city = city.strip()

    query = urllib.parse.urlencode(
        {
            "key": clean_key,
            "q": clean_city,
            "days": "1",
            "aqi": "no",
            "alerts": "no",
        }
    )
    url = f"{WEATHER_API_URL}?{query}"
    request = urllib.request.Request(
        url,
        headers={
            "Accept": "application/json",
            "User-Agent": "abhishek-github-weather/1.0",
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
        api_code, api_msg = _extract_api_error_detail(err_body, clean_key)
        raise _classify_http_error(exc.code, api_code, api_msg) from None
    except (TimeoutError, socket.timeout) as exc:
        safe_err = redact_secret(str(exc), clean_key)
        raise WeatherAPIError(
            f"WeatherAPI request timed out after {timeout}s ({safe_err})."
        ) from None
    except urllib.error.URLError as exc:
        reason = redact_secret(str(exc.reason), clean_key)
        raise WeatherAPIError(f"Network error contacting WeatherAPI: {reason}") from None
    except OSError as exc:
        safe_err = redact_secret(str(exc), clean_key)
        raise WeatherAPIError(f"Unexpected network I/O error contacting WeatherAPI: {safe_err}") from None

    if status < 200 or status >= 300:
        raise WeatherAPIError(f"Unexpected HTTP status {status} from WeatherAPI.")

    try:
        payload = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise WeatherAPIError(f"Invalid JSON response from WeatherAPI: {exc}") from None

    if not isinstance(payload, dict):
        raise WeatherAPIError("WeatherAPI returned a non-object JSON payload.")

    if isinstance(payload.get("error"), dict):
        err = payload["error"]
        api_code = err.get("code") if isinstance(err.get("code"), int) else None
        api_msg = redact_secret(str(err.get("message") or "Unknown API error."), clean_key)
        raise _classify_http_error(400, api_code, api_msg)

    return payload


def parse_weather_payload(
    payload: dict[str, Any],
    *,
    timezone_override: str | None = None,
) -> WeatherForecast:
    """Validate and transform raw WeatherAPI JSON into normalized domain objects."""
    if not isinstance(payload, dict):
        raise WeatherDataError("Weather payload must be a JSON object.")

    location = _require_dict(payload.get("location"), "location")
    current_raw = _require_dict(payload.get("current"), "current")
    forecast_raw = _require_dict(payload.get("forecast"), "forecast")

    forecast_days = forecast_raw.get("forecastday")
    if not isinstance(forecast_days, list) or not forecast_days:
        raise WeatherDataError("Missing 'forecast.forecastday' entries in WeatherAPI response.")
    today_raw = _require_dict(forecast_days[0], "forecast.forecastday[0]")

    location_display, summary_location = _build_location_strings(location)

    api_tz_id = location.get("tz_id")
    api_tz_str = api_tz_id.strip() if isinstance(api_tz_id, str) and api_tz_id.strip() else None
    if timezone_override and timezone_override.strip():
        tz = resolve_timezone(timezone_override.strip())
    else:
        target_tz = api_tz_str or DEFAULT_TIMEZONE
        tz = resolve_timezone(
            target_tz,
            allow_offset_fallback=True,
            fallback_offset_seconds=_compute_location_offset_seconds(location),
        )

    current_cond = _require_dict(current_raw.get("condition"), "current.condition")
    current_condition_text = _require_non_empty_str(current_cond, "text", "current.condition")
    current_icon_url = normalize_icon_url(_require_non_empty_str(current_cond, "icon", "current.condition"))

    temp_c = _require_number(current_raw, "temp_c", "current")
    feelslike_c = _require_number(current_raw, "feelslike_c", "current")
    humidity_val = _require_number(current_raw, "humidity", "current")
    if not (0 <= humidity_val <= 100):
        raise WeatherDataError(f"Humidity out of valid range [0, 100]: {humidity_val}")
    wind_kph = _require_number(current_raw, "wind_kph", "current")

    last_updated_dt = _epoch_or_local_to_dt(
        current_raw,
        "last_updated_epoch",
        "last_updated",
        tz,
        "current",
    )

    if location.get("localtime_epoch") is not None or location.get("localtime") is not None:
        current_date_dt = _epoch_or_local_to_dt(
            location,
            "localtime_epoch",
            "localtime",
            tz,
            "location",
        )
    else:
        date_text = _require_non_empty_str(today_raw, "date", "forecast.forecastday[0]")
        try:
            current_date_dt = dt.datetime.strptime(date_text, "%Y-%m-%d").replace(tzinfo=tz)
        except ValueError as exc:
            raise WeatherDataError(f"Invalid forecast date '{date_text}'.") from exc

    tz_label = _format_tz_label(last_updated_dt)
    current = CurrentWeather(
        location_display=location_display,
        summary_location=summary_location,
        date_str=current_date_dt.strftime("%d/%m/%Y"),
        last_updated_str=f"{last_updated_dt.strftime('%d/%m/%Y %H:%M')} {tz_label}",
        condition_text=current_condition_text,
        icon_url=current_icon_url,
        temp_c=temp_c,
        feelslike_c=feelslike_c,
        humidity=int(round(humidity_val)),
        wind_kph=wind_kph,
    )

    hours_raw = today_raw.get("hour")
    if not isinstance(hours_raw, list) or len(hours_raw) != EXPECTED_HOURLY_COUNT:
        actual_count = len(hours_raw) if isinstance(hours_raw, list) else 0
        raise WeatherDataError(
            f"Missing or incomplete hourly forecast: expected {EXPECTED_HOURLY_COUNT} records, got {actual_count}."
        )

    parsed_hours: list[tuple[dt.datetime, HourlyForecast]] = []
    for idx, item in enumerate(hours_raw):
        ctx = f"forecast.forecastday[0].hour[{idx}]"
        hour_obj = _require_dict(item, ctx)
        hour_dt = _epoch_or_local_to_dt(hour_obj, "time_epoch", "time", tz, ctx)
        cond_obj = _require_dict(hour_obj.get("condition"), f"{ctx}.condition")
        cond_text = _require_non_empty_str(cond_obj, "text", f"{ctx}.condition")
        icon_url = normalize_icon_url(_require_non_empty_str(cond_obj, "icon", f"{ctx}.condition"))
        hour_temp_c = _require_number(hour_obj, "temp_c", ctx)
        hour_wind_kph = _require_number(hour_obj, "wind_kph", ctx)

        parsed_hours.append(
            (
                hour_dt,
                HourlyForecast(
                    hour_label=hour_dt.strftime("%H:00"),
                    condition_text=cond_text,
                    icon_url=icon_url,
                    temp_c=hour_temp_c,
                    wind_kph=hour_wind_kph,
                ),
            )
        )

    parsed_hours.sort(key=lambda pair: pair[0])
    hourly = [entry for _, entry in parsed_hours]

    seen_labels = [entry.hour_label for entry in hourly]
    if len(set(seen_labels)) != EXPECTED_HOURLY_COUNT:
        raise WeatherDataError("Hourly forecast does not contain 24 distinct hour slots.")

    return WeatherForecast(current=current, hourly=hourly)


def render_weather_section(forecast: WeatherForecast) -> str:
    """Render GitHub-compatible Markdown and HTML for the weather dashboard."""
    cur = forecast.current

    esc_full_loc = html.escape(cur.location_display, quote=True)
    esc_summary_loc = html.escape(cur.summary_location, quote=True)
    esc_date = html.escape(cur.date_str, quote=True)
    esc_cond = html.escape(cur.condition_text, quote=True)
    esc_icon = html.escape(cur.icon_url, quote=True)
    esc_updated = html.escape(cur.last_updated_str, quote=True)

    hour_headers = "\n".join(f"<th>{html.escape(h.hour_label, quote=True)}</th>" for h in forecast.hourly)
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
        "### 🌦️ Today's Weather Forecast in My Hometown",
        "",
        "<p>",
        f'<img src="{esc_icon}" width="25" height="25" alt="{esc_cond}" />',
        f"<b>{esc_full_loc} — {esc_date} ({esc_cond})</b>",
        "</p>",
        "",
        "<p>",
        (
            f"<b>Temperature:</b> {cur.temp_c:.1f} °C (Feels like {cur.feelslike_c:.1f} °C) "
            f"&middot; <b>Condition:</b> {esc_cond} "
            f"&middot; <b>Humidity:</b> {cur.humidity}% "
            f"&middot; <b>Wind:</b> {cur.wind_kph:.1f} km/h "
            f"&middot; <sub>Last updated: {esc_updated}</sub>"
        ),
        "</p>",
        "",
        "<details>",
        (
            f'<summary><b>{esc_summary_loc} — {esc_date} '
            f'(<img src="{esc_icon}" width="22" height="22" alt="{esc_cond}" /> '
            f"{esc_cond}) — View hourly weather forecast</b></summary>"
        ),
        "<br />",
        "<table>",
        "<thead>",
        "<tr>",
        "<th>Hour</th>",
        hour_headers,
        "</tr>",
        "</thead>",
        "<tbody>",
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
        "</tbody>",
        "</table>",
        f'<div align="right"><sub>Updated at: {esc_updated} &middot; <a href="https://github.com/AbhishekRBiradar/Weather">AbhishekRBiradar/Weather</a></sub></div>',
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
        description="Update a GitHub profile README.md with a 24-hour WeatherAPI forecast."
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
        help=f"Location query for WeatherAPI (defaults to WEATHER_CITY env var or {DEFAULT_CITY!r}).",
    )
    parser.add_argument(
        "--timezone",
        default=None,
        help="Optional IANA timezone override (defaults to WEATHER_TIMEZONE or API location tz_id).",
    )
    parser.add_argument(
        "--mock-file",
        type=Path,
        default=None,
        help="Optional path to a local WeatherAPI JSON file for offline testing.",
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

    api_key = os.environ.get("WEATHER_API_KEY", "").strip()
    city = (args.city or os.environ.get("WEATHER_CITY") or "").strip() or DEFAULT_CITY
    tz_override = (args.timezone or os.environ.get("WEATHER_TIMEZONE") or "").strip() or None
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
            payload = fetch_forecast(api_key=api_key, city=city)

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
        print(f"[ERROR] {safe_msg}", file=sys.stderr)
        return 1
    except Exception as exc:
        safe_msg = redact_secret(str(exc), api_key)
        print(f"[ERROR] Unexpected failure: {type(exc).__name__}: {safe_msg}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(run())

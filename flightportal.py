#!/usr/bin/env python3
"""Terminal version of smartbutnot/flightportal (originally for Adafruit MatrixPortal).

Polls FlightRadar24 for aircraft within a geographic bounding box and renders
flight details in the terminal with optional ANSI matrix animation.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import gzip
import json
import math
import os
from pathlib import Path
import shutil
import signal
import sys
import time
import tomllib
import urllib.error
import urllib.request

# How often to query FlightRadar24 (seconds)
QUERY_DELAY = 30

# Colours and timings (matching original code.py constants)
ROW_ONE_COLOUR = 0xEE82EE
ROW_TWO_COLOUR = 0x4B0082
ROW_THREE_COLOUR = 0xFFA500
PLANE_COLOUR = 0x4B0082

# Time in seconds to wait between scrolling one label and the next
PAUSE_BETWEEN_LABEL_SCROLLING = 3.0
# Speed plane animation moves (seconds per column shift)
PLANE_SPEED = 0.04
# Speed text labels scroll (seconds per character shift)
TEXT_SPEED = 0.04

DISPLAY_WIDTH = 64
KM_PER_MILE = 1.609344
DEFAULT_RADIUS_KM = 20.0
IP_GEOLOCATION_URLS = (
    "https://ipapi.co/json/",
    "https://ipwho.is/",
    "https://ipinfo.io/json",
)

FLIGHT_SEARCH_HEAD = "https://data-cloud.flightradar24.com/zones/fcgi/feed.js?bounds="
FLIGHT_SEARCH_TAIL = (
    "&faa=1&satellite=1&mlat=1&flarm=1&adsb=1&gnd=0&air=1&vehicles=0"
    "&estimated=0&maxage=14400&gliders=0&stats=0&ems=1&limit=1"
)
FLIGHT_LONG_DETAILS_HEAD = "https://data-live.flightradar24.com/clickhandler/?flight="

REQUEST_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:106.0) "
        "Gecko/20100101 Firefox/106.0"
    ),
    "Cache-Control": "no-store, no-cache, must-revalidate, post-check=0, pre-check=0",
    "Accept": "application/json",
}

# Exact 12x10 plane sprite coordinates from the original displayio.Bitmap
PLANE_PIXELS = {
    (6, 0), (6, 1), (5, 1), (4, 2), (5, 2), (6, 2),
    (9, 3), (5, 3), (4, 3), (3, 3),
    (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4),
    (1, 5), (2, 5), (3, 5), (4, 5), (5, 5), (6, 5), (7, 5), (8, 5), (9, 5),
    (9, 6), (5, 6), (4, 6), (3, 6),
    (6, 9), (6, 8), (5, 8), (4, 7), (5, 7), (6, 7),
}
PLANE_WIDTH = 12
PLANE_HEIGHT = 10


@dataclass
class FlightInfo:
    """Display strings and identifiers extracted from FlightRadar24 details."""

    flight_id: str
    flight_number: str
    callsign: str
    row1_short: str
    row1_long: str
    row2_short: str
    row2_long: str
    row3_short: str
    row3_long: str


def hex_to_ansi_fg(hex_colour: int, use_color: bool) -> str:
    """Return a 24-bit ANSI foreground escape sequence for a 0xRRGGBB integer."""
    if not use_color:
        return ""
    r = (hex_colour >> 16) & 0xFF
    g = (hex_colour >> 8) & 0xFF
    b = hex_colour & 0xFF
    return f"\033[38;2;{r};{g};{b}m"


def ansi_reset(use_color: bool) -> str:
    """Return ANSI reset sequence when color output is enabled."""
    return "\033[0m" if use_color else ""


def build_plane_sprite_rows() -> list[str]:
    """Pack the 12x10 plane bitmap into 5 terminal lines using Unicode half-blocks."""
    rows: list[str] = []
    for y in range(0, PLANE_HEIGHT, 2):
        chars: list[str] = []
        for x in range(PLANE_WIDTH):
            top = (x, y) in PLANE_PIXELS
            bottom = (x, y + 1) in PLANE_PIXELS
            if top and bottom:
                chars.append("█")
            elif top:
                chars.append("▀")
            elif bottom:
                chars.append("▄")
            else:
                chars.append(" ")
        rows.append("".join(chars))
    return rows


def bounds_from_center(lat: float, lon: float, radius_km: float) -> str:
    """Compute a 'top_lat,bottom_lat,left_lon,right_lon' box around (lat, lon)."""
    if radius_km <= 0:
        raise ValueError(f"radius_km must be positive, got {radius_km}")
    delta_lat = radius_km / 111.32
    cos_lat = max(0.01, math.cos(math.radians(lat)))
    delta_lon = radius_km / (111.32 * cos_lat)
    top_lat = min(90.0, lat + delta_lat)
    bottom_lat = max(-90.0, lat - delta_lat)
    left_lon = max(-180.0, lon - delta_lon)
    right_lon = min(180.0, lon + delta_lon)
    return f"{top_lat:.4f},{bottom_lat:.4f},{left_lon:.4f},{right_lon:.4f}"


def _extract_geo_coords(payload: dict) -> tuple[float, float, str] | None:
    """Extract (lat, lon, label) from common IP geolocation JSON payloads."""
    if not isinstance(payload, dict) or payload.get("success") is False:
        return None

    lat = payload.get("latitude")
    lon = payload.get("longitude")
    if lat is None or lon is None:
        loc = payload.get("loc")
        if isinstance(loc, str) and "," in loc:
            lat_str, lon_str = loc.split(",", 1)
            lat, lon = lat_str.strip(), lon_str.strip()

    if lat is None or lon is None:
        return None

    lat_f = float(lat)
    lon_f = float(lon)
    city = payload.get("city") or ""
    region = payload.get("region") or ""
    country = payload.get("country_name") or payload.get("country") or ""
    label = ", ".join(part for part in (city, region, country) if part)
    return lat_f, lon_f, label


def geolocate_ip(timeout: float = 5.0) -> tuple[float, float, str]:
    """Resolve approximate (lat, lon, label) via public HTTPS IP geolocation."""
    errors: list[str] = []
    for url in IP_GEOLOCATION_URLS:
        try:
            payload = fetch_json(url, timeout=timeout)
            parsed = _extract_geo_coords(payload)
            if parsed is not None:
                return parsed
            errors.append(f"{url}: missing coordinates")
        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, ValueError, OSError) as exc:
            errors.append(f"{url}: {exc}")
    raise RuntimeError("IP geolocation failed (" + "; ".join(errors) + ")")


def load_bounds_box(
    cli_bounds: str | None,
    settings_path: Path,
    auto_location: bool = False,
    radius_km: float = DEFAULT_RADIUS_KM,
) -> tuple[str, str | None]:
    """Resolve bounding box and optional location note.

    Order: --bounds -> BOUNDS_BOX/bounds_box env var -> settings.toml -> IP geolocation.
    Pass auto_location=True to skip configured bounds and use IP geolocation directly.
    """
    raw = None if auto_location else (cli_bounds or os.getenv("BOUNDS_BOX") or os.getenv("bounds_box"))
    if not auto_location and not raw:
        candidate = settings_path
        if not candidate.is_file() and settings_path == Path("settings.toml"):
            candidate = Path(__file__).with_name("settings.toml")
        if candidate.is_file():
            with candidate.open("rb") as fh:
                config = tomllib.load(fh)
            raw = config.get("bounds_box") or config.get("BOUNDS_BOX")

    if not raw:
        lat, lon, label = geolocate_ip()
        bounds = bounds_from_center(lat, lon, radius_km)
        place = f"{label} " if label else ""
        note = f"IP location: {place}({lat:.4f}, {lon:.4f}), radius={radius_km:g} km"
        return bounds, note

    parts = [part.strip() for part in str(raw).split(",")]
    if len(parts) != 4:
        raise ValueError(
            f"Invalid bounds_box {raw!r}: expected 4 comma-separated numbers "
            "(top_lat,bottom_lat,left_lon,right_lon)."
        )
    for part in parts:
        float(part)
    return ",".join(parts), None


def fetch_json(url: str, timeout: float = 10.0) -> dict:
    """Perform an HTTP GET request and decode the JSON response."""
    req = urllib.request.Request(url, headers=REQUEST_HEADERS, method="GET")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read()
        if resp.headers.get("Content-Encoding", "").lower() == "gzip":
            raw = gzip.decompress(raw)
    return json.loads(raw.decode("utf-8"))


def extract_first_flight_id(search_data: dict) -> str | None:
    """Return the first aircraft flight ID from an FR24 feed.js payload."""
    if not isinstance(search_data, dict):
        return None
    for flight_id, flight_info in search_data.items():
        if flight_id in ("version", "full_count", "stats"):
            continue
        if isinstance(flight_info, list) and len(flight_info) > 13:
            return str(flight_id)
    return None


def get_flight_id(bounds_box: str) -> str | None:
    """Query FlightRadar24 for the first airborne flight inside bounds_box."""
    url = f"{FLIGHT_SEARCH_HEAD}{bounds_box}{FLIGHT_SEARCH_TAIL}"
    data = fetch_json(url)
    return extract_first_flight_id(data)


def get_flight_details(flight_id: str) -> dict:
    """Fetch full flight details JSON for a given FR24 flight ID."""
    url = f"{FLIGHT_LONG_DETAILS_HEAD}{flight_id}"
    return fetch_json(url)


def _format_pair(left: str, right: str) -> str:
    """Join two optional route labels cleanly with a hyphen when both exist."""
    if left and right:
        return f"{left}-{right}"
    return left or right


def parse_details_json(flight_id: str, long_json: dict) -> FlightInfo | None:
    """Extract display strings from an FR24 clickhandler response."""
    if not isinstance(long_json, dict):
        return None

    identification = long_json.get("identification") or {}
    number_info = identification.get("number") or {}
    flight_number = number_info.get("default") or ""
    flight_callsign = identification.get("callsign") or ""

    aircraft_model_info = (long_json.get("aircraft") or {}).get("model") or {}
    aircraft_code = aircraft_model_info.get("code") or ""
    aircraft_model = aircraft_model_info.get("text") or ""

    airline_name = (long_json.get("airline") or {}).get("name") or ""

    airport_info = long_json.get("airport") or {}
    origin = airport_info.get("origin") or {}
    destination = airport_info.get("destination") or {}

    origin_name = (origin.get("name") or "").replace(" Airport", "")
    origin_code = (origin.get("code") or {}).get("iata") or ""
    destination_name = (destination.get("name") or "").replace(" Airport", "")
    destination_code = (destination.get("code") or {}).get("iata") or ""

    # Optional telemetry fields preserved from code.py for custom filters:
    # trail = long_json.get("trail") or []
    # altitude = trail[0].get("alt") if trail else None
    # speed = trail[0].get("spd") if trail else None
    # heading = trail[0].get("hd") if trail else None

    return FlightInfo(
        flight_id=flight_id,
        flight_number=flight_number,
        callsign=flight_callsign,
        row1_short=flight_number or flight_callsign,
        row1_long=airline_name,
        row2_short=_format_pair(origin_code, destination_code),
        row2_long=_format_pair(origin_name, destination_name),
        row3_short=aircraft_code,
        row3_long=aircraft_model,
    )


class TerminalMatrixDisplay:
    """Renders the 3-row MatrixPortal display and plane animation in a terminal."""

    def __init__(self, width: int, use_color: bool, animate: bool) -> None:
        term_cols = shutil.get_terminal_size((80, 24)).columns
        self.width = max(20, min(width, max(20, term_cols - 4)))
        self.use_color = use_color
        self.animate = animate
        self.sprite_rows = build_plane_sprite_rows()
        self._panel_drawn = False
        self._cursor_hidden = False

    def __enter__(self) -> TerminalMatrixDisplay:
        if self.animate:
            sys.stdout.write("\033[?25l")
            sys.stdout.flush()
            self._cursor_hidden = True
        return self

    def __exit__(self, *_args: object) -> None:
        if self._cursor_hidden:
            sys.stdout.write("\033[?25h" + ansi_reset(self.use_color))
            sys.stdout.flush()
            self._cursor_hidden = False

    def _draw_lines(self, lines: list[str]) -> None:
        """Draw or redraw a fixed-height block of lines in place."""
        if self._panel_drawn:
            sys.stdout.write(f"\033[{len(lines)}A")
        for line in lines:
            sys.stdout.write(f"\r\033[2K{line}\n")
        sys.stdout.flush()
        self._panel_drawn = True

    def _render_box(
        self,
        body_lines: list[str],
        colours: list[int],
        status: str = "",
    ) -> None:
        """Render a bordered panel with coloured content lines."""
        border = "+" + "-" * self.width + "+"
        reset = ansi_reset(self.use_color)
        frame = [border]
        for text, colour in zip(body_lines, colours):
            padded = text[: self.width].ljust(self.width)
            fg = hex_to_ansi_fg(colour, self.use_color)
            frame.append(f"|{fg}{padded}{reset}|")
        bottom = f"+{'-' * self.width}+"
        if status:
            term_cols = shutil.get_terminal_size((80, 24)).columns
            max_status = max(0, term_cols - len(bottom) - 2)
            if max_status > 0:
                bottom = f"{bottom} {status[:max_status]}"
        frame.append(bottom)
        self._draw_lines(frame)

    def _render_text_rows(
        self,
        row1: str,
        row2: str,
        row3: str,
        status: str = "",
    ) -> None:
        """Render the 3 flight text rows padded to the 5-line panel height."""
        self._render_box(
            [row1, "", row2, "", row3],
            [ROW_ONE_COLOUR, 0x000000, ROW_TWO_COLOUR, 0x000000, ROW_THREE_COLOUR],
            status=status,
        )

    def plane_animation(self) -> None:
        """Scroll the 12x10 plane sprite right-to-left across the terminal panel."""
        if not self.animate:
            return
        colours = [PLANE_COLOUR] * len(self.sprite_rows)
        for x in range(self.width + 2, -PLANE_WIDTH - 1, -1):
            frame_rows: list[str] = []
            for sprite_line in self.sprite_rows:
                buf = [" "] * self.width
                for sx, ch in enumerate(sprite_line):
                    px = x + sx
                    if 0 <= px < self.width and ch != " ":
                        buf[px] = ch
                frame_rows.append("".join(buf))
            self._render_box(frame_rows, colours)
            time.sleep(PLANE_SPEED)

    def _scroll_row(
        self,
        rows: list[str],
        row_idx: int,
        long_text: str,
        short_text: str,
    ) -> None:
        """Scroll a single row from right to left, then restore short_text."""
        if not long_text:
            return
        if not self.animate:
            if short_text and long_text != short_text:
                rows[row_idx] = f"{short_text} | {long_text}"
            else:
                rows[row_idx] = long_text
            self._render_text_rows(rows[0], rows[1], rows[2])
            return

        for offset in range(self.width, -len(long_text), -1):
            if offset >= 0:
                visible = (" " * offset) + long_text
            else:
                visible = long_text[-offset:]
            rows[row_idx] = visible[: self.width]
            self._render_text_rows(rows[0], rows[1], rows[2])
            time.sleep(TEXT_SPEED)

        rows[row_idx] = short_text
        self._render_text_rows(rows[0], rows[1], rows[2])
        time.sleep(PAUSE_BETWEEN_LABEL_SCROLLING)

    def display_flight(self, info: FlightInfo) -> None:
        """Display short labels, pause, and scroll each row's long label."""
        rows = [info.row1_short, info.row2_short, info.row3_short]
        if not self.animate:
            pairs = (
                (info.row1_short, info.row1_long),
                (info.row2_short, info.row2_long),
                (info.row3_short, info.row3_long),
            )
            for idx, (short_text, long_text) in enumerate(pairs):
                if long_text:
                    rows[idx] = (
                        f"{short_text} | {long_text}"
                        if short_text and long_text != short_text
                        else long_text
                    )
            self._render_text_rows(rows[0], rows[1], rows[2])
            return

        self._render_text_rows(rows[0], rows[1], rows[2])
        time.sleep(PAUSE_BETWEEN_LABEL_SCROLLING)

        self._scroll_row(rows, 0, info.row1_long, info.row1_short)
        self._scroll_row(rows, 1, info.row2_long, info.row2_short)
        self._scroll_row(rows, 2, info.row3_long, info.row3_short)

    def clear_flight(self, status: str = "Scanning...") -> None:
        """Clear the panel when no flight is overhead."""
        self._render_text_rows("", "", "", status=status)


def print_plain_flight(info: FlightInfo) -> None:
    """Print flight details in plain line-oriented output (for logs or --plain)."""
    timestamp = time.strftime("%H:%M:%S")
    line1 = f"{info.row1_short} ({info.row1_long})" if info.row1_long else info.row1_short
    line2 = f"{info.row2_short} ({info.row2_long})" if info.row2_long else info.row2_short
    line3 = f"{info.row3_short} ({info.row3_long})" if info.row3_long else info.row3_short
    print(f"[{timestamp}] Flight {info.flight_id}: {line1 or 'N/A'} | {line2 or 'N/A'} | {line3 or 'N/A'}")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse command-line options."""
    parser = argparse.ArgumentParser(
        description="Track overhead flights from FlightRadar24 in your terminal."
    )
    parser.add_argument(
        "-b",
        "--bounds",
        help="Geographic bounds 'top_lat,bottom_lat,left_lon,right_lon' "
        "(overrides BOUNDS_BOX env var, settings.toml, and IP geolocation).",
    )
    parser.add_argument(
        "--auto-location",
        action="store_true",
        help="Detect approximate location via IP geolocation (also used automatically "
        "when no bounds are configured).",
    )
    radius_group = parser.add_mutually_exclusive_group()
    radius_group.add_argument(
        "--radius-km",
        type=float,
        default=None,
        help=f"Search box half-width in km when using IP geolocation (default: {DEFAULT_RADIUS_KM:g}).",
    )
    radius_group.add_argument(
        "--radius-miles",
        type=float,
        default=None,
        help="Search box half-width in miles when using IP geolocation.",
    )
    parser.add_argument(
        "--settings",
        type=Path,
        default=Path("settings.toml"),
        help="Path to optional settings.toml file (default: ./settings.toml).",
    )
    parser.add_argument(
        "--delay",
        type=float,
        default=QUERY_DELAY,
        help=f"Seconds between FR24 polls (default: {QUERY_DELAY}).",
    )
    parser.add_argument(
        "--once",
        action="store_true",
        help="Check once and exit instead of polling continuously.",
    )
    parser.add_argument(
        "--plain",
        action="store_true",
        help="Print plain text log lines instead of the animated terminal panel.",
    )
    parser.add_argument(
        "--no-animation",
        action="store_true",
        help="Disable scrolling/plane animations in panel mode.",
    )
    parser.add_argument(
        "--no-color",
        action="store_true",
        help="Disable ANSI 24-bit colors.",
    )
    return parser.parse_args(argv)


def run_poll_cycle(
    bounds_box: str,
    last_flight: str,
    display: TerminalMatrixDisplay | None,
    plain: bool,
) -> str:
    """Run one FR24 search + details lookup cycle and return the updated last_flight."""
    try:
        flight_id = get_flight_id(bounds_box)
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError) as exc:
        msg = f"Search error: {exc}"
        if plain or display is None:
            print(msg, file=sys.stderr)
        else:
            display.clear_flight(status=msg)
        return last_flight

    if not flight_id:
        if plain or display is None:
            print(f"[{time.strftime('%H:%M:%S')}] No flights in bounds.")
        else:
            display.clear_flight(status="No flights in bounds")
        return ""

    if flight_id == last_flight:
        return last_flight

    try:
        details_json = get_flight_details(flight_id)
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, OSError) as exc:
        msg = f"Details error for {flight_id}: {exc}"
        if plain or display is None:
            print(msg, file=sys.stderr)
        else:
            display.clear_flight(status=msg)
        return ""

    info = parse_details_json(flight_id, details_json)
    if info is None:
        msg = f"Failed to parse details for {flight_id}"
        if plain or display is None:
            print(msg, file=sys.stderr)
        else:
            display.clear_flight(status=msg)
        return ""

    if plain or display is None:
        print_plain_flight(info)
    else:
        display.clear_flight(status=f"New flight {flight_id}")
        display.plane_animation()
        display.display_flight(info)

    return flight_id


def main(argv: list[str] | None = None) -> int:
    """Entry point for the terminal flight tracker."""
    args = parse_args(argv)
    if args.radius_km is not None:
        radius_km = args.radius_km
    elif args.radius_miles is not None:
        radius_km = args.radius_miles * KM_PER_MILE
    else:
        radius_km = DEFAULT_RADIUS_KM

    try:
        bounds_box, location_note = load_bounds_box(
            args.bounds,
            args.settings,
            auto_location=args.auto_location,
            radius_km=radius_km,
        )
    except (ValueError, RuntimeError, OSError, tomllib.TOMLDecodeError) as exc:
        print(f"Configuration error: {exc}", file=sys.stderr)
        return 2

    use_plain = args.plain or not sys.stdout.isatty()
    use_color = not args.no_color and sys.stdout.isatty()
    animate = not args.no_animation and not use_plain

    stop_requested = False

    def _handle_sigterm(_signum: int, _frame: object) -> None:
        nonlocal stop_requested
        stop_requested = True

    signal.signal(signal.SIGTERM, _handle_sigterm)

    if location_note:
        print(location_note)
    print(f"FlightPortal terminal tracker | bounds={bounds_box}")
    last_flight = ""

    try:
        if use_plain:
            while not stop_requested:
                last_flight = run_poll_cycle(bounds_box, last_flight, None, plain=True)
                if args.once or stop_requested:
                    break
                time.sleep(args.delay)
        else:
            with TerminalMatrixDisplay(
                width=DISPLAY_WIDTH, use_color=use_color, animate=animate
            ) as display:
                display.clear_flight(status="Starting...")
                while not stop_requested:
                    last_flight = run_poll_cycle(
                        bounds_box, last_flight, display, plain=False
                    )
                    if args.once or stop_requested:
                        break
                    time.sleep(args.delay)
    except KeyboardInterrupt:
        print("\nStopped.")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

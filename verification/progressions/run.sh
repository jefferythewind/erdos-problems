#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for exe in consecutive scales recount higher; do
  g++ -std=c++17 -O3 "$exe.cpp" -o "$work/$exe"
  "$work/$exe" > "$work/result"
  case "$exe" in
    consecutive) diff consecutive.csv "$work/result" ;;
    scales|recount) diff scales.csv "$work/result" ;;
    higher) diff higher.txt "$work/result" ;;
  esac
done
python3 audit.py
python3 pell.py > "$work/pell"
diff pell.txt "$work/pell"
python3 scan.py > "$work/gaps"
diff prime-gaps.txt "$work/gaps"
python3 check.py
python3 penalties.py
if [ "${1:-}" = "--powers" ]; then
  for exe in powers gap_audit; do
    g++ -std=c++17 -O3 "$exe.cpp" -o "$work/$exe"
    "$work/$exe" > "$work/$exe.txt"
  done
  diff pairs.txt "$work/gap_audit.txt"
  python3 certificates.py > "$work/certs"
  diff certificates.txt "$work/certs"
fi

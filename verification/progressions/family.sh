#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 intervals.cpp -o "$tmp/intervals"
python3 generate.py "$tmp/intervals" > "$tmp/results.csv"
diff generated.csv "$tmp/results.csv"
python3 check_family.py
g++ -std=c++17 -O3 rank_check.cpp -lgmpxx -lgmp -o "$tmp/rank"
"$tmp/rank" > "$tmp/check.txt"
diff rank_check.txt "$tmp/check.txt"

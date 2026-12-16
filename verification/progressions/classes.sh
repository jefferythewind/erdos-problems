#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 small_classes.py
python3 pell23.py > "$tmp/orbit"
diff pell23.csv "$tmp/orbit"
for t in two_squares pell_rank; do
  g++ -std=c++17 -O3 "$t.cpp" -lgmpxx -lgmp -o "$tmp/$t"
  "$tmp/$t" > "$tmp/$t.txt"
  diff "$t.txt" "$tmp/$t.txt"
  cat "$tmp/$t.txt"
done

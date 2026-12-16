#!/usr/bin/env bash
set -eu
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
python3 bounds.py
python3 audit.py
if [ "${1:-}" = "--full" ]; then
  g++ -O3 -std=c++17 -fopenmp search.cpp -o search
  ./search > rerun.txt
  diff hits.txt rerun.txt
fi
python3 cover.py
python3 patterns.py
g++ -O3 -std=c++17 -fopenmp sieve.cpp -o sieve
g++ -O3 -std=c++17 count.cpp -o count
./sieve <patterns.txt >sieve.log
./count <patterns.txt
python3 finish.py >finish.log
diff witnesses.txt finish.log
cat finish.log

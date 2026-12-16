#!/usr/bin/env bash
set -eu
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
bash verify.sh >checks.log
g++ -std=c++17 -O3 consecutive.cpp -o consecutive
./consecutive >consecutive.log
g++ -std=c++17 -O3 -fopenmp independent.cpp -o independent
./independent < patterns.txt > independent.log
python3 cross.py > cross.log
python3 margins.py > margins.log
cat consecutive.log cross.log
tail -6 margins.log

# Erdős 137 for lengths 3 through 17

[Blocks17Reviewed.pdf](../../papers/short-blocks/Blocks17Reviewed.pdf) is a conditional research draft. The all-start argument depends on the comparison and local estimates listed in Section 14. The computations establish a separate finite exclusion. [Lean](../../lean/README.md#short-blocks) checks a conditional reduction. The large enumerations remain external.

Use Bash, GCC with OpenMP and unsigned 128-bit integers on 64-bit Linux, and Python 3.9 or later with assertions enabled. From this directory run

```sh
bash verify.sh --full
```

Allow several minutes for the original triple search. To use its supplied hits.txt instead, run bash verify.sh without arguments. Both modes rerun the new search, the direct small sieve, the independent counts, the witness checks and the rational inequalities. The scripts regenerate patterns.txt and sieve.log. OpenMP can change the order of survivor lines. To rebuild the paper run `tectonic Blocks17Reviewed.tex` in `papers/short-blocks` with `extra.tex` alongside it.

Each patterns.txt row gives the centre residue modulo 30030, its zero-based index, block length, exceptional prime and step. In sieve.log each survivor gives h, b, a, j, k with start h times b cubed times a squared minus j. The generated finish.log is compared with witnesses.txt. Its columns give start, length, zero-based index and singleton prime. The totals count block tests, including distinct lengths at the same start. The last 22 rows are independently checked by trial division in finish.py.

## Adversarial review

Run bash review.sh to rerun the original verification with the supplied hits file and then regenerate the independent checks. Compile Blocks17Reviewed.tex with extra.tex in the same directory. Pages 10 and 11 address the application of the literature and the sensitivity of all three cutoffs.

The run in consecutive.cpp generates all eligible integers through 2^55+1 by squarefree kernel, using 96 bands. A kernel is at most 6 times the cube root of this limit. Sorting detects runs without testing prime divisibility of neighbours. Endpoints use 128-bit multiplication before division. The first development version of this additional check overflowed its interval endpoints and stopped. The corrected run completed and reproduced the expected count and hits. This issue was confined to the new audit code.

The second sieve in independent.cpp uses the same mathematical parametrization and the patterns file, but groups cube coefficients by residue, solves for the square classes first, and checks candidate starts modulo prime squares. The sorted table and coverage are checked separately by cross.py using gcds with the rest of each block. Its test depends only on prime support above 3, so adding 30030 to a starting residue preserves the test. It also recomputes the entire products for the 22 final witnesses. The two implementations share the compiler and machine. They are separate implementations by the same author, with no independent referee involved.

margins.py uses the rational enclosures from bounds.py. Its negative stress test concerns the uniform estimates in the paper. Sharper case splitting might change those comparisons.

# Reproducing the progression checks

From this directory use `bash run.sh` with GCC supporting C++17 and unsigned 128-bit integers, Python 3.10+ with assertions enabled, and SymPy. Allow a few minutes. Add `--powers` for the separate powers of two and three searches, which use about 2 GB of memory. The shell script builds in a temporary directory.

## Consecutive triples

- consecutive.cpp sorts the powerful numbers through 10¹⁷ in bands, carrying the two previous entries across each boundary. Each powerful number has a unique form a²b³ with b squarefree. Every odd exponent supplies a factor of b and the remaining exponents are even. The index in consecutive.csv is one-based.
- audit.py checks the exact rank of every reported term and its predecessor by summing floor square roots over squarefree b. This checks all hits independently of the sliding windows. It does not certify completeness on its own.
- scales.cpp checks the entire reduced pair (71,039,123,397,841, 20,641) from the [research note](../../problems/938/README.md). For each squarefree b it tests the first a²b³ above the left endpoint and skips the midpoint if necessary. recount.cpp separately counts representations in each open gap allowing all b. Multiplicity of representations cannot affect whether a gap is empty.
- pell.py checks the first 16 terms of van Doorn's recurrence in Section 3.2 of [arXiv:2605.06697](https://arxiv.org/html/2605.06697v1). The recorded b and coefficient a give an additional powerful entry a²b³. An obstruction suffices, so the search stops on finding one.

## Arbitrary progressions

The conjecture that a powerful progression always has at least two distinct prime factors in its gap is false. The family 7, 8, 9 multiplied by 7ⁿ works for every n ≥ 2. The primitive example 125, 1156, 2187 has gap 1031. Neither establishes consecutiveness. For instance 361 lies strictly between 343 and 392.

- scan.py records all prime-power gaps through last term 10⁷ in prime-gaps.txt. Columns give the three entries, prime, exponent and gcd of the first two terms. There are 81 records.
- higher.cpp checks all odd prime-power gaps with exponent at least two through last term 10¹¹, restricted to primitive triples. Since the step is odd, an odd centre would leave an endpoint congruent to 2 modulo 4. The code searches odd left endpoints and centres divisible by four. It found no examples for 20,605 possible steps. This finite observation does not exclude larger examples.
- powers.cpp and gap_audit.cpp implement the finite searches in [PowerGaps.pdf](../../papers/power-gaps/PowerGaps.pdf). The latter records p, gap and reduced centre in pairs.txt. certificates.py checks the endpoints and records an exponent-one prime in the centre. check.py and penalties.py reuse the rational enclosures from the short-block project. Their analytic assumptions remain external.

## Continued-fraction family

Run `bash family.sh` on 64-bit Linux with Python 3.10+, GCC and the GMP development headers and libraries. No external data is downloaded. The [note](../../papers/spacing/Spacing.pdf) justifies the reduction. generated.csv contains the increasing triple followed by A, B, u, v and H (header h). The final two rows in the parameter count table have no successes.

The Python generator uses integer comparisons to recover continued fractions and their neighbouring rational candidates. intervals.cpp scans both open gaps by splitting the possible factors of a²b³ at the fifth root. It requires the upper endpoint to be at most 10³⁷. The split point only affects speed. All square and cube roots are corrected by integer comparison. check_family.py compares the overlap with the initial scan and tests the spacing rule. rank_check.cpp uses a separate GMP representation count for the largest example. Both implementations permit repeated representations when checking gap emptiness.

## All three square counts

Run `bash classes.sh` from this directory on 64-bit Linux with GCC, Python 3 and GMP development files. [SquareCounts.pdf](../../papers/square-counts/SquareCounts.pdf) gives the method. The direct C++ check uses unsigned 128-bit values for this particular input, which exceeds signed 128-bit range. The second check counts representations with GMP. The counts include repeated representations, so use their differences only to certify gap emptiness.

The screen in pell23.py gives a blocking coefficient b in pell23.csv for each later index tested. It treats a blank field as inconclusive. Only j = 0 is blank, and it is checked in full by the two separate programs. The optional discover.py lists candidate Pell equations with a small-parameter screen. Its output columns are squarefree parameter, X, Y and blocking b (0 if none was found in the screen). The discovery step is unnecessary for verification.

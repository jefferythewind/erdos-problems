# Erdős #938 · Consecutive powerful numbers in arithmetic progression

[Problem](https://www.erdosproblems.com/938) · [Complete scan](../../verification/progressions/consecutive.csv) · [All dilations of one example](../../verification/progressions/scales.csv) · [Lean](../../lean/Progressions.lean) · [Reproduce](../../verification/progressions/README.md)

**The finiteness question remains unresolved here.** In 1976 Erdős asked whether the ordered sequence of powerful integers has only finitely many consecutive three-term arithmetic progressions. The distinction from #364 matters. In #938 a gap may be large, but neither open gap may contain any powerful integer.

## All three classes are represented

[Working paper](../../papers/square-counts/SquareCounts.pdf) · [Lean](../../lean/Pell23.lean) · [Computation](../../verification/progressions/classes.sh)

The two-square example lies well beyond the scan below. With X = 15,191,131,279,719,638,885 and Y = 137,720,427,724,123,513 we have X² − 23³Y² = 2. The entries (X − 2)², (X − 1)² and X² − 2 form a powerful progression. The two gap checks use different integer algorithms. The later 50 candidates from this parameter each contain an intervening powerful integer. The result addresses the nonemptiness question in van Doorn §5.2. No infinitude or priority claim is made.

## Finite results independent of the spectral estimates

Sorting all 686,552,743 powerful integers through 10¹⁷ gives 62 such triples with last term at most that limit. The 18 whose last term is at most 10¹⁴ reproduce the count in [Wouter van Doorn, Table 1](https://arxiv.org/html/2605.06697v1#S5.SS3). Following his Section 5, partition by the number of squares among the three entries.

| Squares | Triples through 10¹⁷ |
|---|---:|
| Zero | 4 |
| One | 58 |
| Two | 0 |

All 62 triples agree with the overlapping range in [Fabian Arevalo’s August 2026 census](https://fabianarevalo.com/powerful-progressions). The zero-square witness below appears as record 35 in [his data](https://github.com/farev/Matematica/blob/main/conjectures/powerful-progressions/data/census_1e19.txt). The first example, in increasing order of the first term, is

**15,344,450,649,475,200 · 15,344,450,653,933,656 · 15,344,450,658,392,112**

The common difference is 4,458,456. These are not just three powerful numbers at equal spacing. The rank check in audit.py counts the powerful integers up to each entry and immediately before it. Their indices are consecutive. No priority claim is made.

## A single reduced progression accounts for 36 of the 62 triples

Write m for the middle term, d for the gap, g = gcd(m,d), M = m/g and D = d/g. The 62 records have just 11 distinct pairs (M,D). All four nonsquare triples share one pair.

- M = 71,039,123,397,841 = 8,428,471²
- D = 20,641
- M − D = 2⁴ · 3³ · (5 · 11 · 73 · 101)²
- M + D = 2 · (23 · 259,123)²

The four multipliers g are 216, 864, 1,000 and 1,372. The first example has squarefree parts 2, 6 and 3. None of these parts is 1.

For this pair the three scaled entries are powerful precisely when g is even and powerful. An odd prime dividing g only once would occur only once in at least one entry because gcd(M,D) = 1. For an odd g the right endpoint fails at 2, and if 2 divides g exactly once the centre fails. Conversely, an even powerful g supplies the missing factor at 2 and introduces no singletons.

**The square bound.** Put r = floor(√(m − 1)). Since r² is powerful, r² ≤ m − d. Hence d ≤ m − r² < 2√m, including when m is a square. Thus d² < 4m, or gD² < 4M. The theorems square_barrier and scale_barrier in Lean verify this unconditionally. An infinite answer to #938 requires infinitely many distinct reduced pairs.

For this pair g ≤ 666,954. Among the 1,021 eligible multipliers, 361 give consecutive triples and 27 give consecutive triples with no squares. This is a complete computation for this particular pair, extending beyond the initial scan. Do not add 361 to 62 since 36 triples overlap. The square bound prevents this family alone from proving infinitude.

## Separating scales and shapes

[Spacing theorem and construction](../../papers/spacing/Spacing.pdf) · [Lean proof](../../lean/Spacing.lean) · [Family data](../../verification/progressions/generated.csv)

For two consecutive powerful progressions with the same ordered squarefree parts, either one is a rational multiple of the other or the larger centre exceeds four times the smaller. Lean checks this unconditionally. A separate continued-fraction search found 221 consecutive progressions through 10³⁷ with a square centre and endpoints twice and three times squares, in either order. The larger search concerns this family alone.

The 221 triples comprise three proportionality classes of sizes 2, 218 and 1. Twenty records also occur in the scan through 10¹⁷. The third class has a centre near 8 × 10³⁵. Its two open gaps were verified separately by counting all representations with GMP. The finite calculation and continued-fraction argument have not been formalized.

## A restriction using ordinary abc

[Gap exponents, Section 9](../../papers/chan-gaps/ChanGaps.pdf) · [Exact checks](../../verification/chan-gaps/triples.py)

Let rad(d) be the product of distinct primes dividing the gap. Under abc, for every fixed δ > 0, only finitely many consecutive triples satisfy rad(d) ≤ d^(1 − δ). In particular, powerful gaps occur only finitely often. This argument uses the coprime identity (M − D)(M + D) + D² = M² and keeps track of the common multiplier g. It gives no explicit cutoff.

## What the height method could prove

[Conditional calculation](height.md) · [Underlying local bounds](../../papers/power-gaps/PowerGaps.pdf)

Subject to the stated comparison and local estimates, the product R of the distinct primes at least 5 dividing the gap must satisfy

**log₂ m < 212.232 + 25.826 log₂ R.**

Consequently a fixed finite set of allowed prime factors in d gives only finitely many triples. The same calculation yields a finite bound when every prime in d occurs to exponent at least 13, even with no restriction on which primes occur. Neither implication settles the case of gaps with many singleton primes.

## A different route to infinitude

[Van Doorn, Sections 3 and 4](https://arxiv.org/html/2605.06697v1) gives powerful triples (x − 2)², (x − 1)², x² − 2 from x² − 343y² = 2. Conjecture 5 concerns avoiding all additional powerful numbers. The first 16 terms of his recurrence each admit an explicit obstruction in [pell.txt](../../verification/progressions/pell.txt). This is a finite check of that particular recurrence. It does not rule out successes later or for other Pell families.

The work here was developed with substantial assistance from ChatGPT. It has not received independent mathematical review.


## A limitation of the unit approach

The [working argument on biquadratic units](units.md) explains why a bounded sum of unit traces is a poor candidate for the denominator in the earlier quartic construction. It is a separate proposed lemma for review, with no role in the Pell witness or its verification.

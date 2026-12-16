# Proof review and reproduction · 15 December 2026

These AI-assisted research drafts have undergone internal review. They have not been independently refereed. Corrections and earlier references are welcome. The conditional results below assume the ordinary abc inequality for each fixed positive epsilon. No particular explicit constant is needed for the two main asymptotic results.

## Gap exponents

[Chan’s question after Theorem 8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf) · [Draft](papers/chan-gaps/ChanGaps.pdf) · [Lean](lean/Chan.lean)

- **Quantifiers.** Fix k before taking limits. Chan permits common factors, and the terms need not be neighbours. The construction gives infinitely many distinct starts. The logarithmic improvement precludes a uniform positive lower constant at the exact exponent.
- **Reduction.** Dividing by the gcd may destroy powerfulness. The proof uses only the original entries to show the scale g is powerful. It handles primes dividing several reduced factors by their total valuation. The lower bound tests the form with the extra factor V, so [Granville’s Theorem 5](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf) applies with degree k + 1 at coprime inputs. The implied constants can depend on k and the chosen loss.
- **Critical sign.** The bound on the gcd uses s − 3/4 > 0. At length three the sign reverses. Section 9 instead uses a primitive abc triple, giving a restriction on repeated prime factors in the gap. This leaves [#938](problems/938/README.md) unresolved.
- **Independent check at length four.** The two products in Section 6 have gcd dividing three. Only the outer pair can share a prime across the two sides. Each outer factor occurs once. This route uses abc directly.
- **Evidence.** The six [Lean lemmas](lean/Chan.lean) cover the scale, divisibility, pair extension, two identities and one coprimality statement. They do not formalize abc, the limiting argument, the Pell lift or the entire theorem. The numerical tests cover 12,232 coprime pairs, 207 constructed progressions and 50 lifting steps. The Section 9 test checks its unconditional inequality on the union of 389 distinct recorded triples. The union is not a census up to the largest example.

## Factorial shifts

[Goel’s Question 5.3](https://hexagonmath.org/pdf/2612.02373v1) · [Draft](papers/factorial-shifts/FactorialShifts.pdf) · [Examples](verification/factorial-shifts/examples.txt)

- **Scope.** The polynomial can vary with the degree and coefficient budgets. The lower bound prescribes the leading coefficient and constructs the rest. It gives no guarantee for an arbitrary fixed polynomial. The upper bound includes H < d. The matching asymptotic is proved here only for H ≥ d and fixed power k.
- **Exceptional cases.** A prime in (n/2,n] excludes zero shift for n ≥ 2. A zero target or shift of magnitude at least n! is bounded directly. Otherwise the reduced difference contributes its absolute value divided by the gcd. The negative gcd term in the logarithmic estimate is discarded in the safe direction.
- **Uniformity.** First fix the abc loss, take the limit superior, then let the loss decrease. In the construction, truncation at 2H + 1 preserves the leading term when H ≥ d. Signed digits fill their entire interval up to that base. The proof treats constant polynomials separately.
- **Tests.** All 5,050 prescribed diagonal leading terms and 2,292 sample budgets reproduced. A separate enumeration of all lower digit vectors for 960 small cases verified both successful and infeasible targets at the selected index. Root tests include zero and both sides of exact powers. No part of the asymptotic is inferred from these checks.

## Other #938 material

[Square counts](papers/square-counts/SquareCounts.pdf) and [spacing](papers/spacing/Spacing.pdf) are independent of abc. The empty-gap calculations are external to Lean. The earlier [Arevalo census](https://fabianarevalo.com/powerful-progressions) includes the zero-square example. The separate [power-gap draft](papers/power-gaps/PowerGaps.pdf) and [height calculation](problems/938/height.md) require additional unverified local and spectral assumptions. Their numerical checks establish only finite ranges and arithmetic with the stated constants. Neither is an input to the two main drafts.

## Reproduction

From the repository root, use Python 3.11 or later with SymPy and assertions enabled. The progression scripts additionally require GCC with 128-bit integer support and GMP on 64-bit Linux. See [progression checks](verification/progressions/README.md) for resource estimates and [Lean setup](lean/README.md) for the pinned toolchain.

```sh
set -e
python3 verification/chan-gaps/check.py
python3 verification/chan-gaps/triples.py
python3 verification/factorial-shifts/construct.py
python3 verification/factorial-shifts/audit.py
bash verification/progressions/classes.sh
bash verification/progressions/family.sh
bash verification/progressions/run.sh --powers
cd lean
lake build
for mod in Progressions Spacing Pell23 Chan; do
  LEAN_NUM_THREADS=1 lake env leanchecker -v "$mod"
done
```

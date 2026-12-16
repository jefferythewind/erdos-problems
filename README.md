# Erdős Problems — Powerful Neighbours

**Erdős #366, #364, #137 and #938 · Gap exponents and factorial shifts**

Timothy DeLise · 15 December 2026 · Research drafts for review

## How close can powerful numbers be?

A positive integer is **powerful** if every prime dividing it occurs at least twice. For a progression of k powerful numbers starting at N, how small can its common difference d be infinitely often? Tsz Ho Chan [asked](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf) whether abc forces an exponent above 1/2 for four terms.

**Assuming abc, we propose the exact exponent (2k − 4)/(2k − 3) for every fixed k ≥ 4.** This gives 4/5, 6/7 and 8/9 for four, five and six terms. The construction is unconditional. Common factors and intervening powerful numbers are allowed.

[Gap exponents (PDF)](papers/chan-gaps/ChanGaps.pdf) · [Source](papers/chan-gaps/ChanGaps.tex) · [Lean lemmas](lean/Chan.lean) · [Proof review and checks](RESEARCH.md)

For [Erdős #938](problems/938/README.md), the terms must be consecutive in the ordered sequence of powerful numbers. Under abc, Section 9 gives finiteness for triples whose gap is itself powerful. **The unrestricted finiteness question remains open in this work.**

## Polynomial shifts of factorials

For every positive degree d, a monic integer polynomial f with coefficients of absolute value at most d can make n! + f(n) a square at n = 2d + 1. For example, 7! + (7³ − 7² − 7 + 2) = 73². Under abc we obtain a matching leading asymptotic for the largest attainable index over polynomial budgets with height bound H ≥ d. This addresses part of [Goel’s Question 5.3](https://hexagonmath.org/pdf/2612.02373v1).

[Factorial shifts (PDF)](papers/factorial-shifts/FactorialShifts.pdf) · [Source](papers/factorial-shifts/FactorialShifts.tex) · [Construction](verification/factorial-shifts/construct.py) · [Independent enumeration](verification/factorial-shifts/audit.py)

## Powerful neighbours and short blocks

[Read the paper (PDF)](papers/powerful-neighbours/PowerfulNeighbours.pdf) · [LaTeX](papers/powerful-neighbours/PowerfulNeighbours.tex) · [Lean proofs](lean/README.md) · [Numerical checks](verification/README.md) · [References](references/README.md)

A positive integer is **cube-full** if every prime dividing it occurs at least three times. Can a powerful number be followed by a cube-full number?

| Question | Proposed conclusion under the stated hypotheses | Lean entry point |
| --- | --- | --- |
| [#366 — Powerful then cube-full](problems/366/README.md) | No such pair | [erdos_366](lean/Erdos366.lean) |
| [#366 — Cube-full then powerful](problems/366/README.md) | Only (8,9) and (12167,12168) | [two_sided](lean/Consequences.lean) |
| [#366 — Consecutive cube-full integers](problems/366/README.md) | No such pair | [no_adjacent_cubefull](lean/Consequences.lean) |
| [#364 — Three consecutive powerful integers](problems/364/README.md) | No such triple | [erdos364_of_366](lean/Triples.lean) |
| [#137 — Powerful product of consecutive terms](problems/137/README.md) | Proposed exclusion for 3 ≤ k ≤ 17. Larger lengths remain outside this argument. | [short_blocks](lean/Blocks17.lean) |

> **Review status.** Lean checks the application in an abstract model. The analytic inputs specialize work by OpenAI and Kika Zen-U Hotta. Their correspondence to the concrete number-field and Witt-vector constructions remains to be verified. The finite exclusion and the reverse list rely on Bhav Jain’s reported search. [Inspect the exact assumptions](lean/README.md).

## Erdős #938 · Consecutive powerful numbers in arithmetic progression

[Research note](problems/938/README.md) · [Data](verification/progressions/consecutive.csv) · [Lean](lean/Progressions.lean) · [Reproduce](verification/progressions/README.md)

[All three square counts (PDF)](papers/square-counts/SquareCounts.pdf) · [Pell recurrence in Lean](lean/Pell23.lean) · [Checks](verification/progressions/classes.sh)

We have explicit examples with zero, one and two squares. For the two-square case a norm-two Pell orbit for 23 gives the candidate. Two exact calculations verify that neither gap contains another powerful integer. The finiteness question remains open here.

Our scan agrees with the overlapping range of [Fabian Arevalo’s earlier census](https://fabianarevalo.com/powerful-progressions), which includes the zero-square witness. The scan through 10¹⁷ finds **62 consecutive progressions**, four with no square terms. A single reduced progression accounts for 36 of the 62. Testing all its possible scales yields 361 consecutive progressions in total, including 27 with no squares. Lean proves the bound on the scale. The enumerations are external. The [proposed restriction on gap primes](problems/938/height.md) is conditional. The finiteness question remains unresolved.

[Spacing theorem and construction](papers/spacing/Spacing.pdf) · [Lean proof](lean/Spacing.lean) · [Family data](verification/progressions/generated.csv)

For two consecutive powerful progressions with the same ordered squarefree parts, either one is a rational multiple of the other or the larger centre exceeds four times the smaller. Lean checks this unconditionally. A separate continued-fraction search found 221 consecutive progressions through 10³⁷ with a square centre and endpoints twice and three times squares, in either order. The larger search concerns this family alone.

## Short blocks in Erdős #137

[Paper with audit appendix](papers/short-blocks/Blocks17Reviewed.pdf) · [Lean assumptions](lean/README.md#short-blocks) · [Search and replication](verification/blocks17/README.md)

For lengths 3 through 17 the new argument selects three equally spaced entries. After dividing by the step, the middle term must be powerful away from 2 and 3. For certain blocks an endpoint may also have a single factor of 5 or 7. The draft gives separate cutoffs for these cases. The extension uses its own searches and does not depend on Jain’s computation.

**Scope of the new proof.** Lean checks the implication from a specialized comparison with local trace data and two finite search obligations. The comparison includes our new local estimates. It remains to establish its concrete realization. The large searches and residue table are checked outside Lean. The unrestricted problem remains open in this work.

## How #366, #364 and #137 are connected

Suppose (m − 1)m(m + 1) is powerful with m ≥ 2. The middle term is coprime to the product of the other two. Consequently both m and (m − 1)(m + 1) are powerful. The key identity is

**(m − 1)(m + 1) + 1 = m².**

Every prime in m² occurs at least four times. This produces a powerful number followed by a cube-full one, exactly the configuration in #366.

[Triples.lean](lean/Triples.lean) proves this implication without any analytic or computational hypothesis. A negative answer to #366 would therefore exclude a powerful product of length three and, in particular, three individually powerful integers. The reverse classification is independent of this deduction.

## Where the bounds meet

Let X be the cube-full term. The paper proposes a joint estimate at frequencies u and pu for p = 2 and p = 3. A condition on the common input at one frequency can force divisibility at the other. Under the analytic hypotheses the cutoff satisfies

**log₂ X < 98.65, so X < 10³¹.**

Jain reports only two cube-full numbers with a powerful neighbour through that range. Both have the powerful term second. B. T. Cameron reports the same result in an independent computation.

## Review and attribution

I am grateful to the authors who shared the underlying results, code and computational records, and to the Lean and mathlib communities. ChatGPT contributed substantially to the mathematical argument, manuscript and code. Responsibility for this application rests with the present project.

Corrections, independent checks and prior references are welcome in [GitHub Issues](https://github.com/jefferythewind/erdos-problems/issues). Particularly useful feedback would identify a specific hypothesis in [Sources.lean](lean/Erdos366/Sources.lean) or [Reverse.lean](lean/Reverse.lean) and compare it with the corresponding source statement.

[Version history](CHANGELOG.md) · [Original #366 project](https://github.com/jefferythewind/erdos-366)

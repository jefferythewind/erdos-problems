# Erdős Problems — Powerful Neighbours

**Conditional results on Erdős problems #366 and #364, and lengths 3 through 17 of #137**

Timothy DeLise · Short blocks draft · 15 December 2026 · Research draft for review

[Read the paper (PDF)](papers/powerful-neighbours/PowerfulNeighbours.pdf) · [LaTeX](papers/powerful-neighbours/PowerfulNeighbours.tex) · [Lean proofs](lean/README.md) · [Numerical checks](verification/README.md) · [References](references/README.md)

A positive integer is **powerful** if every prime dividing it occurs at least twice. It is **cube-full** if every prime dividing it occurs at least three times. Can a powerful number be followed by a cube-full number?

| Question | Proposed conclusion under the stated hypotheses | Lean entry point |
| --- | --- | --- |
| [#366 — Powerful then cube-full](problems/366/README.md) | No such pair | [erdos_366](lean/Erdos366.lean) |
| [#366 — Cube-full then powerful](problems/366/README.md) | Only $(8,9)$ and $(12167,12168)$ | [two_sided](lean/Consequences.lean) |
| [#366 — Consecutive cube-full integers](problems/366/README.md) | No such pair | [no_adjacent_cubefull](lean/Consequences.lean) |
| [#364 — Three consecutive powerful integers](problems/364/README.md) | No such triple | [erdos364_of_366](lean/Triples.lean) |
| [#137 — Powerful product of consecutive terms](problems/137/README.md) | Proposed exclusion for $3 \le k \le 17$. Larger lengths remain outside this argument. | [short_blocks](lean/Blocks17.lean) |

> **Review status.** Lean checks the application in an abstract model. The analytic inputs specialize work by OpenAI and Kika Zen-U Hotta. Their correspondence to the concrete number-field and Witt-vector constructions remains to be verified. The finite exclusion and the reverse list rely on Bhav Jain’s reported search. [Inspect the exact assumptions](lean/README.md).

## Short blocks in Erdős #137

[Paper with audit appendix](papers/short-blocks/Blocks17Reviewed.pdf) · [Lean assumptions](lean/README.md#short-blocks) · [Search and replication](verification/blocks17/README.md)

For lengths 3 through 17 the new argument selects three equally spaced entries. After dividing by the step, the middle term must be powerful away from 2 and 3. For certain blocks an endpoint may also have a single factor of 5 or 7. The draft gives separate cutoffs for these cases. The extension uses its own searches and does not depend on Jain’s computation.

**Scope of the new proof.** Lean checks the implication from a specialized comparison with local trace data and two finite search obligations. The comparison includes our new local estimates. It remains to establish its concrete realization. The large searches and residue table are checked outside Lean. The unrestricted problem remains open in this work.

## Why the three problems are connected

Suppose $(m-1)m(m+1)$ is powerful with $m\ge2$. The middle term is coprime to the product of the other two. Consequently both $m$ and $(m-1)(m+1)$ are powerful. Now use

$$
(m-1)(m+1)+1=m^2.
$$

Every prime in $m^2$ occurs at least four times. This produces a powerful number followed by a cube-full one, exactly the configuration in #366.

[Triples.lean](lean/Triples.lean) proves this implication without any analytic or computational hypothesis. A negative answer to #366 would therefore exclude a powerful product of length three and, in particular, three individually powerful integers. The reverse classification is independent of this deduction.

## Where the bounds meet

Let $X$ be the cube-full term. The paper proposes a joint estimate at frequencies $u$ and $pu$ for $p=2,3$. A condition on the common input at one frequency can force divisibility at the other. Under the analytic hypotheses the resulting cutoff is

$$
X < 2^{98.65} < 10^{31}.
$$

Jain reports only two cube-full numbers with a powerful neighbour through that range. Both have the powerful term second. B. T. Cameron reports the same result in an independent computation.

## Review and attribution

I am grateful to the authors who shared the underlying results, code and computational records, and to the Lean and mathlib communities. ChatGPT contributed substantially to the mathematical argument, manuscript and code. Responsibility for this application rests with the present project.

Corrections, independent checks and prior references are welcome in [GitHub Issues](https://github.com/jefferythewind/erdos-problems/issues). Particularly useful feedback would identify a specific hypothesis in [Sources.lean](lean/Erdos366/Sources.lean) or [Reverse.lean](lean/Reverse.lean) and compare it with the corresponding source statement.

[Version history](CHANGELOG.md) · [Original #366 project](https://github.com/jefferythewind/erdos-366)

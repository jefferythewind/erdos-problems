# Lean 4 · A conditional reduction for Erdős #366

[Main theorem](Erdos366.lean) · [Source hypotheses](Erdos366/Sources.lean) · [Version 3 manuscript](../papers/powerful-neighbours/PowerfulNeighbours.pdf)

The conditional theorem rules out a positive powerful number followed by a cube-full number in any common measurement system satisfying the two analytic interfaces and the stated finite exclusion.

```lean
theorem erdos_366 {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    (finite : FiniteExclusion) :
    ¬ ∃ n : ℕ, 0 < n ∧ Full 2 n ∧ Full 3 (n+1)
```

Here `Full k n` means that every prime dividing n has its kth power dividing n. The theorem `cutoff` needs just the two analytic inputs and proves

$$
\log(n+1) < \frac{9865}{100}\log 2.
$$

**Scope.** This is a formal derivation in an abstract model. The two analytic inputs are our specializations of the cited results. Lean has not checked their equivalence to the original statements or constructed a concrete system satisfying both. That correspondence still needs review. The source papers and the external search are not verified by this project.

## Additional modules in version 3

- [Triples.lean](Triples.lean) imports only the forward project. The theorem `to366` takes any powerful three-term product and constructs a candidate for #366. The theorem `conditional_triples` combines this with the forward hypotheses to obtain #364 and #137 for length three.
- [Reverse.lean](Reverse.lean) uses the signed parameter $y=-X$. Its separate `Reverse.SpectralInput` and `Reverse.MapInput` concern the reverse system. The finite hypothesis `Reverse.FiniteList` restricts cube-full integers with a powerful successor through $10^{31}$ to 8 and 12167.
- [Consequences.lean](Consequences.lean) checks both examples and combines the two directions in `Neighbours.two_sided`. Its earlier necessary conditions for triples are superseded by the stronger exclusion in `Triples.lean`.

The following assumption guide details the forward argument. The reverse system requires its own instance of the analytic hypotheses.

## Build and audit

Use [elan](https://github.com/leanprover/elan) and run from the repository root. The project pins Lean 4.34.1 and mathlib v4.34.1.

```sh
cd lean
lake exe cache get
lake build
lake env lean Erdos366.lean
lake env leanchecker -v Erdos366 Reverse Triples Consequences
```

The Lean file prints dependencies for `Chart.kernel`, `analytic_of_sources`, `cutoff` and `erdos_366`. Each reports `propext`, `Classical.choice` and `Quot.sound`. The mathematical inputs appear as theorem arguments and therefore do not appear in that list. The last command replays the project declarations using Lean’s kernel. No results from Python or C++ are imported.

## What changed

The [earlier formalization](https://github.com/jefferythewind/erdos-366/tree/fdd3512e8eb91dedf78204e299bb9825c0b0bc81/lean) assumed `AnalyticInput` for each candidate above the starting threshold. That statement included the assembled global inequality and the exceptional-prime cases. Now [analytic_of_sources](Erdos366/Sources.lean) proves it. The two analytic hypotheses concern the same measurements for **every** natural n with $n+1>2^{98}$, independently of the fullness conditions.

## What must be supplied

The central issue for a reviewer is whether the following data can all be supplied by the intended construction. See [System.lean](Erdos366/System.lean) for the local rows and [Sources.lean](Erdos366/Sources.lean) for the common system. Places are combined by finite convex averages. Raw cells use the negative of the integrated charge. Cells already handled by isolated bounds store the net contribution and row content separately.

### 1. SpectralInput

- [OpenAI, §§2–3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex) motivates the normalized comparison for each constant mark with the scalar subtraction retained. See [Ledger.comparison](Erdos366/Global.lean). The supplied comparison must apply to the selected target charges and isolated lower estimates on the other cells.
- [Site.rule](Erdos366/System.lean) requires an integral lift and attained readings in each unimodular chart with unit denominator. [Evaluation.schedule](Erdos366/Readings.lean) lists the orders and normalizations. It includes a common initial segment when the third slot is present. The score has to be independent of the chart.
- The system supplies an integral ring, evaluation, Frobenius, valuation thresholds, first-coefficient laws and the common reduction identity, as specified in [Evaluation.lean](Erdos366/Evaluation.lean) and [Coordinates.lean](Erdos366/Coordinates.lean). A [Jet](Erdos366/Readings.lean) supplies a lift modulo the square of the parameter and the defining residue and division laws. There is no implementation of Fontaine’s rings in this repository.

### 2. MapInput

- [Kika Zen-U Hotta, §§3, 8 and 9](https://hexagonmath.org/2612.02415v1) supplies the intended map P and P2 data. [MapData](Erdos366/Reduction.lean) specifies the polynomial root equations, the monic height identity with the Mahler circle majorant, coverage of prime divisors and the P2 bound $\Phi\le -0.3289$.
- [FibreTwo and FibreThree](Erdos366/System.lean) specify the local root counts, residue types, unramified constants, coefficient estimates and isolated weighted-point estimates. The ratio estimate at 3 uses Hotta’s (3.2) before the shear. [Good](Erdos366/Global.lean) states the unexceptional local estimates before using fullness.
- Root indexing, admissibility of the normalized source comparison, embedding weights, finite support and the identification of the local data and heights with the same P2 marks belong to the interpretation of these inputs. The assumptions contain neither the proposed mixed-pair improvements nor the final exceptional loss caps.

### 3. FiniteExclusion

[Bhav Jain’s computation](https://doi.org/10.5281/zenodo.25139770) is used only for the required orientation up to $n+1\le10^{31}$. The separate [C++ count](../verification/count_3full.cpp) checks the number of search inputs. The individual neighbour tests remain external.

## Proof map

| Step | Lean-checked result |
| --- | --- |
| [Evaluation](Erdos366/Evaluation.lean) and [Readings](Erdos366/Readings.lean) | Derive both transfer inequalities from common reduction, factor the lifted row on the first kernel, prove equation (3) and extract normalized witnesses. |
| [Coordinates](Erdos366/Coordinates.lean), [Targets](Erdos366/Targets.lean) and [Fibres](Erdos366/Fibres.lean) | At 2, use the sign factorization and the three separated cube roots to select a chart. At 3, prove the denominator is a unit from the residue alternatives. Verify the integer changes of basis and both contact and derivative estimates. |
| [Local](Erdos366/Local.lean) and [Pairs](Erdos366/Pairs.lean) | Derive the separate kernel thresholds in (4) and prove the four pair savings with the lower-slot factor and derivative slack. |
| [Orbits](Erdos366/Orbits.lean) and [Integration](Erdos366/Integration.lean) | Check both order profiles, evaluate the real interval integrals against $du/u^2$, include the third slot at 2 and the unpaired tail at 3, and recover the isolated debit exactly. |
| [Weights](Erdos366/Weights.lean) | Bound the closed P2 gain formulas above and below by rational tangents and mathlib log bounds. In particular prove $3(g_0+g_1)\ge1.17183$. |
| [System](Erdos366/System.lean), [Places](Erdos366/Places.lean) and [Costs](Erdos366/Costs.lean) | Assemble the fibres, derive the residue and multiplicity cases, credit short-row content and bound the two deficits by 2.23 and 6.678. |
| [Infinite](Erdos366/Infinite.lean) and [Global](Erdos366/Global.lean) | Prove the circle and root bounds, exclude unit-modulus roots, sum the 24 comparisons and account for row content and scalar contact. |
| [Sources](Erdos366/Sources.lean) and [Reduction](Erdos366/Reduction.lean) | Exchange the averages and finite sums, use prime factorization to recover the logarithm, and derive the former analytic input. |
| [Main theorem](Erdos366.lean) | Cover both ranges at $2^{98}$, bound the logarithm and apply the finite exclusion. |

Corrections are welcome, especially on the precise correspondence between the two analytic interfaces and the cited results. This project was developed with ChatGPT using Lean and the work of the mathlib community.

## Short blocks

[Theorem](Blocks17.lean) · [Analytic input](Blocks17/Cutoff.lean) · [Local costs](Blocks17/Costs.lean) · [Arithmetic](Blocks17/Arithmetic.lean) · [Small starts](Blocks17/Starts.lean)

The namespace is `Erdos366.Blocks17`. Run `lake build` and `LEAN_NUM_THREADS=1 lake env leanchecker -v Blocks17` from this directory. The default build prints the axioms for the main declarations. The hypotheses below are theorem arguments.

- `short_blocks` rules out a powerful product of length 3 through 17 at any positive start, assuming `Comparison` and `Searches`.
- `finite_range` assumes only `Searches` and covers $n+k-2 \le 2^{55}$.
- `small_starts` has no search or comparison hypothesis. A kernel calculation checks a prime witness for all 144 starts and 15 lengths.

### What Comparison requires

For every eligible scaled triple with middle term at least $2^{55}$, supply the global comparison in Cutoff.lean and compatible local traces in Costs.lean. The code uses $q=1$ for ordinary triples and $q=5,7$ for the two endpoint exceptions. The middle term must be odd for an exception. The trace cases encode the local inputs before applying the pair estimates. A worst local deficit at each prime can bound its weighted average.

This is a stronger input than the source papers alone. It includes the application of the map, the new local derivative estimates, the parameter and integral bounds and the charge at the exceptional endpoint. Correspondence to the concrete analytic construction is unformalized. Lean uses the existing abstract pair lemmas to derive the two deficit bounds. It then derives strict cutoffs at powers 55, 69 and 73, using elementary logarithm estimates. The sharper decimal cutoffs in the paper are checked separately in Python.

### What Searches requires

1. `centres` restricts ordinary triples through $2^{55}$ to centres 2, 3 and 49. See search.cpp and consecutive.cpp.
2. `rows` requires a valid progression for every residue modulo 30030 and every covered length, with a bounded exclusion for each exceptional row. The Lean index is the first index of the progression. The file patterns.txt instead records the centre index and original centre residue. Subtract the step to recover the first index and subtract the centre index to recover the start residue. See patterns.py, cross.py and the two sieves.

The [verification suite](../verification/blocks17/README.md) provides computational evidence for both inputs. No output file is trusted by the Lean kernel. Lean proves the transfer of cleanliness from residues to actual factors, division by the step, the cutoff reduction, and the small-start conclusion. The proof does not use the #366 finite hypothesis.

## Progressions and #938

[Progressions.lean](Progressions.lean) distinguishes arbitrary powerful progressions from triples with empty open gaps. Theorems seven and primitive_prime refute a proposed prime-power gap obstruction for arbitrary progressions. The theorem middle proves the mod-four condition at an odd gap. For consecutive triples square_barrier proves d² < 4m with m the centre, and scale_barrier bounds every dilation of a fixed progression. These declarations require no analytic or search inputs. The enumeration and the proposed restriction on gap primes are outside Lean. Replay with `LEAN_NUM_THREADS=1 lake env leanchecker -v Progressions`.

[Spacing.lean](Spacing.lean) proves the unconditional spacing theorem for #938. Two positive integers have the same squarefree part exactly when their product is a square. The theorem uses square witnesses for all three products and assumes the two progressions are nonproportional. The proof bounds the squared distance between two rescaled pairs of square roots and uses parity to obtain a strict factor of four. Replay with `LEAN_NUM_THREADS=1 lake env leanchecker -v Spacing`.

[Pell23.lean](Pell23.lean) proves the norm and residue identities and the subsequence for parameter 23. It checks the concrete powerful triple and that the last entry is nonsquare. The two empty gaps are established by external calculations. Replay with `LEAN_NUM_THREADS=1 lake env leanchecker -v Pell23`.

## Gap exponents

[Chan.lean](Chan.lean) proves that the scale of a reduced powerful progression is powerful and that the fourth power of the radical of the reduced product divides the scale times the squared product. It also checks the pair extension, the identities for lengths three and four and coprimality for length three. Run `lake build Chan` and `lake env leanchecker -v Chan`. The Pell lift, use of Granville’s theorem, asymptotic arguments and full exponent result remain outside Lean.

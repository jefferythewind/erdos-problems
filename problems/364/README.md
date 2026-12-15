# Erdős #364 · Three consecutive powerful integers

[Problem statement](https://www.erdosproblems.com/364) · [Paper, §7.1](../../papers/powerful-neighbours/PowerfulNeighbours.pdf) · [Lean reduction](../../lean/Triples.lean)

If $m-1,m,m+1$ are powerful, then $m^2-1=(m-1)(m+1)$ is powerful. Each positive exponent in $m^2$ is at least four. Hence the pair $(m^2-1,m^2)$ would answer [#366](../366/README.md) affirmatively.

**Status.** Lean proves the implication in `erdos364_of_366`. The exclusion of every positive triple in `conditional_triples` inherits the [forward hypotheses](../../lean/README.md). It requires no assumption about the reverse orientation.

The stronger spacing conjecture for the sequence of powerful numbers remains outside this argument.

# Erdős #366 · Consecutive powerful and cube-full integers

[Problem statement](https://www.erdosproblems.com/366) · [Paper, §§1–7](../../papers/powerful-neighbours/PowerfulNeighbours.pdf) · [Hypotheses](../../lean/README.md)

The order of the two entries matters. The original question asks for a powerful $n$ with cube-full $n+1$. We propose a conditional negative answer. The same exclusion would rule out consecutive cube-full integers.

The opposite orientation has two known examples.

$$
2^3+1=3^2,\qquad 23^3+1=2^3\cdot 3^2\cdot13^2.
$$

[Consequences.lean](../../lean/Consequences.lean) checks these witnesses directly. Exhaustiveness requires the reverse analytic inputs and the finite list.

| Cube-full term | Powerful neighbour | Parameter for map P | Lean |
| --- | --- | --- | --- |
| $X$ | $X-1$ | $y=X$ | [Forward exclusion](../../lean/Erdos366.lean) |
| $X$ | $X+1$ | $y=-X$ | [Reverse list](../../lean/Reverse.lean) |

The height depends on $|y|$. The local cases at 3 depend on the sign. In particular, the case $y\equiv-1\pmod3$ requires $X\equiv1\pmod3$ in the reverse orientation.

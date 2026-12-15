# Erdős #137 · Powerful products of consecutive integers

[Problem statement](https://www.erdosproblems.com/137) · [Paper, §7.1](../../papers/powerful-neighbours/PowerfulNeighbours.pdf) · [Lean reduction](../../lean/Triples.lean)

The question allows every length $k\ge3$. Our conditional exclusion covers **exactly the length-three case**.

The endpoints of a triple may share a factor of 2. One cannot conclude that they are individually powerful from the powerfulness of the product. Instead, group them together. For $m\ge2$,

$$
\gcd(m,(m-1)(m+1))=\gcd(m,m^2-1)=1.
$$

If the full product is powerful, each of these coprime factors is powerful. Thus $m^2-1$ is powerful and $m^2$ is cube-full. The construction in `to366` checks this directly. The theorem `length_three` applies a negative answer to [#366](../366/README.md).

For longer blocks the middle term can share primes with more distant factors. No conclusion about those lengths is claimed.

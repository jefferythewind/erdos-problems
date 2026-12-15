# Reproduce the numerical checks

From this directory run

```sh
python3 verify_366.py
g++ -std=c++17 -O3 -fopenmp count_3full.cpp -o count
./count
```

The Python checker uses only the standard library. Keep assertions enabled. For a serial C++ build omit the OpenMP flag. The compiler must support unsigned 128-bit integers.

| Program | Expected output | Scope |
| --- | --- | --- |
| [verify_366.py](verify_366.py) | Upper bound approximately 98.64705790485122 and a pass message | Rational enclosures, frequency weights, seven case bounds and the final inequality |
| [count_3full.cpp](count_3full.cpp) | 100053270534 | Counts cube-full inputs through $10^{31}$, including one |

The Python case labels use $X$ for the positive forward parameter. For the reverse direction read the residue labels as statements about $y=-X$. The maximum is unchanged.

The count uses the unique representation $a^3b^4c^5$ with $b,c$ squarefree and coprime. It does not test the neighbours. See the [search records](../references/README.md) for the two external computations.

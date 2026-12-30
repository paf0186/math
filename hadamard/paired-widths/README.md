# Paired widths at orders four times an odd integer

The [paper](paper/README.md) is Hexagon 2612.10590.

[check36.cpp](check36.cpp) reproduces the exhaustive calculation for Proposition 10 in Section 5. From this directory, run

```sh
c++ -O3 -std=c++17 check36.cpp -o check36
./check36 > run.out
diff -u check36.out run.out
```

The comparison should produce no output. All 2,870,272 signed cases fail at least one necessary condition for the proposed skew matching construction at $n=r=3$. The exclusion applies only to this construction. Hadamard matrices of order 36 exist.

The [order-7924 construction](../order-7924/) is independent of this calculation.

[Paired widths experiments](experiments.md) gives the small completions,
the extra skew matching tests and the cyclic search on the open orders.

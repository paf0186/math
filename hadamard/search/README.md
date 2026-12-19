# Constructing and checking paired inputs

These programs use the Python 3.10+ standard library. Run them here with assertions enabled. The [proof guide](../TwoPair/README.md) names the Lean theorems. The Python searches and timings are separate experiments.

## Generate actual words

```sh
python3 construction.py --a 1 --j 1
python3 construction.py --resistant --a 1 --j 1 --k 2
python3 construction.py --a 1 --j 1 --k 2 --l 1
python3 check_products.py --large
python3 check_borders.py
```

The output of `construction.py` is JSON with four sign strings, a group shape and a reflection parameter. A shape `[m,n]` denotes the direct product of cyclic groups of orders $m,n$ in that order. The last coordinate runs fastest. The reflection is $x\mapsto h-x$.

* Without `--k` or `--l` the length is $5\cdot 9^j a^4$, with $a$ any positive odd integer. Each multiplication keeps a split input that can be used again. Both coordinate axes recover the factors.
* The option `--resistant` changes the seed from 5 to 25. Independent translations of the four words cannot bring any three of their masks into agreement. This includes shifts in **every** coordinate.
* Supplying `--k` rotates a separate pair of channels for each pair, multiplying the length by $2^k+1$ and retaining a paired sign input. The resistant version uses $k\ge1$ and normalizes the common-cut input at zero.
* Supplying `--l` uses a periodic Yang product with a final factor $2^l+1$. It yields complementary words of length $N$ for a Goethals–Seidel matrix of order $4N$. The reflection field is now null. There is no guarantee of further pairing.

For example, the second command returns a paired input on $C_5\times C_3^2\times C_{25}$ of size 1125. To use a different seed or a different common cut, use the functions `join`, `normalize`, `reorient`, `extend`, `compose` in [construction.py](construction.py). The routine `reorient` checks four ways to reverse words through the given reflection. They suffice to detect all common cuts obtainable by the 16 independent reversal choices. A common cut means $f_0 f_1=f_2 f_3$ pointwise. A common mask means all four reversal masks coincide. They are distinct conditions.

[check_products.py](check_products.py) checks signs, correlations, axes, the projection argument, a fivefold substitution and the failure of unrestricted iteration of that substitution. It tests recovery of pairs in Yang outputs by all independent translations and all three pairings. The number successfully recovered is 136 of 160 in the $3\times3$ test and 1,856 of 1,920 in the $3\times5$ test. These are ordered normalized inputs with the specified pairing and a common cut on the second factor. This test allows neither changes of basis nor arbitrary equivalence moves. The plane tests check every shift for $p=3,5$ and, with `--large`, $p=7$. The $a=15$ demonstration checks every site and **four sampled shifts** of the 253,125-site product. The proof for all shifts is in Lean.

[check_borders.py](check_borders.py) independently reads the two source tables, expands the signed matrices for one input of each parity and checks the exact row Gram matrices. It checks both coupled borders and six products with a border on one coordinate. Repeated orders correspond to different tests.

## Check the actual matrices

Run `python3 matrices.py` to assemble both matrices from each of the length-11, 19, 25 and 75 examples. This checks every shift, all triples of translated profiles and every pair of distinct matrix rows. A negative control keeps the original assignment of even and odd labels. For example at length 11 that assignment has 5,280 entries outside $\{-1,1\}$ in the $220$ by $220$ matrix. Relabelling within the two tables removes them all. See the [source tables and credit](../TwoPair/data/README.md).

```sh
python3 matrices.py --out examples
python3 construction.py --resistant --k 1 > input.json
python3 matrices.py input.json --out from-json
```

The second and third commands reproduce the length-75 case, including the direct-product indexing. The sign matrices have one line per row. Storage grows quadratically in the order and a full row-pair check is intended for small verification examples.

## Exact cyclic census

```sh
python3 check_census.py
python3 census.py --direct --validate --time 11 19:7 21:4 31:5
python3 census.py --branch unit-orbit 13:3 31:5
python3 probe.py
```

Here `m:h` specifies cyclic length $m$ and multiplier $h$, with default multiplier 1. In this directory $h$ in a census argument is a **multiplier**, while the reflection parameter is always zero. We require odd $m\ge3$, a unit $h$ of odd multiplicative order and $f_i(0)=+1$. The orbits of $\langle h,-1\rangle$ on the nonzero sites, including short orbits, give $k$ classes numbered in order of their least residues. Each class splits into a directed orbit and its negative. Every word is constant on each directed orbit.

Write $A,B$ for the negative sets of the two masks and $S,T$ for the negative sets of the two pair products. Use XOR for addition, $V=S+T$, $D=A+B$, and $E$ for all nonzero sites. In [paired.py](paired.py) bit 0 of a label means the class of 1. In a stored **word**, bit $x$ means the sign at residue $x$ is negative. Label lists have order $A,B,S,T$. Use arbitrary-precision integers to read the data.

| Branch | Restrictions | Stored data |
|---|---|---|
| `all` | No further restriction | [basic](data/basic.json), [larger](data/larger.json) |
| `opposite` | $D=E$ | Available from CLI |
| `one-opposite` | $D=E$, $V$ the class of 1 | [opposite](data/opposite.json) |
| `unit-orbit` | $V$ the class of 1, required to be a convolution unit | [restrict](data/restrict.json) |
| `common-orbit` | $V=0$, $D$ the class of 1 | [common](data/common.json) |

Counts include orderings of the words, with a fixed pairing $(0,1),(2,3)$. No quotient by equivalence is taken. The field `raw` always gives $2^{6k}$ for the whole paired problem, even in the restricted files. The fields `mod8`, `mod16`, `mod32`, `exact` count only candidates in the indicated branch. Each later test implies the earlier tests. The field `labels` counts the distinct passing label quadruples modulo 8. The histogram `consistent_ranks` records the binary ranks only for labels admitting a lift modulo 16. The fields `classes16`, `classes32`, `classes_exact` omit the multiplicity from flipping all orientations on any occupied noncentral colour class. Other equivalences can remain.

Of the exact solutions, `equal` has $A=B$, `opposite` has $D=E$, `common_cut` has $V=0$, `cut_symmetric` also has $A=0$ or $B=0$, and `reversible` has $V\in\{0,A,B,D\}$. The field `unit_difference` counts cases where $D$ is a unit. The two `nonunit_` fields count cases with **neither** $D$ nor $V$ a unit, before lifting or after the exact test respectively. `examples` contains one witness for each represented category, with the nonunit category taking precedence.

[check_census.py](check_census.py) validates every saved example by correlation at **all** residues, checks units using polynomial gcd, tests count identities, and reruns the independent word-first counts for all eleven full censuses. It does not rerun the larger restricted searches. To regenerate all 45 records with their original checks and compare byte-for-byte, use

```sh
out=$(mktemp -d)
./reproduce.sh "$out"
python3 check_census.py --data "$out"
diff -ru data "$out"
```

The `--validate` option also tests the signed edge sums against direct autocorrelations for all orientations of each visited pair, checks the class flips, and checks each interpolated prediction on the affine space. The `--direct` option matches complete correlation vectors and counts the modular matches independently. Direct matching is faster for these small unrestricted tests. For example the length-15 runs took about 1 s directly and 26 s by lifting on the test machine. The benefit of lifting is control over prescribed products and masks and a compact system for each choice. Neither method gives a general efficient search.

[probe.py](probe.py) tests the linear and quadratic steps without enumerating the resulting space. With the default seed it samples 32 masks at length 283 with multiplier 44 in the one-opposite branch, tests 576 points against integer correlations and reports the ranks. All sampled systems had rank 47 and 41 free orientation bits after fixing the class flips. This is a sample, with no claim about the untested masks or about existence at this length.

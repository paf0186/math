# Core references

The papers on real Hadamard matrices by Caden Young, Jeffery Kline
and Viktor Diakin that this work builds on, with Patrick Farrell's own
papers linked from their folders. "Cited by" lists only citations
from papers in this set.

Each folder holds Hexagon's reading PDF and the TeX source as
deposited, checked against the SHA-256 digests in Hexagon's source
listing. Ancillary files (code, certificates and data) are left on
Hexagon at `https://hexagonmath.org/src/<identifier>/anc`. Hexagon
does not publish the two figures of 2612.01251 separately; they
appear in its PDF. Every paper here is under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Downloaded
on 29 December 2026.

## Young

| Hexagon | Title | Result | Cited by |
|---|---|---|---|
| [2612.00752](2612.00752/) | An asymptotic form of the Hadamard conjecture | Every multiple $n$ of four has at least $n-O(n^{3/4})$ orthogonal sign rows of length $n$. Also arXiv:2612.12372 | Kline 07897, 07927 |
| [2612.06253](2612.06253/) | An iterated logarithm bound for ordinary and symmetric Hadamard orders | A symmetric Hadamard matrix of order $2^eq$ with $e\le3\log^*q+O(1)$ for every odd $q$ | Farrell 09452, 09468; Young 08633 |
| [2612.08633](2612.08633/) | A positive lower density of real Hadamard orders | Order $64m$ for at least $cX$ odd $m\le X$, by adding widths of labelled weighing matrices | Farrell 09452, 09468, 10590, 11821, 11823; Young 10047 |
| [2612.10047](2612.10047/) | Almost all multiples of eight are Hadamard orders | All but $O(X(\log\log X)^{-1+o(1)})$ integers $m\le X$ give order $8m$ | Farrell 09452, 10589, 10590, 11821, 11823 |

## Kline: partial matrices, repair and recovery

| Hexagon | Title | Result | Cited by |
|---|---|---|---|
| [2612.07897](2612.07897/) | Partial Hadamard matrices with deficit near $n^{2/3}$ | Deficit at most $n^{2/3}(\log n)^\varepsilon$, and $2/3$ is the limit of Young's two block construction | Farrell 10590; Kline 07927 |
| [2612.07927](2612.07927/) | Prescribing the size of maximal partial Hadamard matrices | Every deficit $d$ with $n^{2/3}(\log n)^\varepsilon\le d\le cn$ occurs for a maximal partial Hadamard matrix | |
| [2612.04862](2612.04862/) | A Hadamard matrix is determined by a vanishing fraction of its entries | $O(n^2/\log n)$ random entries determine a Hadamard matrix; a Hamming ball of radius $d$ holds at most $\exp(O(d/\log n))$ of them | Farrell 11583, 11970; Kline 07930 |
| [2612.07930](2612.07930/) | Polynomial-time recovery of Hadamard matrices from random erasures and sign flips | Exact recovery from 57.5% random erasures or 14.257% random sign flips | Farrell 11583, 11970 |

Kline's
[2612.09216](https://hexagonmath.org/2612.09216v1), on recovering a
random orthogonal matrix from about half of its entries, is related
but not about Hadamard matrices, so it is not copied here.

## Kline: orders and constructions

| Hexagon | Title | Result | Cited by |
|---|---|---|---|
| [2612.00583](2612.00583/) | A base-two iterated-logarithm bound for Hadamard orders | Under Dirichlet GRH, order $2^eq$ with $e\le C2^{\log^*q}$ | Kline 01251; Young 06253 |
| [2612.01251](2612.01251/) | Hadamard matrices of order $2^sq^2$ for prime powers $q\equiv3\pmod4$ | One construction for all such $q$, with $2^s$ the largest power of two dividing $q+1$ | |
| [2612.01808](2612.01808/) | Regular Hadamard matrices from products of two prime powers | Order $4(pr)^2$ for prime powers $p,r\equiv3\pmod8$ | |
| [2612.02042](2612.02042/) | Twin Hadamard matrices determine their factors | Proves the O Cathain and Stafford conjecture on their automorphism groups | |
| [2612.00705](2612.00705/) | Ryser's conjecture when the order divides the group order | No cyclic difference set has $n$ dividing $v$ | |
| [2612.07918](2612.07918/) | Skew Hadamard difference sets in abelian groups of small rank | Only $C_p$, $C_p^3$ and $C_p^5$ among abelian $p$-groups of rank at most five | |
| [2612.07921](2612.07921/) | Circulant Butson Hadamard matrices $BH(n,4)$ with few odd prime factors | No perfect quaternary sequence at lengths with at most one odd prime factor, or up to $10^7$ | |

## Diakin

| Hexagon | Title | Result | Cited by |
|---|---|---|---|
| [2612.00559](2612.00559/) | Three signed Hadamard blocks: exact extension maxima and structural rigidity of equivalence classes | The largest orthogonal extension of $[H\mid DH\mid EH]$ at order 12 has 28 rows, classified over all 65 classes | Diakin 10770; Kline 07897 |
| [2612.10770](2612.10770/) | Hidden correlations in fractional Hadamard completions | Recovery thresholds for fractional completions of partial Hadamard matrices built from three order 12 blocks | |

## Farrell

| Hexagon | Title | Folder | Cited by |
|---|---|---|---|
| 2612.04489 | Two pairs of reversal masks for Hadamard matrices of orders $20m$ and $28m$ | [two-pair](../two-pair/paper/) | |
| 2612.09452 | Hadamard orders after Young | [orders-after-young](../orders-after-young/paper/) | Farrell 09468, 10590, 11821, 11823; Young 10047 |
| 2612.09468 | Real Hadamard matrices at almost all multiples of sixteen | [sixteen](../sixteen/paper/) | Farrell 09452, 10590, 11821, 11823; Young 10047 |
| 2612.10589 | A Hadamard matrix of order 7924 | [order-7924](../order-7924/paper/) | Farrell 10590 |
| 2612.10590 | Paired widths at orders four times an odd integer | [paired-widths](../paired-widths/paper/) | |
| 2612.11583 | Minimum trades in Hadamard matrices | [minimum-trades](../minimum-trades/paper/) | Farrell 11970 |
| 2612.11821 | Hadamard orders $4P$ for almost all primes $P\equiv1\pmod8$ | [prime-orders](../prime-orders/paper/) | Farrell 09452, 11823 |
| 2612.11823 | A Lean proof of Young's theorem on multiples of eight | [young-eight](../young-eight/paper/) | |
| 2612.11970 | Sign matrices with Gram error below $16n$ are within two entries of a Hadamard matrix | [near-miss-threshold](../near-miss-threshold/paper/) | |

## Other recent preprints

Linked here, since these carry no license allowing redistribution. Reading copies are kept in the private repository `paf0186/hadamard-papers`.

| Source | Title | Result | Cited by |
|---|---|---|---|
| [hadamard-matrix-notes/hadamard, commit 569a714](https://github.com/hadamard-matrix-notes/hadamard/blob/569a714050d8bc02ae95cb0a46d81c3202256f4a/research/BH4m.pdf) (30 December 2026, anonymous, AI-assisted, marked provisional) | Quaternary Hadamard matrices at almost all multiples of four | Quaternary order $4m$ for all but $O(X(\log\log X/\log X)^{1/4})$ integers $m\le X$, with no hypothesis on zeros of $L$-functions, and quaternary order $2p$ for almost all primes $p\equiv1\pmod8$. Posted the same day as Farrell 12647, which reaches a closely related result by a different method | |

## Cited from outside this set

Links only. These are the outside works cited most often by the
papers above, and those the repair papers rely on.

| Work | Cited by |
|---|---|
| Kolpakov, [Hadamard orders in short intervals](https://hexagonmath.org/2612.00445v3), Hexagon 2612.00445 | Farrell 09452; Kline 00583, 01251, 07897, 07927; Young 00752, 06253, 08633, 10047 |
| Alp&ouml;ge, [note on the Riemann hypothesis](https://alpo.ge/remark.pdf) and its [Lean development](https://github.com/leanprover-community/riemann-hypothesis/tree/cd181234705059a5719c24808d66945e79a23cab) | Farrell 09452, 09468, 11821, 11823; Kline 00583 |
| Egan, Kotsireas, London and O Cathain, [Recent progress in the construction of Hadamard matrices](https://arxiv.org/abs/2610.27175v3), arXiv:2610.27175 | Farrell 10589; Kline 01251, 07918 |
| Verma, [Skew and symmetric Hadamard matrices with a prescribed odd part](https://arxiv.org/abs/2612.27940), arXiv:2612.27940 | Farrell 11823; Young 06253, 10047 |
| Mark, [Sparse multi-base representations and asymptotic existence of Hadamard matrices](https://aixiv.online/abs/2611.00465), aiXiv 2611.00465 | Kline 00583; Young 00752 |
| Ter&auml;v&auml;inen, [Quantitative Gowers uniformity of the primes in intervals of length $X^{5/8+\varepsilon}$](https://arxiv.org/abs/2610.03707v2), arXiv:2610.03707 | Farrell 09452, 09468 |
| O Cathain and Wanless, [Trades in complex Hadamard matrices](https://arxiv.org/abs/1502.02353), arXiv:1502.02353 | Farrell 11583, 11970; Kline 04862, 07930 |
| Kline, [Geometric search for Hadamard matrices](https://doi.org/10.1016/j.tcs.2019.01.025), Theoret. Comput. Sci. 778 (2019) | Farrell 11583; Kline 04862, 07930 |
| Henriksson, [Robust forms of the Hadamard conjecture: recovering Hadamard matrices from near-optimal certificates](https://doi.org/10.5281/zenodo.24491094), Zenodo | Farrell 11583, 11970 |
| Banica, [Hadamard matrices and the art of getting stuck](https://hexagonmath.org/2612.04791v1), Hexagon 2612.04791 | Farrell 11583, 11970; Kline 07930 |
| Mark, [Phase geometry, discrete traps, and exact rounding for Hadamard matrices](https://aixiv.online/abs/2611.03103), aiXiv 2611.03103 | Farrell 11583, 11970 |
| Kolpakov, [Recovering a Hadamard matrix from fewer than half an order of sign errors](https://github.com/sashakolpakov/butson_towers/blob/9ad9e0eeefec5fe48694106ed279ad5c1dbf553b/theory/proofs/hadamard_decoding_radius.md), Butson Towers repository | Farrell 11583; Kline 07930 |

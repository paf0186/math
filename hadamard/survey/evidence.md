# Evidence behind the survey

[Methods](README.md) · [Annotated references](references.bib) · [Comparison data](orders.csv) · [Independent checker](verify.py)

## Scope and dating

This snapshot covers the **ordinary real** existence question, with emphasis on August–19 December 2026. I searched arXiv by title and abstract for Hadamard matrices and the conjecture, followed references through Hexagon, aiXiv, DataCite and public research repositories, and compared the results with the Hadamard Matrix Explorer. The bibliography records the versions consulted. Dates refer to submissions or releases, which can differ from the date printed in a PDF. EKLO appears twice because its tables changed. A DOI identifies a deposit and does not establish peer review. Where Zenodo restricted direct access, I used the authors' deposited abstracts via DataCite and, where available, the paper or accompanying repository.

This is a selective review. I counted a real square matrix once per order, including skew or symmetric examples. Multiple constructions, inequivalent matrices, partial arrays, modular results and complex matrices alone cannot increase that count. For example, [Kline's paired construction](https://doi.org/10.5281/zenodo.25030329) and [Burdette–Nicoară](https://arxiv.org/abs/2612.25699v1) overlap at two orders above 10,000. No priority judgment is implied.

## Why the totals differ

| Source | Gaps among the 2,500 multiples of four through 10,000 | First gap |
|---|---:|---:|
| [EKLO v1, Table 5, 19 October](https://arxiv.org/pdf/2610.27175v1) | 95 | 2396 |
| [EKLO v3, Table 5, 13 December](https://arxiv.org/pdf/2610.27175v3) | 61 | 3452 |
| [Explorer v73, December](https://www.math74.com/Hadamard/unknown.html) | 56 | 3452 |
| Explorer plus the three extra witnesses below, 19 December | **53** | **3452** |

These are sets of gaps in particular sources. A gap means I have no construction in this inventory. It carries no implication of nonexistence. The last row covers at least 2,447 multiples of four. The Explorer's own denominator includes orders 1 and 2. Its online tables may change.

The five differences between EKLO v3 and the Explorer, and the three additions beyond it, have the following provenance.

| Orders | Construction and source |
|---|---|
| 3884 | [Hanson](https://doi.org/10.5281/zenodo.25160673) uses an index-two array with a four-wide border. |
| 5028, 5748 | [Burdette–Nicoară, Theorem 1.3(b)](https://arxiv.org/pdf/2612.25699v1) use translation orbits and a conference array. |
| 5036, 5308 | The [Explorer](https://www.math74.com/Hadamard/05/index.html) records width-four bordered arrays. [Matveev](https://doi.org/10.5281/zenodo.25303706) supplied [explicit data](https://doi.org/10.6084/m9.figshare.35366776.v1). A separate [three-sign construction](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/output/matrices/README.md) also covers 5308. |
| 4348 | [Espera](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/k10/h4348/README.md) uses a pointwise product, three shifts and a twelve-wide border. |
| 9532 | [Espera](https://github.com/nia-e/hadamard-adjacent-stuff/tree/c46690919172b037c9b4351a88bfed0340a1d8ae/output/matrices) applies a symmetric Yamada–Kiyasu construction to a skew matrix of order 1192. |
| 6852 | [Schumer, Theorem 4.1](https://hexagonmath.org/2612.04079v2) splits sequences into reflection-even and reflection-odd parts in a Plotkin array. |

These sets overlap in time. The two Espera witnesses were already in a 13 December commit. Among the 53 remaining entries, 45 have form $4p$ with $p$ prime and eight have composite odd part. Every entry is $4\bmod8$.

## Reading the CSV

The 174 rows are the **union** of selected historical comparison sets, restricted to multiples of four through 10,000. They do not represent 174 new discoveries. Each flag is 1 for membership and 0 otherwise.

* `cp_v2_gap` expands [Cati–Pasechnik v2, Table 4](https://arxiv.org/pdf/2411.18897v2) into orders. For each odd-part entry $q(m)$ include $2^t q$ for $2\le t<m$ in range. The resulting 164 entries reflect that table's coverage. Some were already obtainable from older work.
* `august_12` and `eklo_v3_table6` record the twelve matrices of EKLO §3 and the 69 orders of Appendix A, respectively.
* `eklo_v1_gap` and `eklo_v3_gap` expand Table 5 in each version by multiplying each listed prime by its row factor. Three entries disappear between those versions without appearing in Table 6. The Explorer gives 6712 and 8248 by doubling 3356 and 4124, and 8696 by Seberry–Yamada. [Kumar](https://github.com/vatskishan03/Hadamard) also notes the discrepancy.
* `explorer_v73_gap` preserves the live list as retrieved. `status` is the reconciled result. The `construction` column follows the [Explorer notation](https://www.math74.com/Hadamard/notation.html) or identifies the external construction. The last column links to the input used for the check.

## Reproducing the checks

I checked **122 matrices at 121 distinct orders** in the CSV. These comprise 118 Explorer PNGs, two gzipped sign matrices from Espera, and both matrices reconstructed from Schumer's two quadruples. For Schumer the checker reads only the two JSON inputs from the source archive. No downloaded programs are run.

The checker confirms dimensions and signs, then tests every pair of distinct rows, **2,128,920,412 pairs** in total. Encoding each sign as one bit gives inner product $n-2d$ for Hamming distance $d$. Every pair differed in exactly $n/2$ entries. Each diagonal is automatically $n$. This establishes the Gram identity for the tested inputs. The remaining coverage uses the Explorer and the cited literature. The tests do not check novelty, inequivalence or the authors' general proofs.

With Python 3.10 or newer and Pillow installed, run from this directory. The first command checks one example of each input format. The second checks the full CSV and keeps downloaded files for reuse.

```sh
python3 verify.py 668 4348 6852
python3 verify.py --cache ~/.cache/hadamard-2026-12
```

The full run uses about 108 MiB of downloads and can take many minutes. The checker reads the current files at the cited URLs unless cached. Explorer data are mutable. The Espera commit and Schumer source version are pinned.

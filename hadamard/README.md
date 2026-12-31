# Hadamard matrices

Work on which orders admit a real Hadamard matrix: code and proofs for
papers on Hexagon, and a survey of the literature.

[Update on Recent progress on the Hadamard conjecture](notes/update-2612.12670.md) follows Section 6 of [Hexagon 2612.12670v1](https://hexagonmath.org/2612.12670v1) on repair and quaternary matrices.

| Folder | Contents |
|---|---|
| [survey](survey/README.md) | Literature survey through 19 December 2026, its bibliography, the table of orders and the script that rechecks it |
| [references](references/README.md) | Core reference set: the Hadamard papers by Young, Kline and Diakin, with what each cites from the others |
| [two-pair](two-pair/TwoPair/README.md) | Lean development for the two-pair criterion, with the [paper](two-pair/paper/README.md), an unposted draft on products and the [Python searches](two-pair/search/README.md) |
| [orders-after-young](orders-after-young/paper/README.md) | Both versions of Hadamard orders after Young as deposited |
| [sixteen](sixteen/paper/README.md) | The note on multiples of sixteen as deposited |
| [order-7924](order-7924/README.md) | Search, construction and independent check of a matrix of order 7924, with the [paper](order-7924/paper/README.md) as deposited |
| [paired-widths](paired-widths/README.md) | Exhaustive calculation for Proposition 10 of the paired widths paper, and later experiments, with the [paper](paired-widths/paper/README.md) as deposited |
| [minimum-trades](minimum-trades/paper/README.md) | The minimum trades paper as deposited |
| [prime-orders](prime-orders/paper/README.md) | The primes paper as deposited |
| [young-eight](young-eight/paper/README.md) | The note on the Lean proof of Young's theorem on multiples of eight, as deposited |
| [near-miss-threshold](near-miss-threshold/paper/README.md) | The note on sign matrices with Gram error below $16n$, as deposited |
| [levels-and-repair](levels-and-repair/paper/README.md) | The levels, stalls and repair paper as deposited |
| [near-miss](near-miss/README.md) | The near-miss study behind that note, the Gram error [levels](near-miss/levels/README.md) at and above $16n$, and the [completion](near-miss/levels/completion/README.md) of stuck matrices by keeping one row from each pair. Deposited in [levels and repair](levels-and-repair/paper/README.md) |
| [kline-completions](kline-completions/README.md) | Gram error of truncated Hadamard matrices and of sign completions of Kline's arrays. Deposited in [levels and repair](levels-and-repair/paper/README.md) |
| [repair-library](repair-library/README.md) | Repair and recovery techniques: fixed observation masks, list repair, repair after tensoring, recovery from row products and from lost lines. Deposited in [identification](repair-library/paper/README.md) and, for tensor repair, [levels and repair](levels-and-repair/paper/README.md) |
| [primes-8p](primes-8p/README.md) | The signed form of Young's construction: quaternary orders $4m$ for almost all odd $m$ and real orders $8P$ and $32P$ at primes, with the [paper](primes-8p/paper/README.md) as deposited |
| [verma](verma/) | Lean project for the note on Verma's construction |
| [pairing](pairing/) | Lean project for the note on balanced counts and row pairs |
| [notes](notes/README.md) | Shorter write-ups that are not papers |

## Papers

| Hexagon | Title | Files in this repository |
|---|---|---|
| [2612.04489](https://hexagonmath.org/2612.04489v1) | Two pairs of reversal masks for Hadamard matrices of orders 20m and 28m | [paper](two-pair/paper/), [submitted Lean](../submitted-lean/two-pair-masks/) |
| [2612.09452](https://hexagonmath.org/2612.09452v2) | Hadamard orders after Young (version 2; [version 1](https://hexagonmath.org/2612.09452v1)) | [paper](orders-after-young/paper/), submitted Lean for [version 1](../submitted-lean/hadamard-orders-after-young/) and [version 2](../submitted-lean/hadamard-orders-after-young-v2/) |
| [2612.09468](https://hexagonmath.org/2612.09468v1) | Real Hadamard matrices at almost all multiples of sixteen | [paper](sixteen/paper/) |
| [2612.10589](https://hexagonmath.org/2612.10589v1) | A Hadamard matrix of order 7924 | [paper](order-7924/paper/), [construction](order-7924/) |
| [2612.10590](https://hexagonmath.org/2612.10590v1) | Paired widths at orders four times an odd integer | [paper](paired-widths/paper/), [calculation](paired-widths/) |
| [2612.11583](https://hexagonmath.org/2612.11583v1) | Minimum trades in Hadamard matrices | [paper](minimum-trades/paper/), [submitted Lean](../submitted-lean/minimum-trades/) |
| [2612.11821](https://hexagonmath.org/2612.11821v1) | Hadamard orders 4P for almost all primes P congruent to 1 modulo 8 via Young's construction | [paper](prime-orders/paper/), [submitted Lean](../submitted-lean/prime-orders/) |
| [2612.11823](https://hexagonmath.org/2612.11823v1) | A Lean proof of Young's theorem that almost all multiples of eight are Hadamard orders | [paper](young-eight/paper/), [submitted Lean](../submitted-lean/young-eight/) |
| [2612.11970](https://hexagonmath.org/2612.11970v1) | Sign matrices with Gram error below 16n are within two entries of a Hadamard matrix | [paper](near-miss-threshold/paper/), [submitted Lean](../submitted-lean/near-miss-threshold/) |
| [2612.12644](https://hexagonmath.org/2612.12644v1) | Sign matrices near Hadamard matrices: levels, stalls and repair | [paper](levels-and-repair/paper/), Lean at commit 4639c1c |
| [2612.12646](https://hexagonmath.org/2612.12646v1) | Identifying Hadamard matrices from partial and damaged data | [paper](repair-library/paper/), Lean at commit f5d9634 |
| [2612.12647](https://hexagonmath.org/2612.12647v1) | Quaternary Hadamard orders 4m for almost all odd m | [paper](primes-8p/paper/), Lean at commit da4a5a6 |

The papers' links to this repository use fixed commits, so they show the
layout at the time of submission. There, `order-7924` and `paired-widths`
are in `hadamard/search/`.

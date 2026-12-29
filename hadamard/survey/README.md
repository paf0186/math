# The Hadamard conjecture, by method

**Literature through 19 December 2026** · [Annotated BibTeX](references.bib) · [Order tables and verification](evidence.md)

**Research note** · [Two pairs of reversal masks for orders $20m$ and $28m$](../two-pair/paper/main.pdf) · [Lean theorem](../two-pair/TwoPair.lean) · [Verification and source](../two-pair/paper/README.md)

For every positive multiple $n$ of four, does some $H\in\{-1,1\}^{n\times n}$ satisfy $HH^\top=nI_n$? **The general question remains open.** Two recent results quantify how close we can get. Above every sufficiently large target there is a full matrix within a gap that grows more slowly than any fixed iterate of the logarithm. At the exact target width, the proportion of exactly orthogonal rows we can construct tends to one. Neither statement lets us fill a prescribed square.

The common algebraic idea is to control **where the inner products fail to vanish**. In seven of the twelve August examples a border cancels the remaining correlations. In Young's December construction two extra blocks of columns cancel them. A different line encodes all shifts at once in a polynomial identity and studies the arithmetic of lengths that identity permits.

| Question | Main reading | What the result leaves unspecified |
|---|---|---|
| How many doublings suffice for every odd part? | [Kolpakov, §§2–4](https://hexagonmath.org/pdf/2612.00445v3), [Espera, draft](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/doubling/linear.md) | The exponent need not be two |
| How many orthogonal sign rows fit at exactly width $n$? | [Young, §§1–2](https://arxiv.org/pdf/2612.12372v1), [Kline, §§1–5](https://github.com/jeff-kline/partial-hadamard-two-thirds/blob/v1.0.0/paper/main.pdf) | Completion to $n$ rows |
| How can one search for full matrices? | [November construction paper, §§3–5](https://hexagonmath.org/pdf/2611.00637v1), [Schumer, §§3–5](https://hexagonmath.org/pdf/2612.04079v2) | Existence of the required sequences |
| Can a complex family give real signs? | [Burdette and Nicoară, Theorems 1.1–1.3](https://arxiv.org/pdf/2612.25699v1) | Existence of the required patterns |
| Can the construction preserve skewness or symmetry? | [Verma, §§2–4](https://arxiv.org/pdf/2612.27940v1) | Existence at the minimum admissible exponent |

The best single overview is [Egan, Kotsireas, London and Ó Catháin (EKLO), v3](https://arxiv.org/abs/2610.27175v3). Several key results below appeared after its 13 December revision or outside arXiv. Theorems below are reported as stated by their authors. I checked explicit matrices separately, without replaying the general proofs or Lean developments.

## 1. Full matrices after fewer doublings

For odd $q>1$, write $\tau(q)$ for the least $e$ such that order $2^e q$ exists. Tensoring with the two-by-two Hadamard matrix gives every larger exponent. Thus the conjecture is exactly $\tau(q)=2$ for every such $q$. Seberry Wallis established finiteness in 1976. The recent change is the rate of growth of the **upper bound**.

**From integer representations to sequences.** [Joshua Mark, 5 November](https://aixiv.online/abs/2611.00465), Theorem 4.2, writes $(q-1)/2$ as a short sum of numbers $2^a10^b$. Each is a length of a binary Golay pair, two sign sequences whose aperiodic autocorrelations cancel at every nonzero shift. Craigen's construction converts a list of these lengths into a matrix. The number of summands controls the exponent, giving $\tau(q)=O(\log q/\log\log q)$. [Kline's December refinement](https://doi.org/10.5281/zenodo.24867900) uses recursive sums and products of sign polynomials to get $\exp(O(\sqrt{\log\log q}))$.

**Why products help.** [Kolpakov's 5 December revision](https://hexagonmath.org/2612.00445v3) calls a sparse polynomial matrix $V(z)$ of length $a$ and width $2^w$ a *packet*. Its key identity is

$$
V(z^{-1})^\top V(z)=2aI.
$$

Each nonconstant coefficient of this product is a sum of correlations at one shift, hence zero. Each row and column of each coefficient of $V$ has one sign in each of two colour classes. Multiplication by two Walsh blocks fills the zeros with signs. Substituting a cyclic shift of order $a$ for $z$ then yields a real Hadamard matrix of order $2^w a$.

Lemmas 4–5 give the arithmetic behind the construction. Inputs of lengths $a,b$ and log-widths $u,v$ give

| Operation | New length | Sufficient log-width |
|---|---:|---:|
| Multiply with delayed coefficients | $2ab$ | $\max(u,v)$ |
| Place two copies around a middle block | $2a+b$ | $u+v+1$ |

Multiplication preserves the larger width, but introduces an extra factor of two in the length. Kolpakov uses a theorem of Drappeau and Shao to split an integer into three summands having only small prime factors. Their factors can be handled recursively. Matching the low binary digits absorbs surplus powers of two. For example, if $q-b=2^R M$ and a packet for $M$ has length $2^fM$ with $f<R$, it can be doubled to $2^{R-1}M$. Inserting $b$ between two copies gives exactly $q$.

Let $L(q)=\log^*q$ count base-two logarithms until the result is at most two.

* **Kolpakov, Theorem 1 and Corollary 2.** Three summands per recursion level give $\tau(q)\le C3^{L(q)}$. Consequently, for every sufficiently large $x$ there is a full Hadamard order $h$ with $0<h-x\le 2^{C'3^{L(x)}}$. To see the connection, take the next multiple of $2^e$ above $x$, with $e$ large enough to cover the bound on $\tau$ for all odd parts up to $2x$. The gap is at most $2^e$. This upper bound still grows without limit. This estimate alone leaves open whether the orders have positive lower density.
* **[Kline, 6 December, Theorem 1](https://hexagonmath.org/2612.00583v1).** Under the generalized Riemann hypothesis for Dirichlet L-functions, the bound becomes $C2^{L(q)}$. Three smooth summands are used at the root. Below it, two suffice for most primes, and the summands must avoid factors that failed at earlier stages. This is the hypothesis as stated in the theorem.
* **[Nia Espera, 13 December, repository claim](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/docs/summary.md).** The claimed bound is $C(1+L(q))$, also for amicable skew and symmetric pairs. The crucial change is to construct many attainable intermediate lengths by multiplying and adding one. A final Fourier argument represents every large target by a bounded sum. This avoids paying for several recursive summands at every level. The early [draft](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/doubling/linear.md) labels itself proposed. A later argument appears in the [Lean source](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/Absurd/Packet/Linear.lean). The lower bound in §8 of the draft concerns derivations using the two packet operations only.

## 2. Prescribe the width and lose few rows

Let $R(n)$ be the largest number of orthogonal sign rows of length $n$. A nearby larger Hadamard matrix is surprisingly unhelpful. If deleting $r>0$ columns leaves a subset of rows orthogonal, those rows must also be mutually orthogonal on the deleted columns, so there can be at most $r$ of them.

[Young, 8 December, Theorem 1](https://arxiv.org/abs/2612.12372v1) instead starts with a **smaller** square sign matrix $S$ of order $th=n-s_0-s_1$. For orthogonal length-$t$ sign columns $v_0,v_1$, put $Q_j=v_jv_j^\top$. He engineers

$$
SS^\top=I_h\otimes(nI_t-s_0Q_0-s_1Q_1).
$$

Take $h$ rows $P_j$ of a known Hadamard matrix of order $s_j$. Appending $P_j\otimes v_j$ contributes exactly $s_j I_h\otimes Q_j$ to the row Gram matrix. The two blocks therefore give $n$ columns and exact orthogonality. One width comes from Paley's construction and the other has a large power of two dividing it. The hard step is arranging the core and these widths simultaneously. Taking $t$ of size $n^{1/4}$ gives $n-R(n)=O(n^{3/4})$ for every multiple of four, improving the previous general guarantee of roughly half the rows.

[Kline, released 15 December, Theorem 1](https://doi.org/10.5281/zenodo.25221567) replaces Young's lists of sign polynomials by shorter ones from Kolpakov and averages over the first prime to find the second in a shorter interval. This allows $t$ close to $n^{1/3}$. For each fixed $\varepsilon>0$ and all sufficiently large multiples of four, the claimed bound is

$$
n-R(n)\le n^{2/3}(\log n)^\varepsilon.
$$

**Why the exponent matters.** In Young's two-block construction with its residue condition, Kline gets two lower bounds on the constructed deficit, $(t-2)^2$ and $2n/(t+2)$. Balancing them explains the exponent $2/3$. This limits that construction alone. Kline also obtains *maximal* partial arrays of nearly full size. No row can be added to those arrays, even though larger sets exist at the same width. A maximal set can be smaller than a maximum one. See also the [16 December deficit classification](https://doi.org/10.5281/zenodo.25263931).

## 3. Exact squares from controlled correlations

For a sign function $f$ on a finite abelian group $G$ of size $m$, put $P_f(d)=\sum_x f(x)f(x+d)$. This is a row inner product in the matrix with entries $f(y-x)$. A Goethals–Seidel array arranges four such matrices and their reversals so that cross terms cancel. The remaining condition for order $4m$ is $\sum_{i=1}^4P_{f_i}(d)=0$ at every nonzero shift.

**Borders change which sequences are useful.** For four circulants of even order $m$, a sum of $-4$ at every nonzero shift can be cancelled by a border of width four, giving order $4m+4$. Summing over all shifts shows that the four squared row sums add to $4m-4(m-1)=4$. Since each row sum is even, they normalize to $(2,0,0,0)$ as required by EKLO Theorem 5. For the August construction at 668 this changes the search from length 167 to 166, allowing a split over $\mathbb Z_2\times\mathbb Z_{83}$. A pair of signs $x,y$ in a two-element fibre becomes $(x+y)/2,(x-y)/2$. Exactly one is nonzero. Once supports are fixed, the signs in the two parts can be searched separately. A meet-in-the-middle search matches the correlation vectors of two blocks against the residual required of the other two.

For a wider border $b=4(k-1)$, an index-$k$ subgroup separates nonzero shifts into two classes. The required sums are $-b$ inside the subgroup and $+4$ outside. A compatible border constant on cosets, with a Hadamard corner, cancels this structured error. The border equations are additional constraints. Compression to quotients filters candidates before lifting them, while invariance under a multiplier group replaces individual free signs by orbit signs. The latter restriction was absent at 668 and 716.

The [12 August release](https://epoch.ai/frontiermath/open-problems/hadamard) supplied the matrices. [EKLO §3](https://arxiv.org/pdf/2610.27175v3) recovered their structure. The [19 November write-up credited to Claude under human supervision](https://hexagonmath.org/2611.00637v1) explains the searches and a second construction at 668. The distinction matters when reading exclusions such as [Ramos, Hulak and de Queiroz](https://arxiv.org/abs/2607.20765v2). Their bound on common multiplier groups applies to a pair of length 333. The construction above uses a quadruple of length 166.

**Constrain three sequences and derive the fourth.** [Espera's bordered construction](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/k10/h4348/README.md) sets $D=ABC$ pointwise for signs on $\mathbb F_p$, $p\equiv3\pmod4$ prime. For a fixed nonzero $\lambda$, require $P_F(h)+P_F(\lambda h)+P_F(\lambda^2h)$ to equal $-3$ for each of $A,B,C$ and $+1$ for $D$ at every nonzero shift. These conditions suffice for a width-12 border and order $16p+12$. They also force $3(\sum_xD(x))^2=4p-1$, illustrating the arithmetic restriction introduced by the ansatz.

**Exploit a common reflection.** [Schumer, 18–19 December, Theorem 4.1](https://hexagonmath.org/2612.04079v2) obtains order $12m$ from a complementary quadruple when the last three sequences change sign at exactly the same positions under one reflection $R$. The parts $(f+Rf)/2$ and $(f-Rf)/2$ have disjoint supports. The shared support pattern allows an even part from one sequence and an odd part from another to fill a block entirely with signs. A coupled Plotkin design cancels the cross terms. In the example $m=571$, a multiplier of order three permutes the last three sequences. Demanding invariance of all four under the same larger group would exclude the solution by their row sums.

**A two-pair extension.** For the other two arrays in [Schumer, Remark 4.2 and §9](https://hexagonmath.org/pdf/2612.04079v2), the published sufficient condition requires all four masks to agree. In our [note](../two-pair/paper/main.pdf) we relabel the even and odd variables independently. The incidence graph splits into two components, so agreement within each pair suffices for both $20m$ and $28m$. [Lean](../two-pair/TwoPair.lean) also proves necessity for these fixed substitutions. Finding a complementary quadruple with these masks at a given length remains a separate problem.

## 4. Design the blocks before filling the square

**Reuse a small ingredient.** Four periodic $T$-matrices of order $t$ are circulants with disjoint supports, entries $0,\pm1$ and $\sum T_iT_i^\top=tI$. Cooper–Wallis combines them with four compatible Williamson-type matrices of order $w$ to give order $4tw$. The disjoint supports ensure every entry is a sign. The two Gram identities and the compatibility equations ensure orthogonality. [Schumer's September construction](https://doi.org/10.5281/zenodo.22820997) uses the same $t=151$ with $w=9,11,13$.

[Kumar](https://github.com/vatskishan03/Hadamard) identifies a four-by-four circulant block structure inside Paley matrices built from prime powers congruent to 3 modulo 8 and applies Seberry–Yamada multiplication to the blocks. [Kolpakov](https://hexagonmath.org/2611.01070v4) uses a sixth-root action and restriction of scalars to obtain reusable real blocks. His [29 November paper](https://hexagonmath.org/2611.01381v2) shows how one periodic design of length 631 gives whole families, including $631(q+1)$ for prime powers $q\equiv3\pmod4$. Working with ingredients retains more freedom than tensoring two finished matrices, which can introduce unwanted factors of two.

**Save a factor of four.** [Kline, 13 December](https://hexagonmath.org/2612.01808v2), Theorem 1, constructs regular Hadamard matrices (constant row sum) of order $4(pr)^2$ for prime powers $p,r\equiv3\pmod8$. Tensoring the two classical regular matrices would give $16(pr)^2$. Instead, a cross-correlation identity lets four sign functions on one finite plane combine with disjoint ternary matrices on the other before the final array is formed.

**Prescribe a movable rectangle.** [Burdette and Nicoară, 16 December](https://arxiv.org/abs/2612.25699v1) prove that for $n\ge3$ a real Hadamard matrix exists exactly when there are infinitely many inequivalent complex Hadamard matrices of that order with exactly three distinct entry values. For a fixed pattern, five distinct normalized realizations already force one symbol to occupy rectangles of area $n$, disjoint in rows and columns. After relabeling, the family is $A+zB$ with $|z|=1$, where $B$ marks these rectangles. Setting $z=1$ recovers real signs.

The smallest example of the mechanism is a pair of orthogonal rows. They agree in half the columns. Their half-sum and half-difference live on complementary halves, so a common phase on the agreement rectangle preserves orthogonality after normalizing the first row. Prescribing **which** half agrees in a structured array forces relations between blocks. Reflection gives Golay equations in one construction. Translation gives a weighing matrix problem in another.

In Theorem 1.3(b), an integer $s\ge1$, $k\in\{2,4,8\}$, a prime power $2ks+1$ and a weighing matrix $W(4s+4,4s+2)$ suffice for order $4(2ks+k+1)$. A $W(v,r)$ has entries $0,\pm1$ and Gram matrix $rI_v$. For $k=4,s=179$, the prime is 1433 and a Paley conference matrix of order 360 supplies the array, giving order 5748. The restriction on the entry pattern is essential. Unrestricted complex Hadamard matrices exist at every order via the Fourier matrix.

## 5. Preserving extra structure

[Verma, 17 December](https://arxiv.org/abs/2612.27940v1) addresses Seberry's question of whether every odd part occurs for **skew** matrices. Write the skew matrix as $I+S$ with $S^\top=-S$, and its symmetric mate as $W$. Amicability becomes $SW+WS=0$. This anticommutation cancels mixed terms in tensor constructions.

For $v=2a+1$, split $a$ into powers of two. On each corresponding interval a Golay pair $x,y$ supplies masks $(x+y)/2,(x-y)/2$ with disjoint supports. A singleton needs only one mask. If $w$ is the number of ones in the binary expansion of $a$ and $b=a\bmod 2$, there are $2w-b$ masks. Each costs a factor of 16 in the paired construction. Thus Theorems 1.1–1.2 give an amicable skew and symmetric pair of order $2^e v$ for $e\ge8w-4b$, and a symmetric matrix alone for $e\ge2w-b+1$. This answers the prescribed-odd-part question in the preprint. The [8 December survey](https://arxiv.org/abs/2612.12658v1) distinguishes it from skew existence at every multiple of four. [Espera's separate construction](https://github.com/nia-e/hadamard-adjacent-stuff/blob/c46690919172b037c9b4351a88bfed0340a1d8ae/fold/skew.md) also uses masks and gives the stronger asymptotic claim discussed above.

## Other notions of closeness

* **A square with nearly equal singular values.** [Alexeev, Jasper and Mixon](https://arxiv.org/abs/2511.14653v2) obtain condition number at most $1+n^{-\alpha}$ for every fixed $0<\alpha<17/92$ and all sufficiently large $n$. Mark's Corollary 7.2 extends the range to $\alpha<1/4$ using smaller gaps and random rounding. Exact orthogonality requires condition number one.
* **Local repair.** [Mark, 27 November](https://aixiv.online/abs/2611.03103) shows that squared Gram error $\lVert HH^\top-nI\rVert_F^2=8(n-1)$ certifies a unique one-entry repair when $4\mid n$. He also constructs infinite families where every one- or two-entry change increases the error. A downhill direction among complex phases need not yield a real sign matrix.
* **Modular orthogonality.** [Gu's 18 December draft](https://doi.org/10.5281/zenodo.25384502) reports both Gram congruences modulo 512 at every multiple of four. At large orders an off-diagonal inner product can be a nonzero multiple of 512. Congruences at a fixed modulus therefore leave a different problem from Young's exact row orthogonality.

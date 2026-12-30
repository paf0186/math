# Fixed observation masks for Hadamard matrices

A single pattern of observations must distinguish every labelled real
Hadamard matrix of the given order. At powers of two, it can leave
$\Theta(n^2/(\log n)^2)$ cells hidden. The order stays the same if
one requires only that the observations distinguish pairs at minimum
distance.

The [paper](paper/main.pdf) gives the proof. The [source](paper/main.tex)
is a standalone pdfLaTeX file. Run `pdflatex main.tex` twice in
`paper/` to rebuild it.

## Question and results

A mask is the set of hidden cells. A trade is the nonempty set of
cells on which two Hadamard matrices differ. A mask is safe exactly
when it contains no trade. Write $U(n)$ for the maximum size of a
safe mask and $U_{\min}(n)$ for the maximum size of a mask containing
no trade of size $n$, the minimum by Farrell, Hexagon 2612.11583v1,
Section 3. Row permutations, column permutations and sign changes
count as changes whenever they alter the labelled matrix.

For $n\ge 2$ the bounds are
$$
\frac{n^2}{4608(\log n)^2}\le U(n)\le U_{\min}(n).
$$
At powers of two, $U_{\min}(n)\le Cn^2/(\log n)^2$ for an absolute
constant $C$. Here $\log$ is natural. When no Hadamard matrix exists,
both maxima equal $n^2$ by definition.

Kline, Hexagon 2612.04862v1, Theorem 1.1, fixes the target before
drawing the random observations. His Proposition 1.3 shows that
observing at most a quarter of the cells cannot distinguish every
target. At powers of two the proportion that a fixed observation
set must reveal tends to one. Adaptive identification is a separate
question, treated in his Corollary 1.10.

## Further bounds

A [mask retaining distance](distance.md) can hide the same order
of area as in the lower bound while leaving at least
$(1-\epsilon)n$ disagreements visible for every distinct pair.
Here $0<\epsilon<1$ is fixed and the constant depends on it.

The [orders note](orders.md) extends the upper bound to $n=hm$
when $h$ is a Hadamard order and $m$ is a power of two at least
two, with $\log m$ in the denominator in place of $\log n$.
At Hadamard orders congruent to four modulo eight,
$U_{\min}(n)/n^2$ tends to $1/\sqrt2$. This leaves room for
larger trades to impose additional constraints.

## Proof and checks

We count signed differences for the lower bound and force a trade
of size $n$ for the upper bound.

* In a prescribed square of side $r$, a difference of weight $d$
  admits a basis of actual rows with at most $rd/n$ nonzeros, and
  likewise for columns. Squared maximal minors give a probability
  distribution on the bases. Its inclusion probabilities are the
  diagonal entries of the corresponding projection.
* The positions and signs on these two bases determine the signed
  difference. A nonzero row already carries its label. This bounds
  the count by $(2n^2+1)^{2\lfloor rd/n\rfloor}$ even as the
  starting matrix varies. For $3r\log(2n^2+1)\le n\log 2$ fewer
  than half the subsets of the square are unsafe. Some subset and
  its relative complement are therefore both safe.
* At powers of two any collection of $\ell$ rectangles of size
  $a$ by $b$, disjoint on both axes with $\ell ab=n$, occurs as
  a minimum trade. A skew factor supplies the signs, and two Walsh
  factors supply the groups. This uses the compression converse
  in Farrell, Hexagon 2612.11583v1, Section 3.
* In a dense enough mask, one can pack these rectangles by grouping
  the edges according to endpoint degree. The longer side compensates
  for the lack of a degree bound on one axis. Sampling distinct
  columns needs room for the sample. The bound used in the paper is
  $b\le pR/4$ when at least $pR^2/2$ edges remain in a band of
  side $R$. A matching on two rows and two columns shows why one
  cannot drop this condition without changing the estimate.

The [packing notes](Packing.md) give details of the degree bounds,
rounding and summation. One can avoid sorting degrees altogether.
For $s<n$ keep only vertices of degree greater than $e/s$, where
$e$ is the size of the mask. There are at most $s$ such vertices on
each side. At $s\ge n$ keep all vertices. When $s$ doubles, every
new edge has an endpoint of degree at most $e/s$. This is the same
estimate used in the proof with ranks.

The [integer check](scripts/check_block_embedding.py) constructs the
tensor, permutes the two axes independently with a fixed seed and
negates the matched rectangles. It checks both Gram identities before
and after the change, the skew signs, the vanishing sums off the
selected rows, and the exact support of the difference. Run it with
Python 3.10 or later and assertions enabled.

```sh
python3 scripts/check_block_embedding.py
```

Every ordered factor triple was checked, with one relabelling per
triple. The table gives the counts. Arbitrary relabellings are
covered by the proof.

| Order | Triples checked | Failures |
| ---: | ---: | ---: |
| 16 | 15 | 0 |
| 32 | 21 | 0 |

## Lean

Use the full repository, since the Lake project imports the frozen
copies of `Young.Widths`, `NearMiss.Family` and `Switch.RealBlocks`
under `submitted-lean/`. The pin is Lean 4.38.0-rc2 with Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Run the following from
this directory on the build host.

```sh
bash scripts/verify.sh
```

The script sources the repository environment, fetches the imported
Mathlib modules from the cache, runs `lake build Masks`, checks each
audit with `lake env lean` and repeats the integer check.
[Audit.lean](Audit.lean) lists the principal statements.
[Basic.lean](Masks/Basic.lean) defines support, safety and packings.
[Universal.lean](Masks/Universal.lean) defines the two maxima and
proves that safety is equivalent to determination by the visible cells.
[Masks.lean](Masks.lean) proves the full theorem as
`Masks.fixed_masks`. Both packing arguments and all the estimates
are proved. The audits report only `propext`, `Classical.choice`
and `Quot.sound`. The paper appendix maps each numbered result to
its declaration.

[EmbedAudit.lean](EmbedAudit.lean) also checks the extension used
in the [orders note](orders.md). Theorem
`Masks.block_trade_of_hadamard` takes an arbitrary Hadamard
factor with one positive column on the long side. The short side
and the number of matched blocks remain powers of two.
The two asymptotic arguments in the note are on paper.

[DistanceAudit.lean](DistanceAudit.lean) checks the number of
affected rows and columns, the support count and the finite
colouring argument. The finite statement gives the area and
distance bounds. Its proof uses a square of prescribed size, with
the location of the mask inside that square described on paper.
Theorem `Masks.exists_visible_distance`
gives the asymptotic hidden area and minimum visible distance.
Theorem `Masks.unique_of_visible_distance` applies the distance
bound to simultaneous errors and erasures.

## Open questions

Can $U(n)$ have positive density along Hadamard orders congruent
to four modulo eight, even just along orders $4p$ for odd primes
$p$? The minimum trade obstruction allows this. In the packing
argument the two block sizes must be chosen independently over a
range of scales. For example, at order
$4p$ with $p$ an odd prime the available factors cannot follow the
choices in the proof. The asymptotic constants at powers of two and
an efficient way to produce the safe masks also remain open here.

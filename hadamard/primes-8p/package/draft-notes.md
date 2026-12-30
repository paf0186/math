# Notes for the writer

The signed construction supplies a quaternary predecessor. This lets the
new proof avoid the two-square width and Fourier estimates in the draft.
The following checks refer to the unchanged file
`hadamard/primes-8p/paper/main.tex` and the files in `Primes8p/`.

## Predecessor and lift

At lines 112 to 125, doubling by the order two Walsh matrix gives cells
of determinant -2. Reversing each column pair gives determinant +2.
In the transfer at lines 155 to 191 use the orbit representative first
on both axes. The calculation in [transfers.md](transfers.md) gives
determinant -2 throughout. Duplication at lines 555 to 565 preserves
that determinant, since both rows get the same sign from the selected
entry of the weighing matrix (`Fill.lean`, definition of the fill).
Thus even the draft's application has constant cell determinant.

Credit Miyamoto, *A construction of Hadamard matrices*, J. Combin.
Theory Ser. A 57 (1991), 86 to 108, Theorem 7, as stated in Kline,
Zenodo 24597897 v0.1.0, Section 1. For odd $P$ a conference matrix
of order $P+1$ and $Q(P-1)$ give $Q(4P)$. The Paley conference exists
for each odd prime by Farrell 2612.11821, Section 8. Kline, Theorem 1,
allows a paired real input of order $2(P-1)$ with both determinant
signs and a symmetric or skew-symmetric conference. See also Kline,
Section 2, Definition 3 and the paragraph that follows it, for the
orientation convention.

At lines 212 to 226 the superposition works on entire consecutive
cells. On the outer squares the diagonal holes are filled by Walsh
cells. The central square has complementary conference supports. Each
edge uses just one conference, and the opposite rectangles are tiled
by the input and its transformed transpose. Thus this proof gives
$T(8P)$. Burdette and Nicoara, arXiv:2612.25699v3, Section 5,
"Lifting the rectangle", say this explicitly after the display defining
$G$ and the final lift. Retain that citation. The draft's Lean
`Lift.lean`, theorem `lift`, concludes only $H(8P)$. In the new
argument $Q(4P)$ itself gives $T(8P)$.

## Scope of the old Lean statements

In `Assembly.lean`, lines 22 to 38, `ShortWidth` uses one threshold
and one constant for every packet order and cutoff admitting the stated
data. Farrell 2612.10590, Section 2, Lemma 2, is stated with the slowly
growing common order. Lines 704 to 717 of the draft disclose the
difference. The call at `Assembly.lean`, lines 52 to 63, needs only
the order selected by `commonPackets (4*X)`. Restrict the hypothesis to
that choice if the old argument stays, or justify the stronger
uniformity. The signed theorem has its own proved uniform width bound.

In `Orders.lean`, `orders` assumes `AllSI`, `ShortWidth` and `Counting`.
The last includes the deduction of both certificate counts from the
weighted estimate. The implication from (D) to Proposition 5 and the
proof of Lemma 7 are on paper, as the draft says at lines 678 to 690
and 704 to 724. Keep the new list of audited statements separate.
Retain the exact reference to Alpoge and Lean community contributors,
revision `cd181234705059a5719c24808d66945e79a23cab`,
`src/Main.lean`, `LFunction_ne_zero_of_half_lt_re`, and the statement in
`src/Statements.lean`. For the new results use the dyadic restriction
(G) of Farrell 2612.11821, Section 1. Replace the source placeholder
defined at line 14 and used at line 667 with the final source location
and revision before submission.

## Details if the old argument is kept

* At lines 399 to 416, the corner shifts $2s-t-1$ differ by at most
  $2(H-1)+8H<10H<Y$ for large $X$. Distinct shifts therefore stay
  distinct modulo each averaging prime.
* At lines 456 to 485 take one representative of each reduced class
  $v$ modulo $q$, including the trivial frequency for $q=1$. For
  $h_2>M$ the progression parameter runs through full periods modulo
  $h_2/M$. The permutation polynomial gives a complete sum of a
  nontrivial additive character, hence zero.
* At lines 512 to 529 fix $b$ before summing over $n$. The reduced
  classes modulo $Mq$ are fixed by $2b-1$ modulo $M$ and $v$ modulo
  $q$. Only their Ramanujan weights depend on $n$.
* At lines 588 to 593 use "Alternatively" in place of "Equivalently".
  Since $B$ and $g$ are powers of two with $B<g$, a multiple of $g$
  is a multiple of $B$, but $B$ itself is not a multiple of $g$.
  The packet evaluated at length $(r-1)/(2B)$ and filled at width
  $B/2$ already gives $H((r-1)/2)$. This is the argument used in
  the draft's Lean assembly.

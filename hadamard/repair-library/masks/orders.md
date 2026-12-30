# The order and the minimum trade obstruction

Write $U_{\min}(n)$ for the largest number of holes avoiding
every trade of size $n$ at order $n$. Logs are natural. We use
the numbering of [the mask paper](paper/main.tex).

## A large power of two factor

If $n=hm$ with $h$ a Hadamard order and $m\ge2$ a power of two,
then $U_{\min}(n)=O(n^2/\log^2 m)$ with an absolute constant.
Thus if $m\ge n^\delta$ for fixed $\delta>0$, this matches the
order of the lower bound for $U(n)$ in Proposition 4.

In Lemma 5 the long side $a$ can be any Hadamard order. Its
factor in the tensor product needs only a positive first column,
obtained by row signs. Keep the skew factor $\ell$ and the other
side $b$ dyadic. In Lemmas 6 and 7 and Proposition 8 use
$T=n/\log m$, $x=R/T$ and the same two orientations of each
degree band. The sparse case $p<x^{-3}$ still costs $T^2/x$.
Otherwise choose

$$
 a=h\,2^{\lfloor(\log_2 m)/4\rfloor},\qquad
 b=\text{largest power of two at most }\frac{\log m}{8\log(4/p)} .
$$

Tensoring gives the required order $a$. Since $1\le x\le2\log m$
and $\log(4/p)\le3\log(4x)$, for large $m$ the choice of $b$
exists and $(a/h)b\le m$, so $\ell=n/(ab)$ is dyadic. Also
$pR\ge n/(4\log^3 m)\ge4b$ and
$R(p/4)^b\ge Tm^{-1/8}\ge a$. Deletion as in Lemma 7 bounds
the dense band, for $e$ holes in all, by

$$
 \frac{4ne}{bR}+\frac{2n^2}{a}
 \le 192e\frac{\log(4x)}x+\frac{4n^2}{m^{1/4}} .
$$

Starting at $\lceil 2^{20}T\rceil$, the coefficient of $e$ sums
to less than $1/2$ as in Proposition 8. The last terms total
$O(n^2\log m/m^{1/4})=o(T^2)$, and the starting square and
sparse bands cost $O(T^2)$. For bounded $m$ use $e\le n^2$.

## Orders congruent to four modulo eight

Along Hadamard orders $n\equiv4\pmod8$,

$$
 U_{\min}(n)=(1/\sqrt2+o(1))n^2 .
$$

For example, Paley gives the unbounded sequence $3^{2j+1}+1$
(Farrell, Hexagon 2612.11970, Section 1). At any even Hadamard
order, two rows cannot have $n/2$ common holes. Otherwise move
their disagreement half there by a column permutation and exchange
the rows, as in Kline, Hexagon 2612.04862, Proposition 1.3,
Section 6. Thus for column hole counts $d_j$ and mean $\bar d$,

$$
 n\bar d(\bar d-1)\le\sum_j d_j(d_j-1)
 \le n(n-1)(n/2-1),
$$

giving the upper bound.

Keep one row and one column visible. Hide every other cell
independently with fixed probability $0<q<1/\sqrt2$. The visible
cross hits every whole line, opposite-sign exchange and skew
diagonal. By Farrell, Hexagon 2612.11583, Theorem 1 and Section 3,
the remaining minimum supports are rectangles of area $n$ with
both sides even, including equal-sign exchanges.

For fixed even $2\le s<16$, the common holes of any $s$ rows
are dominated by $\operatorname{Bin}(n,q^s)$. Since
$q^s<2^{-s/2}\le1/s$, the probability of at least $n/s$ is
exponentially small by the binomial tail bound. This covers all
$O(n^s)$ choices on both axes. For shorter side
$16\le s\le\sqrt n$ dividing $n$, the log number of placements
in one orientation is at most

$$
 s\log(en/s)+(n/s)\log(es)
 \le o(n)+n\log(16e)/16
$$

uniformly, since $\log(es)/s$ decreases. Each placement is hidden
with probability at most $q^n$, and $\log(16e)/16<\log\sqrt2$.
Summing over both orientations and all lengths still gives $o(1)$.
The hole density tends to $q$ in probability by the variance bound.
Let $q$ increase to $1/\sqrt2$. This proves the claim for
$U_{\min}$ and leaves the density question for $U$ open.

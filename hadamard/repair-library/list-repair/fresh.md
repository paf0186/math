# Identification from a repair list and fresh observations

Let $X$ be a labelled sign square of order $n\ge2$ and $C\ge1$
fixed. Let $L$ contain exactly the labelled Hadamard matrices at
Hamming distance at most $\lfloor Cn\rfloor$ from $X$. Fix
$H\in L$. Independently at each cell, observe its sign in $H$
with probability $p$, reversing a retained sign with probability
$(1-\rho)/2$, where $0<\rho\le1$. This is the conditional law
given $X,H$. In particular the sample must be fresh.

Choose a member of $L$ with the fewest disagreements on the
observed cells, breaking ties arbitrarily. For a constant $A_C$,
the probability of error is at most $n^{-2}$ whenever

$$
 np\rho^2\ge A_C\log^2 n .
$$

The time is $\exp(O_C(\log^2(2n)))$. There is no hypothesis on
the products of rows. Along powers of two this order of $np\rho^2$
is necessary in the worst case if $\rho\le\rho_0<1$. With no
flips we give a lower bound for unique consistency.

## The upper bound

Fix a competitor at distance $d$ from $H$. At a cell where the
two signs differ, let $W$ be the disagreement score of $H$ minus
that of the competitor. Thus $W$ is $0$ on erasure, $-1$ on a
correct observation and $1$ on a flip. The estimate
$e^t\le1+t+t^2$ for $|t|\le1$ gives

$$
 E e^{\rho W/2}\le 1+\tfrac\rho2 E W+\tfrac{\rho^2}4 E W^2
 =1-p\rho^2/4\le e^{-p\rho^2/4}.
$$

A tie or win requires the sum of these independent scores to be
nonnegative. Markov's inequality applied to its exponential gives
probability at most $\exp(-p\rho^2 d/4)$. This is the noise
estimate of Kline, Hexagon 2612.04862, Section 1, Noise remark,
and its proof in Section 6. It includes $\rho=1$.

Distinct Hadamard matrices have $d\ge n$ by Farrell,
Hexagon 2612.11583, Section 3. The union bound therefore gives
at most $|L|\exp(-np\rho^2/4)$ even counting ties as failures.
By [nested completion](nested.md) and the record count,
$\log |L|\le D_C\log^2(2n)$. In fact, writing the size bound as
$2^{A(\lfloor\log_2(2n)\rfloor+1)^2}$, one can take
$D_C=4A/\log 2$. The error is at most $n^{-2}$ as soon as

$$
 np\rho^2\ge (4D_C+8/\log 2)\log^2(2n),
$$

since $\log^2(2n)\ge(\log 2)\log n$. Now $\log(2n)\le2\log n$
for $n\ge2$, so $A_C=16D_C+32/\log 2$ suffices. Scoring each
list member costs one scan of the square.

## Walsh alternatives with noise

Put $n=2^k$, $a=\lfloor k/2\rfloor$, $b=k-a$ and take $X$ to
be the Walsh matrix on $\mathbf F_2^a\times\mathbf F_2^b$.
Write $N=2^{ab}$. There exists a set $\mathcal F$ of $N$
distinct Hadamard neighbours of $X$, each at distance $n$, such
that for $0\le p\le1$ and $0\le\rho<1$ and any disjoint decision
events $(D_Y)_{Y\in\mathcal F}$, average success under the uniform
choice of target in $\mathcal F$ is at most
$$
 \sqrt{\frac{(1+4p\rho^2/(1-\rho^2))^n}{N}} .
$$
All these targets belong to $L$ since $C\ge1$. This existence
statement is the one in [FreshLowerAudit.lean](FreshLowerAudit.lean).

Here is an explicit choice of witnesses for the paper proof.
For each binary $b$ by $a$ matrix $M$, negate the entries on

$$
 S_M=\{(x,Mx):x\in\mathbf F_2^a\}\times
     \{(-M^T y,y):y\in\mathbf F_2^b\}.
$$

These are the subspace rectangles of Hexagon 2612.04791,
Theorem 11.5 and its proof. The two factors are a subspace and
its annihilator, so the rectangle is positive and has area $n$.
In an inner product of a changed and an unchanged row the sum
over the selected columns is zero by character orthogonality.
Thus each changed square $H_M$ is Hadamard. Its affected rows
recover $M$, so we have $N$ distinct neighbours.

Let $P_0$ be the law at $X$. For $Y\in\mathcal F$ let $L_Y$ be
the likelihood ratio of the law at $Y$ to $P_0$ on its support.
The laws have the same support, also at $p=0,1$. At a changed
cell the two nonzero-sign masses $u=p(1+\rho)/2$ and
$v=p(1-\rho)/2$ exchange places. For $p>0$ the second moment
factor is $1-p+v^2/u+u^2/v$. Unchanged cells contribute one.
Consequently, also by direct inspection at $p=0$,

$$
 E_0 L_Y^2=(1+4p\rho^2/(1-\rho^2))^n .
$$

For any estimator let $D_Y$ be the event that it returns $Y$.
For each fixed random seed these events are disjoint. Summing
over $Y\in\mathcal F$, Cauchy-Schwarz gives

$$
 \frac1N\sum_Y E_0[L_Y 1_{D_Y}]
 \le \frac1N\sqrt{\sum_Y E_0 L_Y^2\ \sum_Y P_0(D_Y)}
 \le \sqrt{\frac{(1+4p\rho^2/(1-\rho^2))^n}{N}} .
$$

The same bound holds after averaging over an independent seed.
Here $\log N=(\log n)^2/(4\log 2)+O(1)$. For instance, if
$\rho\le\rho_0<1$ and $np\rho^2\le
(1-\rho_0^2)(\log n)^2/(64\log 2)$, the logarithm of the
numerator under the root is at most $(\log n)^2/(16\log 2)$.
Average success tends to zero, so the worst target has success
tending to zero even with the centre and the whole list supplied.

## Unique consistency without flips

Now let $H=X$, $\rho=1$ and $0\le p<1$. Let $Z$ count the
rectangles $S_M$ missed by the sample. Write
$\lambda=-n\log(1-p)$. Then

$$
 \Pr(Z>0)\longrightarrow
 \begin{cases}
  1 & \log N-\lambda\longrightarrow+\infty,\\
  0 & \lambda-\log N\longrightarrow+\infty .
 \end{cases}
$$

Indeed, let $D=M-M'$ have rank $t$. The row intersection is
indexed by $\ker D$ and the column intersection by $\ker D^T$.
Thus $|S_M\cap S_{M'}|=2^{a-t}2^{b-t}=n/4^t$. Both rectangles
are missed exactly when all cells of their union are erased.
Each difference occurs for $N$ ordered pairs. For uniform $D$,

$$
 EZ=Ne^{-\lambda},\qquad
 \frac{E Z^2}{(EZ)^2}=E_D\exp(\lambda/4^{\operatorname{rank} D}).
$$

Above the stated threshold the first moment tends to zero. Below
it the rank zero term is $e^\lambda/N=o(1)$. Put
$T=\lfloor k/8\rfloor$. Each map of rank at most $T$ factors
through $\mathbf F_2^T$ by choosing coordinates on its image
and padding with zeroes. There are at most $2^{kT}$ such pairs
of factors. Ranks from one through $T$ therefore contribute at
most $2^{kT}e^{\lambda/4}/N\le2^{kT-3ab/4}=o(1)$. At higher
ranks the multiplier is at most $\exp(\log N/4^T)=1+o(1)$.
Now $\Pr(Z>0)\ge(EZ)^2/E Z^2$ gives the lower side.

Since $\lambda\sim np$ when $p\to0$ and $p>0$, the obstruction
has the same order as the sufficient sample size. A missed
rectangle leaves both $X$ and $H_M$ consistent. The upper side
only rules out these particular witnesses. The argument gives
neither a sharp threshold for uniqueness in the full list nor
a lower bound for estimation without noise.

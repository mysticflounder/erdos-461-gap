# The logarithmic gap on normalized sequences in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We consider sequences on which the number of distinct labels is sublinear and the logarithms of the labels are typically close to $\log T$. The aim here is to rule out a gap bounded by any fixed multiple of $(\log\log T)^2$ on a positive fraction of positions along such a sequence.

Write $n=n(T)\ge0$ and let $T\to\infty$ through integers. For $1\le i\le T$ put
$$
 X_i=s_T(n+i),\qquad L=\log T,\quad W=\log L,\quad
 A=W^2,\quad U=L/A,\quad g_i=\log(T/X_i).
$$
Use natural logarithms and let $I$ be uniform on $\{1,\ldots,T\}$.

**Theorem 1 (PROVEN, pen and paper).** Suppose
$$
 \frac{f(n,T)}T\longrightarrow0,\qquad
 \frac{\log X_I}{L}\longrightarrow1\quad\text{in probability}. \tag{1}
$$
Then for every fixed $K>0$,
$$
 \mathbb P(g_I\le K A)\longrightarrow0. \tag{2}
$$

**Corollary 2 (PROVEN, pen and paper).** Under (1), for every fixed $K>0$,
$$
 \mathbb P\left(\#\{i:X_i=X_I\}>\exp(KA)\right)\longrightarrow1.
$$
Indeed, by (2) with $K+1$, except on a set of probability $o(1)$ the label is below $T\exp(-(K+1)A)$. There are at most that many possible positive integer labels in this range. Those occurring at most $\exp(KA)$ times cover at most $T\exp(-A)$ positions.

The [lower scale estimate](gap-scale.md) gives $\mathbb P(g_I\le o(A))\to0$ under the first hypothesis. The [selection argument for rough divisors](rough-divisors.md#7-selection-of-shorter-intervals) gives a sequence satisfying both hypotheses if the uniform lower bound fails. Here (2) allows the gap to grow faster than $A$ and still be $o(L)$ in probability, so a further argument would be required to resolve the problem.

### How exceptional positions enter

Let $E=\{i:X_i>T\}$. Any repeated label divides the difference of its positions. Consequently every label on $E$ occurs once and $|E|/T\le f(n,T)/T\to0$. We count selected divisors $h$ on all positions. Although $E$ is small, a position there may contribute many divisors. Our proof concerns their distribution in the variable
$$
 x(b)=\frac{\log b}{A},\qquad t=t(h)=x(h)-U=\frac{\log(h/T)}{A}.
$$
Every contribution for $t>0$ comes from $E$. [Proposition 3](#3-the-contribution-of-exceptional-positions) shows that these positions account for asymptotically all the contributions in each fixed bounded interval of negative $t$ as well. Each position with $0\le g_i\le KA$ supplies a divisor in such an interval, allowing a small loss for its smallest prime factors.

## 1. Counting divisors

Fix $\lambda\ge4$. We use the exact family of [the transfer estimate, §1](gap-escape-transfer.md#1-the-family-of-divisors). We recall its definition to specify which changes to a divisor are allowed later. A mark is a prime $\ell<T$ with $x(\ell)\ge1$. The actual marks at $i$ are those dividing $X_i$. The prime factors of a squarefree product $h$ of marks are called red. At $h\mid X_i$, call the other actual marks blue. Shell $r$ means $e^r\le x<e^{r+1}$ for an integer $r\ge0$.

Use the transfer estimate's disjoint sets $\mathcal P,\mathcal Q$ of primes, each of reciprocal sum $\lambda+o(1)$. Both lie between $T^{a_0}$ and $T^{1/3}$ for a fixed $a_0>0$. Their exact cutoffs depend on $\lambda$ and the constant from [the inverse sieve, Corollary 4](inverse-sieve.md#4-arbitrary-representatives). For a small fixed $\tau>0$ put
$$
 \kappa=\tau/10,\quad c=\tau^2/10^5,\quad
 r_1=\lceil(1-\tau/2)W\rceil,\quad r_2=\lceil(1-\tau/4)W\rceil.
$$
Use incidences $(i,h,p,q)$ with $h\mid X_i$, retaining $p\in\mathcal P$ and $q\in\mathcal Q$ as distinguished red marks. Write $h=pqd z Z$ where

* $d$ contains all other red marks of shells $r\ge r_2$,
* $z$ contains the red marks of shells $r<r_1$, with at most $\lceil W^2\rceil$ per shell,
* $Z$ contains the red marks of shells $r_1\le r<r_2$ chosen from the reserved batches.

In this last range intersect each shell with the prime intervals $(2^v,2^{v+1}]$ for integers $v$. Use full batches of $\lfloor L^\kappa\rfloor$ consecutive primes in each intersection, in increasing order, dropping the incomplete batch. Choose one prime from each of $k$ distinct intersections, with $\tau W/10\le k\le W$. We also require $p\in\mathcal P_d^*$, the set supplied by the transfer estimate. Neither this last restriction nor the batch condition depends on the choices in $z$.

Give each incidence mass $1/T$ at its coordinate $t(h)$. Write $\mathcal M_T$ for the resulting measure on $J=(-\infty,c)$. For a class $B$ of incidences let $\mathcal M_T[B]$ denote its contribution. We refer to the distribution in $t$ as a profile. By [the transfer estimate, Theorem 1](gap-escape-transfer.md#2-statements), there is a finite $C$ such that
$$
 \mathcal M_T\longrightarrow C\,dt\quad\text{on }J. \tag{3}
$$
Here and below convergence on an open interval is tested on continuous functions compactly supported in it. In particular the masses of every fixed compact subinterval are bounded. On compact subintervals of $(-\infty,0]$, omitting the restrictions on $z,Z$ and the test $p\in\mathcal P_d^*$ while keeping $h$ squarefree with the same distinguished prime conditions adds only $o(1)$ incidence mass. We will use this last conclusion in §4.

## 2. Separating the incidences on $E$

Choose $\tau=10^{-6}$ and $\delta=10^{-8}$ as in [the sparse estimate](gap-escape-sparse.md). Use [Proposition 1 for sums over subsets](gap-escape-profile.md) at density excess $\delta/2$ to choose $\epsilon,c_0,m_0$, reducing $\epsilon$ to at most $1/4$ and $c_0$ to at most one. Fix
$$
 0<\eta<10^{-8}\min(\delta,\kappa,\epsilon,c_0),\qquad
 m\in\mathbb Z_{>0},\quad (c_0/3)2^m>400 .
$$
The mesh begins at an integer $j_0\to\infty$, $j_0\le\sqrt W$, taken to satisfy [the sparse estimate, (2)](gap-escape-sparse.md#1-statement-and-choice-of-the-first-scale). Its successor rule is $j\mapsto\lceil(1+\eta/100)j\rceil$. Stop before exceeding $(1-\tau)W$. All other estimates hold for any such starting sequence.

At mesh point $j$ put $D=e^j$. Count the actual marks in $[1,D)$ in the variable $x$. Call the position weakly dense at $j$ if the count is at least $(1+\delta/2)j$, and strongly dense if it is at least $(1+\delta)j$. Its onset is the first strongly dense mesh point, when one exists.

Divide shell $r$ from the left into bins of width $2^{-\lceil100r\rceil}$, allowing the last bin to be shorter. A red mark in that shell is active at $i$ when its bin contains at least $e^{100r}$ distinct actual marks at $i$. Perform the following tests at **every weakly dense** mesh point $j$. Among the complete shells
$$
 (1+\eta)j\le r,\qquad r+1\le(1+2\eta)j,
$$
test all red marks in a shell if it can be the last of $m+1$ red-occupied shells with successive index gaps at least three. The test fails for an inactive mark. These shells all have index below $r_1$.

Partition the incidences on $E$ into three disjoint classes.

* $F$ contains those with at least one failure.
* $H$ contains those outside $F$ with onset $j_0$.
* $S$ contains those outside $F$ with a later onset or no onset.

The distinction between the two density thresholds matters here. The weaker threshold permits testing further shells after the first strong count, before the active marks in the tested range can contribute to a new count. We place no other restrictions on $H$. In particular any typicality conditions used to estimate these classes have to be paid for within the estimates.

We use three results for this partition.

1. By [the crowding estimate, Proposition 1](gap-escape-crowding.md), for each $\psi\in C^\infty_c(J)$ with $\int t^v\psi(t)\,dt=0$ for $v=0,\ldots,m_0-1$,
   $$
    \int\psi\,d\mathcal M_T[F]=o(1). \tag{4}
   $$
   The proof assigns each incidence in $F$ to its largest failing mesh point. The restrictions at higher mesh points can then be kept when completing the lower red subset. This is where cancellation in a sum over subsets enters.
2. By [the sparse estimate, Theorem 1](gap-escape-sparse.md), on each compact subinterval $B$ of $J$,
   $$
    \mathcal M_T[S](B)=o(1). \tag{5}
   $$
   The mesh may start slowly enough to exploit the second hypothesis in (1). The choice is made along the original sequence before taking any subsequences in §3.

3. By [the shift estimate, Proposition 1](gap-escape-shifts.md), along any subsequence on which $\mathcal M_T[H]\to\theta\,dt$ on $(0,c)$, each bounded open interval $B$ with closure in $(-\infty,0)$ satisfies
   $$
    \liminf \mathcal M_T[H](B)\ge\theta |B|. \tag{6}
   $$
   Here Proposition 1 of the crowding estimate supplies activity in the shells used for shifting. The shift estimate uses [signed sums of the red marks](gap-escape-signs.md) to compare the numbers of available choices in neighboring bins. The position $i$ stays fixed in the comparison, so membership in $E$ is preserved.

## 3. The contribution of exceptional positions

**Proposition 3 (PROVEN, pen and paper).** Under (1), for the family in §1 with the parameter choices of §2 and every fixed $M>0$,
$$
 \mathcal M_T[i\notin E]([-M,0])\longrightarrow0. \tag{7}
$$
Thus the $o(T)$ exceptional positions with $X_i>T$ carry all but $o(1)$ of the incidence mass in this interval.

**Proof.**
Start with an arbitrary subsequence. We first extract a further subsequence on which the integral against $\mathcal M_T[F]$ has a limit for every smooth compactly supported test in $J$.

Choose a nonnegative smooth function $b$ compactly supported in $J$, positive on an open interval. The $m_0$ functions $t^v b(t)$, $0\le v<m_0$, have an invertible moment matrix
$$
 B_{uv}=\int_J t^{u+v} b(t)\,dt\qquad(0\le u,v<m_0).
$$
Indeed its quadratic form integrates a polynomial square against $b$, strictly positively for a nonzero polynomial. The integrals of these finitely many functions against $\mathcal M_T[F]$ are bounded by (3). Take a further subsequence on which each converges. There is a polynomial $P$ of degree at most $m_0-1$ such that the limits are $\int_J t^v b(t)P(t)\,dt$, by invertibility of $B$. For an arbitrary smooth compactly supported test, subtract a linear combination of the same functions with matching moments up to order $m_0-1$. Applying (4) to the difference gives
$$
 \int_J\psi\,d\mathcal M_T[F]\longrightarrow\int_J\psi(t)P(t)\,dt
 \qquad(\psi\in C^\infty_c(J)).
$$

Since $0\le\mathcal M_T[F]\le\mathcal M_T$, (3) gives $0\le P\le C$ pointwise on $J$ by testing on nonnegative smooth functions supported in small intervals. The interval $J$ is unbounded to the left. A polynomial bounded there is constant, so write $P=\beta$ with $0\le\beta\le C$. The convergence extends to continuous compactly supported functions by uniform approximation within a fixed compact neighborhood and the local mass bound. It also gives convergence of the masses of any fixed bounded interval with closure in $J$, by approximating its indicator from above and below. This last observation applies to (3) as well.

For $0<t<c$, divisibility forces $X_i\ge h>T$. The whole measure there is the sum of the contributions from $F,H,S$. Thus (3)–(5) give
$$
 \mathcal M_T[H]\longrightarrow(C-\beta)\,dt\quad\text{on }(0,c).
$$
For each bounded open interval $B$ with closure in $(-\infty,0)$, use (6) to get
$$
 \begin{aligned}
 \limsup\mathcal M_T[i\notin E](B)
 &\le \limsup\big(\mathcal M_T(B)-\mathcal M_T[F](B)\big)
       -\liminf\mathcal M_T[H](B)\\
 &\le (C-\beta)|B|-(C-\beta)|B|=0.
 \end{aligned}
$$
To reach $[-M,0]$ take $B=(-M-1,-u)$ for $0<u<M$ and bound the remaining mass on $[-u,0]$ by the full mass, which tends to $Cu$. Let $u$ decrease to zero. We have proved (7) on a further subsequence of each subsequence, so (7) holds on the entire sequence.

## 4. Returning to the labels

Fix $K>0$. By (1) the outcomes in $E$ have probability $o(1)$. Set $s_i=1$ on $E$. On the other outcomes let $s_i$ denote the part of $X_i$ supported on primes with $x<1$, including their full powers. Just as in [the lower scale estimate, §1](gap-scale.md#1-selecting-the-factors),
$$
 \mathbb E[\mathbf1_{\{I\notin E\}}\log s_I]
 \le\sum_{\ell<e^A}\ \sum_{\substack{r\ge1\\\ell^r\le T}}
       (\log\ell)\left(\frac1{\ell^r}+\frac1T\right)
 \le A+O(1),
$$
where $\ell$ runs over primes.
The first powers in the main sum use partial summation in [the prime reciprocal estimate (8)](gap-escape-profile.md#4-arithmetic-transfer) with error exponent $B=2$. Higher powers cost $O(1)$, and the errors from $1/T$ cost at most $e^A L/T$. For fixed $R>0$, omitting $\log s_i>RA$ therefore costs at most $(1+o(1))/R$ in probability. The probability off $E$ that any mark occurs with exponent at least two is at most
$$
 \sum_{\substack{e^A\le\ell\\\ell^2\le T}}\frac{2}{\ell^2}=o(1).
$$

For either $\mathcal P$ or $\mathcal Q$ the number of primes dividing $n+I$ has mean $\lambda+o(1)$ and variance at most $\lambda+o(1)$. Each single hit has probability $1/p+O(1/T)$ and each distinct pair has probability $1/(pq)+O(1/T)$. Summing all the errors costs $O(T^{2/3}/T)$ since the primes are at most $T^{1/3}$. By Chebyshev, the probability that either set has no hit is at most $2/\lambda+o(1)$.

Now suppose $i$ survives these exclusions and $g_i\le KA$. The product $h=X_i/s_i$ is squarefree with red marks only, has at least one pair of distinguished primes, and satisfies
$$
 -(K+R)\le t(h)=-\frac{g_i+\log s_i}{A}\le0 .
$$
Each such position gives at least one incidence of the enlarged family at the end of §1. The incidences added by enlargement have mass $o(1)$, while (7) gives mass $o(1)$ off $E$ in the original family. It follows that
$$
 \limsup_{T\to\infty}\mathbb P(g_I\le K A)\le\frac1R+\frac2\lambda .
$$
The argument holds for arbitrary fixed $R$ and $\lambda\ge4$. Taking both arbitrarily large proves the asserted implication.

## Completion matrix

[Independent review](reviews/skeptic-gap-escape-2026-12-26.md)

| Claim | Location | Status |
|---|---|---|
| A1. Transfer and removal of restrictions | [Transfer, Theorem 1](gap-escape-transfer.md) | PROVEN, pen and paper |
| A2. Estimate for sums over subsets | [Subset sums, Proposition 1](gap-escape-profile.md) | PROVEN, pen and paper |
| A3. Cancellation for $F$ and propagation of activity | [Crowding, Proposition 1](gap-escape-crowding.md) | PROVEN, pen and paper |
| A4. Signed sums | [Signs, Theorem 1](gap-escape-signs.md) | PROVEN, pen and paper |
| A5. Exclusion of $S$ | [Sparse estimate, Theorem 1](gap-escape-sparse.md) | PROVEN, pen and paper |
| A6. Shifting the profile of $H$ | [Shifts, Proposition 1](gap-escape-shifts.md) | PROVEN, pen and paper |
| P1. Partition and parameter choices | §§1–2 | PROVEN, pen and paper |
| P2. Constant contribution of $F$ and exhaustion by $E$ | §3 | PROVEN, pen and paper |
| P3. Conclusion for positions | §4 | PROVEN, pen and paper |
| P4. Multiplicity of the sampled label | Corollary 2 | PROVEN, pen and paper |

The remaining question for the original uniform lower bound is how to handle gaps growing faster than every fixed multiple of $A$ under (1).

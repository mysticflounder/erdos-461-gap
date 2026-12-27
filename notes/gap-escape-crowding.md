# From sums over divisors to crowded prime ranges in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The unrestricted lower bound is **CONJECTURED**. This note gives two steps of the [argument for the logarithmic gap](gap-escape.md). Rows where many primes divide the smooth component allow us to average a signed test over subsets of those primes. When this estimate cannot be used directly, the same row must have many choices of a prime in each of certain narrow intervals.

## 1. Setup and statement

All logarithms are natural. Use
$$
 L=\log T,\quad W=\log L,\quad A=W^2,\quad U=L/A,\quad
 x(a)=\log(a)/A,\quad X_i=s_T(n+i),\quad E=\{i:X_i>T\}.
$$
Here $1\le i\le T$, $n\ge0$ is integral and $T\to\infty$ through integers. A mark is a prime $p$ with $1\le x(p)$ and $p<T$. It is actual if $p\mid X_i$. For a squarefree divisor $h$ of $X_i$ supported on marks, its prime factors are called red. Write $t(h)=x(h)-U$. Use the family in the [transfer estimate](gap-escape-transfer.md), retaining its distinguished primes and counting each incidence with weight $1/T$. We work under that estimate's hypotheses. We spell out the properties of the family needed here.

* On compact intervals of $t$ in $(-\infty,c)$, where $c>0$ is supplied by transfer, atypical red configurations below the reserved batches of primes have mass $o(1)$ whenever they have probability $o(1)$ in the independent prime model of the transfer estimate. We use this only for counts in whole shells and prefixes of shells.
* Each integer $h$ carries at most a bounded number of choices of the two distinguished primes. In the ranges used below, both are above the shells we change. All restrictions on the larger primes, including the restriction on the first distinguished prime, are independent of the red choices in these shells. For the red marks in a lower prefix $1\le x<e^j$ the only restriction within the transfer family is the shell count cap $\lceil W^2\rceil$, or restrictions automatic for at most $2j$ marks. The support of a test function below will itself restrict $t$.

Take $\tau,\delta\in(0,1/10)$. For density excess $\delta/2$ take the constants $\epsilon,c_0,m_0$ in [Proposition 1 for sums over subsets](gap-escape-profile.md). Reduce $\epsilon$ to at most $1/4$, and $c_0$ to at most one. Take
$$
 0<\eta<10^{-6}\min(\delta,\tau,\epsilon,c_0),
 \qquad \alpha=c_0/3.
$$
Use the mesh starting at an integer $j_0\to\infty$ with $j_0\le\lceil\sqrt W\rceil$, with successor
$\lceil(1+\eta/100)j\rceil$, stopping before exceeding $(1-\tau)W$.
At $j$ put $D=e^j$. Count distinct actual marks with $1\le x<D$.
Call the row weakly dense at $j$ if this count is at least $(1+\delta/2)j$ and strongly dense if it is at least $(1+\delta)j$. The onset is the first strongly dense mesh point if one exists.

Shell $r$, for integers $r\ge0$, means $e^r\le x<e^{r+1}$. Cut it from the left into bins of width $2^{-\lceil100r\rceil}$, allowing a shorter last bin. A red mark in this shell is active if its bin contains at least $e^{100r}$ distinct actual marks. In particular the total number of **inactive actual** marks in shell $r$ is at most
$$
 (1+e^{r+1}2^{\lceil100r\rceil})e^{100r}< e^{172r} \tag{1}
$$
for all large $r$.

Fix an integer $m$ large enough that $\alpha 2^m>400$. At each weakly dense mesh point test the complete shells
$$
 \mathcal S_j=\{r:(1+\eta)j\le r,\quad r+1\le(1+2\eta)j\}.
$$
These shells are below the reserved batches since $(1+2\eta)(1-\tau)<1-\tau/2$. Call a shell occupied if it contains a red mark. Test every red mark of a shell $r_m$ admitting $m$ earlier occupied shells $r_0,\ldots,r_{m-1}$, all in $\mathcal S_j$, with $r_{\ell+1}-r_\ell\ge3$ for $0\le\ell<m$. A test fails if the tested mark is inactive. Let $F$ consist of the incidences on $E$ with at least one failed test. No typicality requirement enters this definition.

**Proposition 1 (PROVEN, pen and paper).** For every real $\psi\in C^\infty_c((-\infty,c))$ with $\int t^k\psi(t)\,dt=0$ for integers $0\le k<m_0$,
$$
 \frac1T\sum_{(i,h,\ldots)\in F}\psi(t(h))=o(1). \tag{2}
$$
On any compact interval in $(-\infty,c)$, apart from incidences of mass $o(1)$, every incidence on $E$ outside $F$ with onset $j_*$ has all red marks active in the shells
$$
 (1+3\eta)j_*\le r\le (1-\tau)W. \tag{3}
$$

### Typical counts

The following bounds suffice, simultaneously at all mesh points outside a set of mass $o(1)$ on a given compact interval.

1. There are between $(1-\epsilon)j$ and $2j$ red marks below $D$ and at most $j^2$ in $\mathcal S_j$.
2. The complete shells in $[(1+\eta)j,(1+5\eta/4)j]$ contain at least $m$ occupied shells at successive index gaps at least three. The complete shells in $[(1+3\eta/2)j,(1+7\eta/4)j]$ contain an occupied shell. Here the intervals are in the variable $\log x$.

Indeed the harmonic sum of primes over each whole shell is $1+O(1/(Ae^r))$ by [the elementary prime sums](gap-scale.md#1-selecting-the-factors). With independent prime inclusions of probability $1/p$ or $1/(p+1)$ the mean below $D$ is $j+O(1)$ and the variance is at most the mean. The mean in $\mathcal S_j$ is $O(j)$. Chebyshev's inequality and Markov's inequality give failure probability $O_\epsilon(1/j)$ in item 1. In item 2 take every third complete shell in each specified interval. Their occupancies are independent with probabilities bounded below by a positive constant since $\prod(1-u_i)\le\exp(-\sum u_i)$ for $0\le u_i\le1$. Another application of Chebyshev gives failure probability $O_{\eta,m}(1/j)$. Summation costs $O_{\eta,m,\epsilon}(1/j_0)$ by geometric growth. The transfer estimate gives the assertion for incidences. The same calculation holds for Poisson counts with these intensities.

## 2. Finding a prime with few choices

Assign each incidence in $F$ to its **largest** failing mesh point $j$. At this point alone impose the count bounds in item 1. The total change in (2) is $o(1)$ since the summands are bounded. At the assigned point choose the first failing chain $r_0,\ldots,r_m$ in lexicographic order, with an inactive red mark in the last shell. Work on a fixed row with this chain. Write $N_l$ for the number of actual marks in shell $r_l$ and $u_l$ for the number of red ones. For $0\le l\le m$ put
$$
 B_l=\prod_{k<l}(1+N_k-u_k).
$$
Call $l<m$ deficient if $N_l\le D^\alpha B_l$. For $l=m$ test the same inequality with $N_l$ replaced by the number of inactive actual marks in that shell.

There is a deficient index. Otherwise $N_0>D^\alpha$ and $1+N_k-u_k\ge N_k/2$ at every $k<m$ once $j$ is large, since $u_k\le j^2$. Induction would give
$$
 N_l>2^{1-2^l}D^{\alpha 2^l} \quad(l<m)
$$
and the same lower bound for the inactive count at $l=m$. This contradicts (1) since $r_m\le(1+2\eta)j$. Use the first deficient $l$, and select the smallest red prime $z$ from its shell, restricting the choice to inactive ones if $l=m$.

Write $h=b z R$, where $R$ is the entire red product below $D$. For a fixed row, $b$, distinguished primes, chain and $l$, there are at most $D^\alpha B_l$ possible $z$. Indeed $u_k$ for $k<l$ is read from $b$, so $B_l$ is fixed. Form $B_l$ possible integers $a$ by taking, from each shell $r_k$ for $k<l$, either nothing or one actual prime outside $b$. They are distinct by factorization, coprime to $b$ and made of primes with $x\ge D$. They satisfy
$$
 x(a)\le\frac{e^{r_l-2}}{1-e^{-3}}<\tfrac12 e^{r_l}.
$$
In particular $a=1$ is allowed. These integers will let us count a row with many possible $z$ by using several different progressions through it.

## 3. Cancellation on the progressions

At fixed $j,i,b,z$ and with the other choices above fixed, take $s$ in $[(1-\epsilon)j,2j]$ integral. The admissible products $R$ of exactly $s$ marks are either absent or include all subsets of this size from the actual marks with $1\le x<D$, with the support condition enforced by $\psi$. To see this, the test at $j$ and every larger mesh point uses only the row and red marks above $D$. Tests at smaller mesh points play no role. The count $u_k$, the choice of $l,z$ and the restrictions on the distinguished primes and the batches do not change. The shell cap is automatic below $D$ because $2j\le W^2$. There is no restriction on which of the actual lower marks are omitted. This is the reason for assigning failures in decreasing order.

Put $P_j(i)$ equal to zero unless the row is weakly dense at $j$. On the other rows use
$$
 P_j(i)=\sum_{(1-\epsilon)j\le s\le 2j}
 \sup_{v\in\mathbb R}
 \left|\sum_{\substack{R\text{ as above}\\\omega(R)=s}}
                 \psi(x(R)-v)\right|,
$$
where the inner sum uses **all** subsets and $\omega(R)$ counts distinct prime factors. The contribution from the completions of a fixed choice of $z$ before dividing by $T$ is bounded in absolute value by $P_j(i)$, taking $v=U-x(bz)$. For a fixed chain, $l,b$ and choice of distinguished primes, the bound after summation over $z$ is therefore
$$
 D^\alpha B_l P_j(i)=D^\alpha\sum_a P_j(i). \tag{4}
$$
This is a bound after cancellation, so we may now drop restrictions when summing its nonnegative right side.

A contributing $b$ has only primes with $x\ge D$ and satisfies, writing $C$ for a bound on $|t|$ on the support of $\psi$,
$$
 e^{r_l}-C\le U-x(b)\le D^{1+2\eta}+2jD+C\le 2D^{1+2\eta}.
$$
For each resulting $b,a$ one has
$$
 U-x(ba)\ge \tfrac12 D^{1+\eta}-C .
$$
The row belongs to the progression $ba\mid n+i$, on which $n+i$ has step $ba$ coprime to all primes being tested in $P_j$. This progression has length $N$ between $T/(2ba)$ and $2T/(ba)$, and $\log N\ge A D^{1+\eta/2}$ for all sufficiently large $T$.
Apply the [fixed cardinality form of the profile estimate](gap-escape-profile.md) with $\xi=\eta/2$ and the reflected test $\psi(-t)$. It gives
$$
 \frac1T\sum_{ba\mid n+i,\ 1\le i\le T}P_j(i)
 \ll_{\psi,\delta,\eta} \frac{jD^{-c_0}}{ba}. \tag{5}
$$

We claim $\sum_b 1/b\ll D^{2\eta}$ and $\sum_a 1/a\ll D^{2\eta}$, enlarging the sets to all choices allowed by the size and prime restrictions. For $a$ the Euler product for marks in $[D,D^{1+2\eta}]$ gives the estimate by the prime sums in §1. For $b$ use $b\ge T^{1/2}$, since $2AD^{1+2\eta}=o(L)$ uniformly on the mesh. The size range occupies $O(AD^{1+2\eta})$ dyadic intervals. In each, the reciprocal sum for numbers with all prime factors at least $\exp(AD)$ is $O(1/(AD))$ by the [upper sieve in Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), applicable since $AD=o(L)$. This proves the claim.

The distinguished primes are both in $b$ and above a fixed positive power of $T$, so their choices for fixed $b$ cost only a constant. There are $O_m(j^{m+1})$ chains and index choices. Summing (4) by (5) therefore costs
$$
 O_{\psi,\delta,\eta,m}\left(j^{m+2}D^{\alpha+4\eta-c_0}\right)
$$
at this mesh point, with dependence also on the fixed transfer parameters. Since $\alpha+4\eta<c_0$, even summing over all integers $j\ge j_0$ gives $o(1)$. This proves (2).

## 4. Propagating activity

Impose item 2 of §1, and consider an incidence on $E$ outside $F$ with strong onset $j_*$. For every weakly dense mesh point $j$, all red marks in complete shells with
$$
 (1+3\eta/2)j\le r,\qquad r+1\le(1+2\eta)j
$$
are active. Indeed the $m$ earlier shells exist by item 2, with separation at least three from the tested shell for large $j$. In particular at least one of these shells has an active mark. Consequently by the time the mesh reaches a point $j'\ge(1+2\eta)j$, the cumulative actual count is at least $e^{100j}$.

Every mesh point from onset onwards is weakly dense. If there were a first failure at $j'$, then for $j'<(1+2\eta)j_*$ monotonicity gives count at least $(1+\delta)j_*>(1+\delta/2)j'$. Otherwise take the last mesh point $j\le j'/(1+2\eta)$. It is weakly dense and $j'\le(1+3\eta)j$ by the mesh spacing for large $j_0$. The preceding exponential lower bound contradicts failure here as well. Finally the intervals of shell indices just displayed overlap for successive mesh points, since $j_{\mathrm{next}}\le(1+\eta/50)j$ eventually. The last mesh point is at least $(1-\tau)W/(1+\eta/50)$, so their union contains (3). This proves the second assertion. $\square$

## 5. Completion matrix

[Independent review](reviews/skeptic-gap-escape-crowding-2026-12-26.md)

| Obligation | Argument | Status |
| --- | --- | --- |
| Exceptional mass for red counts | §1, transfer estimate | PROVEN, pen and paper |
| Deficient choice with a bounded reverse count | §2, (1) | PROVEN, pen and paper |
| Cancellation at the largest failure | §3, fixed cardinality profile and sieve | PROVEN, pen and paper |
| Propagation from onset | §4, weak and strong density thresholds | PROVEN, pen and paper |
| Lean formalization | Outstanding | Open |

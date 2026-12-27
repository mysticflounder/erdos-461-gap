# Grouping labels while preserving exact divisor probabilities in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. This note studies how much one can deduce using the probabilities that individual integers divide the label. We allow arbitrary real weights, impose exact probabilities and do not assign the labels to positions in an interval.

Let $M\ge3$ be an integer. Put $D_M=\operatorname{lcm}(1,\ldots,M)$, write $\log^+ t=\max(0,\log t)$ for $t>0$, and define
$$
  \Psi_M(v)=\min\left(1,\frac vM(1+\log^+(M/v))\right),
       \qquad a=\frac{2\log\log M}{\log M}.
$$
We call the expected value of $\Psi_M$ the score. Write $v_p(m)$ for the exponent of a prime $p$ in $m$, and $P^-(m)$ for the least prime factor of $m>1$, with $P^-(1)=+\infty$. All logarithms are natural.

**Theorem 1 (PROVEN, pen and paper).** For each sufficiently large $M$ one can choose a probability law $\nu_M$ supported on at most $M$ positive divisors of $D_M$, with
$$
 \nu_M\{v:d\mid v\}=\frac1d\quad(1\le d\le M),\qquad
 \int\Psi_M\,d\nu_M=o(a).
 \tag{1}
$$
In particular for every fixed $R>1$ its mass above $M/R$ is $o(a)$, since $\Psi_M(v)\ge 1/R$ there. To require prime factors strictly below $M$, remove the factor $M$ from all labels containing it when $M$ is prime. The tests for $d<M$ are unchanged, and the score cannot increase since $\Psi_M$ is nondecreasing.

## 1. Relation to actual intervals

**Proposition 2 (PROVEN, pen and paper).** For $n\ge0$ an integer, take $I$ uniform on $\{1,\ldots,M\}$ and write $L_i=s_M(n+i)$. Then
$$
                   \mathbb E\Psi_M(L_I)\ll f(n,M)/M .
$$

**Proof.** Any label $y>M$ occurs at most once, since $y$ divides the difference of positions sharing that label. For $y\le M$, the multiples of $y$ in the interval, divided by $y$, form an interval of length $U\le1+M/y$. To have label $y$ the quotient must avoid all primes below $M$. The [upper sieve](rough-divisors.md#an-upper-sieve) gives a bound $O(U/(1+\log U))$ for the number of these quotients. Indeed use $Q=U^{1/8}$ in that mean square argument, so $Q^4/U\le1$, and count all positions for bounded $U$. This bounds the multiplicity by $O((M/y)/(1+\log(M/y)))$. Each label thus contributes $O(1/M)$ to the expectation. $\square$

For every $d<M$, the actual probability that $d\mid L_I$ differs from $1/d$ by at most $1/M$, by counting multiples of $d$ in the interval. Theorem 1 concerns laws with zero error, including a test at $d=M$. A lower bound of order $(\log\log M)/\log M$ for the score of actual intervals would improve the [reported bound](https://www.erdosproblems.com/461#additional-notes) $f(n,M)\gg M/\log M$. Theorem 1 rules out proving this order of score from the separate probability tests and the support bound alone for real weights. The theorem leaves open whether exact tests allow a score of order $1/\log M$ or smaller.

The [divisor marginal construction](divisor-marginals.md) gives exact probabilities and vanishing tails at every fixed positive fraction of $M$. The [floor constraints](floor-constraints.md) and [weighted windows](weighted-windows.md) allow specified errors in some probabilities. Their score uses $\min(1,v/M)$ without the logarithmic factor. Here we begin with a law having exact probabilities and group many labels of comparable size at one common multiple. We correct the smaller masses by Möbius inversion. The main issue is to keep every corrected mass nonnegative.

## 2. A starting law

**Proof of Theorem 1 (PROVEN, pen and paper).** Let $\ell=\log M$ and let $C=C(a)\in[1-a,1-a/2]$ be the constant of [Lemma 2 on power sums](divisor-marginals.md#power-sum-estimates). Write
$$
 H(x)=\frac{1-Cx^{-a}}a,\quad
 B(x)=\sum_{j\le x}\frac{\mu(j)}{j}H(x/j)\qquad(x\ge 1).
$$
Here $\mu$ is the Möbius function. We use [(3) in the proof of Lemma 3 on floor constraints](floor-constraints.md#1-a-law-with-one-sided-divisor-errors) with parameter $A=2$. For $1\le x\le M$ it gives
$$
 0<B(x)\le 2,\qquad
 B(x)\ge
 \begin{cases}
 c_0 & 1\le x\le e^{\sqrt\ell},\\
 \tfrac12\ell^{-10} & e^{\sqrt\ell}\le x\le M .
 \end{cases} \tag{2}
$$
The bounds on $B$ there are independent of that note's later modification of $H$. On $[1,R]$ for any fixed $R$ the only possible discontinuities are at integers, and between consecutive integers the derivative with respect to $\log x$ has absolute value at most $\sum_{j\le R}1/j$.

Give mass $C M^{-a}$ to the law of a random divisor of $D_M$ with independent prime exponents of upper tails $p^{-j(1-a)}$ for $1\le j\le v_p(D_M)$. Also put mass
$$
   w_m=\frac a m B(M/m)
$$
at every $m\le M$. The first component contributes $C (m/M)^a/m$ to the mass of multiples of $m$. The second contributes $aH(M/m)/m$ by Möbius inversion. Thus their sum is the probability law with the required tests, and $C M^{-a}=C\ell^{-2}=o(a)$.

This starting law has score of order $a$. For the lower bound retain only $M/2<m\le M$, where $B(M/m)\ge c_0$ and $\Psi_M(m)\ge1/2$. For the upper bound use $B\le2$ and $\sum_{m\le M}(1+\log(M/m))\le 2M$, by comparison with the integral over $(0,M]$.

For every fixed integer $R\ge 2$, we will change the second component so that, as $M\to\infty$, its mass above $M/R$ is $o_R(a)$ and the remaining masses at $m\le M/R$ are at most $3a/m$. The constant 3 is absolute. For the little-oh statement, once the bound in §4 is proved, choose $h$ and then $\epsilon$ so the mass is at most $a/j$ for every $M$ beyond a threshold $M_j$, taking successively larger thresholds and using these choices on $M_j\le M<M_{j+1}$. We first give a divisor estimate.

## 3. Avoiding a divisor near a specified size

**Lemma 3 (PROVEN, pen and paper).** In this section only, let $R$ denote a uniform random integer in $(N,2N]$. For $P>1$ and $0<\eta<1/10$, let $\mathcal E(P,\eta)$ be the event that $R$ has a divisor in $[P^{1-\eta},P^{1+\eta}]$. Then
$$
 \lim_{\eta\downarrow0}\limsup_{P\to\infty}\limsup_{N\to\infty}
     \mathbb P(\mathcal E(P,\eta))=0 . \tag{3}
$$
Here $P>1$ and $N\ge1$ can be real. All uses of this estimate below have the displayed order of limits.

**Proof.** Put $J=\log(1/\eta)$ and $Z=P^\eta$. For each fixed $P,\eta$, the joint law of the prime exponents at primes at most $P^2$ tends to that of independent geometric exponents with upper tails $p^{-j}$. This follows by counting residue classes for each fixed exponent vector and exhausting the resulting probability law. In that geometric model the expected logarithm of the part at primes at most $Z$ is $\sum_{p\le Z}(\log p)/(p-1)=\log Z+O(1)$. By Markov's inequality the probability that this part exceeds $P^{J\eta}$ is $O(1/J)$ in the iterated limit. Write $N_*(r)$ for the number of prime factors of $r$ in $(Z,P^2]$ counted with multiplicities. For $t$ fixed in a neighborhood of $1$, the expectation of $t^{N_*(R)}$ in this model is
$$
 \prod_{Z<p\le P^2}\frac{1-p^{-1}}{1-t/p}
     =\exp((t-1)J+O_t(1)),
$$
by taking logarithms of the factors and using $\sum_p p^{-2}<\infty$. For the prime sums we use [(3) and (4) of Lemma 2 on gap dispersion](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). Taking $t>1$ sufficiently close to $1$ for the upper tail and $t<1$ for the lower tail bounds the probabilities of $N_*(R)>9J/8$ and $N_*(R)\le7J/8$ by $O(e^{-cJ})$ in the limiting model.

Except on the first exceptional event, a divisor as in (3) leaves, after removing its factors at primes at most $Z$, a divisor $u$ of $R$ in the set
$$
 \mathcal U=\{u:P^{1-(J+1)\eta}\le u\le P^{1+\eta},\ P^-(u)>Z\}.
$$
For $t=1$ or $1/2$ and sufficiently small $\eta$ we have
$$
 \sum_{u\in\mathcal U}\frac{t^{\Omega(u)}}u
   \ll J\eta e^{tJ}, \tag{4}
$$
for $P$ sufficiently large in terms of $\eta$. Here $\Omega$ counts all prime factors with multiplicities. Multiply by $\log u\ge(\log P)/2$, expand $\log u=\sum_{p^j\mid u}\log p$ over $j\ge1$ and write $u=vp^j$. For each $v$, the inner sum of $(\log p)/p^j$ is at most $(J+2)\eta\log P+O(1)$ by the prime sum estimate, including prime powers of exponent at least two by absolute convergence. The remaining sum of $t^{\Omega(v)}/v$ is at most $\prod_{Z<p\le P^2}(1-t/p)^{-1}\ll e^{tJ}$. This proves (4).

The chance of any $u\in\mathcal U$ with $\Omega(u)\le J/4$ dividing $R$ is at most $O(2^{J/4}J\eta e^{J/2})$ in the limit by (4). For a fixed remaining $u$, on $u\mid R$ and $N_*(R)\le9J/8$ we have $N_*(R/u)\le7J/8$. The conditional limiting prime exponent law for $R/u$ is the same as the original one. Summing the resulting probability bounds $O(e^{-cJ}/u)$ over $u$ costs $O(Je^{-cJ})$ by (4) with $t=1$. Together these errors give an upper bound $O(1/\log(1/\eta))$ for the two inner limit superiors in (3), proving the lemma. $\square$

## 4. Fixed bands of primes

**Continuation of the proof of Theorem 1.** Fix integers $R\ge 2$, $h\ge1$ and $0<\epsilon<1/10$. We will leave total mass at most
$$
 O_R(2^{-h}a)+O_{R,h}(\epsilon a)
$$
above $M/R$ in the changed second component.

Take $\gamma>0$ with $h\gamma<\epsilon^2$. Use bins $[P,e^\gamma P)$ of primes with endpoints successive powers of $e^\gamma$. For sufficiently large $P$, the reciprocal sum $w(P)$ of the primes in this bin satisfies
$$
 c_\gamma/\log P\le w(P)\le C_\gamma/\log P
$$
by the prime number theorem [1, Section 13.7], since for fixed $\gamma>0$ the count of primes in the bin is asymptotic to $(e^\gamma-1)P/\log P$. Choose $\eta$ sufficiently small and a lower bound on $P$ sufficiently large that the innermost limit superior in (3) is at most $\epsilon$ for all bins used.

For $1\le j\le h$ choose in order bands $[B_j,C_j)$ made of consecutive full bins. Put
$$
 H_j=\sum_{B_j\le p<C_j}1/p,\qquad H_j^+=(1+\epsilon)H_j .
$$
Here and in the sum defining $w(P)$ the index $p$ runs over primes. Require
$$
 \log B_j\ge (10/\eta)
 \left(1+\log R+h\gamma+\sum_{i<j}\log C_i\right),
 \qquad H_j\ge D\prod_{i<j}\log C_i . \tag{5}
$$
The parameter $D$ may depend on $R,h,\epsilon,\eta,\gamma$, but will be fixed independently of the band endpoints. Each lower endpoint can be made as large as needed after choosing earlier bands. Each $H_j$ can then be made as large as needed by taking $C_j$ sufficiently large. All bands are fixed before taking $M\to\infty$.

In the $j$th band choose an ordered pair of distinct primes $p_j,p'_j$ in the same bin with lower endpoint $P_j$. Also choose an integer $r\ge1$. Let
$$
 v=r\prod_j p_jp'_j.
$$
We call the choices a block, and its $2^h$ members are the products $d=r\prod_j q_j$ with $q_j\in\{p_j,p'_j\}$. We use these conditions on a block.

1. Each member $d$ lies in $(M/R,M]$.
2. In each bin $r$ has at most one prime factor with multiplicity. In each chosen bin it has none. The total number of prime factors in band $j$ for $r$ is at most $H_j^+-1$.
3. For every chosen bin $r$ has no divisor in $[P_j^{1-\eta},P_j^{1+\eta}]$.

All bins in condition 2 are those in our $h$ bands. Every admissible $v$ divides $D_M$, since $r\le M$ and the selected primes are distinct primes below $M$ not dividing $r$. Also $v>M$ by (5) and condition 1. Give each admissible block the weight
$$
 \omega=\frac{a\lambda}{r}
 \prod_{j=1}^h\frac1{2H_j^+ w(P_j)p_jp'_j},\qquad
 \lambda=\min_{d\text{ a member}} B(M/d) . \tag{6}
$$
These are nonnegative. We add weight $\omega$ at $v$ for each ordered choice. To preserve all divisor counts simultaneously, subtract from $w_m$ at every $m\le M$ with $m\mid v$ the signed quantity
$$
   \omega\,F_m(v),\qquad
   F_m(v)=\sum_{\substack{k\mid v/m\\ k\le M/m}}\mu(k).
   \tag{7}
$$
For $d\le M$ dividing $v$, the sum of $F_m(v)$ over $d\mid m$, $m\mid v$, $m\le M$ is $1$. Group by $b=mk$ to get the inner sum $\sum_{k\mid b/d}\mu(k)$, leaving only $b=d$. If $d\nmid v$ there are no terms. Thus the adjustment preserves all the required probabilities, including total mass. It remains to bound the subtractions.

## 5. The large labels

A divisor $m$ of $v$ has the form $e$ times some of the selected primes, with $e\mid r$. Write $z_j=0,1,2$ for the number of primes of the $j$th selected pair used in $m$. Call a band empty, single or double respectively in that divisor. If all bands are single then the corresponding member has size $m(r/e)$. If $m>M/R$, this only allows $r/e<R$, and more than one value of $r/e$ can occur. We will use Möbius cancellation in this case.

If any band is not single, let $j$ be the last such band and put $u=r/e$. Choose any member $d$ agreeing at the single bands. We have
$$
 \log(d/m)=\log u+\sum_{z_i=0}\log P_i
     -\sum_{z_i=2}\log P_i+O(h\gamma)
$$
with absolute error at most $h\gamma$. If the last such band is empty, then $m\le M/R$ by (5). If it is double and $m\le M$, then $d>M/R$ forces $\log u>(1-\eta)\log P_j$ by (5). Condition 3 then gives $\log u>(1+\eta)\log P_j$, whence $m\le M/R$ by (5). Thus every divisor $m$ of $v$ in $(M/R,M]$ has every band single. Every multiple $mk\mid v$ with $mk\le M$ must then have those same single choices. Conversely all $k\mid r/e$ work since $m(r/e)$ is a member. Hence
$$
   F_m(v)=\mathbf1_{r=e}
   \qquad(M/R<m\le M,\ m\mid v).
$$
The total subtraction at a large label $d$ is precisely $u_d$, the sum of the weights (6) of all blocks having $d$ as a member.

For a fixed member $d$ the choice of one prime factor $q_j$ in each band determines $r=d/\prod q_j$. There are at most $H_j^+$ choices per band if any representation exists. At each chosen prime, summing over all partners and both orders costs at most one for the normalized harmonic partner sum. Since $\lambda\le B(M/d)$, this proves $u_d\le w_d$. Summing over members also shows that the total mass added at the integers $v$ is $2^{-h}\sum_{M/R<d\le M}u_d\ll_R 2^{-h}a$.

## 6. The subtractions at smaller labels

We prove that for large $M$ each $m\le M/R$ has total signed subtraction of absolute value at most $w_m/2$. Write $x=M/m$. We first obtain a bound as small as desired times $a/m$ by choosing the fixed parameters. A refinement for $\log x>\sqrt\ell$ will use the fact that all the bands are fixed.

Fix the pattern $z$ of $m$ in a block and the choices of which of the ordered primes are used by $m$. In the sum (7), fix also the choices of selected primes used by $mk$. Let their counts be $t_j\ge z_j$. Write $Q_z,Q_t$ for the corresponding products of selected primes, including the empty product 1. Put
$$
 e=m/Q_z,\qquad r=e u,\qquad Q=\prod_j p_j.
$$
The contribution to $F_m(v)$ for the chosen extension, up to a fixed sign, is
$$
  \sum_{\substack{k_0\mid u\\ e k_0 Q_t\le M}}\mu(k_0).
  \tag{8}
$$
This follows by writing $k=k_0 Q_t/Q_z$ and using coprimality with $r$. The condition $M/R<rQ\le M$ always restricts $u$ to
$$
    U/R<u\le U,\qquad U=M/(eQ). \tag{9}
$$

### The factors in the sum over selected primes

Here are bounds we will use when summing (6) over blocks at fixed $m$. Any pattern that occurs has the following properties.

* At a double band of $m$, the selected pair is determined by $m$ up to order, since this is the only bin with two prime factors in that band in $v$.
* At a single band of $m$, there are at most $H_j^++1$ possible selected primes from $m$. The sum over the other prime of its reciprocal divided by $w(P_j)$ is at most one.
* At an empty band of $m$, the sum over ordered pairs of $1/(2H_j^+ w(P_j)p_jp'_j)$ is at most $H_j/(2H_j^+)$.

After writing $1/r=1/(e u)$, the denominators of the primes of $Q_z$ combine with $1/e$ to give $1/m$. Thus the cost, apart from $a/m$, the summation with weight $1/u$ in (9) and constants depending only on $R,h,\gamma$, is at most
$$
    \prod_{z_i=2}\frac{\log P_i}{H_i}. \tag{10}
$$
Here we have used $\lambda\le 2$. The sum of $1/u$ in (9) alone is $O_R(1)$. All patterns and choices of orientation or extension have cardinality bounded in terms of $h$ when the primes themselves are summed as just explained.

### The case $u=1$

Since $m\le M/R$, the pattern $z$ cannot be entirely single when $u=1$. By the calculation of Section 5 its last nonsingle band $j$ must be empty. The absolute value of (7) without its weight is at most $4^h$ in this case. The condition $M/R<eQ\le M$ restricts $p_j$, after fixing the choices at other bands, to an interval of endpoint ratio $R$. The sum of reciprocal integers in such an interval is $O_R(1)$. Summing over its partner as above therefore improves the empty-band bound by giving $O_R(1/H_j)$ in place of $O(1)$. Every double band of $m$ has index below $j$. By (5) the bound (10) times $1/H_j$ is at most $1/D$. This part of the subtraction has absolute value at most $O_{R,h,\gamma}(a/(Dm))$.

### The case $u>1$

If $t$ is entirely single or its last nonsingle band is empty then $r Q_t\le M$ by condition 1 or (5). Thus every $k_0\mid u$ enters (8), giving zero.

Suppose instead the last nonsingle band of $t$ is double and has index $j$. In terms of $b=u/k_0$ the inequality in (8) is $b\ge rQ_t/M$. By condition 1 and (5),
$$
 P_j^{1-\eta/2}<rQ_t/M<P_j^{1+\eta/2}.
$$
Since $b\mid r$, condition 3 shows that the cutoff in (8) is precisely $b>P_j$. If $u<P_j^{1-\eta}$ the sum vanishes. Otherwise $u>P_j^{1+\eta}$. In this last case the sum also vanishes whenever a prime $p\le P_j^\eta$ divides $u$. Indeed pair the squarefree divisors $k_0$ not containing $p$ with $p k_0$. The two complementary divisors differ by a factor $p$, so condition 3 prevents them from lying on opposite sides of $P_j$. The Möbius values cancel.

For the remaining $u$, replace (8) by its negative complementary sum, since $u>1$. Its absolute value is bounded by the number of factorizations
$$
       u=bk_0,\qquad b<P_j^{1-\eta},\quad k_0>P_j^{2\eta},
       \qquad P^-(u)>P_j^\eta ,
$$
allowing $b=1$. We claim that this bound has sum $O_{R,\eta}(1/\log P_j)$ with weight $1/u$ on (9). For fixed $b$ the $k_0$ lie in an interval of endpoint ratio $R$. For a nonempty sum its upper endpoint $V=U/b$ exceeds $P_j^{2\eta}$. The elementary upper sieve on $[1,V]$ with $Q_{\mathrm{sieve}}=\lfloor P_j^{\eta/4}\rfloor$ bounds the number avoiding all primes up to $P_j^\eta$ by $O_\eta(V/\log P_j)$. This is the same mean square calculation cited in Section 1, since $Q_{\mathrm{sieve}}^4/V\le 1$. Each such reciprocal in the interval is at most $R/V$. Finally the sum of $1/b$ over permissible $b$ is at most
$$
       \prod_{P_j^\eta<p\le P_j}(1-1/p)^{-1}\ll_\eta 1
$$
by the harmonic sum of primes. This proves the claim.

All indices with $z_i=2$ satisfy $i\le j$. If $z_j=2$, the factor $1/\log P_j$ just obtained cancels the numerator at $j$ in (10), and (5) leaves at most $1/D$. If $z_j<2$, use $1/\log P_j\le 1/\log B_j$ and impose also
$$
          \log B_j\ge D\prod_{i<j}\log C_i            \tag{11}
$$
when choosing each band. This again leaves at most $1/D$, uniformly over the selection at $j$. We have obtained a total bound $O_{R,h,\gamma,\eta}(a/(Dm))$ for all cases. Taking $D$ large gives the desired $w_m/2$ bound in the range $x\le \exp(\sqrt\ell)$ by (2).

### Refinement for $\log x>\sqrt\ell$

All selected primes lie in fixed finite bands. For any fixed pattern and primes, $U=x Q_z/Q$ is between two fixed positive multiples of $x$. Thus $u>1$ for large $M$. Only the last-double case in (8) need be treated. In the complementary sum keep the sign and use the exact cutoff $b<P_j$. The possibilities for $b$ are bounded by a constant depending on the fixed bands. With $u=bk_0$, (9) now puts $k_0$ in an interval bounded above and below by positive fixed multiples of $x$.

For clarity, the following are the only other restrictions or weights in this summation.

* Condition 1 restricts $k_0$ to an interval by intersecting finitely many intervals. The factor $\lambda$ as a function of $k_0$ is bounded and has uniformly bounded total variation there. Indeed, each constituent $B(M/(e b k_0\prod q_i))$ traverses only $[1,R]$ in monotone order of its argument. Use the derivative bound in Section 2, at most $R$ jumps of size at most $2$, and the fact that the variation of a finite minimum is at most the sum of the variations.
* The conditions on $r=e b k_0$ in 2 and 3 are finite Boolean combinations of divisibility by fixed integers. For example, a repeated prime in a bin can be detected by checking its square, a pair in the same bin by its product, and the divisor exclusion in 3 uses all integers in a fixed finite interval. Thus at fixed $e,b$ they are combinations of tests $g\mid k_0$ with $g$ from a fixed finite set. Expanding the Boolean combinations gives linear combinations of single such tests, with bounded coefficients depending on the bands. There is no need to impose a roughness condition on $u$ for the signed complementary sum.

For fixed $g$ and any fixed $A>0$ one has
$$
    \sum_{\substack{k\le y\\g\mid k}}\mu(k)\ll_{g,A} y(\log(2y))^{-A}.
$$
If $g$ is not squarefree the sum vanishes. Otherwise remove $g$ and restrict the other factor to be coprime to $g$. The restricted Möbius function is the Dirichlet convolution of $\mu$ with the indicator of positive integers supported on the primes of $g$. Apply the [Mertens estimate used in the proof of (3) on floor constraints](floor-constraints.md#1-a-law-with-one-sided-divisor-errors), $\sum_{k\le z}\mu(k)\ll z\exp(-c\sqrt{\log z})$ from [2, Theorem 1.1, (10)], to terms with this supported factor at most $\sqrt{y/g}$. For the remaining terms use the trivial bound and $\sum_{b:\ p\mid b\Rightarrow p\mid g} b^{-1/2}<\infty$. This proves the assertion.

Partial summation, using the variation bound and the weight $1/k_0$, gives a bound $O((\log x)^{-24})$ for each resulting sum with $A=24$. The denominators outside this sum supply a factor $a/m$ times a bounded constant, since the choices of primes and $b$ are fixed. Summing over those finite choices gives $O((a/m)\ell^{-12})$ with a constant allowed to depend on the bands. This is at most $w_m/2$ eventually by (2), completing the proof of nonnegativity. In particular the adjusted mass from the second component at $m\le M/R$ is at most $3a/m$.

## 7. How much mass is left on the original large labels?

Use weights $1/d$ for $M/R<d\le M$. We will show
$$
     \sum_{M/R<d\le M}(w_d-u_d)\ll_{R,h}\epsilon a .
$$
For any fixed finite set of primes, under these weights after normalization their joint exponent law tends to the independent geometric model used in Section 3. This follows by partial summation in residue classes or by counting multiples for each exponent condition. Likewise the unnormalized reciprocal weight lost to the event in (3) on any interval $(N,RN]$ has limit superior $O_R(\epsilon)$ for the chosen bins, by covering by finitely many dyadic intervals and bounding each reciprocal by the reciprocal lower endpoint.

Except for a set of reciprocal weight $O_{R,h}(\epsilon)$, $d$ meets all three requirements below.

* The logarithm of $M/d$ lies at distance greater than $2\epsilon$ from $\log j$ for all integers $1\le j\le R$.
* The number of distinct prime factors of $d$ in each band is between $(1-\epsilon)H_j$ and $(1+\epsilon)H_j$.
* No bin contains two prime factors of $d$, counted with multiplicities.

The first claim follows by harmonic summation on the excluded intervals. For the second, the limiting count in each band has expectation $H_j$ and variance at most $H_j$. We may take $D\ge\epsilon^{-3}$. For the third, the limiting probability of two factors in one bin is at most $w(P)^2$ by summing over pairs including repetitions. The sum of these bounds over all bins above $B_1$ tends to zero as $B_1$ increases, by their geometric endpoints and the estimate on $w(P)$.

For a remaining $d$, take all choices of one of its prime factors $q_j$ per band. Then $r=d/\prod_j q_j$ meets condition 2. Every permitted choice of partners meets condition 1 and by (2), the derivative bound in Section 2 and $h\gamma<\epsilon^2$ gives
$$
      \lambda\ge B(M/d)- O_R(\epsilon^2).
$$
In each chosen bin excluding the already chosen prime itself from the partner sum costs at most an $\epsilon$ fraction since $1/(p w(P))\to0$ as the lower endpoint increases. Thus, before enforcing condition 3, the count of the representations of $d$ as a member using (6) is at least
$$
 \frac{a}{d}\left(\frac{(1-\epsilon)^2}{1+\epsilon}\right)^h
             \big(B(M/d)-O_R(\epsilon^2)\big).
$$

To bound the loss from condition 3, first sum over all choices of $q_j$, with weights $\prod_j (H_j^+ q_j)^{-1}$. Their sum is at most one. For fixed choices, $r$ ranges over an interval of endpoint ratio $R$ with upper endpoint $M/\prod_j q_j$. Its reciprocal mass lost to condition 3 is $O_{R,h}(\epsilon)$ in the limit by (3) and the choice of bins. Only finitely many choices occur for fixed bands. The normalized partner sums cost at most one per band and $\lambda\le2$, giving a total loss $O_{R,h}(\epsilon a)$. Combining the bounds and using $w_d\le 2a/d$ proves the displayed estimate.

## 8. Score and support

Together the adjusted masses above $M/R$ contribute at most $O_R(2^{-h}a)+O_{R,h}(\epsilon a)$ from the second component, including the newly added blocks. The first component has total mass $o(a)$. By the pointwise bound of Section 6, the contribution to the score from the remaining adjusted masses is at most
$$
    \frac{3a}{M}\sum_{m\le M/R}\big(1+\log(M/m)\big)
    \le \frac{3a(2+\log R)}{R}
$$
by integration. For each fixed $R,h,\epsilon$ this applies for all sufficiently large $M$.

Minimize the score subject to the exact tests over probability measures on divisors of $D_M$. The feasible set is nonempty and compact. A minimizer of least support has at most $M$ atoms. Otherwise the columns of its divisor tests on its positive coordinates are linearly dependent. Moving a small amount in either direction along a dependence preserves the tests, including normalization. Minimality forces the score to be constant on this segment and one may continue to a zero coordinate, contradicting least support.

The limit superior of this minimum divided by $a$ is at most
$$
    3(2+\log R)/R+O_R(2^{-h})+O_{R,h}(\epsilon).
$$
Taking $\epsilon\downarrow0$, then $h\to\infty$, then $R\to\infty$ gives (1). $\square$

### Rate for the explicitly grouped law

**Proposition 4 (PROVEN, pen and paper).** Before minimization, a law constructed in §§2–7 with $D\ge1$, $R\ge2$, $B_1$ above a sufficiently large absolute threshold and $C_h\le M$ has score at least a positive absolute constant times $\sqrt{\log\log M}/\log M$. This bound allows $h$ to vary subject to these conditions.

**Proof.** In $(M/2,M]$ the original mass $\sum_d w_d$ is $\gg a$ by §2. Each remaining mass $w_d-u_d$ there has score per unit mass at least $1/2$. The new masses at $v>M$ have score per unit mass one and each such block accounts for at most $2^h$ of the member charges in this interval. Hence the score is at least
$$
 \frac12\sum_{M/2<d\le M}(w_d-u_d)
      +2^{-h}\sum_{M/2<d\le M}u_d
    \ge 2^{-h}\sum_{M/2<d\le M}w_d .
$$
For $j\ge2$, (5) gives $H_j\ge\log C_{j-1}$ and the prime harmonic sum gives $H_j\le\log\log C_j+O(1)$. Taking $B_1$ sufficiently large yields $\log\log C_j\ge4\log\log C_{j-1}$. Since $C_h\le M$, this implies $2^h\ll\sqrt{\log\log M}$, giving the stated bound.

The same argument gives the stronger lower bound $\gg_\delta(\log\log M)^{1-\delta}/\log M$ for every fixed $\delta>0$. Indeed, for any $A>1$, the bound $\log\log C_j\ge\log C_{j-1}-O(1)$ gives growth by a factor at least $A$ once $\log\log C_{j-1}$ exceeds a threshold depending only on $A$. Growth by a factor of four reaches this threshold after at most $O_A(1)$ bands if the sequence continues that far. Taking $A=2^{1/\delta}$ gives $2^h\ll_\delta(\log\log M)^\delta$. $\square$

## 9. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| P1. Multiplicities and the interval score | PROVEN (pen and paper) | ✅ done | §1 and the [upper sieve](rough-divisors.md#an-upper-sieve) |
| P2. Starting masses and bounds on $B$ | PROVEN (pen and paper) | ✅ done | §2, [power sums](divisor-marginals.md#power-sum-estimates) and [the proof of Lemma 3](floor-constraints.md#1-a-law-with-one-sided-divisor-errors) |
| P3. Probability of a divisor near a given size | PROVEN (pen and paper) | ✅ done | §3 and [elementary prime sums](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| P4. Choice of bands and preservation of all tests | PROVEN (pen and paper) | ✅ done | §4 |
| P5. Subtractions above $M/R$ | PROVEN (pen and paper) | ✅ done | §5 |
| P6. Nonnegativity at smaller labels, including the signed estimates | PROVEN (pen and paper) | ✅ done | §6 |
| P7. Upper bound for the mass of the ungrouped large labels | PROVEN (pen and paper) | ✅ done | §7 |
| P8. Score, order of limits and support at most $M$ | PROVEN (pen and paper) | ✅ done | §8 |
| P9. Lower bound for the grouped law before minimization | PROVEN (pen and paper) | ✅ done | Proposition 4 |
| E1. Prime number theorem | PROVEN (pen and paper) | ✅ done | [1, Section 13.7] |
| E2. Quantitative Mertens bound | PROVEN (pen and paper) | ✅ done | [2, Theorem 1.1, (10)] and [the estimate used here](floor-constraints.md#1-a-law-with-one-sided-divisor-errors) |
| L1. Lean formalization of P1–P9 | CONJECTURED | ⬜ open | No formalization claimed |
| L2. Lean input for E1 | CONJECTURED | ⬜ open | Requires a verified import or formal proof |
| L3. Lean input for E2 | CONJECTURED | ⬜ open | Requires a verified import or formal proof |
| Q1. Uniform linear lower bound in Problem #461 | CONJECTURED | ⬜ open | Real weights do not supply positions in an interval |

## 10. Remaining questions

The first question for actual intervals is how to use the fact that all labels divisible by a given $d<M$ occupy one complete residue class in the window. Theorem 1 also leaves a quantitative question for the relaxed laws. Can one achieve a score $O(1/\log M)$ with all the probabilities in (1) exact? Proposition 4 rules out that rate for the explicitly grouped laws under its stated conditions. The minimization over all feasible laws in §8 may reduce the score further.

## References

[1] Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Section 13.7. [Publisher record](https://doi.org/10.1007/978-1-4757-5579-4)

[2] Ethan Simpson Lee and Nicol Leong, [*New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*](https://arxiv.org/html/2208.06141v5#S1.E10), arXiv:2208.06141v5 (2026), Theorem 1.1, equation (10).

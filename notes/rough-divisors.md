# A partition by rough divisors in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and additional notes](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We give a family of progressions for a window of length $T$. Among positions with smooth component between $T/U$ and $T$, all but $O(T\log U/\log T)$ belong to exactly one progression, uniformly in the starting point. We also describe how the partition behaves on a progression in the family.

For integers $T\ge 4$ and $m\ge 1$ put $L(m)=s_T(m)$. Write $P^-(d)$ for the least prime factor of an integer $d>1$. We call $d$ rough at $T$ if
$$
dP^-(d)>T.
$$
Let $\mathcal D(T)$ consist of the integers $1<d<T$ rough at $T$ that have no proper divisor greater than one rough at $T$. For $1\le B\le T$ write $\mathcal D_B(T)=\{d\in\mathcal D(T):d\le T/B\}$. For an interval $I$ of consecutive positive integers the progression for $d$ consists of all its multiples in $I$. All logarithms are natural and all implicit constants below are absolute.

**Theorem 1 (PROVEN, pen and paper).** Let $I$ have length $N\ge T^{9/10}$. For $2\le U\le T$ and $1\le B\le T$,
$$
\#\{m\in I:T/U\le L(m)\le T,\quad d\nmid m\text{ for every }d\in\mathcal D_B(T)\}
  \ll N\frac{\log(UB)}{\log T}.
\tag{1}
$$
The progressions for $\mathcal D(T)$ are pairwise disjoint on $L(m)\le T$. Each $d\in\mathcal D(T)$ exceeds $\sqrt T$, and
$$
 |\mathcal D(T)|\asymp \frac{T}{\log T},\qquad
 \sum_{d\in\mathcal D_B(T)}\frac1d
 =1+O\!\left(\frac{\log(2B)}{\log T}\right).
\tag{2}
$$

In particular $B=1$ gives the count in the opening paragraph. In the window $I=[1,T]$ the progressions cover all but $O(T/\log T)$ integers, as proved in §4. In a translated window, more than one progression can pass through the same position with $L(m)>T$. Proposition 2 counts the lost coverage up to the error in (2) and rounding. Proposition 3 compares the final rough divisor of a label to the label itself.

**Theorem 4 (PROVEN, pen and paper).** If the uniform lower bound in Problem #461 fails, there is a sequence of intervals $[n+1,n+T]$, $T\to\infty$, such that for a uniform $m$ in the interval
$$
 \frac{f(n,T)}T\longrightarrow 0,\qquad
 \frac{\log s_T(m)}{\log T}\longrightarrow 1\quad\text{in probability}.
$$
More precisely, from any sequence with $f(n,T)/T\to0$, one can select for each sufficiently late interval a progression of multiples of a squarefree integer $d$ and use the quotient interval of length $M_d=\lfloor T/d\rfloor$ starting after $n_d=\lfloor n/d\rfloor$. The quotient intervals satisfy both limits with $\log M_d/\log T\to1/2$. For windows on any sequence satisfying both limits, the two properties pass in reciprocal-weighted mean to the shorter windows of Proposition 2, as specified in §7.

### Relation to other results

The [progression overlap theorem](progression-overlap.md) selects divisors near $T$ under a hypothesis on $f(n,T)$. Here we use a family determined by $T$ alone. The [gap dispersion theorem](gap-dispersion.md) concerns the distribution of $\log(T/L)$ under bounds on divisor counts. Its elementary prime estimates are the only prior results used below.

## 1. Why uncovered positions impose a condition at every cutoff

Suppose $d<e$ are rough at $T$ and $d\nmid e$. Some prime in $d$ has higher multiplicity than in $e$. Thus
$$
\operatorname{lcm}(d,e)\ge eP^-(d)>eT/d>T.
\tag{3}
$$
This applies to distinct members of $\mathcal D(T)$ by minimality. Each is below $T$, so divisibility of $m$ by either gives divisibility of $L(m)$ by it. This proves disjointness on $L(m)\le T$. Also $P^-(d)\le d$ gives $d>\sqrt T$ for every integer rough at $T$.

Put $Y=T^{1/5}$. Take a position with $T/U\le L(m)\le T$. For any real $1\le x\le Y$, suppose that
$$
 s_x(m)\ge B,\qquad U s_x(m)<x.
$$
Then $d=L(m)/s_x(m)$ satisfies $T/x<d\le T/B$ and $P^-(d)\ge x$. It is rough at $T$. If $d<T$, a divisibility-minimal divisor of $d$ rough at $T$ belongs to $\mathcal D_B(T)$. The endpoint $d=T$ requires $T\mid m$, which costs at most $N/T+1\ll N/\log T$ positions. Hence it suffices to bound the probability, for a uniform $m\in I$, of
$$
 U s_x(m)\ge x\quad\text{whenever }1\le x\le Y\text{ and }s_x(m)\ge B.
\tag{4}
$$
For $B=1$ this tests every $x$ in the range. We can take $B\le T^{1/10}$ in proving (1), since otherwise its right side with a factor of ten bounds $N$.

## 2. Comparing the first prime factors to independent valuations

Use [Lemma 2, (3)–(4) of the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) in the form
$$
 \sum_{p\le x}\frac{\log p}{p}=\log x+O(1),\qquad
 \prod_{p<x}(1-1/p)\asymp\frac1{\log x}\qquad(x\ge 2),
\tag{5}
$$
where $p$ always denotes a prime. Also $\sum_{Y^a<p\le Y^b}1/p\to\log(b/a)$ for fixed $0<a<b$, by partial summation of the first estimate.

### An upper sieve

For $2\le z\le Y$ and any interval of length $M\ge T^{1/2}/2$, the fraction of integers having no prime factor below $z$ is $O(1/\log z)$. To prove this, take $Q=z^{1/3}$ and use the Möbius function $\mu$, Euler's totient $\varphi$, and
$$
 c_d(v)=\sum_{\substack{1\le a\le d\\(a,d)=1}} \exp(2\pi\mathrm i av/d),
 \qquad W(v)=\sum_{d\le Q}\frac{\mu(d)c_d(v)}{\varphi(d)},
 \qquad G=\sum_{d\le Q}\frac{\mu(d)^2}{\varphi(d)}.
$$
If $v$ has no prime factor below $z$, then $(v,d)=1$ for $d\le Q$. Expanding the coprimality condition in $c_d(v)$ gives $\sum_{k\mid(d,v)} k\mu(d/k)=\mu(d)$, so $W(v)=G$ there.

The mean of $|W|^2$ on the interval is $G+O(Q^4/M)$. Indeed the diagonal of the reduced fractions gives $G$. Every nonzero circular difference has size at least $Q^{-2}$, so the geometric sum bound gives an average of size $O(Q^2/M)$ for its exponential. The sum of absolute coefficient values is at most $Q$. Also $G\gg\log z$ by summing $1/d$ over the squarefree integers $d\le Q$. A positive proportion of integers up to any integer $D\ge1$ are squarefree, by the union bound over multiples of $k^2$ for $k\ge2$ and $\sum_{k\ge2}1/k^2<1$. Partial summation gives the logarithmic bound. Since $Q^4/M=O(1)$, dividing the mean square by $G^2$ proves the sieve estimate.

### Stopping after a partial product

Expose the prime factors of $m$ below $Y$ in nondecreasing order with multiplicities, stopping at the first partial product $a\ge Y$ or after exhausting the factors if their product is below $Y$. Use $a=1$ for the empty product. On reaching $Y$, put $z$ equal to the last prime exposed. Otherwise put $z=Y$. In either case $a<Y^2$. For each possible $a$, its occurrence says exactly that $a\mid m$ and $m/a$ has no prime factor below $z$. In the first case this allows further copies of the last prime. The probability of each $a$ is $O(1/(a\log z))$ by the upper sieve on the quotient interval of length at least $N/a-1\ge T^{1/2}/2$ and at most $N/a+1$, for large $T$.

In a comparison model take independent geometric valuations $v_p$ at primes $p<Y$, with $\mathbb P(v_p\ge j)=p^{-j}$ for nonnegative integers $j$. The probability of the same stopped product is exactly
$$
 \frac1a\prod_{p<z}(1-1/p).
$$
By (5), for every event determined by the stopped product, the probability in the interval is at most a constant times the independent probability. This applies to (4). Before reaching $Y$ all earlier products are recorded by $a$, and from the crossing prime onward any product that includes that prime is at least $Y$.

## 3. The probability of staying above the threshold

Work in the independent model. Put $H=\log Y$ and
$$
 S(t)=\sum_{\substack{p\le\exp(t)\\p<Y}} v_p\log p,\qquad 0\le t\le H.
$$
The mean of $S(t)$ is $t+O(1)$ uniformly by (5) and $\sum_p(\log p)/(p(p-1))<\infty$. The same bound holds just before any jump.

**Survival estimate.** Starting at a deterministic $t_0\le H/2$ with $h\ge0$, the probability that
$$
 h+S(t)-S(t_0)-(t-t_0)\ge0\qquad(t_0\le t\le H)
\tag{6}
$$
is $O((h+1)/H)$. The inequalities include the limits from the left at jumps after $t_0$.

To prove the estimate, increase the starting balance to $h+1$ and stop when linear descent first reaches zero, including a left limit just before a jump. Retain the final balance if the process never stops. The resulting nonnegative balance has expectation at most $h+O(1)$. Indeed inclusion of each jump is decided before seeing its size. The expected sum of the included jumps therefore equals the expected sum of their unconditional means over the included times. On every path this latter sum differs by $O(1)$ from the elapsed time, by the uniform mean estimate at both endpoints. This is the stopped expectation argument for the martingale $S(t)-\mathbb E S(t)$.

On the event (6) the enlarged balance never hits zero. If also at least four distinct primes in $(Y^{2/3},Y^{5/6}]$ have positive valuations, the final balance exceeds $H$ since these jumps alone contribute at least $8H/3$. The four-prime event has probability bounded below by a positive constant for large $Y$. Split the exponent interval into four equal parts and require a hit in each, using independence and the prime harmonic sum after (5). Both events increase in each valuation, so their intersection has probability at least the product of the probabilities. For one independent variable $X$, two increasing functions $f,g$ have nonnegative covariance by expanding $\mathbb E[(f(X)-f(X'))(g(X)-g(X'))]$ for an independent copy $X'$. Conditioning on one coordinate at a time proves the product bound for finitely many independent variables, since the conditional means are increasing in the remaining coordinates. The expectation bound on the enlarged balance now proves (6)'s probability estimate.

### The first prime to reach $B$

For $B=1$ use (6) directly with $h=\log U$ and $t_0=0$. The left limits account for the strict cutoff $p<x$ in (4). Suppose $1<B\le T^{1/10}$. Put $b=\log B$ and let $\tau$ be the first time $S$ reaches $b$, with $\tau=\infty$ if it never does. If $\tau>H/2$ then all primes in $(\max(2,B),Y^{1/2}]$ have zero valuations. This costs $O((1+b)/H)$ by (5).

On $\tau\le H/2$, write $q=\exp(\tau)$ for the crossing prime. The inequalities (4) imply (6) for $t_0=\tau$ and
$$
 h=\log U+S(\tau)-\tau.
$$
Indeed the limit just above $q$ uses the full valuation at $q$, and at each later prime the limit from the left gives the product before that prime. We have $h\ge\log U$ since the crossing includes $q$. The prime factors before $q$ have logarithms summing to less than $b$, so
$$
 S(\tau)-\tau < b+(v_q-1)\log q.
$$
The expected cost of the extra copies, including the restriction to this crossing event, is bounded by
$$
 \mathbb E\sum_{p<Y}\max(v_p-1,0)\log p
 =\sum_{p<Y}\frac{\log p}{p(p-1)}=O(1).
$$
After conditioning on the crossing prime and all valuations through it, the remaining valuations are still independent with their original laws. Apply (6) to the remaining process and average the resulting bound. Together with the late crossings this gives $O(\log(UB)/H)$ for the independent probability of (4). The comparison in §2 and the endpoint count in §1 prove (1).

## 4. The size and reciprocal sum of the family

Take the dyadic intervals $(T/2^{j+1},T/2^j]$, starting at $j=0$ and keeping those with $2^{j+2}\le T^{1/10}$. Each contains at least $T^{9/10}$ integers for large $T$. Except possibly at $T$ itself we have $L(m)=m$. Take $U=2^{j+1}$ and $B_j=2^{j+2}$. Any member $m$ of $\mathcal D(T)$ in this interval has no divisor in $\mathcal D_{B_j}(T)$ by minimality and $m>T/B_j$. Applying (1) gives
$$
 |\mathcal D(T)| \ll
 \frac{T}{\log T}\sum_{j\ge0}2^{-j}(j+2)+T^{9/10}
 \ll T/\log T.
$$
The last term accounts for the rest of the dyadic partition. For the lower bound choose an absolute constant $C>1$ so large that (5) gives $\sum_{T/C<p<T}(\log p)/p\ge 1$ for large $T$. Each summand is at most $C\log T/T$, and all these primes are members of $\mathcal D(T)$ for $T>C^2$.

Apply (1) on the same intervals with $U=2^{j+1}$ and the original $B$. Summing gives at most $O(T\log(2B)/\log T)$ integers up to $T$ outside the union, including the tail and a possible endpoint. Distinct members contribute disjoint multiples up to $T$ by (3). Replacing $\lfloor T/d\rfloor$ by $T/d$ costs at most $|\mathcal D(T)|$ in total, proving (2). All estimates extend to bounded $T$ by enlarging constants. This proves Theorem 1.

## 5. Restriction to a progression

Return to $I=[n+1,n+T]$, with $n\ge0$ an integer, and put $E=\{m\in I:L(m)>T\}$. For a positive integer $a$ and a real $X\ge 1$ define
$$
 \mathcal H_X(a)=\{e>1:e\mid a,\ eP^-(e)>X\}.
$$
This set permits an endpoint $e=X$. For $d\in\mathcal D_B(T)$ set
$$
 M_d=\lfloor T/d\rfloor,\qquad n_d=\lfloor n/d\rfloor,\qquad
 J_d=\{v\in\mathbb Z:dv\in I\}.
$$
The interval $J_d$ starts at $n_d+1$ and has $M_d$ or $M_d+1$ terms.

**Proposition 2 (PROVEN, pen and paper).** On $m=dv\in I\setminus E$, we have
$$
 L(m)=d\,s_{M_d+1}(v),\qquad
 \{e\in\mathcal H_T(L(m)):e>d\}
 = \{da:a\in\mathcal H_{M_d}(s_{M_d+1}(v))\}.
\tag{7}
$$
For $1\le B\le T$ and $2\le U\le T$ we have
$$
 \sum_{d\in\mathcal D_B(T)}\#\{v\in J_d:dv\in E\}
 = |E|+C_B+O\!\left(\frac{T\log(2B)}{\log T}\right),
\qquad
 C_B\le\#\{m\in I:L(m)<T/U\}+O\!\left(\frac{T\log(UB)}{\log T}\right),
\tag{8}
$$
where $C_B$ counts positions outside $E$ with no divisor in $\mathcal D_B(T)$.

In particular suppose a sequence with $T\to\infty$ satisfies both $f(n,T)=o(T)$ and $\log L(m)/\log T\to1$ in probability for a uniform $m\in I$. Then uniformly for $1\le B\le T$,
$$
 \sum_{d\in\mathcal D_B(T)}\frac1d\,\frac{f(n_d,M_d)}{M_d}=o(1).
\tag{9}
$$
The logarithmic convergence is an additional hypothesis in (9).

**Proof.** For $m=dv\notin E$ we have $L(m)/d=s_T(v)\le M_d$. Every prime of this quotient is at most $M_d$, and $M_d+1\le T$, proving the label formula. All members of $\mathcal H_T(L(m))$ are ordered by divisibility by (3). For $a>1$ dividing $L(m)/d$, the least prime of $da$ is the least prime of $a$, since $P^-(d)>T/d\ge M_d$. The integer $aP^-(a)$ exceeds $T/d$ precisely when it exceeds $M_d$, proving the second formula in (7).

By (2) the total number of pairs $(d,v)$ with $d\in\mathcal D_B(T)$ and $v\in J_d$ is $T+O(T\log(2B)/\log T)$. Of these, exactly $T-|E|-C_B$ have $dv\notin E$ by disjointness. Subtraction and (1) give (8).

For (9) it suffices to prove the case $B=1$, since every summand is nonnegative and $\mathcal D_B(T)\subseteq\mathcal D(T)$. For each fixed $c>0$ a label $l\ge cT$ occurs at most $1+1/c$ times by divisibility. Thus $f(n,T)=o(T)$ gives $\#\{m\in I:L(m)\ge cT\}=o(T)$, in particular $|E|=o(T)$. Use $U=T^\eta$ in (8) for fixed $0<\eta<1$ and $B=1$. The logarithmic convergence and then $\eta\downarrow0$ give $C_1=o(T)$, so the sum on the left of (8) for $B=1$ is $o(T)$.

In the local interval $[n_d+1,n_d+M_d]\subseteq J_d$, there are at most $cM_d$ distinct labels below $cM_d$. Each position with $s_{M_d}(v)\ge cM_d$ has
$$
 L(dv)\ge d\,s_{M_d}(v)\ge cdM_d\ge cT/2.
$$
Summing over $d$, the number of such positions outside $E$ is $o(T)$ by disjointness, and the number inside $E$, with multiplicities, is $o(T)$ by (8). Therefore the left side of (9) is at most $c\sum_{d\in\mathcal D_B(T)}1/d+o(1)$ since $dM_d\ge T/2$. Let $c\downarrow0$ and use (2).

## 6. The last rough divisor

Write $D(m)$ for the largest element of $\mathcal H_T(L(m))$, or $1$ if that set is empty. On $m\notin E$ write
$$
 g(m)=\log(T/L(m)),\qquad V(m)=\log(T/D(m)).
$$
We always have $0\le g(m)\le V(m)$ on this set.

**Proposition 3 (PROVEN, pen and paper).** For $1\le G\le W\le\log T$,
$$
 \frac1T\#\{m\in I\setminus E:g(m)\le G,\ V(m)\ge W\}
 \ll G/W.
\tag{10}
$$

**Proof.** We may suppose $W\ge 4$, since otherwise the bound holds with constant four. The contribution of $D(m)=1$ is $O(G/\log T)$ by (1) with $B=1$, $U=\exp(G)$. For a fixed $d=D(m)>1$ under consideration put $X=T/d\ge\exp(W)$, $M=\lfloor X\rfloor$ and $v=m/d$. As in the proof of (7), $a=L(m)/d=s_{M+1}(v)\le M$ and $\mathcal H_M(a)$ is empty by maximality of $d$. In particular $a<M$, since $M>1$ would itself be rough at $M$. Thus $a=s_M(v)$ and $a\ge X\exp(-G)\ge M\exp(-G)$. If $G\le\log M$ apply (1) with length $|J_d|\in\{M,M+1\}$, threshold $M$, $B=1$, $U=\exp(G)$. Here $J_d$ is defined by the same formula as in §5 for the present $d$. If $G>\log M$ use the full length of $J_d$. In both cases the number of these positions is $O(XG/\log X)$ since $\log M\asymp\log X$.

It remains to sum $1/(d\log(T/d))$ over $d>1$ rough at $T$ with $T/d\ge\exp(W)$. In the range $k\le\log(T/d)<k+1$ we have $d\le T\exp(-k)$ and no prime at most $\exp(k)$ divides $d$. A nonempty range has $k\le(\log T)/2$ since $d>\sqrt T$. Apply the upper sieve from §2 up to $z=\exp(2k/5)\le T^{1/5}$ to the interval $[1,\lfloor T\exp(-k)\rfloor]$ of length at least $T^{1/2}/2$. This gives $O(T\exp(-k)/k)$ possibilities. The contribution to the reciprocal sum with the log denominator is $O(1/k^2)$ since $d>T\exp(-k-1)$. Summing for $k\ge\lfloor W\rfloor$ gives $O(1/W)$, proving (10).

## 7. Selection of shorter intervals

For integers $K\ge 2$ and $r\ge0$ define the mean logarithmic deficit
$$
 A(r,K)=\frac1K\sum_{r<v\le r+K}
    \max\left(0,1-\frac{\log s_K(v)}{\log K}\right).
$$
For $K=1$ put $A(r,1)=0$. If $f(r,K)/K\to0$ along a sequence, the upper tail $s_K(v)>K$ has probability tending to zero by divisibility. On such a sequence, $A(r,K)\to0$ implies the claimed logarithmic convergence by Markov's inequality. Conversely the convergence implies $A(r,K)\to0$ because the summand lies in $[0,1]$.

### A choice with products just below the square root

**Proof of Theorem 4.** Failure of the proposed lower bound supplies a sequence with $f(n,T)/T\to0$, necessarily with $T\to\infty$ since $f\ge1$. Fix $0<\delta<1/8$. Choose a positive integer $h$ and real $0<a<a'$ with
$$
 \tfrac12-2\delta<ha<ha'<\tfrac12-\delta,\qquad (2h+1)a'<1.
$$
For example, choose $ha,ha'$ in the indicated open interval first and then take $h$ large. Let $\mathcal A$ consist of the products of $h$ distinct primes in $(T^a,T^{a'}]$. This is a different family from $\mathcal D(T)$. By the prime harmonic sum,
$$
 \sum_{d\in\mathcal A}\frac1d\longrightarrow
 \lambda=\frac{(\log(a'/a))^h}{h!}>0.
$$
Indeed each term with a repeated prime in the expansion of the $h$th power costs in total $O_h(T^{-a})$ times a bounded power of the prime reciprocal sum.

Write $\mathbb E$ for the average over $m\in I$. Let $Q(m)$ count primes in the indicated band dividing $m$, and set
$$
 H(m)=\#\{d\in\mathcal A:d\mid m\},\qquad
 Z(m)=\frac1{\log T}\sum_{\substack{p\le\sqrt T\\p\mid m}}\log p .
$$
Then
$$
 \mathbb E H^{2+1/h}\le \mathbb E Q^{2h+1}\ll_\delta 1,\qquad
 \mathbb E Z^2\ll 1.
 \tag{11}
$$
For the first estimate use $H\le Q^h$ and expand the moment of $Q$. Each product $b$ of the distinct primes in a term is at most $T$ by $(2h+1)a'<1$, so the probability of the term is at most $2/b$. Group by the partition of the slots into equal primes and sum using the bounded reciprocal mass of the band. In the second expansion, products of two distinct primes are at most $T$, so the off-diagonal terms are bounded by twice the square of the normalized sum in (5). For the diagonal, $(\log p/\log T)^2\le\log p/\log T$ gives the same boundedness.

For $d\in\mathcal A$ use $M_d=\lfloor T/d\rfloor$ and $n_d=\lfloor n/d\rfloor$ as in §5. Average over all pairs
$$
 d\in\mathcal A,\qquad n_d<v\le n_d+M_d.
$$
Each pair has $dv\in I$. There are $(\lambda+o(1))T$ pairs since $|\mathcal A|\le\sqrt T$. In all limits through the next two paragraphs $\delta$ is fixed.

For each fixed $c>0$, positions with $L(m)\ge cT/2$ have proportion $o(1)$ by the bound using $f$ in §5. Their fraction among pairs is also $o(1)$ by Hölder's inequality with $H$ and (11). Since $dM_d\ge T/2$, every pair with $s_{M_d}(v)\ge cM_d$ lies above one of these positions. Bounding the number of distinct local labels below $cM_d$ by $cM_d$ and then letting $c$ decrease to zero shows that the pair average of $f(n_d,M_d)/M_d$ tends to zero.

The average of $Z(v)$ on each of the shorter intervals is
$$
 \frac1{\log T}\sum_{p\le\sqrt T}\frac{\log p}{p}
       + O(\sqrt T/M_d)=\tfrac12+o(1)
$$
uniformly, since $M_d\ge T^{1/2+\delta}/2$. For pairs with $dv\in E$ the contribution to the sum of $Z(v)$ is at most
$$
 T\mathbb E[\mathbf1_E H Z]=o(T).
$$
Indeed $Z(v)\le Z(dv)$, and in Hölder's inequality the exponents $2+1/h$ for $H$ and $2$ for $Z$ leave the strictly positive reciprocal exponent $1-1/(2+1/h)-1/2$ for the indicator. Use (11) and $|E|=o(T)$. On all other pairs we have, for large $T$,
$$
 Z(v)\le\frac{\log s_{M_d}(v)}{\log T}
        \le\frac{\log(T/d)}{\log T}\le \tfrac12+2\delta .
$$
The first inequality uses $M_d>\sqrt T$, and the middle one uses $d\,s_{M_d}(v)\le L(dv)\le T$. Since $\log M_d/\log T\ge1/2$ for large $T$, the local positive deficit at such a pair is at most $2(1/2+2\delta-Z(v))$. On pairs above $E$ use the bound one. Consequently the pair average of $A(n_d,M_d)$ is at most $4\delta+o(1)$.

There is therefore a $d$ with
$$
 A(n_d,M_d)+f(n_d,M_d)/M_d\le 4\delta+o(1).
$$
Take $\delta_j\downarrow0$ and strictly increasing indices $N_j$ such that for $\delta=\delta_j$ the error is at most $\delta_j$ on every original interval of index at least $N_j$. Use that choice of $\delta$ at all indices from $N_j$ through $N_{j+1}-1$. The selected intervals have lengths tending to infinity and $\log M_d/\log T\to1/2$ by the bounds on $ha$ and $ha'$. Both summands tend to zero, which proves the asserted selection.

### Transfer for the family of minimal divisors

Now suppose both limits in Theorem 4 hold in the original intervals. Then in addition to (9) we have
$$
 \sum_{d\in\mathcal D(T)}\frac{A(n_d,M_d)}{d}=o(1).
 \tag{12}
$$
For (12) alone it suffices that $A(n,T)\to0$ and $|E|/T\to0$. Nonnegativity also gives (12) uniformly with the sum restricted to any $\mathcal D_B(T)$. Fix $0<\eta<1/10$. The summands from $M_d<T^\eta$ cost $O(\eta)+o(1)$ by subtracting (2) with $B=2T^\eta$ from (2) with $B=1$, since $T/d<M_d+1<2T^\eta$. For the remaining $d$, count the same first $M_d$ quotients as in (9). Pairs above $E$ are $o(T)$ in number by (8), using $B=1$, $U=T^\xi$ for fixed $0<\xi<1$, the bound $\#\{m:L(m)<T/U\}\le TA(n,T)/\xi$ inside $I$, and then $\xi\downarrow0$. Pairs with $dv\notin E$ are counted at most once at each original position by (3). By (7), $s_{M_d}(v)=L(dv)/d$ unless $M_d$ is prime and $L(dv)/d=M_d$. The latter case costs at most two positions per $d$ by divisibility by $M_d$, hence $o(T)$ by (2).

For every remaining pair the local deficit is bounded by
$$
 \frac{\log(T/L(dv))}{\eta\log T},
$$
since $M_d\le T/d$. The sum of these bounds is at most $T A(n,T)/\eta=o(T)$ for fixed $\eta$. Weighting pairs by $1/(dM_d)\le2/T$ proves that their contribution in (12) tends to zero, and the same holds for the discarded pairs with $M_d\ge T^\eta$. Letting $\eta\downarrow0$ proves (12) and completes Theorem 4.

## 8. Completion matrix

The proof is by pen and paper. No Lean formalization is claimed.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| 1 | Least common multiple bound and reduction to (4) | PROVEN (paper) | ✅ done | §1 |
| 2 | Elementary prime sums and product | PROVEN (paper) | ✅ done | (5), [gap dispersion, Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| 3 | Upper sieve and comparison for the stopped product | PROVEN (paper) | ✅ done | §2 |
| 4 | Stopped expectation and positive correlation | PROVEN (paper) | ✅ done | §3, (6) |
| 5 | Crossing $B$ and uniform exceptional count | PROVEN (paper) | ✅ done | §3, (1) |
| 6 | Count, reciprocal sum and coverage up to $T$ | PROVEN (paper) | ✅ done | §4, (2) |
| 7 | Restriction, lost coverage and conditional transfer | PROVEN (paper) | ✅ done | §5, (7)–(9) |
| 8 | Bound using the final rough divisor | PROVEN (paper) | ✅ done | §6, (10) |
| 9 | Selection by products below the square root | PROVEN (paper) | ✅ done | §7, (11) |
| 10 | Transfer of the mean deficit | PROVEN (paper) | ✅ done | §7, (12) |
| 11 | Uniform linear lower bound for $f(n,T)$ | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## 9. What remains

Theorem 1 gives the exceptional count and the reciprocal sum of the progressions. It allows an arbitrarily large number of them through a single position in $E$ as far as the disjointness assertion is concerned.

1. Can the restriction in (9) and (12) be repeated down to bounded window lengths while controlling the cumulative loss in (8)?
2. Does $f(n,T)=o(T)$ force logarithmic convergence on the original sequence, without selection of smaller intervals? The [logarithmic atom theorem](logarithmic-atom.md) supplies positive mass at the endpoint in every limiting law.

Both questions are open here. {{NEEDS_RESEARCH}}

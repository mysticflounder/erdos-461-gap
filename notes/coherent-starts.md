# Coherent choices of residues for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. In the [upper construction](upper-bound.md), the primes using a common start account for all but $o(\log T)$ of the weight $\sum_{p<T}(\log p)/p$. Its remaining choices improve lower-order terms. Here we allow the exceptional primes and all higher lifts to depend on the common start, and determine the optimal leading constant **on average** in this class.

## 1. Statement

Let $T\to\infty$ through integers, $n\ge0$ integral, $L=\log T$, and $y_i=s_T(n+i)$ for $1\le i\le T$. Use integer reference values
$$
 t_i=A+Bi,\qquad B\ge1.
$$
Assume that a set $E$ of primes below $T$ satisfies
$$
 \frac1L\sum_{p\in E}\frac{\log p}{p}=o(1),\qquad
 p\mid n+i\ \Longleftrightarrow\ p\mid t_i
 \quad(1\le i\le T,\ p<T,\ p\notin E). \tag{1}
$$
All sums indexed by $p$ are over primes. In particular $E$ may contain every prime up to $T^{o(1)}$. We need no agreement of valuations beyond (1).

**Theorem 1 (PROVEN, pen and paper).**

1. Suppose $\max_i|t_i|\le T^{1+o(1)}$. Then
   $$
   f(n,T)/T\ge 1/2-o(1).
   $$
2. Let $A$ be uniform over the integers in $(Z,2Z]$, $Z\ge T$. Fix $B$ before sampling and set $M=\max(Z,BT)$. Assume $B=o(Z)$, or allow arbitrary $B$ when $\log Z/L\to\infty$. Choose $E,n$ after seeing $A$, subject to (1) uniformly in $A$. If $\log M/L\to u\in(1,\infty]$, then
   $$
   \frac{\mathbb E f(n,T)}T\longrightarrow G(u),\qquad
   G(u)=1-\int_{\max(1,u-1)}^u\omega(v)\,dv\quad(1<u<\infty),\qquad
   G(\infty)=1-c_0, \tag{2}
   $$
   where
   $$
   \omega(v)=\sum_{k\ge1}\frac{w^{*k}(v)}{k!},\qquad
   w(v)=\frac{\mathbf 1_{v\ge1}}v,\qquad
   c_0=\lim_{x\to\infty}(\log x)\prod_{p\le x}(1-1/p).
   $$
   Here $w$ vanishes below 1, $*$ denotes convolution and the sum is locally finite. The constant exists by [the prime estimates in Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). When $\log M/L\to1$ the lower limit of the average is at least $1/2$, sharp already with $B=1$.
3. In the averaging model, with no convergence assumption on $\log M/L$,
   $$
   \liminf_{T\to\infty}\frac{\mathbb E f(n,T)}T\ge 1-\log 2.
   $$
   The average tends to $1-\log 2$ exactly when $\log M/L\to2$.

In part 2 there is no independence requirement on the choices made after sampling. The minimum over exceptional values of $A$ is outside the conclusion. The choice $B=1,n=A$ shows that the leading constant in part 3 is attained in the limit.

## 2. Joint valuations at small primes

**Lemma 2 (PROVEN, pen and paper).** Let $I$ be uniform in an interval of $M$ consecutive integers. For $Y\ge2$ with $\log Y=o(\log M)$, consider the valuation pairs of $A+BI$ and $n+I$ at all primes $p\le Y$, where $(A,B)=1$. Their law is within $o(1)$ in total variation of the following law, uniformly in the coefficients. Independently for each $p$, use one uniform $p$-adic integer in place of $I$ in both forms. This means that its residue at each power of $p$ is uniform and all these residues are compatible. Assign valuation $+\infty$ to zero.

*Proof.* Put $s=\log M/\log Y$ and $h=\lfloor s^{1/4}\rfloor$. Group the primes in blocks
$$
 Y^{2^{-j-1}}<p\le Y^{2^{-j}},\quad j=0,1,\ldots,
$$
retaining only nonempty blocks. By the [prime reciprocal estimate](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), $\sum 2/p$ in each block is at most an absolute constant $C_1$. Cap the valuations in block $j$ at $b_j=h+j$. In either law reaching a cap has probability at most
$$
 2\sum_{p\le Y}p^{-h}+2\pi(Y)/M=o(1)
$$
by a union bound. A form with $p\mid B$ and $(A,B)=1$ has valuation zero at $p$.

Write $z_p$ for the capped pair at $p$, and $\delta_z$ for unit mass at $z$. Expand the joint point mass in each block as a tensor product of
$\delta_0+(\delta_{z_p}-\delta_0)$, where $0$ is the pair of zeros. Keep only terms using at most $b_j$ differences in block $j$. If $N_j$ is the number of nonzero pairs, the discarded mass in the sum of absolute values norm is zero for $N_j\le b_j$, and otherwise bounded by
$$
 1+\sum_{r=0}^{b_j}2^r\binom{N_j}r
 \le 4^{b_j}\binom{N_j}{b_j}.
$$
Indeed $\binom{N_j}r\le\binom{N_j}{b_j}\binom{b_j}r$ for $r\le b_j$. Write $U_j$ for the last bound. Expanding the product over blocks shows that the error in the full tensor product is at most $\prod_j(1+U_j)-1$.

Any choice of up to $b_j$ primes per block uses a joint modulus $D$ of their powers $p^{b_j}$ with
$$
 \log D\le(\log Y)\sum_{j\ge0}2^{-j}(h+j)^2=o(\log M).
$$
By the Chinese remainder theorem, each outcome on these primes has its independent-model probability times $1+O(D/M)$ in the interval. Indeed this holds for each residue class modulo $D$. Consequently in either law
$$
 \mathbb E\bigg[\prod_j(1+U_j)-1\bigg]
 \le 2\left(\prod_j\left(1+\frac{(4C_1)^{b_j}}{b_j!}\right)-1\right)=o(1).
$$
Here we expanded the binomial coefficients into subsets and used the bound $2/p$ on a nonzero pair in the independent model. The sum over $j$ of the nonconstant factors tends to zero by the factorial tail.

For the retained expansion, compare expectations term by term. Each difference has norm at most $2\mathbf 1_{z_p\ne0}$. The same relative residue estimate gives a total error at most
$$
 M^{-1+o(1)}\prod_{p\le Y}(1+4/p)=o(1)
$$
by summing the resulting absolute bounds. This proves the lemma. $\square$

## 3. Labels near height one

*Proof of Theorem 1, part 1.* Each prime $p<T$ dividing $B$ belongs to $E$, since $p\mid t_i$ is constant in $i$ whereas $p\mid n+i$ takes both truth values. Dividing $A,B$ by their greatest common divisor therefore preserves (1) and cannot increase the maximum absolute value. Use the resulting primitive form from now on.

We first reduce the ratio $y_i/|t_i|$ to a product over small primes. Choose $Y\to\infty$, $\log Y=o(L)$, with $\sum_{p\in E,\,p>Y}1/p=o(1)$. For example take $\log Y=L\sqrt{\epsilon_T+1/L}$ with $\epsilon_T$ the left side of (1). A primitive form $t_i$ has at most one root modulo each prime and each prime power. Thus the number of positions affected by an exceptional prime above $Y$, or by a square of any prime $Y<p<T$ in either form, is
$$
 \ll T\sum_{p\in E,\,p>Y}1/p+T\sum_{p>Y}p^{-2}+\pi(T)=o(T).
$$

We also discard any zero of $t_i$ and positions with a prime $p\ge T$ dividing a nonzero $t_i$. To count the latter, put $D=\max(3,B,\lceil\max_i|t_i|/T\rceil)=T^{o(1)}$, using $B(T-1)\le2\max_i|t_i|$. Write $|t_i|=rp$, with $r\le D$ and $(r,B)=1$. The condition $r\mid t_i$ gives one class of $i\bmod r$. For either sign, $p$ is a linear form of slope $\pm B$ in the index on this class. Apply the [elementary upper sieve](large-prime-lines.md#1-an-elementary-upper-sieve) in an interval of length $O(T/r)$ comparable to $T/r$. At small primes not dividing $B$ one class is forbidden. The sieve and the prime product estimate give
$$
 \ll \frac{T}{rL}\frac{B}{\varphi(B)}
$$
possible indices, since $\log(T/r)\sim L$ and $p\ge T$. The sum over $r$ is $o(T)$ because
$$
 \sum_{\substack{r\le D\\(r,B)=1}}\frac1r
 \le\prod_{\substack{p\le D\\p\nmid B}}(1-1/p)^{-1}
 \ll(\log D)\frac{\varphi(B)}B .
$$

On the remaining rows we have exactly
$$
 \frac{y_i}{|t_i|}
 =\prod_{p\le Y}p^{v_p(n+i)-v_p(t_i)}. \tag{3}
$$
Thus in any bounded score based on the ratio we may use Lemma 2 with error $o(1)$ in the mean. In its independent model each exponent difference at $p\nmid B$ has a symmetric law. In fact the uniform local input $z$ can be replaced by $-n-A/B-z$, which swaps the valuations. For $p\mid B$ the difference is nonnegative. Consequently the product in (3) is at least a random variable whose logarithm is symmetric.

Write $R_i=y_i/|t_i|$. Count one unit for $R_i>1$ and half for $R_i=1$. For $T>2$ each quotient $(n+i)/y_i$ is odd because $y_i$ contains the full power of 2. If two distinct positions have the same label $y$, subtracting the factorizations gives $2y\mid i-i'$ and hence
$$
 |t_i-t_{i'}|\ge2By .
$$
The counted values lie in $[-y,y]$, so two can occur only at opposite endpoints, each contributing half. The score per label is at most one. By symmetry and monotonicity the independent model gives mean score at least $1/2$, proving part 1 after the $o(1)$ errors. $\square$

## 4. The averaged profile

*Proof of Theorem 1, part 2 for $u>1$.* For a uniform index $I$, independent of $A$, put
$$
 S=\log s_T(A+BI)/L,\qquad S'=\log y_I/L .
$$
We claim that $S'-S\to0$ in probability in the joint law. For first powers, conditionally on $A$, the mean absolute change is at most
$$
 \frac2L\sum_{p\in E}\frac{\log p}p
 +\frac{2}{TL}\sum_{p<T}\log p
 +\frac1L\sum_{\substack{p\mid B\\p<T}}\log p\,\mathbf1_{p\mid A}. \tag{4}
$$
The final term allows primes dividing both coefficients. In the average over $A$, the probability that $p\mid A$ is at most $1/p+O(1/Z)$. All primes in this sum necessarily belong to $E$ by the observation at the start of §3. Thus its expected contribution is $o(1)$ by (1) and $\sum_{p<T}\log p=O(T)$. For higher powers in $s_T(A+BI)$ we average over $A$ at fixed $I$, and in $y_I$ over $I$ at fixed $A,n$. In an interval of length $M\ge T$ consecutive integers, first discard the positions hit by the least power of each prime $p<T$ exceeding $M$, at cost at most $\pi(T)/M=o(1)$. The mean normalized contribution of powers from the second up to $M$ is
$$
 \le\frac2L\sum_p\sum_{k\ge2}\frac{\log p}{p^k}=o(1).
$$
This proves the claim in the joint law.

For fixed $0<\theta<1$, counting small labels and using uniqueness above $T$ gives
$$
 \Pr(S'\ge1)\le\frac{\mathbb E f(n,T)}T
 \le \Pr(S'\ge1-\theta)+T^{-\theta}. \tag{5}
$$
It suffices to compute $\Pr(S<1)$ and check $\lim_{\theta\downarrow0}\limsup_T\Pr(|S-1|\le\theta)=0$.

### Finite $u>1$

Here $B=o(Z)$. Let $W$ be uniform over the integers from 1 to $BT$, independent of $A$, and take $I=\lceil W/B\rceil$. Conditional on $W$, the laws of $A+BI$ and $m=A+W$ are uniform on intervals shifted by less than $B$. Their total variation distance is $O(B/Z)=o(1)$. For probabilities concerning $S$ alone we may therefore use $m$ in place of $A+BI$. One summand of $m$ is uniform on $M+O(1)$ consecutive integers. Conditioning on the other gives
$$
 \Pr(d\mid m)=1/d+O(1/M),\qquad
 \Pr(m<M e^{-\sqrt L})=o(1).
$$
As $T<m\le3M$, this gives $\log m/L\to u$ in probability.

Now use the count of [Lemma 3 for independent heights](independent-heights.md#2-the-distribution-from-the-first-start) at cutoff $T$. The probability of a repeated prime factor $p\ge T$ is $O(T^{-1}+M^{-1/2})$ by summing $1/p^2+O(1/M)$ up to $\sqrt{3M}$. Discard this event. The number of prime factors above the cutoff is bounded in terms of $u$. If $S<1$ then the set of all prime factors $\ge T$ is the unique subset of these factors with product $d$ satisfying $m/d<T$. Indeed omitting any one leaves a cofactor at least $T$. This subset is nonempty since $m>T$. Conversely, such a subset gives $S<1$.

For any fixed $k$, tuples of $k$ distinct primes $\ge T$ with product at most $3M$ have total rounding error $o(1)$ when counting multiples by $1/d+O(1/M)$. After fixing $k-1$ factors of product $D$, the number of choices for the last is $O(M/(DL))$ by the prime counting estimate and the lower bound $T$. The reciprocal sum of previous tuples is bounded in terms of $u$. By the [prime reciprocal estimate](upper-bound.md#sizes-of-the-parameters), in the exponent variable $v=\log p/L$ these reciprocal weights converge to $dv/v$ on compact intervals of $[1,\infty)$. Products converge by rectangles, with repeated primes contributing $o(1)$ in reciprocal weights. Boundaries of regions cut out by sums of exponents have zero limiting measure.

Thus the convergence in probability of $\log m/L$ permits the range $m/T<d\le m$ to be replaced by $u-1<\log d/L\le u$ with error $o(1)$. Indeed, outside a set of probability $o(1)$ the resulting discrepancies lie in arbitrarily thin fixed boundary strips, and the number of tuples dividing any one $m$ is bounded in terms of $u$. Dividing the ordered count by $k!$ and summing over $k$ gives
$$
 \Pr(S<1)\longrightarrow\int_{\max(1,u-1)}^u\omega(v)\,dv .
$$
Fix $0<\theta<(u-1)/3$. Discard the repeated-prime event above and $|\log m/L-u|>\theta$, of total probability $o(1)$. If $|S-1|\le\theta$ on the remaining event, there must be a nonempty tuple whose exponent sum is within $2\theta$ of $u-1$. Its limiting upper probability tends to zero with $\theta$ by the same count. This proves (2) for finite $u>1$.

### The limit $u=\infty$

Here $L=o(\log Z)$, since in the case $B=o(Z)$ we have $M\le TZ$ eventually. At fixed $I$, Lemma 2 applied to the uniform $A$ and the form $A+BI$ gives the independent model for all primes $p<T$. In this model the product of their powers has probability $\prod_{p<T}(1-1/p)/d$ at each positive integer $d$ supported by these primes, by the geometric valuation laws. Every $d<T$ is supported. Summing $1/d$ below $T$ gives $\Pr(S<1)\to c_0$. Summing over all integers between $T^{1-\theta}$ and $T^{1+\theta}$ bounds the threshold probability by $2c_0\theta+o(1)$. This proves (2) at infinity. $\square$

## 5. Positive starts of height tending to one

*Proof of the rest of part 2.* Suppose $\log M/L\to1$. We have $\max_i|t_i|\le3M=T^{1+o(1)}$. Part 1 therefore gives the lower bound, uniformly for all $A$ by taking the worst choice at each $T$.

For sharpness take $B=1$. Put
$$
 D=\log(3Z/T)+\sqrt L,\qquad Y=\exp(\sqrt{DL}).
$$
Then $D\to\infty$, $D=o(L)$ and $\log Y/D\to\infty$. For $p\le Y$ take the valuations of $A+1+i$, and for $Y<p<T$ take those of $A+i$. For each $p<T$ choose a power $p^k>4Z+1$. The Chinese remainder theorem realizes the choices by a positive $n$, prescribing $n\equiv A+1$ or $A$ respectively modulo $p^k$. The prime weight of the changed range tends to zero.

Outside $o(T)$ positions we have (3) with $t_i=A+i$. In its independent model $\log R_i$ is symmetric, and we claim that $\Pr(|\log R_i|\le D)=o(1)$. For every prime $e^{2D}<p\le Y$ the chance that exactly one of the two consecutive forms is divisible by $p$ is $2/p$. The count $J$ of such events tends to infinity in probability by the prime reciprocal estimate and independence, since its variance is at most its diverging mean. Condition on which events occur, the absolute values of their changes and the contributions at the other primes. The $J$ signs are independent and fair by local symmetry. Each signed term has magnitude greater than $2D$. Sets of positive signs giving a sum in $[-D,D]$ form an antichain, since passing to a proper superset increases the sum by more than $2D$. A uniformly random ordering of the signs gives a chain of initial subsets meeting the antichain at most once. Since a particular subset of size $j$ appears with probability $1/\binom Jj$, the conditional probability is at most $2^{-J}\binom J{\lfloor J/2\rfloor}=o(1)$ as $J\to\infty$. This proves the claim.

By Lemma 2, a fraction $1/2-o(1)$ of the positions have $\log R_i<-D$ and hence $y_i\le3Z e^{-D}=T e^{-\sqrt L}$. Counting these labels by size and all other positions separately proves sharpness. $\square$

## 6. Optimization

*Proof of part 3.* By [Lemma 4 on the function $\omega$](independent-heights.md#3-bounds-at-zero-and-one-upper-hit), $\omega(v)=1/v$ on $[1,2]$ and $\omega(v)\le4/7$ on $[7/4,\infty)$. The integral in (2) is $\log u$ for $1<u\le2$. On $2<u\le 11/4$ its derivative is at most $4/7-1/(u-1)$, strictly negative on the open interval. For $u\ge11/4$ the integral is at most $4/7$. The same bound holds for $c_0$. Indeed for each integer $j\ge3$ take $B=1,n=A,Z=T^j$ and choose increasing $T=T_j$ large enough that the average fraction differs from $G(j)$ by at most $1/j$. Its limit is $G(\infty)$ by the infinite-height case. Thus $G$ has unique minimum $1-\log2$ at $2$. The lower bound at height one is strictly larger as well. Passing to convergent subsequences of $\log M/L$ in $[1,\infty]$ gives both assertions. $\square$

## 7. Completion matrix

These claims are **PROVEN by pen and paper**, with a [separate review](reviews/skeptic-coherent-starts-2026-12-26.md).

| Claim | Argument |
| --- | --- |
| Joint valuation comparison | Lemma 2, truncation in blocks and the Chinese remainder theorem |
| Height-one lower bounds | §3, sieve, parity and spacing |
| Profile for $1<u\le\infty$ | §4, comparison in probability and the count at the threshold |
| Sharp lower bound at positive height one | §5, a unit shift of the small-prime residues |
| Optimal leading constant on average | §6, maximization of the integral and subsequences |

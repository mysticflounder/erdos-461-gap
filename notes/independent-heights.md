# Averaging independent start heights for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound is **CONJECTURED**. This note proves a lower bound on the *average* number of distinct labels when different sets of primes take their residues from independently chosen starts. A particular start in the average may have fewer labels.

Write $L_i=s_T(n+i)$ for $1\le i\le T$. All logarithms are natural. Put $h=\log 2$. Fix $1/2\le a\le1$ and $u\ge1$, and let $r=-\log a$. For positive integers $T\to\infty$, make the following choices.

1. Draw an integer $B$ uniformly from $(T^u,2T^u]$. Use $B$ as the start for every prime $p<T$ with $p\le T^a$.
2. Partition the **upper primes** $T^a<p<T$ into disjoint sets. For each set $j$, draw an integer uniformly from $(X_j,2X_j]$, with $X_j\ge T$. Use it as the start for the primes in that set. All draws, including $B$, are independent. The partition and heights $X_j$ are deterministic and may depend on $T$.

For a prime $p$ assigned a start $b$, prescribe $n\equiv b\pmod{p^e}$ with $p^e>b+T$. This preserves the full exponent of $p$ in each $b+i$. The Chinese remainder theorem gives a nonnegative $n$ with all the prescribed residues. Indeed, if $D$ is the product of these prime powers, for each modulus $m$ choose by Bézout's identity an inverse of $D/m$ modulo $m$. Multiplying each assigned residue by $D/m$ and its inverse, and adding over $m$, gives the desired residues. Take a nonnegative representative.

**Theorem 1 (PROVEN, pen and paper).** For any such choice of $n$,
$$
\frac1T\mathbb E f(n,T)\ \ge\ \frac1T\mathbb E\#\{1\le i\le T:L_i\ge T\}
\ \ge\ 1-h+\frac{r}{200}-o(1).
\tag{1}
$$
The expectation is over the chosen starts. A repeated label divides a nonzero difference of two indices of absolute value less than $T$. This proves the first inequality.

**Theorem 2 (PROVEN, pen and paper).** Bound (1) also holds when the residues of $n$ modulo the upper primes have any joint law independent of $B$ that satisfies (2) below. Let $I$ be uniform on $1,\ldots,T$, independent of the choices. An upper prime $p$ is a *hit* when $p\mid n+I$. Write $x_p=\log p/\log T$. Assume for every fixed continuous $g\ge0$ on $[a,1]^2$ that the expectation over ordered pairs satisfies
$$
\mathbb E\sum_{\substack{p,q\ \mathrm{hits}\\p\ne q}}g(x_p,x_q)
\ \le\ \int_a^1\int_a^1g(x,y)\frac{dx\,dy}{xy}+o(1).
\tag{2}
$$
Any lifts of the upper residues to higher prime powers are allowed. Only divisibility by those primes is used.

## 1. Relation to the upper bound and inputs

**PROVEN (pen and paper).** The [upper construction, Theorem 1](upper-bound.md) gives starts with $f(n,T)/T$ below $1-\log 2$ for every sufficiently large $T$. Its common set of positions for the largest primes is chosen separately from the average over the smaller primes. Theorem 1 here shows that, for a fixed split $a<1$, the average over independent starts stays above $1-\log 2$ by a positive amount in the limit. Theorem 2 identifies a hypothesis on pairs of hits that suffices for the same conclusion. Neither theorem gives a lower bound for the minimum over all choices.

The prime estimates used below are
$$
\pi(y)\ll y/\log y,\qquad
\sum_{b<p\le c}\frac1p=\log\frac{\log c}{\log b}+O(1/\log b)\qquad(c\ge b\ge3),
$$
where $\pi(y)$ counts primes at most $y$. See [the upper-bound proof, equations (6) and (7)](upper-bound.md#sizes-of-the-parameters) and its [review](reviews/skeptic-upper-bound-2026-12-26.md). That proof deduces both from Christian Axler, *New estimates for some functions defined over primes*, [Theorem 1, (1.4)–(1.5)](https://math.colgate.edu/~integers/s52/s52.pdf), numbered Theorem 1.1 in the [preprint](https://arxiv.org/abs/1703.08032).

We first compute the probability that the contribution from $p\le T^a$ lies below a given threshold. Section 3 bounds this probability at the thresholds needed when there are zero or one upper hits. Two hits already give a product above $T$. Section 4 uses (2) to combine the cases.

## 2. The distribution from the first start

**Lemma 3 (PROVEN, pen and paper).** The distribution satisfies (3) below, uniformly in the row and in the threshold parameter $x$.

Put $z=T^a$, $t=1/a=e^r$ and $\lambda=u/a\ge t$. Let $M_i$ be the product of all prime factors $p\le z$ of $B+i$, with multiplicities. When $a=1$, including $T$ itself if prime changes any row probability by at most $O(1/T)$, which we absorb. For $0\le s\le2$ define $\rho(s)=1-\log\max(1,s)$. For $v\ge1$ define
$$
\omega(v)=\sum_{k\ge1}\frac{w^{*k}(v)}{k!},\qquad
w(v)=\frac{\mathbf 1_{v\ge1}}v,
$$
where $w=0$ below 1 and $*$ is convolution on the real line. The sum is locally finite. Uniformly in $1\le i\le T$ and $0\le x\le1$,
$$
\Pr(M_i<T^{1-x})=F_x+o(1),\qquad
F_x=\int_{\max(1,\lambda-t+tx)}^\lambda \omega(v)\rho(\lambda-v)\,dv .
\tag{3}
$$

To check this formula, let $m=B+i\in (T^u,3T^u]$. The probability that a prime above $z$ divides $m$ to exponent at least two is $O(1/z+T^{-u/2})$, by a sum of $1/p^2+O(T^{-u})$ up to $\sqrt{3T^u}$. The number of prime factors above $z$ is bounded by a constant depending on $u,a$, even with repeats. Discarding these square events in bounded sums therefore costs $o(1)$.

Let $R$ be the set of primes above $z$ dividing $m$, and $d_J=\prod_{p\in J}p$. Outside the discarded events the indicator in (3) is
$$
\sum_{\varnothing\ne J\subseteq R}
\mathbf 1_{m/d_J<T^{1-x}} (1-|R\setminus J|).
$$
Omitting at least two factors leaves a cofactor greater than $z^2\ge T$. Omitting one has coefficient zero. If $R$ is empty, $m>T$, so both sides vanish.

Except in a strip of width $\log 3/\log z$ in $v=\log d_J/\log z$, the cutoff here is $v>\lambda-t+tx$. Expand the last factor as $1$ minus a sum over one extra prime. In each term count multiples of the entire product $d\le3T^u$ with probability $1/d+O(T^{-u})$. For each fixed tuple length the number of such tuples is $O_{u,a}(T^u/\log T)$. Indeed, fixing all but the last prime with product $D$, the last has at most $O_a(T^u/(D\log T))$ choices since it exceeds $z$, and the reciprocal prime sum on $(z,3T^u]$ is bounded. Thus the total rounding error is $o(1)$.

By the prime reciprocal estimate in Section 1, reciprocal weights on exponents $y=\log p/\log z$ above 1 converge on compact intervals to $dy/y$. Products converge by taking rectangles then approximating regions bounded by finitely many hyperplanes. Repeated primes in reciprocal weights cost $O_{u,a}(1/z)$. The strip above has mass $o(1)$ uniformly in its center, by subdivision into a fine fixed grid and the continuity of the limiting cumulative distributions of sums. The same reasoning permits the upper cutoff on total exponent $\lambda+\log 3/\log z$ to be replaced by $\lambda$. An unordered $k$-tuple $J$ supplies $w^{*k}(v)\,dv/k!$. The extra prime can have exponent from 1 to $\lambda-v$, so subtraction gives $1-\log\max(1,\lambda-v)=\rho(\lambda-v)$. This proves (3), whose right side is continuous in $x$.

## 3. Bounds at zero and one upper hit

**Lemma 4 (PROVEN, pen and paper).** The function $\omega$ satisfies (4), and the limiting probabilities $F_x$ in (3) satisfy (5) below.

Multiplying each convolution by its argument and using symmetry gives
$$
v\omega(v)=1+\int_1^{v-1}\omega(y)\,dy
$$
with the integral taken as zero for $v\le2$. In particular $\omega(v)=1/v$ on $[1,2]$, $\omega(v)=(1+\log(v-1))/v$ on $[2,3]$, and
$$
\omega(v)\ge1/2\quad(v\ge1),\qquad
\omega(v)\le4/7\quad(v\ge7/4).
\tag{4}
$$
For the lower bound on $[2,3]$ use $\log(v-1)\ge(v-2)/2$. For the upper bound there, the maximum of $1+\log y-4(1+y)/7$ occurs at $y=7/4$ and equals $\log(7/4)-4/7<0$. The first four terms of the exponential series at $4/7$ already exceed $7/4$. For $v\ge3$, write $v\omega(v)=3\omega(3)+\int_2^{v-1}\omega(y)\,dy$ and continue the bounds on successive unit intervals.

Write
$$
H(t)=h+\int_1^t\frac{1-\log s}{1+s}\,ds,\quad
d=\max(0,t+1-\lambda)\in[0,1],\quad
G(b)=\int_b^{7/4}(1/v-4/7)\,dv
$$
for $1\le b\le7/4$, with $G(b)=0$ for $b\ge7/4$. The estimates needed are
$$
F_0\le H(t)-d/10-d^2/12,\qquad
F_x\le(4/7)t(1-x)+G(2-d)\quad(a\le x\le1).
\tag{5}
$$
For the second bound in (5) the integration interval in (3) has length $t(1-x)$ and left endpoint at least $2-d$.

If $t\le\lambda\le t+1$, every $m$ having a prime above $z$ gives $M_i<T$ up to probability $o(1)$. The exceptional prime must lie in $(z,3z]$ and its reciprocal mass tends to zero. As $\lambda\le3$, inclusion and exclusion of one and two such primes gives
$$
F_0=\log\lambda-\tfrac12\int_1^{\lambda-1}
\frac{\log(\lambda-y)}y\,dy,
$$
where the integral is zero when $\lambda\le2$. Triples contribute $o(1)$ even at $\lambda=3$ by the zero volume of the limiting region. These counts use the same tuple estimates as (3). The derivative in $\lambda$ is $(1-\log\max(1,\lambda-1))/\lambda$ by differentiation, using $1/[y(\lambda-y)]=(1/y+1/(\lambda-y))/\lambda$. At $\lambda=t+1$ the value is $H(t)$. The function $s\mapsto(1-\log\max(1,s))/(1+s)$ on $[0,2]$ is at least $1/10$ and has derivative at most $-1/6$ on either side of 1. Integration from $t-d$ to $t$ gives the first bound in (5).

Now let $b=\lambda-t\ge1$. When $1<b<4/3$, differentiation of (3) in $\lambda$ with $t$ fixed gives
$$
\omega(\lambda)-\rho(t)\omega(b)+\int_b^\lambda\omega(v)\rho'(\lambda-v)\,dv
\ \le\ 4/7-3\rho(t)/4-(1-\rho(t))/2<0
$$
by (4) and $\rho(t)\ge1-h>3/10$. By continuity, $F_0\le H(t)$ on $1\le b\le4/3$. When $b\ge4/3$, (3) and (4) give
$$
F_0\le \tfrac47 A(t)+G(4/3)\rho(t-5/12),\qquad
A(t)=\int_0^t\rho(s)\,ds=2t-1-t\log t.
$$
Indeed $v\le7/4$ in the excess integral forces $\lambda-v\ge t-5/12$. We detail the numerical slack. The difference $D(t)=H(t)-4A(t)/7$ has derivative $(1-\log t)(1/(1+t)-4/7)<0$. The tangent $1/(1+s)\ge(16-4s)/25$ at $s=3/2$ gives $H(2)\ge(23+h)/25$, and hence $D(2)>1/40$ since $0.693<h<0.7$. These rational bounds for $h$ follow by summing the first three terms of $2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$ and bounding the tail geometrically. Also $G(4/3)=\log(21/16)-5/21<0.035$ since $1+0.273+0.273^2/2+0.273^3/6>21/16$. If $t\ge7/4$ use $\rho(t-5/12)\le1-\log(4/3)\le5/7$, the latter from $\log y\ge2(y-1)/(y+1)$ for $y\ge1$ by differentiation. If $t\le7/4$ use $D(t)\ge D(2)+(3/10)(4/7-4/11)/4>0.035$. These two estimates give $F_0\le H(t)$ and finish (5).

## 4. Combining the prime sets

**Lemma 5 (PROVEN, pen and paper).** The first moment of the hits converges to $dx/x$ on $[a,1]$ when tested against continuous functions. The independent starts in Theorem 1 satisfy (2).

Let $N$ count upper hits. Their expected counting measure in the variable $x$ converges to $dx/x$ on $[a,1]$ for any law independent of the row $I$. For each fixed residue there are $T/p+O(1)$ hits and there are $O(T/\log T)$ primes. We verify (2) for the ordinary starts in Theorem 1. Conditional on $I$, primes in different sets hit jointly with probability $1/(pq)+O(1/(pT)+1/(qT)+1/T^2)$ by independence, with total error $o(1)$. In the same set $j$, the probability vanishes if $pq>3X_j$, and otherwise it is at most $1/(pq)+O(1/X_j)$. For fixed $p$ in that set the possible $q$ exceed $T^a$ and are at most $3X_j/p$, giving $O_a(X_j/(p\log T))$ choices. Summing over $p$ again costs $o(1)$. The errors remain $o(1)$ when weighted by the bounded function $g$. The double reciprocal sum tends to the integral in (2) by Section 1, with the excluded diagonal contributing $O_g(T^{-a})$. This verifies (2) even when the number of sets grows.

*Proof of Theorems 1 and 2.* By Lemma 5 it suffices to prove Theorem 2. The estimates in Lemma 3 hold at each fixed row, so independence from $B$ permits us to use them after conditioning on $I$ and the hits.

Conditional on $I$ and the upper hits, the chance of a label below $T$ is at most $F_0+o(1)$ for no hits and $F_x+o(1)$ for just one at $x$. Two hits already give a product above $T$. A common upper bound, up to the uniform $o(1)$, is
$$
F_0+\sum_{p\ \mathrm{hit}}(F_{x_p}-F_0)
+\sum_{p<q\ \mathrm{hits}}\left(F_0-\frac{F_{x_p}+F_{x_q}}2\right).
$$
For $N=0,1$ this gives the stated values. For $N=2$ it is the half sum of the two $F$ values. For $N\ge3$ it equals $(1-N+\binom N2)F_0+(3-N)\sum F_{x_p}/2\ge F_0$, since $F_x\le F_0$. The pair kernel is nonnegative. Using (2) and the first moment, the expected fraction below $T$ is bounded up to $o(1)$ by
$$
C F_0+(1-r/2)\int_a^1 F_x\,\frac{dx}x,\qquad C=1-r+r^2/2.
\tag{6}
$$

For $d\le1/4$ the $G$ term in (5) is zero. For $d>1/4$ convexity gives $G(2-d)\le dG(1)<d/7$ by (4)'s logarithm estimate. Thus in (6) the extra contribution from this term is at most $(1-C)d/7$, which is less than $C(d/10+d^2/12)$ when $d>1/4$ because $C\ge 0.545$. Also
$$
\tfrac47 t\int_a^1(1-x)\,\frac{dx}x
=\tfrac47\int_0^r s e^s\,ds\le\tfrac{10}{21}r^2\le r^2/2
$$
by the chord $e^s\le1+s/h$ on $[0,h]$. The derivative of $H(e^r)$ is $(1-r)e^r/(1+e^r)\le (1-r)(1/2+r/4)$, since the derivative of $e^r/(1+e^r)$ is at most $1/4$. Hence (6) is at most
$$
C(h+r/2-r^2/8-r^3/12)+(1-r/2)r^2/2
=h+r\left(1/2-h+(h/2-1/8)r+r^2/24+r^3/48-r^4/24\right).
$$
The parenthesis is below $-1/200$ by $0.693<h<0.7$ and $0\le r<0.7$, using the lower bound on $h$ in the negative term and the upper bounds in all positive terms. This yields (1).

## 5. Completion matrix

All proof obligations in the paper argument are **PROVEN by pen and paper**. The separate Lean rows describe formalization work. No Lean result is used.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| H1 | Simultaneous realization of valuations and uniqueness for labels at least $T$ | PROVEN (paper) | ✅ done | Preamble |
| H2 | Estimate for the sum of $\log p$ over primes up to a bound | PROVEN (published proof) | ✅ done | [Axler, Theorem 1, (1.4)–(1.5)](https://math.colgate.edu/~integers/s52/s52.pdf) |
| H3 | Prime counts and reciprocal prime sums | PROVEN (paper) | ✅ done | [Upper-bound proof, (6) and (7)](upper-bound.md#sizes-of-the-parameters) |
| H4 | Cutoff, squared primes and decomposition by the large factors | PROVEN (paper) | ✅ done | Section 2 |
| H5 | Tuple estimates, limiting integrals and uniformity in (3) | PROVEN (paper) | ✅ done | Lemma 3 |
| H6 | Convolution identity and (4) | PROVEN (paper) | ✅ done | Lemma 4 |
| H7 | Estimates (5) over the full range of heights | PROVEN (paper) | ✅ done | Lemma 4 |
| H8 | First moment and verification of (2) | PROVEN (paper) | ✅ done | Lemma 5 |
| H9 | Conditional bound by the first two moments, giving (6) | PROVEN (paper) | ✅ done | Section 4 |
| H10 | Error terms and numerical bound in (1) | PROVEN (paper) | ✅ done | Section 4 |
| H11 | Theorem 2 and its application to Theorem 1 | PROVEN (paper) | ✅ done | Sections 2–4 |
| H2L | Lean counterpart of Axler's estimate | | ⬜ open | {{NEEDS_RESEARCH}} |
| H3L | Lean counterparts of the prime estimates in Section 1 | | ⬜ open | {{NEEDS_RESEARCH}} |
| HL | Lean counterparts of the remaining paper deductions | | ⬜ open | {{NEEDS_PROOF}} |

## 6. Scope of the result

**PROVEN (pen and paper).** For fixed $1/2\le a\le1$ and $u\ge1$, both averages in (1) have lower limit at least $1-\log 2+(-\log a)/200$ under the hypotheses of either theorem. See the [independent review](reviews/skeptic-independent-heights-2026-12-26.md).

The unrestricted linear lower bound in [Erdős Problem #461](https://www.erdosproblems.com/461) remains **CONJECTURED**. The average leaves open whether exceptional choices of the starts, or upper residues correlated with $B$, give a smaller leading constant in the upper bound.

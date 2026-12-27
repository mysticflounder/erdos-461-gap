# Counts in every residue class for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and notes](https://www.erdosproblems.com/461) · [Erdős Problem #461](https://www.erdosproblems.com/461)

The unrestricted lower bound remains **CONJECTURED**. This note concerns a relaxation. If $U$ is uniform on $T$ consecutive integers, each residue class modulo $q$ has either $\lfloor T/q\rfloor$ or $\lceil T/q\rceil$ representatives. We allow an arbitrary probability law on positive integers and require each expected count to lie between these two integers.

For an integer $T\ge 3$ define
$$
 \Psi_T(y)=
 \begin{cases}
 (y/T)(1+\log(T/y)) & (0<y\le T),\\
 1 & (y>T).
 \end{cases}
$$
All logarithms are natural. The [sieve estimate for a single label](exact-marginals.md#1-relation-to-actual-intervals) gives
$\sum_{i=1}^T\Psi_T(s_T(n+i))\ll f(n,T)$ for every integer $n\ge0$.
The [problem notes](https://www.erdosproblems.com/461#additional-notes) report the lower bound $f(n,T)\gg T/\log T$.

**Theorem 1 (PROVEN, pen and paper).** For every sufficiently large integer $T$ there exists a positive integer-valued random variable $U$ with finite support satisfying both
$$
 \lfloor T/q\rfloor\ \le\ T\mathbb P(U\equiv r\bmod q)\
 \le\ \lceil T/q\rceil
 \qquad(q\ge1,\ r\in\mathbb Z)
 \tag{1}
$$
and
$$
 \mathbb E\Psi_T(s_T(U))\le (\log T)^{-2+o(1)} .
 \tag{2}
$$
Here $q$ ranges over all positive integers, without a size restriction.

A simultaneous test $d_j\mid U+h_j$ for a finite list of positive integers $d_j$ and integer shifts $h_j$ is either impossible or specifies one residue modulo $\operatorname{lcm}_j d_j$. Indeed, if there is one solution, the differences from it of the other solutions are exactly the multiples of that least common multiple. Thus (1) also treats every such list, using the same law for all lists. The score in (2) concerns only the unshifted label.

### Relation to previous bounds

[Floor constraints, Lemma 3](floor-constraints.md#1-a-law-with-one-sided-divisor-errors) provides the starting law for divisibility at residue zero. We use its two measures before reducing the support. To obtain all the other residues we randomize an integer subject to a prescribed greatest common divisor. The extra issue is that the two bounds in (1) can coincide or one of them can be arbitrarily close to $T/q$. We arrange exact probabilities throughout a neighborhood of these cases.

[Joint divisor tests, Theorem 1](joint-tests.md) gives exact compatible probabilities for a prescribed set of $T^{o(1)}$ distinct shifts in $\{0,\ldots,T\}$ and divisors at most $T$ with all prime factors below $T$. It gives vanishing tails at all the prescribed shifts. Here the count bounds allow rounding, the shifts and divisors are unrestricted, and our small score is required at one position. Section 5 gives the resulting limitation on signed combinations of tests.

## 1. The starting law

Throughout the argument write
$$
 \ell=\log T,\qquad K=\log\ell,\qquad \delta=K^3/\ell.
$$
Choose $N$ to be the smallest even integer at least $(1+\delta/3)T$. For large $T$ we have
$$
 1+\delta/3\le N/T\le1+\delta/2 .
$$
For parameters at $N$ put
$$
 \ell_N=\log N,\quad K_N=\log\ell_N,\quad W_N=\log K_N,\quad
 \delta_N=K_N^3/\ell_N,\quad
 a=2K_N/\ell_N,\quad
 R=\exp(K_N-25W_N^{13}),\quad X=R\exp(W_N^3+12W_N^{13}).
$$
In particular $\delta_N/\delta\to1$, $\log R\ge W_N^{11}$ eventually, $X\to\infty$, $X\le2\ell$ eventually, and $R=\ell^{1-o(1)}$.

Let $D=\operatorname{lcm}(1,\ldots,N)$. We use [Lemma 3 and §6 of the floor constraints proof](floor-constraints.md#6-the-two-measures-and-their-score) with window parameter $N$ and $A=2$. The [audit of that construction](reviews/skeptic-floor-constraints-2026-12-26.md) checks both measures. The random label $F$ divides $D$. The first measure is supported on integers at most $N$. The second has mass $C N^{-a}$, where $1-a\le C\le1-a/2$. After normalization it has independent prime exponents, with probability $p^{-j(1-a)}$ of exponent at least $j$ for $p<N$ and $0\le j\le v_p(D)$. Since $N$ is composite, these primes cover $D$. The estimate for the combined measure is
$$
 \mathbb E\min(1,F/N)\ll \frac{K_N}{\ell_N R}\le \ell^{-2+o(1)} .
 \tag{3}
$$

For $v\mid D$ define $\Delta(v)=1-v\mathbb P(v\mid F)$. The properties we need are
$$
\begin{aligned}
 &0\le\Delta(v)\ll K^2/\ell &&(v\le N),\\
 &\Delta(v)=0 &&\left(v\le N,\quad N/v\ge X\ \text{or}\
       \operatorname{dist}(N/v,\mathbb Z)\le\delta_N N/v\right),\\
 &\Delta(v)=1-C(N/v)^a &&(v>N).
\end{aligned}
\tag{4}
$$
The first two assertions for $v<N$ use $0\le G\le1+\log R$ and the zero set of $G$ in that lemma. At $v=N$, §6 gives first-measure mass $aP(1)/N$ at $N$, in its notation. The transform there gives $P(1)=H(1)-G(1)=(1-C)/a$ because $G(1)=0$. The second measure gives $C/N$ to multiples of $N$, so $\Delta(N)=0$. For $v>N$ only the independent exponents contribute, giving divisibility probability $CN^{-a}v^{-(1-a)}$. In particular $0\le\Delta(v)\le1$ on all divisors of $D$.

## 2. A finite lift

Conditionally on $F$, choose $U_0$ uniformly in
$$
 \{u\in\{1,\ldots,D\}:\gcd(u,D)=F\}.
$$
This set contains $F$. Independently draw $J$ uniformly in $\{0,\ldots,B-1\}$ with $B=\operatorname{lcm}(1,\ldots,2T)$, and take
$$
 U=U_0+DJ .
$$
This positive integer has finite support and $\gcd(U,D)=F$.

Given a modulus $q$ put $q_0=\gcd(q,D)$ and $s=q/q_0$. The congruence $U\equiv r\bmod q$ requires $U_0\equiv r\bmod q_0$. Under this requirement it imposes a single class on $J$ modulo $s$, since $\gcd(D/q_0,s)=1$. For $s=1$ this imposes no restriction. For $s>2T$ the probability is at most $1/s+1/B<1/T$ for large $T$, by counting in the $B$ consecutive choices for $J$. In this case $q>T$, so (1) holds. For $s\le2T$ we have $s\mid B$, giving
$$
 q\mathbb P(U\equiv r\bmod q)=q_0\mathbb P(U_0\equiv r\bmod q_0).
 \tag{5}
$$

Write $g=\gcd(r,q_0)$, $Q=q_0/g$. Let $\varphi$ be Euler's totient, $\mu$ the Möbius function and $\operatorname{rad}Q$ the product of the distinct primes in $Q$. The law of $U_0\bmod D$ is invariant under multiplication by any unit modulo $D$. Each unit modulo $q_0$ lifts to a unit modulo $D$ by requiring residue $1$ at primes in $D$ missing from $q_0$ and using the Chinese remainder theorem. The units modulo $q_0$ act transitively on residues with gcd $g$. Indeed, after dividing by $g$ the residues are units modulo $Q$, and their ratio lifts to a unit modulo $q_0$ by the same argument. There are $\varphi(Q)$ such residues. Inclusion and exclusion gives
$$
 \varphi(Q)\mathbb P(U_0\equiv r\bmod q_0)
 =\mathbb P(\gcd(U_0,q_0)=g)
 =\sum_{m\mid\operatorname{rad}Q}\mu(m)\mathbb P(gm\mid F).
$$
For $Q=1$ the sum consists of $m=1$ and $\varphi(1)=1$. This also covers $q_0=1$. For $s\le2T$, (5) and $\sum_{m\mid\operatorname{rad}Q}\mu(m)/m=\varphi(Q)/Q$ yield
$$
 \left|q\mathbb P(U\equiv r\bmod q)-1\right|
 \le\frac Q{\varphi(Q)}
     \sum_{m\mid\operatorname{rad}Q}\frac{\Delta(gm)}m .
 \tag{6}
$$

## 3. Rounding for every residue class

We verify (1) in the remaining case $s\le2T$. The sum in (6) with every deficit replaced by $1$ gives
$$
 M(Q)=\frac Q{\varphi(Q)}
 \sum_{m\mid\operatorname{rad}Q}\frac1m
 =\prod_{p\mid Q}\frac{p+1}{p-1}.
$$
We use the bounds
$$
 M(Q)\ll(1+\log\log(3Q))^2,\qquad
 M(Q)\ll \ell^2\quad(Q\mid D).
 \tag{7}
$$
For $y\ge3$ the sum of $1/p$ up to $y$ is $\log\log y+O(1)$ by [the prime sum estimate (7)](upper-bound.md#sizes-of-the-parameters). Since $\log((p+1)/(p-1))=2/p+O(1/p^2)$, the product over all primes up to $y$ is $O((\log y)^2)$. Taking $y=N$ gives the second bound. For the first, take $y=\max(3,\log(3Q))$. At most $\log Q/\log y$ prime divisors exceed $y$, so their logarithmic contribution is $O((\log Q)/(y\log y))=O(1)$. This also gives (7) for the empty product.

### Moduli up to $2T$

If $q\le2T$, then $gm\le2T$ in (6). By (4), $\Delta(gm)\ll K^2/\ell$ throughout, since for $v>N$ in this range
$$
 1-C(N/v)^a\le (1-C)+a\log(v/N)\le a(1+\log 2).
$$
Moreover, nonzero terms require $gm>N/X$, hence $m>Q/(2X)$ because $gQ=q_0\le2T$. Uniformly in $Q$,
$$
 \frac Q{\varphi(Q)}
 \sum_{\substack{m\mid\operatorname{rad}Q\\m>Q/(2X)}}\frac1m=o(K).
 \tag{8}
$$
For $Q\le X^4$ use (7) and $X\le2\ell$ to bound the left side by $O((1+\log K)^2)=o(K)$. For $Q>X^4$ there are at most $2\sqrt Q$ divisors by pairing each with its complement. The left side is at most $4XM(Q)/\sqrt Q$, which tends uniformly to zero since $X<Q^{1/4}$ and $X\to\infty$. Thus (6) gives
$$
 |q\mathbb P(U\equiv r\bmod q)-1|=o(\delta)
 \qquad (q\le 2T).
 \tag{9}
$$

Write $x=T/q$. If $\operatorname{dist}(x,\mathbb Z)>\delta x/4$, then (9) places the expected count between the neighboring integers for large $T$. Otherwise there is an integer $b\ge1$ with $|x-b|\le\delta x/4$, as $x>0$ and $\delta/4<1$. Every $v=gm$ in (6) divides $q$. We have
$$
 \left|\frac Nv-b\frac qv\right|
 \le \frac qv\left(\frac{N-T}q+|x-b|\right)
 \le \frac{3\delta}4\frac Tv
 \le \delta_N\frac Nv .
$$
Also $N/q=(N/T)x\ge(1+\delta/3)b/(1+\delta/4)>1$, so $v\le N$. Since $bq/v$ is an integer, all the deficits vanish by (4). The expected count is exactly $x$, including when $q\mid T$.

### Larger moduli

For $2T<q\le T\ell^3$, (4) gives $\Delta(v)\ll K^2/\ell$ for all $v\mid q_0$, using $\log(v/N)\le3K$ when $v>N$. By (7), $M(Q)\ll K^2$. Hence the right side of (6) is $O(K^4/\ell)=o(1)$. Multiplying the probability by $T$ gives at most $(1+o(1))T/q<1$. For $q>T\ell^3$, use $\Delta(v)\le1$ and $Q\mid D$ in (6) and (7) to get an expected count $O(T\ell^2/q)=o(1)$. Both ranges have endpoints $0$ and $1$. This completes (1).

## 4. The score at the unshifted integer

For each prime $p<T$, let $e_p$ be its exponent in $D$. The event $p^{e_p+1}\mid U$ requires $p^{e_p}\mid F$ and then one residue of $J$ modulo $p$. This residue has probability $1/p$ because $p\mid B$. By (4), the probability that any such exponent exceeds its cap is at most
$$
 \sum_{p<T} p^{-e_p-1}\ll N^{-1/2}.
 \tag{10}
$$
For $p\le\sqrt N$ each summand is below $1/N$ by maximality of the prime power. For the remaining primes bound by the sum of $m^{-2}$ over integers $m>\sqrt N$. Outside this exceptional event $s_T(U)\mid F$.

Put $Z=\min(1,F/T)$ and $b(z)=z(1-\log z)$ for $0<z\le1$, with $b(0)=0$. This function is increasing and concave by differentiation. By (3),
$$
 \mathbb E Z\le (N/T)\mathbb E\min(1,F/N)\le\ell^{-2+o(1)} .
$$
Since $\Psi_T(F)=b(Z)$ and $\Psi_T\le1$, (10) and Jensen's inequality give
$$
 \mathbb E\Psi_T(s_T(U))
 \le O(N^{-1/2})+b(\mathbb E Z)
 \le\ell^{-2+o(1)} .
$$
For the last bound use monotonicity at an upper bound $\ell^{-2+\epsilon_T}$ with $\epsilon_T\to0$. The factor $1+(2-\epsilon_T)\log\ell$ is $\ell^{o(1)}$. This ends the argument for Theorem 1.

## 5. A bound on signed combinations of tests

**Corollary 2 (PROVEN, pen and paper).** Fix $T$. Let $w$ be a nonnegative function on positive integers such that, for each label $k$ and every interval,
$$
 w(k)\,\#\{1\le i\le T:s_T(n+i)=k\}\le1
 \qquad(k\ge1,\ n\ge0).
 \tag{11}
$$
Choose finitely many real coefficients $c_{q,r}$ indexed by positive integers $q$ and residues $r\bmod q$. Assume the pointwise inequality
$$
 \sum_{q,r} c_{q,r}\mathbf1_{\{u\equiv r\bmod q\}}
 \le w(s_T(u))\qquad(u\in\mathbb Z_{>0}).
 \tag{12}
$$
Define
$$
 B_T=\sum_{c_{q,r}>0} c_{q,r}\lfloor T/q\rfloor+
     \sum_{c_{q,r}<0} c_{q,r}\lceil T/q\rceil .
$$
Then $B_T\le f(n,T)$ for every $n\ge0$, and uniformly over all these choices
$$
 B_T\le T(\log T)^{-2+o(1)} \qquad(T\to\infty).
 \tag{13}
$$

**Argument.** Summing (12) over the interval gives the first assertion. The count bounds give $B_T$ as a lower bound on the sum on the left. On the right, each distinct label contributes at most one by (11).

To bound what this procedure can give, we first show that
$$
 w(k)\ll \Psi_T(k)
 \qquad\text{whenever all prime factors of }k\text{ are below }T.
 \tag{14}
$$
For such $k$ the interval at $n=k-1$ contains an occurrence since $s_T(k)=k$, so $w(k)\le1$. This suffices for $k>T$ and for bounded $m=\lfloor T/k\rfloor$ when $k\le T$. For large $m$ let $\mathcal A$ be the primes in $(m/2,m]$. By [the prime count (6)](upper-bound.md#sizes-of-the-parameters), $|\mathcal A|\gg m/\log m$. For each prime $p\le m/2$ none of these offsets is zero modulo $p$. For $p>m/2$ we have $|\mathcal A|\le\lceil m/2\rceil$ and in fact $|\mathcal A|<p$ for large $m$, since the same prime estimate gives $|\mathcal A|=O(m/\log m)$. Thus modulo every $p<T$ there is a residue avoiding all $-j$ with $j\in\mathcal A$. Choose a nonnegative integer $b$ with these residues by the Chinese remainder theorem. At start $n=kb$ we have
$$
 1\le kj\le T,\qquad s_T(n+kj)=s_T(k(b+j))=k
 \qquad(j\in\mathcal A).
$$
Consequently (11) gives $w(k)\ll (\log m)/m\ll \Psi_T(k)$, using $m\le T/k<m+1$. This proves (14).

Finally (1) bounds the signed combination from below when averaged against the law in Theorem 1. By (12), (14) and (2),
$$
 B_T\le T\sum_{q,r}c_{q,r}\mathbb P(U\equiv r\bmod q)
 \le T\mathbb E w(s_T(U))
 \ll T\mathbb E\Psi_T(s_T(U))\le T(\log T)^{-2+o(1)} .
$$
This allows a constant term through $q=1$. Each simultaneous divisibility test described after Theorem 1 is also available in (12) through one residue, with impossible tests contributing zero.

## 6. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Starting law and its two measures | PROVEN (pen and paper) | ✅ done | [Floor constraints, Lemma 3 and §6](floor-constraints.md#1-a-law-with-one-sided-divisor-errors) |
| Prime counts and reciprocal sums | PROVEN (pen and paper) | ✅ done | [Upper bound, (6) and (7)](upper-bound.md#sizes-of-the-parameters) |
| Sieve bound for the comparison with intervals | PROVEN (pen and paper) | ✅ done | [Exact marginals, Proposition 2](exact-marginals.md#1-relation-to-actual-intervals) |
| Choice of $N$, endpoints and extended deficits | PROVEN (pen and paper) | ✅ done | §1, (4) |
| Finite lift and residue formula | PROVEN (pen and paper) | ✅ done | §2, (5) and (6) |
| Uniform estimates and integer rounding | PROVEN (pen and paper) | ✅ done | §3, (7)–(9) |
| Uncapped score and Theorem 1 | PROVEN (pen and paper) | ✅ done | §4, (10) and Jensen's inequality |
| Label weights and Corollary 2 | PROVEN (pen and paper) | ✅ done | §5, (11)–(14) |
| Uniform linear bound for intervals | CONJECTURED | ⬜ open | Outside the relaxation |

The [independent audit](reviews/skeptic-all-residues-2026-12-26.md) covers the pen-and-paper argument. Its Lean formalization, including the cited inputs, remains open.

## 7. Scope and remaining questions

The obstruction in (13) applies to the pointwise inequality (12), the individual contribution bounds (11) and separate use of the two endpoints in (1). It leaves open whether one can recover the reported lower bound by coupling the counts more tightly. First, one can require the counts to be integers and to arise from a single translate of the interval. Second, one can test several shifted scores together, while (2) controls just one. The original linear bound remains **CONJECTURED**. {{NEEDS_RESEARCH}}

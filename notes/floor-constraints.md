# Floor constraints and residue classes in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and notes](https://www.erdosproblems.com/461) · [Erdős Problem #461](https://www.erdosproblems.com/461)

The uniform linear bound remains **CONJECTURED**. Theorem 1 concerns what the individual count and spacing bounds can force for real weights. Theorem 2 gives a sufficient condition for an array of integer labels to agree with an actual interval at most positions. The first theorem supplies no such array.

Let $T\ge2$ be an integer and let $\mathcal L_T$ consist of the positive divisors of $\operatorname{lcm}(1,\ldots,T)$ all of whose prime factors are below $T$. For a random positive integer $F$ define
$$
S_T(F)=\mathbb E\min(1,F/T),\qquad
\ell=\log T,\quad K=\log\ell,\quad U=\log K.
$$
The last two logarithms are used only for large $T$. All logarithms without a subscript are natural.

**Theorem 1 (PROVEN, pen and paper).** For every sufficiently large $T$ and every real $R$ in the range
$$
U^{11}\le\log R\le K-25U^{13},
$$
there is a probability law $F$ on $\mathcal L_T$ with
$$
|\operatorname{supp} F|\asymp T/R,\qquad S_T(F)\asymp K/(\ell R).
$$
For every integer $1\le d<T$, with $x=T/d$, one has
$$
\lfloor x\rfloor\le T\mathbb P(d\mid F)\le x,\qquad
0\le 1-d\mathbb P(d\mid F)\ll K^2/\ell .
$$
The last difference is zero whenever $x\ge X=R\exp(U^3+12U^{13})$ or $\operatorname{dist}(x,\mathbb Z)\le\delta x$ with $\delta=K^3/\ell$. At individual labels the same law satisfies
$$
\max_{k\le T} k(1+\log(T/k))\mathbb P(F=k)=1/e+o(1),
\qquad \sup_{k>T} T\mathbb P(F=k)=o(1).
$$
All the estimates are uniform in $R$. In particular, choosing $R=\ell\exp(-25U^{13})$ gives
$$
|\operatorname{supp} F|\le T(\log T)^{-1+o(1)},\qquad
 S_T(F)\le(\log T)^{-2+o(1)}.
$$

For a spatial comparison, assign a label $l_i\in\mathcal L_T$ to each $1\le i\le T$, and write $g$ for the number of distinct assigned labels. Let $q$ run over prime powers $p^j\le T$ with $p<T$ and $j\ge1$. Write
$$
\begin{aligned}
 A_q&=\{i:q\mid l_i\},& s_q&=|A_q|,\\
 R_q(r)&=\{1\le i\le T:i\equiv r\bmod q\},&
 e_q&=\min_{r\bmod q}|A_q\triangle R_q(r)|,\\
 C_q&=\#\{(i,j)\in A_q^2:q\nmid i-j\},&
 V&=\sum_q(q/T) C_q,\qquad \Delta=\sum_q(T/q-s_q).
\end{aligned}
$$
The symbol $\triangle$ denotes symmetric difference. The deficit $\Delta$ is signed.

**Theorem 2 (PROVEN, pen and paper).** For any such assignment some integer $n\ge0$ satisfies
$$
\#\{1\le i\le T:s_T(n+i)\ne l_i\}
\ \le\ 3\sum_q e_q+\lfloor\log_2 T\rfloor
\ \ll\ \max(\Delta,0)+V+T/\log T .
$$
In particular
$$
f(n,T)\le g+O\big(\max(\Delta,0)+V+T/\log T\big).
$$

### Why the distinctions matter

**PROVEN (pen and paper).** For an actual interval, take $I$ uniform on its $T$ positions and put $L=s_T(n+I)$. For $d<T$ the divisibility event $d\mid L$ is $I\equiv-n\bmod d$. Its count is either $\lfloor T/d\rfloor$ or $\lceil T/d\rceil$. A label $k$ occurs only at positions in one residue class modulo $k$, so $\mathbb P(L=k)\le\lceil T/k\rceil/T$. Theorem 1 meets the resulting closed intervals for the counts and all these individual upper bounds for large $T$. Real weights may give noninteger counts. In particular the upper bound $x$ in Theorem 1 is a feature of that construction and is not imposed on actual intervals.

The [weighted window argument](weighted-windows.md) shows $S_T(L)\le 2 f(n,T)/T$ for uniform positions and constructs real-weight laws with small scores under monotone error bounds. An error of at most $1/T$ in a divisibility probability alone may violate the integer endpoints, for example when $T/d$ is integral. Theorem 1 respects both endpoints and also reduces the support. Since $U^{13}=o(K)$, its upper endpoint choice of $R$ rules out deducing any lower bound of order $T/(\log T)^{1-\epsilon}$ for support, for fixed $\epsilon>0$, from those relaxed constraints. This does not rule out improvements over the [reported order $T/\log T$](https://www.erdosproblems.com/461#additional-notes) by factors of size $(\log T)^{o(1)}$.

The rest of the proof first modifies the [fractional divisor construction](divisor-marginals.md) in a way that keeps exact divisibility probabilities near integer ratios. Sections 7 and 8 reduce its support by changing the weights in one component. Section 9 proves the independent statement about positions.

## 1. A law with one-sided divisor errors

**Lemma 3 (PROVEN, pen and paper).** Let $T$ be a sufficiently large integer. Set $\ell=\log T$, $K=\log\ell$, $U=\log K$. Choose $2\le A\le10$ and $R$ with
$$
 U^{11}\le\log R\le K-25U^{13}.
$$
Put $a=AK/\ell$, $s=1-a$, $\delta=K^3/\ell$ and $X=R\exp(U^3+12U^{13})$. There is a finite law of a positive integer $F$ with all prime factors below $T$ such that, for $1\le d<T$ and $x=T/d$,
$$
 \begin{aligned}
 \lfloor x\rfloor&\le T\mathbb P(d\mid F)\le x,\\
 1-d\mathbb P(d\mid F)&=aG(x),\qquad 0\le G(x)\le 1+\log R.
 \end{aligned}
 \tag{1}
$$
The function $G$ in (6) vanishes when $x\ge X$ or $\operatorname{dist}(x,\mathbb Z)\le\delta x$. In particular, (1) then gives equality at the upper endpoint.

The law is a sum of two nonnegative measures. The first is supported on $O(T/R)$ integers at most $T$. The second has mass $\epsilon=C(a)\ell^{-A}$, where $1-a\le C(a)\le1-a/2$ is the constant in Lemma 2 of the [divisor construction](divisor-marginals.md). After normalization the second measure is the law of
$$
 V=\prod_{p<T}p^{\min(V_p,v_p(L))},\qquad
 L=\operatorname{lcm}(1,\ldots,T),\qquad
 \mathbb P(V_p\ge j)=p^{-js}\quad(j=0,1,\ldots),
$$
with independent nonnegative integer exponents $V_p$ indexed by primes. Before any support reduction,
$$
 \mathbb P(d\mid V)=d^{-s}\quad(1\le d<T),\qquad
 \mathbb E\min(1,F/T)\asymp\frac{K}{\ell R}.
 \tag{2}
$$
All bounds are uniform in $A$ and $R$. One can also preserve (1) and the upper bound in (2) on at most $T-1$ labels, without requiring the decomposition to persist.

*Proof.* Write $C=C(a)$. For $y\ge1$ put $H(y)=(1-Cy^{-a})/a$ and set $H(y)=0$ below $1$. For any function $h$ vanishing below $1$ define
$$
 (\mathcal M h)(x)=\sum_{m\le x}\frac{\mu(m)}m h(x/m),\qquad B(x)=(\mathcal M H)(x),
$$
where $\mu$ denotes the Möbius function. The first measure will use $\mathcal M(H-G)$ in place of $B$. To verify its nonnegativity we first need uniform bounds on $B$. We show that for some absolute $c>0$,
$$
 \begin{aligned}
 0\le B(x)&\le 2 &&(1\le x\le T),\\
 B(x)&\ge c &&(1\le x\le e^{\sqrt\ell}),\\
 B(x)&\ge \tfrac12\ell^{-10} &&(e^{\sqrt\ell}\le x\le T).
 \end{aligned}
 \tag{3}
$$

We use the quantitative Möbius estimate of Lee and Leong, Theorem 1.1, equation (10), quoted in the proof of Lemma 2 of [weighted windows](weighted-windows.md). Absorbing the factor $\log z$ in the exponential and increasing the constant on a bounded interval gives
$$
 M(z)=\sum_{m\le z}\mu(m)\ll z e^{-c\sqrt{\log z}}\qquad(z\ge1).
$$
Here and below $c$ may decrease between bounds. In particular
$$
 W(v)=\sum_{m\le e^v}\frac{\mu(m)}m\ll e^{-c\sqrt v}\qquad(v\ge0).
 \tag{4}
$$
Indeed the series $\sum_m\mu(m)/m$ converges by partial summation. Its value is zero because $\sum_m\mu(m)m^{-\sigma}=1/\zeta(\sigma)\to0$ as $\sigma\downarrow1$. The passage to the limit follows by writing the series as $\sigma\int_1^\infty M(z)z^{-\sigma-1}\,dz$ and using the displayed bound for domination. The tail at $e^v$ is bounded by $O(e^{-c\sqrt v}+\int_v^\infty e^{-c\sqrt u}\,du)$, which gives (4) after decreasing $c$.

The power-sum identity in the proof of Proposition 3 of the [divisor construction](divisor-marginals.md) gives, for real $x\ge1$,
$$
 B(x)=x^{-a}+E_a(x),\qquad
 E_a(x)=\frac1x\sum_{m\le x}\mu(m)u_a(x/m).
$$
Here $u_a(y)=y g_a(y)$ is the function of Lemma 2 there. The identity comes from grouping products $mj$ in the power sums, so it holds for our varying $a$. For $0<a\le1/2$, that lemma gives $|u_a(y)|\le1$, with a uniform strict gap below $1$ on each fixed compact interval. The derivative between integers has absolute value at most $2$ and every jump has size $1$.

For large $x$ put $Z_0=(\log x)^{24}$. Terms with $m\le x/Z_0$ in $E_a$ cost at most $1/Z_0$. On the remaining range the weights $u_a(x/m)$ have variation $O(Z_0)$. Since $M(z)\ll z/(\log z)^{50}$ for large $z$ and $\log(x/Z_0)\ge(\log x)/2$ eventually, summation by parts bounds the remaining terms by $O(Z_0(\log x)^{-50})$. Thus $E_a(x)\ll(\log x)^{-24}$ uniformly. For $e^{\sqrt\ell}\le x\le T$ the error is $O(\ell^{-12})$ while $x^{-a}\ge\ell^{-A}\ge\ell^{-10}$. For $x\le e^{\sqrt\ell}$ we have $x^{-a}=1-o(1)$ uniformly. Use $|E_a|\le1/2$ above a sufficiently large fixed threshold and the compact-interval gap below that threshold. Together with $|E_a|\le1$ throughout, this proves (3).

We will use a consequence that controls a weighted integral of $W$ even for bounded $v$,
$$
 I(v)=\int_0^v W(u)\,du\ge c(1-e^{-v})\qquad(v\ge0).
 \tag{5}
$$
For this purpose take $A=2$ and a subsequence $T\to\infty$ along which $(1-C)/a$ tends to $h\in[1/2,1]$. For fixed $y\ge1$, $H(y)\to h+\log y$. The finite sum $B(e^v)$ therefore tends to $hW(v)+I(v)$ for each fixed $v\ge0$, since integrating $W$ gives the weight $v-\log m$ on each term with $m\le e^v$. By (3) the limit is at least $c$. The function $I$ is locally absolutely continuous with $I'=W$ almost everywhere and $I(0)=0$. Multiplying $I+hI'\ge c$ by $e^{v/h}$ and integrating gives $I(v)\ge c(1-e^{-v/h})$, proving (5).

## 2. Removing mass near the cutoff

Define
$$
 Y=R e^{U^3},\qquad D=12U^{13},\qquad X=Ye^D,\qquad \lambda=U^{-12}.
$$
In particular $X\le\ell\exp(-12U^{13})$ for large $T$. For $y\ge1$ set
$$
 \begin{aligned}
 J(y)&=H(y)-H(y/R),\\
 G_0(y)&=J(y)\exp\big(-\lambda(\log(y/Y))_+\big),\\
 G(y)&=G_0(y)\mathbf1_{\{y<X\}}\mathbf1_{\{\operatorname{dist}(y,\mathbb Z)>\delta y\}},
 \end{aligned}
 \tag{6}
$$
where $t_+=\max(t,0)$. Extend all three functions by zero below $1$. We have
$$
 0\le G\le G_0\le J\le H(R)\le1+\log R\ll K.
$$
Indeed $H$ increases and $H(y)\le1+\log y$ for $y\ge1$. For $y\ge R$ the expression $J(y)=C(R^a-1)y^{-a}/a$ is decreasing. On $[R,Y]$ it is $(1+o(1))\log R$ uniformly, since $a\log Y=o(1)$ and $C\to1$.

The required nonnegativity is
$$
 P(x)=B(x)-\mathcal M G(x)\ge0\qquad(1\le x\le T).
 \tag{7}
$$
For $x<R$ all of $H(x)$ is removed except in the indicated neighborhoods of integers. For $x\ge R$ we will retain the positive contribution $B(x/R)$ and bound the cost of the modifications to $J$.

First consider the cutoff at $X$. Terms with $y=x/m\ge X$ in $\mathcal M G_0(x)$ have weights $G_0(x/m)$ monotone in $m$ on $m\le x/X$ and bounded by $O(Ke^{-\lambda D})=O(K^{-11})$. By (4) and summation by parts, discarding all these terms changes the transform by $O(K^{-11})$. For $x\le Y$ no terms are discarded.

## 3. The exponential taper

For $x\le Y$ the identity $G_0(y)=J(y)$ for $y\le x$ gives $B(x)-\mathcal M G_0(x)=B(x/R)$, with $B$ zero below $1$. We show that
$$
 B(x)-\mathcal M G_0(x)\ge B(x/R)-o(1)\qquad(Y\le x\le e^{\sqrt\ell}).
 \tag{8}
$$
For $z\ge0$ let $b(e^z)=e^{-az}(1-e^{-\lambda z})$ and let $b$ vanish below $1$. Then $J(y)-G_0(y)=J(Y)b(y/Y)$. Put $v=\log(x/Y)$. Since $b(1)=0$, integrating the derivative of $b(e^z)$ in the finite transform gives
$$
 \mathcal M b(e^v)
 =(a+\lambda)e^{-(a+\lambda)v}\int_0^v e^{(a+\lambda)u}W(u)\,du
 -a\int_0^v e^{-a(v-u)}W(u)\,du .
$$
The last term is $O(a)$ by (4). For $0\le v\le D$ the first term is nonnegative for sufficiently large $T$. For $v\le1$ this uses $W(u)\ge1/2$ on $[0,1]$. For $1\le v\le D$ the first integral is $I(v)+O(a+\lambda)$. Indeed $(a+\lambda)\sqrt D=o(1)$, so (4) bounds the absolute error by
$$
 O\left((a+\lambda)\int_0^\infty u e^{-c\sqrt u/2}\,du\right).
$$
Now (5) supplies a positive lower bound independent of $v$ on $[1,D]$. For $v>D$ split the first integral at $v/2$. Including its prefactor, the absolute contribution is
$$
 O\left((a+\lambda)\left(e^{-\lambda D/2}+\int_{D/2}^\infty|W(u)|\,du\right)\right)=o(1/K).
$$
Since $Ka=o(1)$ and $J(Y)\ll K$, the extra term $J(Y)\mathcal M b(x/Y)$ is bounded below by $-o(1)$. This proves (8).

## 4. Neighborhoods controlled by a single integer

We first record three bounds on the divisors of $1\le n\le2\ell^3$. With $\theta=1/(10U)$ and $\varphi$ Euler's totient function,
$$
 \sum_{m\mid n}\frac{|\mu(m)|}{m^{1-\theta}}\ll U^4,\qquad
 \frac{\varphi(n)}n\gg U^{-4},\qquad
 \sum_{m\mid n}\frac{|\mu(m)|\log m}{m^{1-a-\lambda}}\ll U^5.
 \tag{9}
$$
The first sum is the product of $1+p^{-1+\theta}$ over primes dividing $n$. There are $O(K)$ such primes, so those above $K^2$ contribute $O(1/K)$ to the logarithm of the product. For $p\le K^2$ we have $p^\theta\le e^{1/5}$ and
$$
 \sum_{p\le K^2}\frac1p
 \le e\log\zeta(1+1/(2U))\le e\log(1+2U).
$$
The first inequality uses $p^{1/(2U)}\le e$ and the Euler product, the second integral comparison. Since $e^{6/5}<4$, this gives the first bound in (9). For the second use $(1-1/p)^{-1}=(1+1/p)/(1-1/p^2)$ and $\prod_p(1-p^{-2})^{-1}=\zeta(2)$. The third uses $m^{a+\lambda}\log m\ll U m^\theta$, since $a+\lambda\le\theta/2$ eventually.

Suppose $1\le x<1/(3\delta)$. Each term with $m\le x$ suppressed by the distance condition in (6) satisfies $|x-mj|\le\delta x<1/3$ for some integer $j\ge1$. If any such terms occur, the integer $N=mj$ is unique and the suppressed terms after the cutoff are exactly those with $m\mid N$, $m\le x$ and $x/m<X$. Thus the amount to add back to $B-\mathcal M G_0$ for the distance condition is
$$
 Q(x,N)=\sum_{\substack{m\mid N\\m\le x}}\frac{\mu(m)}m G_0(x/m)
$$
up to an error $O(K^{-11}U^4)=o(1)$ from $x/m\ge X$, using (9). This error vanishes when $x<X$. Set $Q=0$ if no such $N$ exists.

**The case $x<R$.** Here $Q\ge0$. To see this, use the formula $\widetilde H(y)=(1-Cy^{-a})/a$ also for $y$ just below $1$. The complete divisor sum with this formula is
$$
 \sum_{m\mid N}\frac{\mu(m)}m\widetilde H(x/m)
 =\frac1a\left(\frac{\varphi(N)}N-Cx^{-a}\prod_{p\mid N}(1-p^{a-1})\right)
 \ge\frac{\varphi(N)}N H(x).
$$
Every factor $1-p^{a-1}$ is at most $1-1/p$. When $x<N$ the complete sum includes one extra term with $m=N$, since $|N-x|<1/3$. We have $0\le\widetilde H(x/N)\le H(x)$ because $x/N\ge1/(1+\delta)$, $C\le1-a/2$ and $(1+\delta)^a\le1+a\delta$. Omitting this term costs at most $H(x)/N$, which is covered by the preceding lower bound.

**The case $R\le x\le Y$.** Here too $Q\ge0$. Use the complete divisor sum with $G_0=0$ below $1$. For $m\ge2$ we have $|G_0(x/m)-G_0(x)|\ll\log m$. In fact $G_0=J$ on this range of arguments, and each copy of $H$ in $J$ has derivative at most $1$ in the logarithmic variable away from its single jump, whose size is at most $1$. By (9),
$$
 Q(x,N)=\frac{\varphi(N)}N G_0(x)+O(U^5)
 \ge c U^{-4}\log R-O(U^5)>0
$$
whenever $N$ exists, since $\log R\ge U^{11}$.

**The case $Y<x<1/(3\delta)$.** Now $Q\ge-o(1)$. For $m\le x/R$ the decreasing power and exponential factor in (6) give
$$
 1\le G_0(x/m)/G_0(x)\le m^{a+\lambda}.
$$
Replacing $G_0(x/m)$ by $G_0(x)$ on these divisors costs $O(G_0(x)(a+\lambda)U^5)$ by $m^{a+\lambda}-1\le(a+\lambda)m^{a+\lambda}\log m$ and (9). On $m>x/R$ both the original sum and the replacement cost $O(K U^4 e^{-\theta U^3})=o(1)$ by the first bound in (9), since $x/R\ge e^{U^3}$. The main term $\varphi(N)G_0(x)/N$ absorbs the first error by $(a+\lambda)U^5=o(U^{-4})$ and (9).

## 5. Neighborhoods containing several integers

For $1/(3\delta)\le x\le e^{\sqrt\ell}$ we bound the absolute sum of the suppressed terms with $1\le x/m<X$ by $o(1)$. If $x\ge\ell^3$, fix a possible integer $1\le j\le2X$. The condition $|x-mj|\le\delta x$ restricts $m$ to an interval of length $2\delta x/j$ with $m\ge(1-\delta)x/j$. Thus the reciprocal weights sum to $O(\delta+j/x)$ for this $j$. Summing over $j$ and allowing the factor $O(K)$ from $G_0$ gives
$$
 O\big(K(\delta X+X^2/x)\big)=o(1).
$$

For $1/(3\delta)\le x\le\ell^3$ put $H_*=\max(1,\delta x)$ and $Z=\exp(10U^{13})$. Each suppressed term gives an integer $n=mj$ in $[x-H_*,x+H_*]$ and satisfies
$$
 m\ge x/X\ge H_*Z,
$$
since $H_*\le3\delta x$ and $3\delta X Z\le3K^3\exp(-2U^{13})$. We sum over all such $n$ and all their squarefree divisors $m\ge H_*Z$, as $\mu(m)$ vanishes on the other divisors.

Form $r$ by multiplying the prime factors of $m$ in increasing order, starting at $1$ and stopping just before the next multiplication would exceed $H_*$. Write $m=rq$ and $b=H_*/r\ge1$. Every prime of $q$ exceeds $b$, and $q\ge bZ$. For each $r\le H_*$ there are $O(b)$ integers $n$ in the interval divisible by $r$, all at most $2\ell^3$.

For a fixed such $n$, if $b\le K^2$, the sum of $1/q$ over the possible $q$ is at most $O(U^4Z^{-\theta})$ by (9). If $b>K^2$, set $w=U/\log b<1/2$. The product of $1+p^{-w}$ over the primes dividing $n$ above $b$ is bounded by an absolute constant, since each $p^{-w}\le K^{-1}$ and $n$ has $O(K)$ prime factors. Hence
$$
 \sum_q\frac1q\le(bZ)^{-1+w}
 \prod_{\substack{p\mid n\\p>b}}(1+p^{-w})
 \ll K b^{-1}Z^{-1/2}.
$$
Multiply by $O(b)$ for the choices of $n$ and sum with weight $1/r$ over $r\le H_*$. Including the bound on $G_0$, the total cost is
$$
 O\left(K(1+\log H_*)\left[K^2U^4Z^{-\theta}+K Z^{-1/2}\right]\right)=o(1),
$$
because $\log H_*=O(K)$ and $\theta\log Z=U^{12}$.

This proves (7) up to $e^{\sqrt\ell}$. For $x<R$ the expression $P(x)$ is exactly $Q$. For $R\le x\le e^{\sqrt\ell}$ it is at least $B(x/R)-o(1)\ge c-o(1)$ by (3), (8) and the preceding estimates on the omitted terms. For $e^{\sqrt\ell}\le x\le T$, the variation of $G$ including the endpoints is $O(KX)$, since $G_0$ is monotone on each of $[1,R)$ and $[R,\infty)$, bounded by $O(K)$, and we suppress $O(X)$ intervals. Only $m\ge x/X$ can occur, and $\log(x/X)\ge\sqrt\ell/2$ eventually. By (4) and summation by parts,
$$
 |\mathcal M G(x)|\ll KX\exp(-c\ell^{1/4})=o(\ell^{-10}).
$$
Together with (3) this finishes (7). The same estimates and the bound on $E_a$ in Section 1 give $P(x)=x^{-a}+o(\ell^{-10})$ uniformly on this last range.

## 6. The two measures and their score

Give each $1\le k\le T$ mass $aP(T/k)/k$ and add the measure $\epsilon\,\operatorname{Law}(V)$ of Lemma 3, where $\epsilon=CT^{-a}=C\ell^{-A}$. Both measures are nonnegative by (7) and the construction of $V$. For $1\le d<T$, every prime power in $d$ is covered by the caps in $V$, so independence gives $\mathbb P(d\mid V)=d^{-s}$. The combined mass of multiples of $d$, multiplied by $d$, is
$$
 a\sum_{j\le x}\frac{P(x/j)}j+C x^{-a}
 =a(H(x)-G(x))+C x^{-a}=1-aG(x).
$$
Indeed, expanding $P=\mathcal M(H-G)$ and grouping terms by the product $jm$ leaves only the product $1$ by $\sum_{m\mid n}\mu(m)=\mathbf1_{\{n=1\}}$. At $d=1$ this gives total mass $1$ because $T>X$. If $T$ is prime, move the first measure's mass at $T$ to $1$. This preserves all the tests and can only decrease the score. Every prime factor of each resulting label is below $T$.

When $G(x)>0$ we have $aG(x)\ll K^2/\ell<\delta$ and $x-\lfloor x\rfloor>\delta x$. Thus $x(1-aG(x))>\lfloor x\rfloor$. When $G(x)=0$ the count equals $x$. This proves (1).

To bound the support and score of the first measure, we use $P(x)\ll K^2$ uniformly, since $G\ll K$ and $\sum_{x/X\le m\le x}1/m\le1+\log X$. If $x\le Y$ and no positive integer $N$ satisfies $|x-N|\le\delta x$, then $P(x)=B(x/R)\le2$, vanishing below $R$. For $x=T/k\le Y$ an exceptional $k$ satisfies $|T-kN|\le\delta T$ for some $N\le2Y$. There are at most
$$
 \sum_{N\le2Y}(2\delta T/N+1)\ll\delta TK+Y
$$
such $k$. There are at most $T/R$ integers $k$ with $x\ge R$, and at most $T/Y$ with $x>Y$. This bounds the first measure's support by $O(T/R)$ since $R\le\ell e^{-25U^{13}}$ and $Y\le\ell$. Its score contribution from a label $k$ before any reassignment is $aP(T/k)/T$. Therefore
$$
 \mathbb E\min(1,F/T)
 \ll a\big(1/R+K^2(\delta K+Y/T+1/Y)\big)+\ell^{-A}
 \ll K/(\ell R),
$$
using $Y/R=e^{U^3}$ and $K^2\delta K R\le K^6e^{-25U^{13}}$. For $R\le T/k\le2R$ we have $P(T/k)\ge B(T/(kR))\ge c$ by Sections 3 and 4. There are $T/(2R)+O(1)$ such $k$, all below $T$, so their contribution alone is $\gg a/R$. This gives the lower bound in (2) for the stated construction.

Finally, if only the marginal probabilities and the upper score bound are required, fix all $T-1$ marginal probabilities and minimize the score over laws on the same finite set of labels. The $d=1$ row fixes total mass, so the feasible set is compact. A minimizer with the fewest positive coordinates has linearly independent incidence columns on its support. Indeed a nonzero dependence allows small perturbations in both directions, so the objective has zero slope along it. The normalization row forces the dependence to have both signs, and moving until the first coordinate vanishes contradicts minimality of the support. Hence at most $T-1$ labels suffice. $\square$

## 7. Fewer atoms while preserving selected expectations

**Lemma 4 (PROVEN, pen and paper).** Let $f_1,\ldots,f_N$ be indicator functions on a finite set, $N\ge2$. Suppose a probability law on the set has expectations $p_i$ for these functions. Select $k\ge1$ expectations to keep exact, including that of the constant one function. Prescribe tolerances $\eta_i>0$ for the remaining expectations. If the original atom weights are at most $b>0$ with $1/b\le N$, there is a law with the same cap on weights, the selected expectations unchanged and $|\mathbb E f_i-p_i|\le\eta_i$ for every remaining row, with support at most
$$
 k+1/b+O\left((\log(2N))^3\max_{i\ \mathrm{remaining}}\frac{p_i+\eta_i}{\eta_i^2}\right).
 \tag{10}
$$
Take the maximum as zero if all rows are exact. One can take $b=1$ in the absence of a specified cap.

*Proof.* Among the capped laws preserving all $N$ expectations, choose one with the fewest weights strictly between zero and $b$. The columns of indicator values on those atoms are linearly independent. A dependence has both signs by the constant row. Moving along the dependence until one of those weights hits zero or $b$, keeping the other coordinates fixed, would contradict minimality. Thus at most $N$ weights lie strictly between the bounds. At most $1/b$ weights equal $b$. Restrict the problem to this support of at most $2N$ atoms.

Write $q$ for a column of probabilities and $f_i$ also for the row of its indicator values. Set
$$
 H(q)=-\sum_j q_j\log q_j,\qquad r_i=f_iq-p_i,\qquad
 \theta_i=\frac{4\log(2N)}{\eta_i}
$$
with $0\log0=0$ and $\theta_i$ only used on the remaining rows. Minimize the continuous function
$$
 H(q)+\frac1N\sum_{i\ \mathrm{remaining}}
 \big(\exp(\theta_i r_i)+\exp(-\theta_i r_i)\big)
$$
over capped probability vectors preserving the $k$ selected expectations. The feasible set is nonempty and compact. At the law preserving all rows this expression is at most $\log(2N)+2$, by Jensen's inequality for $\log$ applied to $1/q_j$ with weights $q_j$ on positive entries. Since entropy is nonnegative, at a minimizer each exponential is at most $N(\log(2N)+2)<(2N)^4$. Hence $|r_i|<\eta_i$ for all remaining rows.

Now freeze the entries that are zero or $b$. There are $n$ entries strictly between the bounds. On these coordinates let $D$ be the diagonal matrix with entries $\sqrt{q_j}$, and let $u_i$ be the restriction of the row $f_i$ to them. The vectors $v\in\mathbb R^n$ satisfying $u_i Dv=0$ for the selected rows form a space of dimension $m\ge n-k$. Vary the free entries by $tDv$ for any such $v$. Both signs of small $t$ are feasible, and the entropy has second derivative $-\|v\|^2$ at zero along this line. The full second derivative is nonnegative, giving
$$
\|v\|^2\le\frac1N\sum_{i\ \mathrm{remaining}}\theta_i^2
 \big(\exp(\theta_i r_i)+\exp(-\theta_i r_i)\big)(u_i Dv)^2.
$$
Sum over an orthonormal basis of the space. The sum of $(u_iDv)^2$ is the squared length of a projection, at most $\|u_i D\|^2\le f_i q\le p_i+\eta_i$ on the remaining rows since the entries of $f_i$ are zero or one. Using the objective bound gives
$$
 n-k\le m\le(\log(2N)+2)
  \max_{i\ \mathrm{remaining}}\theta_i^2(p_i+\eta_i).
$$
Adding the saturated entries proves (10). $\square$

## 8. Proof of Theorem 1

**PROVEN (pen and paper).** Take $A=10$ in Lemma 3 and use its original decomposition before any reduction of support. The small labels have score contribution $O(K/(\ell R))$. They use at most
$$
 T/R+\sum_{1\le j\le 2R}(2\delta T/j+1)\ll T/R
$$
distinct labels. Indeed for $x=T/k<R$ the positivity of the weight at $k$ requires $|x-j|\le\delta x$ for some integer $j\le2R$, as in Section 6. This puts $k$ in $|T-kj|\le\delta T$. Moving a possible prime label $T$ to $1$ does not increase support. The bound uses $\delta K=K^4/\ell$, $R\le\ell\exp(-25U^{13})$ and $K^4\exp(-25U^{13})=o(1)$.

Write $\varepsilon=CT^{-a}=C\ell^{-10}$ for the mass of the geometric component. We change only its conditional law. For the $N=T-1$ indicators of divisibility by $d<T$ its initial expectations are $p_d=d^{a-1}$. Take the atom cap $b=R/T$ in Lemma 4. To check feasibility, for $\sqrt T<p<T$ the exponent cap is one and the largest probability of either value is $1-p^{a-1}$ for large $T$. The independent prime exponents determine the integer uniquely. Thus the conditional probability of each integer is at most
$$
 \exp\left(-\sum_{\sqrt T<p<T}p^{a-1}\right)\le \exp(-c\ell^5)
$$
for some absolute $c>0$. Here $p^a\ge T^{a/2}=\ell^5$ and the sum of $1/p$ on this interval tends to $\log 2$ by [Lemma 2 and (4) of the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). This bound is smaller than $R/T$, and $T/R\le N$.

Preserve exactly all the rows with $x=T/d\ge X$ or $\operatorname{dist}(x,\mathbb Z)\le\delta x$. These include $d=1$. Their number is at most
$$
 T/X+\sum_{1\le j\le2X}(2\delta T/j+1)\ll T/R
$$
by the same counting argument, since $R\le X\le\ell$. On each remaining row use
$$
 \eta_d=\frac1{\varepsilon\ell K^{12}d}.
$$
We have $p_d=d^a/d\le C/(\varepsilon d)\le1/(\varepsilon d)$. Hence $(p_d+\eta_d)/\eta_d^2\ll\varepsilon T\ell^2K^{24}$. The support from (10) is
$$
 O(T/R+\varepsilon T\ell^5K^{24})=O(T/R).
$$
The geometric contribution to the score is at most $\varepsilon$ before and after the change. All labels still belong to $\mathcal L_T$. The first measure is unchanged. By the end of Section 6, its $T/(2R)+O(1)$ distinct positive atoms with $R\le T/k\le2R$ already give score $\gg K/(\ell R)$. This gives the lower estimates for both support and score.

On every remaining row the change in $d\mathbb P(d\mid F)$ is at most $\varepsilon d\eta_d=1/(\ell K^{12})$. To check the sign, recall that before this change the normalized probability was $1-aG(x)$. At such a row $G(x)=G_0(x)\ge K^{-12}/2$. In fact $J(x)=H(x)\ge1/2$ for $x<R$, while for $R\le x<X$ we have
$$
 J(x)=C(R^a-1)x^{-a}/a\ge C X^{-a}\log R\ge1/2
$$
eventually. The taper is at least $\exp(-12U)=K^{-12}$. Since $a=10K/\ell$, the change is smaller than $aG(x)$. The upper bound $x$ on $T\mathbb P(d\mid F)$ persists. Also $|1-d\mathbb P(d\mid F)|\ll K^2/\ell<\delta$ on these rows for all large $T$. The distance from $x$ to its floor exceeds $\delta x$ here. This proves the lower bound. All selected rows retain their exact values.

Finally the geometric mass at each individual label is at most $\varepsilon R/T=o(1/T)$. For $k\le T$ put $t=\log(T/k)$. Its contribution to $k(1+t)\mathbb P(F=k)$ is at most $\varepsilon R(1+t)e^{-t}=o(1)$. For $t\le\sqrt\ell$ the small-label contribution is at most $a(1+t)O(K^2)=o(1)$ by Section 6. For $t\ge\sqrt\ell$ the estimates in Sections 1 and 5 give $P(e^t)=e^{-at}+o(1/K)$ uniformly. Since $a(1+t)=O(K)$, the small-label contribution here is
$$
 a(1+t)e^{-at}+o(1)\le 1/e+o(1),
$$
using $u e^{-u}\le 1/e$ for $u\ge0$. A prime $T$ moved to label $1$ adds at most $O((1+\ell)aK^2/T)=o(1)$ there. At $k=\lfloor T\exp(-1/a)\rfloor$, we have $t=1/a+o(1)>\sqrt\ell$ for all large $T$, so the displayed contribution tends to $1/e$. This proves the asserted maximum and completes Theorem 1. $\square$

## 9. Proof of Theorem 2

**PROVEN (pen and paper).** For each $q$ choose a minimizing residue class $R_q$. For a prime $p<T$, let $b$ be the greatest exponent with $p^b\le T$. Its sets $A_{p^j}$ are nested. If all chosen residues at these powers are compatible under reduction, keep them. Otherwise let $k\ge2$ be the first exponent whose chosen residue does not reduce to the one at $k-1$. Retain the residues through $k-1$ and lift that last residue coherently, in any way, to exponent $b$.

At the first failure the original classes $R_{p^k}$ and $R_{p^{k-1}}$ are disjoint. Thus
$$
 |R_{p^k}|\le e_{p^k}+e_{p^{k-1}}.
$$
Indeed a position in $R_{p^k}$ either misses $A_{p^k}$ or lies in $A_{p^{k-1}}$ outside $R_{p^{k-1}}$. The new class at $k$ has size at most twice the old one since both sizes are either $\lfloor T/p^k\rfloor$ or $\lceil T/p^k\rceil$ and the floor is positive. By nesting, every disagreement at $j\ge k$ lies in $A_{p^k}$ or in the new class at $k$. All of $A_{p^k}$ already lies in the original error sets at $k$ and $k-1$ because the two original classes are disjoint. Over all primes the new disagreements are therefore covered by the original errors and one new class per first failure. The union has at most $3\sum_q e_q$ positions.

If the retained or lifted class modulo $p^b$ contains fewer than $p$ positions, lift it one step more to a class modulo $p^{b+1}$ containing none. Otherwise choose any lift. Even then the lifted class contains at most one position since $p^{b+1}>T$. In this second case $p$ positions at spacing $p^b$ require $T>(p-1)p^b$. Thus
$$
 p-1 < T^{1/(b+1)} < p .
$$
There is at most one such prime for each $b$, giving at most $\lfloor\log_2 T\rfloor$ extra positions. Prescribe $-n$ equal to each final residue and use the Chinese remainder theorem for these pairwise coprime prime powers to choose a nonnegative integer $n$. The labels in $\mathcal L_T$ have no exponent above $b$ at $p$. Outside the listed disagreement sets every exponent agrees, proving the first inequality. The distinct-label count increases by at most the number of changed positions.

To bound $\sum_q e_q$, fix a row $q$ and abbreviate $s=s_q$, $M=\lceil T/q\rceil$. Let $n_r=|A_q\cap R_q(r)|$, $a=\max_r n_r$ and $b=s-a$. Since $\sum_r n_r^2\le as$, the ordered pair count $C_q=s^2-\sum_r n_r^2$ is at least $sb$. The class attaining $a$ gives $e_q\le M-s+2b$. We show that
$$
 e_q\le3W_q,\qquad
 W_q=M-s+C_q/M
   =\frac{(M-s)^2}M+\sum_r n_r(1-n_r/M)\ge0. \tag{11}
$$
If $s\le M$, it suffices to show $2b\le2(M-s)+3sb/M$. For $s\ge2M/3$ the last term already suffices. For $s<2M/3$, use $b\le s$ and $(2-3s/M)s\le 2(M-s)$, the latter by $3u^2-4u+2>0$ for $u=s/M$.

If $s\ge M$, then $C_q/M\ge b$ and $C_q/M\ge2(s-M)$. For the second inequality when $s\ge2M$, use $C_q\ge s(s-a)\ge s(s-M)$. For $M\le s\le2M$, the sum of squares of numbers in $[0,M]$ with sum $s$ is at most $M^2+(s-M)^2$. Indeed shifting mass from a smaller to a larger of two entries in $(0,M)$ increases the sum of squares until one reaches an endpoint. Repeating leaves at most one interior entry. Subtracting the bound from $s^2$ proves the inequality for $C_q$. Thus $3C_q/M\ge2b+2(s-M)$, proving (11) also for $s\ge M$.

Summing (11) gives
$$
 \sum_q e_q\le3\sum_q W_q\le3(\Delta+\#\{q\}+V).
$$
Here $M-T/q<1$ and $1/M\le q/T$. The number of prime powers in question is $O(T/\log T)$. Indeed the [prime sum bound in the proof of Lemma 2 of the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) gives $\sum_{p\le T}\log p=O(T)$, so the primes above $\sqrt T$ number $O(T/\log T)$. There are at most $\sqrt T$ smaller primes and at most $\sqrt T\log_2 T$ powers of exponent at least two. This completes Theorem 2. $\square$

**Corollary 5 (PROVEN, pen and paper).** Fix a function $h(T)\ge T/\log T$. A sequence of arrays with $T\to\infty$ and $g+\max(\Delta,0)+V=O(h(T))$ gives intervals along the same sequence with $f(n,T)=O(h(T))$. Conversely, from any intervals with $f(n,T)=O(h(T))$ take
$$
 l_i=\gcd(s_T(n+i),\operatorname{lcm}(1,\ldots,T)).
$$
Then $g\le f(n,T)$ and the prime-power hit sets are entire residue classes. Hence $V=0$ and $|\Delta|\le\#\{q\}=O(T/\log T)$. This proves the converse estimate for the arrays. The forward estimate is Theorem 2. The same two arguments apply to $o(T)$ in place of $O(h(T))$ since $T/\log T=o(T)$. In particular, for the capped arrays $V=0$ says precisely that $\gcd(l_i,l_j)$ divides $i-j$ for every pair. Indeed each tested prime power dividing both labels must divide the difference, and these prime powers include every factor in the prime-power decomposition of that gcd.

## 10. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Count intervals and individual capacities | PROVEN (pen and paper) | ✅ done | Residue and spacing argument in the preamble |
| Power sums and inversion | PROVEN (pen and paper) | ✅ done | [Lemma 2 and proof of Proposition 3](divisor-marginals.md#power-sum-estimates) |
| Quantitative Möbius estimate | PROVEN (pen and paper) | ✅ done | [1], Theorem 1.1, (10) |
| Uniform baseline and integrated Möbius bounds | PROVEN (pen and paper) | ✅ done | Section 1 |
| Initial change of weights and exponential taper | PROVEN (pen and paper) | ✅ done | Sections 2 and 3 |
| Single integer, several integers and far tail | PROVEN (pen and paper) | ✅ done | Sections 4 and 5 |
| Nonnegative decomposition and one-sided counts | PROVEN (pen and paper) | ✅ done | Lemma 3, Section 6 |
| Support reduction with exact and approximate rows | PROVEN (pen and paper) | ✅ done | Lemma 4, entropy and second derivatives |
| Prime reciprocal sum and prime count | PROVEN (pen and paper) | ✅ done | [Lemma 2, its proof and (4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| All bounds in the same law | PROVEN (pen and paper) | ✅ done | Theorem 1, Section 8 |
| Coherent lifts, Chinese remainder construction and pair bound | PROVEN (pen and paper) | ✅ done | Theorem 2, Section 9 |
| Two transfers between arrays and intervals | PROVEN (pen and paper) | ✅ done | Corollary 5 |
| Unrestricted linear lower bound | CONJECTURED | ⬜ open | Theorem 1 uses real weights and Theorem 2 needs positions |

This is a pen-and-paper proof. A Lean formalization of [1] and of the argument here remains a separate open task.

## 11. What remains

**PROVEN (pen and paper).** The fractional laws obey the individual count intervals and label capacities simultaneously. Their support can be as small as $T(\log T)^{-1+o(1)}$. Theorem 2 requires an assignment to positions. For that step even a small aggregate error in prime-power residue classes suffices.

The linear lower bound in #461 remains **CONJECTURED**. The first remaining question here is whether an array with $g=o(T)$ must have a positive proportion of $T$ in the sum of the positive part of the aggregate deficit and the weighted count of pairs violating the residue conditions. A separate question is what the individual tests can force when their counts and the label multiplicities must be integers. The fractional construction does not answer either question.

## Reference

[1] Ethan Simpson Lee and Nicol Leong, [*New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*](https://arxiv.org/html/2208.06141v5#S1.E10), arXiv:2208.06141v5 (2026), Theorem 1.1, equation (10).

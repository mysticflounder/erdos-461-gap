# Weighted windows and divisor tests in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and notes](https://www.erdosproblems.com/461) · [Erdős Problem #461](https://www.erdosproblems.com/461)

The uniform linear bound remains **CONJECTURED**. This note asks how much one can deduce from separate upper bounds on the errors in counting multiples of $d<T$ in a weighted interval. We prove an obstruction to improving the reported order $T/\log T$ by a particular argument using those bounds.

Take an integer $T\ge 2$ and weights $w_1,\dots,w_T\ge 0$ of sum one. Their largest normalized residue error at $d$ is
$$
E_d(w)=\max_{r\bmod d}
\left|d\sum_{\substack{1\le j\le T\\ j\equiv r\bmod d}} w_j-1\right|
\qquad (1\le d<T).
$$
For a random positive integer $L$ write
$$
D_d(L)=|d\,\mathbb P(d\mid L)-1|,
\qquad S_T(L)=\mathbb E\min(1,L/T).
$$
All logarithms are natural.

**Theorem 1 (PROVEN, pen and paper).** For all sufficiently large $T$ there is a law $L_T$ supported on at most $T-1$ positive integers, each with all prime factors below $T$, such that
$$
S_T(L_T)\ll\frac1{\log T}.
$$
The same laws have the following property. Let $B>0$ be fixed. For each $T$, let $h_T:[1,\infty)\to[0,\infty)$ be nondecreasing. Suppose there exist weights as above with
$$
E_d(w)\le B\exp(-h_T(T/d))\qquad(1\le d<T). \tag{1}
$$
Then
$$
\max_{1\le d<T} D_d(L_T)\exp(h_T(T/d))\longrightarrow 0. \tag{2}
$$
For a fixed profile $h_T=h$, the existence of weights satisfying (1) for an unbounded sequence of $T$ implies
$$
\int_2^\infty\frac{h(x)}{1+x^2}\,dx<\infty. \tag{3}
$$
For each fixed nondecreasing $h\ge0$ with $h(x)=o(x)$, in particular each such profile satisfying (3), one can choose laws depending on $h$ with the same support and prime restrictions and (2) for all large $T$, and with $S_T(L_T)=o(1/\log T)$.

### Why the score occurs

**PROVEN (pen and paper).** Let $n\ge0$ be an integer, take $\mathbb P(I=j)=w_j$ and write $L=s_T(n+I)$. For $d<T$ all prime factors of $d$ occur among the primes used to form $s_T$. Thus $d\mid L$ exactly when $I\equiv -n\bmod d$, so $D_d(L)\le E_d(w)$. If $\max_j w_j\le A/T$, then
$$
S_T(L)\le 2A f(n,T)/T. \tag{4}
$$
Indeed all positions with label $l$ lie in one residue class modulo $l$. There are at most $1+T/l$ such positions and $(1+T/l)\min(1,l/T)\le2$. Multiplying by $A/T$ and summing over the distinct labels proves (4).

For bounded $A$, a lower bound on the score growing faster than $1/\log T$ would improve the order in the [reported bound of Erdős and Graham](https://www.erdosproblems.com/461#additional-notes) by (4). Theorem 1 rules out deriving such a score bound for arbitrary real-weight laws from the support bound $T$, the prime restriction and the pointwise inequalities $D_d\le B\exp(-h_T(T/d))$ under (1).

The [fractional divisor construction](divisor-marginals.md) gives laws with $D_d=0$ and $L_T/T\to0$ in probability. Here we need an explicit rate for the score. We move the cutoff for the small labels to $M<T$, while retaining the full set of primes in a separate random factor model. The errors for $d\le M$ stay zero. An estimate on the Fourier transform of the window gives room for small errors above $M$ under every monotone bound in (1).

## 1. Moving the cutoff

**Lemma 2 (PROVEN, pen and paper).** Put $\ell=\log T$, $K=\log\ell$ and choose a real $R$ with $2\le R\le\ell$. Let
$$
M=\lfloor T/R\rfloor,\qquad a=\frac{2K}{\log M},\qquad s=1-a.
$$
Uniformly in this range, for large $T$ there is a law $L$ satisfying the support and prime restrictions of Theorem 1, with
$$
\begin{aligned}
S_T(L)&\le 2a/R+\ell^{-2},\\
D_d(L)&=0 &&(1\le d\le M),\\
D_d(L)&\le 2a(1+\log(2R)) &&(M<d<T).
\end{aligned}\tag{5}
$$

*Proof.* We have $M\ge T/(2R)$, so $\log M\ge 2\ell/3$ eventually and $a\le 3K/\ell\le1/2$. Take $C=C(a)\in[1-a,1-a/2]$ and $g_a$ from [Lemma 2 of the fractional construction](divisor-marginals.md#power-sum-estimates). For $u_a(y)=y g_a(y)$ that lemma gives $|u_a|\le1$ on $[1,\infty)$ and $|u_a|\le 1-\delta_U$ on any fixed $[1,U]$, with $\delta_U>0$ independent of $a$. The derivative bound $|u_a'|\le2$ between integers and jumps of size one in its proof give total variation at most $3U$ on $[1,U]$.

For $k\le M$, set $x=M/k$ and, with $\mu$ the Möbius function, define
$$
A(k)=x\sum_{m\le x}\frac{\mu(m)}m
\left(1-C(m/x)^a\right).
$$
Two finite identities from [Proposition 3 of the fractional construction](divisor-marginals.md#nonnegative-masses) hold for every such $a$.
$$
\begin{aligned}
\sum_{\substack{k\le M\\d\mid k}} A(k)&=\frac Md-C(M/d)^s &&(1\le d\le M),\\
\frac{A(k)}{a x}&=x^{-a}+E_a(x),&
E_a(x)&=\frac1x\sum_{m\le x}\mu(m)u_a(x/m).
\end{aligned}\tag{6}
$$
The first identity is Möbius inversion over multiples. For the second, insert the definition of $g_a$ into $E_a$ and group the terms of the power sums by the product of their index with $m$. The identity $\sum_{m\mid r}\mu(m)=\mathbf1_{r=1}$ leaves $x^{-a}$ as the term to add back to $E_a$. These identities give $A(k)\le2ax$. We check nonnegativity separately because $a\log M=2K$ now grows with $T$.

Write $P(v)=\sum_{m\le v}\mu(m)$. We use the quantitative Möbius estimate
$$
|P(v)|\ll v/(\log v)^{13}\qquad(v\ge2). \tag{7}
$$
For $v\ge\exp(4589.20)$, [1, Theorem 1.1, (10)] gives $|P(v)|<33.56v(\log v)\exp(-\sqrt{(\log v)/5.56})$. This implies (7) since $(\log v)^{14}\exp(-\sqrt{(\log v)/5.56})$ is bounded, and the bounded initial interval can be covered by increasing the implied constant.

For large $x$ put $U=(\log x)^6$. The terms $m\le x/U$ contribute at most $1/U$ to $|E_a(x)|$. On $x/U<m\le x$, summation by parts, including both endpoints, bounds the contribution by
$$
(2+3U)\sup_{v\ge x/U}\frac{|P(v)|}{v}.
$$
Indeed the variation of $u_a(x/m)$ is at most $3U$ and each partial sum $P(v)$ used at an endpoint or in the summation has $x/U\le v\le x$. Since $\log(x/U)\ge(\log x)/2$ eventually, (7) gives $|E_a(x)|\ll(\log x)^{-6}$ uniformly in $a$.

If $x\ge \exp(\sqrt\ell)$ this is $O(\ell^{-3})$, whereas $x^{-a}\ge M^{-a}=\ell^{-2}$. For $1\le x<\exp(\sqrt\ell)$ we have $x^{-a}=1-o(1)$ uniformly. On this second range $|E_a(x)|\le1/2$ above a sufficiently large fixed threshold $U_0$. Below it the bound $1-\delta_{U_0}$ for $|u_a|$ gives the same bound for $|E_a|$. This proves $A(k)\ge0$ throughout.

For each prime $p<T$, independently take a nonnegative integer $V_p$ with $\mathbb P(V_p\ge j)=p^{-js}$ for $j\ge0$. Set $b_p=\max\{j:p^j\le T\}$ and $V=\prod_{p<T}p^{\min(V_p,b_p)}$. Every $d<T$ has exponents within these caps, so $\mathbb P(d\mid V)=d^{-s}$. Give each $k\le M$ mass $A(k)/M$ and add $CM^{-a}$ times the law of $V$. Denote the result by $L$. By (6),
$$
d\,\mathbb P(d\mid L)=
\begin{cases}
1 & d\le M,\\
C(d/M)^a & M<d<T.
\end{cases} \tag{8}
$$
The case $d=1$ proves normalization. For $d>M$, use $1-C\le a$ and $0\le a\log(d/M)\le a\log(2R)=o(1)$ uniformly. The inequality $e^v-1\le2v$ for $0\le v\le1$ gives the last bound of (5). For the score we have
$$
S_T(L)\le\sum_{k\le M}\frac{2a}k\frac{k}{T}+CM^{-a}
\le 2a/R+\ell^{-2}.
$$

To reduce the support, keep all the expectations in (8) fixed and minimize the score over laws on the current finite support. This feasible set is a closed subset of a finite probability simplex and hence compact. Choose a minimizer with the fewest positive coordinates. Its columns $(\mathbf1_{d\mid k})_{1\le d<T}$ at positive coordinates must be linearly independent. Indeed a dependence has both signs by the row $d=1$. Small moves along it in either direction preserve feasibility, so by minimality the linear objective is constant along it. Move until the first coordinate vanishes to contradict the choice of support. There are $T-1$ rows, giving the asserted bound. $\square$

### Some explicit rates

**Corollary 3 (PROVEN, pen and paper).** The following choices in Lemma 2 give the indicated tradeoffs. Errors expressed as little-oh are uniform in $d<T$.

* With $R=K^2$ the score is $O(1/(\ell K))$ and $D_d=o((d/T)^b)$ for every fixed $b>0$.
* With $R=K\log K$ the score is $O(1/(\ell\log K))$ and $D_d=o(\exp(-c(T/d)^\beta))$ for every fixed $c>0$, $0<\beta<1$.
* For any fixed $c>0$, with $R=K/(2c)$ the score is $O_c(1/\ell)$ and $D_d=o(\exp(-cT/d))$.
* With $R=\ell/(100K^2)$ the score is $O(K^3/\ell^2)$ and $|\mathbb P(d\mid L)-1/d|\le1/T$ for every $d<T$.

*Proof.* The scores come from (5). For $d>M$ one has $T/d<R$ and $D_d=O(K^2/\ell)$ in the whole range of Lemma 2. Multiplying this error by $K^{2b}$, by $\exp(c(K\log K)^\beta)=\exp(o(K))$, or by $\exp(K/2)$ gives a quantity tending to zero in each of the first three cases since $\ell=e^K$. In the last case $1+\log(2R)\le 2K$ eventually and $a\le3K/\ell$. Thus $(T/d)D_d\le R\cdot12K^2/\ell<1$. For $d\le M$ all errors vanish. $\square$

## 2. Restrictions on window errors

For a choice of weights write
$$
F_T(z)=\sum_{j=1}^T w_j\exp(2\pi i jz/T).
$$
This is an entire function of modulus at most one in the closed upper half-plane. On the real axis $|F_T'|\le 2\pi$. For every integer $2\le d<T$ we have
$$
|F_T(T/d)|\le E_d(w). \tag{9}
$$
Indeed group the sum by residues modulo $d$ and subtract $1/d$ from each residue mass. The value is unchanged because the sum of the $d$th roots of unity is zero. The new coefficients have absolute value at most $E_d(w)/d$.

**Lemma 4 (PROVEN, pen and paper).** For each $H>0$,
$$
\int_{\mathbb R} -\log |F_T(x)|\,\frac{H\,dx}{\pi(H^2+x^2)}
\le 2\pi H. \tag{10}
$$
The value of the integrand at a zero is interpreted as $+\infty$.

*Proof.* Set
$$
G(\zeta)=F_T\left(iH\frac{1+\zeta}{1-\zeta}\right).
$$
The real part of $(1+\zeta)/(1-\zeta)$ is $(1-|\zeta|^2)/|1-\zeta|^2$, so $|G|\le1$ on the open unit disk. Also $G(0)=F_T(iH)\ge e^{-2\pi H}$ by positivity of the weights.

We justify the circle average used here. Choose $0<\rho<1$ with no zero on $|\zeta|=\rho$. On a neighborhood of the closed disk of radius $\rho$, factor out all zeros $b$ inside it with multiplicity. There are finitely many because $G(0)>0$ and zeros of a nonzero analytic function are isolated. The remaining nonvanishing factor has an analytic logarithm on a slightly larger disk, obtained by integrating the power series of its logarithmic derivative and choosing the constant at zero. By averaging that logarithm's convergent power series, its real part has circle average equal to its value at zero. Each zero factor satisfies
$$
\frac1{2\pi}\int_0^{2\pi}\log|\rho e^{i\theta}-b|\,d\theta
=\log\rho\ge\log|b|
$$
by averaging the power series for $\log(1-(b/\rho)e^{-i\theta})$. Adding these statements gives
$$
\frac1{2\pi}\int_0^{2\pi}-\log|G(\rho e^{i\theta})|\,d\theta
\le-\log|G(0)|\le2\pi H.
$$
Let $\rho\uparrow1$ through radii avoiding zeros. On every closed subarc of $0<\theta<2\pi$ the radial values converge uniformly to $F_T(-H\cot(\theta/2))$. The same holds after applying the continuous function $\min\{N,-\log|\cdot|\}$ on the closed unit disk, with value $N$ at zero. All these truncated integrands are nonnegative. Thus every such subarc integral, normalized by $2\pi$, is at most $2\pi H$ in the limit. Exhaust the circle except $\theta=0$ and let $N\to\infty$ by monotone convergence. Substitution of $x=-H\cot(\theta/2)$ gives (10). $\square$

**Lemma 5 (PROVEN, pen and paper).** There is an absolute $C_0>0$ such that for every sequence $H=H(T)\to\infty$ with $H=o(\log T)$ and all large $T$, some integer $d$ satisfies
$$
H/2\le T/d\le3H,\qquad E_d(w)\ge \exp(-C_0H). \tag{11}
$$

*Proof.* The interval $[H,2H]$ has mass $\eta=(\arctan 2-\arctan 1)/\pi>0$ under the measure in (10). Thus at some $x$ there, $|F_T(x)|\ge\exp(-2\pi H/\eta)$, by taking the maximum on the interval. Take $d$ nearest $T/x$. For large $T$ we have $2\le d<T$ and $|T/d-x|\le x^2/T$ since $d\ge T/(2x)$. This gives the stated band for $T/d$. By (9) and the derivative bound,
$$
E_d(w)\ge \exp(-2\pi H/\eta)-O(H^2/T).
$$
Since $H=o(\log T)$, the error is at most half the first term eventually. Take $C_0=2\pi/\eta+1$. $\square$

## 3. Proof of Theorem 1

**PROVEN (pen and paper).** For the varying profiles, use Lemma 2 with $R=K/(8C_0)$. This gives $S_T(L_T)=O(1/\ell)$ and makes no use of the weights or profiles. Apply Lemma 5 with $H=2(R+1)$. At the resulting $d$, monotonicity and (1) imply
$$
h_T(R+1)\le h_T(T/d)\le C_0H+\log B
=K/4+2C_0+\log B\le K/2
$$
for all sufficiently large $T$. For every $d>M$ we have $T/d<R$, so (5) bounds the left side of (2) by $O(K^2 e^{K/2}/\ell)=o(1)$, with zero contribution from $d\le M$.

Now suppose $h_T=h$ along an unbounded sequence of windows satisfying (1). Fix $Y>2$ and take $x\in[2,Y]$. For $d=\lfloor T/x\rfloor$ we have $2\le d<T$ for all large $T$, $T/d\ge x$ and $T/d-x=O_Y(1/T)$. By (9), the derivative bound and monotonicity,
$$
|F_T(x)|\le B\exp(-h(x))+O_Y(1/T)\le 2B\exp(-h(x))
$$
eventually, uniformly on this interval because $h(Y)<\infty$. With $H=1$, (10) then gives
$$
\int_2^Y\frac{h(x)}{1+x^2}\,dx
\le 2\pi^2+\log(2B)\int_2^Y\frac{dx}{1+x^2}.
$$
The right side is bounded above independently of $Y$, proving (3). In particular no weight family admits a fixed positive exponential rate $h(x)=cx$ in (1) along an unbounded sequence. The third case of Corollary 3 concerns the constructed law.

Finally for fixed $h$ satisfying (3), the integral over $[x,2x]$ is at least $xh(x)/(1+4x^2)$, so $h(x)=o(x)$. For any fixed nonnegative nondecreasing $h$ with $h(x)=o(x)$ we proceed as follows. Choose $R$ as the largest integer in $[2,\ell]$ with $h(R+1)\le K/2$. For each fixed $A>0$, $\lceil AK\rceil$ is eligible eventually. Thus $R/K\to\infty$, and (5) gives $S_T(L_T)=o(1/\ell)$. The same bound $O(K^2 e^{K/2}/\ell)$ for (2) applies since $T/d<R$ when $d>M$. $\square$

## 4. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Link between window, errors and score | PROVEN (pen and paper) | ✅ done | Residue counting and spacing, (4) |
| Power sum estimates and finite inversion | PROVEN (pen and paper) | ✅ done | [Lemma 2 and identities in Proposition 3](divisor-marginals.md#power-sum-estimates), (6) |
| Quantitative Möbius estimate | PROVEN (pen and paper) | ✅ done | [1], (7) |
| Positivity for growing tilt, error and score bounds | PROVEN (pen and paper) | ✅ done | Lemma 2, (5)–(8) |
| Reduction of support and explicit rates | PROVEN (pen and paper) | ✅ done | End of Lemma 2 and Corollary 3 |
| Circle means, passage to the boundary and Fourier comparison | PROVEN (pen and paper) | ✅ done | (9) and Lemma 4 |
| Exponential lower bound at some modulus | PROVEN (pen and paper) | ✅ done | Lemma 5 |
| Common law, integral condition and fixed-profile law | PROVEN (pen and paper) | ✅ done | Section 3 |
| Original linear lower bound | CONJECTURED | ⬜ open | The theorem only treats a relaxation |

A Lean formalization of (7) and of this argument is outside the pen-and-paper proof. The corresponding formalization tasks remain open.

## 5. Scope and remaining questions

**PROVEN (pen and paper).** Theorem 1 gives a single sequence of real-weight laws with score $O(1/\log T)$ meeting all the indicated monotone upper bounds asymptotically. The law for a fixed profile with the smaller score may depend on that profile. The construction enforces exact marginals only through $M$. Even an absolute error at most $1/T$ alone does not force exactness when $d$ divides $T$.

The proof does not give intervals, weights in $T^{-1}\mathbb Z$, or a support bound of order $T/\log T$. It compares with the monotone envelope in (1). It does not assert $D_d(L_T)\le E_d(w)$ for each individual $d$ or give the joint residue errors of a common translate.

For the **CONJECTURED** interval bound the first remaining question here is whether one can keep the actual residue classes across several moduli or subintervals and use their common translate. A second question is how much the exact count constraints and integrality of the unweighted law add to a score argument.

## Reference

[1] Ethan Simpson Lee and Nicol Leong, [*New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*](https://arxiv.org/html/2208.06141v5#S1.E10), arXiv:2208.06141v5 (2026), Theorem 1.1, equation (10).

# A fractional divisor-marginal obstruction for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461, statement and additional notes](https://www.erdosproblems.com/461)

The problem remains open. Erdős and Graham report the uniform bound $f(n,t)\gg t/\log t$. This note proves a result about a relaxation of the divisibility data of an interval. Write
$$
\mathcal D_N=\{d\in\mathbb Z_{\ge1}: d\le N\text{ and every prime factor of }d\text{ is }<N\}
$$
for an integer $N\ge2$. All logarithms are natural. For a finitely supported random variable $Y$, write $H(Y)=-\sum_y \mathbb P(Y=y)\log\mathbb P(Y=y)$, summing over its support.

**Theorem 1 (PROVEN, pen and paper).** For every sufficiently large integer $N$ there exists a probability law of a positive integer $F_N$ with at most $N$ support points such that every prime dividing a support point is below $N$ and
$$
\mathbb P(d\mid F_N)=\frac1d\qquad(d\in\mathcal D_N).
$$
One may choose these laws so that $F_N/N\to0$ in probability and $\log N-H(F_N)\to\infty$ as $N\to\infty$. The weights are real.

### Relation to interval data

**PROVEN (pen and paper).** For a nonnegative integer $n$, let $I$ be uniform on $\{1,\ldots,N\}$ and put $S=s_N(n+I)$. For $d\in\mathcal D_N$, the event $d\mid S$ is the event $d\mid n+I$ because the definition of $s_N$ retains the full exponent of every prime dividing $d$. Partitioning into successive blocks of length $d$ and one remaining block shows that the interval contains either $\lfloor N/d\rfloor$ or $\lceil N/d\rceil$ multiples of $d$. In particular $1/d$ lies in the closed interval of possible marginal bounds for $\mathbb P(d\mid S)$. Theorem 1 also respects the bound of $N$ distinct labels.

For $0<\varepsilon\le1$, a label $v\ge\varepsilon N$ can occur in at most $\lceil N/v\rceil\le\lceil1/\varepsilon\rceil$ positions, since those positions all have $v\mid n+I$. Thus a uniform bound $\mathbb P(S\ge\varepsilon N)\ge\eta>0$ would give $f(n,N)\ge \eta N/\lceil1/\varepsilon\rceil$. Conversely, if $f(n,N)\ge cN$, then fewer than $cN/2$ positive integer labels lie below $cN/2$, so $\mathbb P(S\ge cN/2)\ge c/2$. Theorem 1 rules out deriving such a fixed positive tail, or an entropy bound $H(S)\ge\log N-O(1)$, from the marginal bounds and the support bound alone in the class of real-weight laws. Interval labels carry additional structure, including weights in $N^{-1}\mathbb Z$ and the positions of the hits of each divisor. The question of a linear support bound for the interval remains open.

## Power-sum estimates

**Lemma 2 (PROVEN, pen and paper).** Put $0<a\le1/2$, $s=1-a$, and $H_m^{(s)}=\sum_{k=1}^m k^{-s}$. There is a constant $C=C(a)\in[1-a,1-a/2]$ such that the function
$$
g_a(y)=y^{-a}\left(\frac{y^a-C}{a}-H_{\lfloor y\rfloor}^{(s)}\right)
\qquad (y\ge1)
$$
satisfies $|y g_a(y)|\le1$. On each fixed $[1,B]$, $B\ge1$, the bound improves to $1-\delta_B$ for some $\delta_B>0$ independent of $a$, and the total variation of $y g_a(y)$ is bounded independently of $a$.

*Proof.* Put $D_m=m^a-aH_m^{(s)}$ for $m\ge1$. Since $u^{-s}$ is strictly decreasing and strictly convex on $[m,m+1]$,
$$
0<\frac{D_{m+1}-D_m}{a}
 =\int_m^{m+1}\bigl(u^{-s}-(m+1)^{-s}\bigr)\,du
 <\frac{m^{-s}-(m+1)^{-s}}2 .
$$
The upper estimate integrates the chord of $u^{-s}$. The upper bounds telescope, so $D_m$ increases to a limit $C$ between $D_1=1-a$ and $D_1+a/2$. For $R_m=(C-D_m)/a$, summing the same bounds gives $0<R_m\le m^{-s}/2$. For $1\le m\le M$, the first integral alone gives a positive lower bound uniform in $a$ for fixed $M$. Indeed the finitely many integrals have strictly positive minima on the compact parameter interval $s\in[1/2,1]$.

If $m\le y<m+1$, the expression in parentheses defining $g_a(y)$ increases from $-R_m$ to the left limit $(m+1)^{-s}-R_{m+1}$. Multiplication by $y^s$ gives the bounds
$$
 -\frac12\left(\frac{m+1}{m}\right)^s
 \le y g_a(y)\le 1-(m+1)^sR_{m+1}.
$$
The upper bound uses $R_{m+1}\le (m+1)^{-s}/2$. Its gap below $1$ is uniform for bounded $m$ by the lower bound on $R_{m+1}$. For $m\ge2$, the lower bound is at least $-3/4$. For $m=1$, the gap between the chord bound and the integral over $[1,2]$ has a positive minimum over $s\in[1/2,1]$ by strict convexity and continuity. Keeping that gap in the sum for $R_1$ gives $R_1\le1/2-\rho$ for some $\rho>0$ independent of $a$. Hence $y g_a(y)\ge-2R_1\ge-1+2\rho$ on $[1,2)$.

Write $u_a(y)=y g_a(y)$. At each integer $j\ge2$, $u_a$ jumps by $-1$ because $H_j^{(s)}-H_{j-1}^{(s)}=j^{-s}$. Between consecutive integers, $u_a'(y)=s u_a(y)/y+1$, of absolute value at most $2$. There are finitely many jumps on $[1,B]$, so these bounds give the required uniform variation. $\square$

## Nonnegative masses

**Proposition 3 (PROVEN, pen and paper).** Fix an integer $K\ge1$. Set $a=K/\log N$ and take $N$ sufficiently large depending on $K$. With $s$ and $C$ as in Lemma 2, there are masses $A(k)$ for $1\le k\le N$ satisfying
$$
0\le A(k)\le \frac{2aN}{k},
\qquad
\sum_{\substack{k\le N\\d\mid k}} A(k)
=\frac Nd-C\left(\frac Nd\right)^s
\qquad(1\le d\le N).
$$

*Proof.* For $x=N/k$ define
$$
A(k)=x\sum_{m\le x}\frac{\mu(m)}m
 \left(1-C\left(\frac mx\right)^a\right),
$$
where $\mu$ is the Möbius function and summation indices are positive integers. If $J(z)=z-Cz^s$, then $A(k)=\sum_{m\le N/k}\mu(m)J(N/(km))$. Thus
$$
\sum_{\substack{k\le N\\d\mid k}} A(k)
=\sum_{r\le N/d}J\left(\frac{N}{dr}\right)\sum_{m\mid r}\mu(m)
=J(N/d).
$$
Here the terms are grouped by $r=(k/d)m$, and $\sum_{m\mid r}\mu(m)$ is $1$ at $r=1$ and $0$ otherwise by expansion over the distinct prime divisors of $r$.

By the definition of $g_a$,
$$
\begin{aligned}
\frac{A(k)}{ax}
 &=\sum_{m\le x}\frac{\mu(m)}m g_a(x/m)
 +x^{-a}\sum_{m\le x}\frac{\mu(m)}{m^s}H_{\lfloor x/m\rfloor}^{(s)}\\
 &=E_a(x)+x^{-a},
\qquad
E_a(x)=\sum_{m\le x}\frac{\mu(m)}m g_a(x/m).
\end{aligned}
$$
In the second sum on the first line, group the products $mj=r$ for $j\le x/m$ to obtain $\sum_{r\le x}r^{-s}\sum_{m\mid r}\mu(m)=1$. Also $|E_a(x)|\le1$, since $|u_a(x/m)|\le1$ and $E_a(x)=x^{-1}\sum_{m\le x}\mu(m)u_a(x/m)$. This gives $A(k)\le2ax$.

To bound $E_a(x)$ uniformly as $x\to\infty$, fix $B>1$. Terms with $m\le x/B$ contribute at most $1/B$ in absolute value. In the remainder put $w_m=u_a(x/m)$ and $M(v)=\sum_{m\le v}\mu(m)$. Let $L_0=\lfloor x/B\rfloor+1$ and $R_0=\lfloor x\rfloor$. When $L_0\le R_0$, summation by parts gives
$$
\sum_{m=L_0}^{R_0}\mu(m)w_m
=M(R_0)w_{R_0}-M(L_0-1)w_{L_0}
 +\sum_{m=L_0}^{R_0-1}M(m)(w_m-w_{m+1}).
$$
The absolute value is at most $\max_{0\le v\le x}|M(v)|\bigl(2+\operatorname{Var}_{[1,B]}(u_a)\bigr)$, since $x/m$ is monotone and lies in $[1,B]$ for these indices. The prime number theorem gives $M(v)=o(v)$ [1], which implies $\max_{0\le v\le x}|M(v)|=o(x)$ by splitting the maximum at any fixed $V$ beyond which $|M(v)|/v$ is small. Dividing by $x$ bounds the remainder by $o_B(1)$ uniformly in $a$. First taking $x\to\infty$ with $B$ fixed and then taking $B\to\infty$ proves $\sup_{0<a\le1/2}|E_a(x)|\to0$.

For $x\ge X_0(K)$, choose $X_0(K)$ large enough that $|E_a(x)|\le e^{-K}/2$ uniformly in $a$. For our $a=K/\log N$ and $x\le N$, $x^{-a}\ge e^{-K}$. For $1\le x<X_0(K)$ use the strict gap on $[1,X_0(K)]$ to get $|E_a(x)|\le1-\delta_{X_0(K)}$. For fixed $K$, $x^{-a}\to1$ uniformly on that bounded range as $N\to\infty$. For all sufficiently large $N$ we therefore have $x^{-a}+E_a(x)>0$ throughout $[1,N]$. $\square$

## The finite law

**PROVEN (pen and paper).** Take $N$ and $K$ as in Proposition 3 and let $L=\operatorname{lcm}(1,\ldots,N)$. Independently for every prime $p\le N$, choose a nonnegative integer $V_p$ with $\mathbb P(V_p\ge j)=p^{-js}$ for integers $j\ge0$. This is a probability law, with weights $(1-p^{-s})p^{-js}$ at $j\ge0$. Write $v_p$ for the exponent of $p$ in a positive integer and put
$$
V=\prod_{p\le N}p^{\min(V_p,v_p(L))}.
$$
The values of $V$ are divisors of $L$, so its support is finite. For $1\le d\le N$, every $v_p(d)$ is at most $v_p(L)$, so independence gives $\mathbb P(d\mid V)=d^{-s}$.

Give mass $A(k)$ to each $k\le N$ and add mass $CN^s$ distributed according to the law of $V$. By Proposition 3, the combined weight of multiples of each $d\le N$ is
$$
\frac Nd-C\left(\frac Nd\right)^s+CN^s d^{-s}=\frac Nd.
$$
At $d=1$ this gives total mass $N$, so division by $N$ yields a probability law. If $N$ is prime, remove the factor $N^{v_N(y)}$ from each value $y$. This preserves divisibility by $d\in\mathcal D_N$ and can only decrease the value. When $N$ is composite, every prime in the construction is already below $N$. Call the resulting finite law $G_N$.

For each $K\ge1$ choose a strictly increasing integer threshold $N_K$ such that Proposition 3 applies for all $N\ge N_K$ and $\log N_K\ge K^2+2K$. For $N\ge N_1$, choose the largest $K$ with $N_K\le N$. Then $K\to\infty$ and $a=K/\log N\le1/(K+2)\to0$. Define $T_N=N\exp(-1/\sqrt a)$. Since $\log T_N=\log N-\sqrt{\log N/K}\to\infty$, we have $T_N\ge1$ for all sufficiently large $N$. The geometric component has total normalized mass $CN^{-a}\le e^{-K}$. The normalized masses from Proposition 3 give
$$
\mathbb P(G_N\ge T_N)
\le 2a\sum_{T_N\le k\le N}\frac1k+e^{-K}
\le 2a\left(\frac1{T_N}+\log\frac N{T_N}\right)+e^{-K}
=o(1).
$$
The harmonic sum estimate bounds the first term by $1/T_N$ and compares the rest to the integral of $1/u$ from $\lceil T_N\rceil$ to $N$. The logarithmic term in parentheses equals $1/\sqrt a$.

## Support reduction and entropy

**PROVEN (pen and paper).** For each $N$, let $\mathcal S$ denote the finite support of $G_N$. Consider all vectors $(q_y)_{y\in\mathcal S}$ with $q_y\ge0$ and $\sum_{y:\,d\mid y}q_y=1/d$ for $d\in\mathcal D_N$. The row $d=1$ gives $\sum_yq_y=1$, so these vectors form a closed subset of a finite-dimensional simplex. The set is compact and contains the law of $G_N$. Choose a minimizer of $\sum_{y\ge T_N}q_y$ with the fewest positive coordinates among the minimizers. Such a choice exists since the objective is continuous and the number of positive coordinates takes finitely many integer values.

The incidence matrix of the divisor tests has at most $N$ rows. If the chosen vector has more than $N$ positive coordinates, its columns at those coordinates admit a nonzero linear dependence. Write $h$ for the corresponding kernel vector, extended by zero on the other coordinates. The normalization row gives $\sum_y h_y=0$, so $h$ has both signs. Small perturbations $q+\lambda h$ of either sign are feasible, forcing $\sum_{y\ge T_N}h_y=0$ by minimality. Taking $\lambda=\min_{h_y<0} q_y/(-h_y)>0$ keeps every coordinate nonnegative and makes at least one positive coordinate vanish. The vector still satisfies the divisor tests and has the same objective, a contradiction. The minimizer therefore gives a law $F_N$ with at most $N$ support points.

Put $b_N=\mathbb P(F_N\ge T_N)$. By the choice of minimizer, $b_N\le\mathbb P(G_N\ge T_N)=o(1)$. Since $T_N/N\to0$, this gives $F_N/N\to0$ in probability. There are at most $T_N$ positive integers below $T_N$ and at most $N$ support points above or at it. Splitting the entropy sum at $T_N$ yields the sum of the binary entropy of the split and the two conditional entropies weighted by $1-b_N$ and $b_N$. The entropy on $m$ possible values is at most $\log m$, by concavity of $\log$ applied to $\sum_y q_y\log(1/q_y)$ with weights $q_y$ on the positive probabilities. A group with probability zero contributes zero. Therefore
$$
H(F_N)\le\log 2+(1-b_N)\log T_N+b_N\log N,
\qquad
\log N-H(F_N)\ge\frac{1-b_N}{\sqrt a}-\log 2\to\infty.
$$
This completes Theorem 1. $\square$

## Conditional divisor tests

**Corollary 4 (PROVEN, pen and paper).** For any $d\in\mathcal D_N$ put $X=N/d$. For either $Y=G_N$ before support reduction or $Y=F_N$ after support reduction, one has
$$
\mathbb P\bigl(m\text{ divides }Y/d\mid d\text{ divides }Y\bigr)=\frac1m
\qquad\bigl(m\in\mathbb Z_{\ge1},\ m\le X,\text{ all prime factors of }m<N\bigr).
$$
For $G_N$ before support reduction, every $d\in\mathcal D_N$ also satisfies, for $0<c\le1$,
$$
\mathbb P\bigl(G_N/d\ge cX\mid d\text{ divides }G_N\bigr)
\le 2a\sum_{cX\le j\le X}\frac1j+CX^{-a}
\le 2a(1+\log(1/c))+X^{-a}.
$$
In particular, for any fixed $0<\delta\le1$ and $c>0$, the conditional relative tails tend to zero uniformly over the tested divisors with $N/d\ge N^\delta$ in the law $G_N$.

*Proof.* For each $m$ in the stated range, $md\in\mathcal D_N$. Under $d\mid Y$ the event that $m$ divides the quotient is the event $md\mid Y$, so its conditional probability is $(1/(md))/(1/d)=1/m$ in both laws. Before support reduction, the conditional mass in the tail from low labels $dj$ is at most
$$
\frac1X\sum_{cX\le j\le X}A(dj)\le 2a\sum_{cX\le j\le X}\frac1j.
$$
The remaining geometric component contributes at most its total conditional mass $CN^{s-1}d^{-s}/(1/d)=CX^{-a}$. The removal of factors $N$ in the prime case preserves the conditioning event and only decreases the quotient. When the reciprocal sum is nonempty, its first term is at most $1$, and the rest is at most $\log(1/c)$ by integral comparison starting at the first index $\max(1,\lceil cX\rceil)\ge cX$. This gives the bound. For fixed $c\in(0,1]$ and $X\ge N^\delta$, one has $X^{-a}\le e^{-\delta K}\to0$ as well as $a\to0$. For $c>1$, the tail event is contained in the event at $c=1$. The objective used for $F_N$ controls a single unconditional tail. The displayed conditional tail estimate is for $G_N$. $\square$

## Completion matrix

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| O1 | Relate interval divisibility and the large-label tail to the original problem | PROVEN (pen and paper) | ✅ done | Relation to interval data |
| O2 | Uniform power-sum bounds and bounded variation | PROVEN (pen and paper) | ✅ done | Lemma 2 |
| O3 | Prime number theorem input $\sum_{m\le v}\mu(m)=o(v)$ | PROVEN (published proof) | ✅ done | [1, §13.7 and Theorem 4.14] |
| O4 | Mathlib or Formal Conjectures formulation of the analytic input for a Lean version | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| O5 | Möbius sum identities, uniform cancellation and mass positivity | PROVEN (pen and paper) | ✅ done | Proposition 3 |
| O6 | Finite probability law, prime-factor restriction and choice of parameters for its tail | PROVEN (pen and paper) | ✅ done | The finite law |
| O7 | Reduce the support and bound the entropy of the resulting law | PROVEN (pen and paper) | ✅ done | Support reduction and entropy |
| O8 | Conditional divisibility tests and conditional tail before support reduction | PROVEN (pen and paper) | ✅ done | Corollary 4 |
| O9 | Uniform linear lower bound for actual interval labels | CONJECTURED | ⬜ open | `{{NEEDS_PROOF}}` |

## Remaining interval question

The marginal equations leave the positions of divisible labels unspecified. In an interval the positions of labels divisible by $d\in\mathcal D_N$ form the restriction of one residue class modulo $d$ to $\{1,\ldots,N\}$. The proof of a large-label tail for intervals requires information beyond the hypotheses of Theorem 1. [Mathematical audit](reviews/skeptic-divisor-marginals-2026-12-26.md)

## Prior entropy obstruction

**PROVEN (pen and paper, Pr_Huang).** The forum argument of 19 July 2026 already rules out a uniform $O(1)$ Shannon-entropy deficit for actual intervals. It chooses the residues of $n$ independently and uniformly modulo the least powers of the primes $p<N$ that exceed $N$. The Chinese remainder theorem realizes these choices by a positive integer $n$. Write $Q=N\prod_{p<N}(1-1/p)\asymp N/\log N$ by Mertens' product estimate [1, Theorem 13.13]. For every positive integer $u\le Q$, the exact valuations of $u$ are below these prime-power cutoffs. At each position, the probability of the label $u$ is $Q/(Nu)$, by multiplying the probabilities of the specified exact valuations. Thus the multiplicity $m_u$ has mean $Q/u$. By Jensen's inequality for $z\log z$, extended by zero at $z=0$, the expected unnormalized entropy deficit $\sum_u m_u\log m_u$ is at least $\sum_{u\le Q}(Q/u)\log(Q/u)\gg N\log N$. For the last estimate, it suffices to sum over $u\le\sqrt Q$, where $\log(Q/u)\ge(\log Q)/2$. Division by $N$ gives the Shannon-entropy deficit. The result in this note concerns failure of a constant-scale tail in the relaxation with exact real-weight divisibility marginals. [Pr_Huang's forum comment](https://www.erdosproblems.com/forum/thread/461#post-7850)

[1] Tom M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976. Section 13.7 proves the prime number theorem, and Theorem 4.14 gives the assertion about $M(v)$. [Publisher record](https://doi.org/10.1007/978-1-4757-5579-4)

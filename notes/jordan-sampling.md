# Sampling divisors with the Jordan totient in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. Here we study three estimates for individual intervals. [The earlier comparison](large-parts.md) samples successive prime powers and gives a residual logarithm close to uniform on $[0,A]$. Theorem 1 below samples a divisor in one step. Its residual logarithm has an exponential tail up to $\log T$, and its error depends linearly on the truncated mean gap. Theorems 2 and 3 compare that gap with the discrepancy in the exact product of the large prime factors.

Let $T\ge 3$, $n\ge0$ be integers. Let $I,U,V$ be independent and uniform on $[1,T]\cap\mathbb Z$. Use natural logarithms. Write $X=s_T(n+I)$, $g=\log(T/X)$, $\rho=\mathbb P(X>T)$, and $g_+=\max(g,0)$. Set
$$
 G_A=\mathbb E\min(1,g_+/A),\qquad 1\le A\le\log T.
$$
All constants below are absolute.

For $0<s\le1$ use the Jordan totient
$$
 J_s(d)=d^s \eta_s(d),\qquad
 \eta_s(d)=\prod_{p\mid d}(1-p^{-s}).
$$

**Theorem 1 (shorter intervals, PROVEN, pen and paper).** Set $s=1/A$, $Z=\sum_{m\le T}m^s$, $M_d=\lfloor T/d\rfloor$ and $r_d=\lfloor n/d\rfloor$. Sample a positive integer $d\le T$ with probability $J_s(d)M_d/Z$, then $v$ uniformly among the integers in $r_d<v\le r_d+M_d$. This gives
$$
 \mathbb P(\log(T/d)\ge u)=e^{-u/A}(1+O(1/A))\qquad(0\le u\le\log T),
 \tag{1}
$$
where the endpoint $u=\log T$ counts $d=1$. There is a coupling with the uniform position $I$ giving
$$
 \mathbb P(n+I=dv,\ X=d s_{M_d}(v))\ge1-O(\rho+G_A+1/A),
$$
and
$$
 \left|f(n,T)/T-\mathbb E[f(r_d,M_d)/M_d]\right|\ll \rho+G_A+1/A.
 \tag{2}
$$

Let $D_A(m)=\prod_{p>e^A}p^{v_p(m)}$. Call a positive integer rough here if all its prime divisors exceed $e^A$. This includes $1$. Fix $H,K\ge1$. As in [Theorem 1 of the earlier comparison](large-parts.md), for each rough integer $d$ choose an integer $1\le h_d\le H$ and a partition of the position interval into at most $K$ subintervals. Write $B_d$ for the index of the subinterval. Let $\Delta$ denote the total variation distance (the supremum over events) between
$$
 (d,(n+I)\bmod h_d,B_d(I)),\quad d=D_A(X)
 \qquad\text{and}\qquad
 (d,U\bmod h_d,B_d(V)),\quad d=D_A(U).
$$
Here $V$ records an independent position. Write $\Delta_A$ for the distance when both observations are omitted, taking $h_d=1$ and one bin for each $d$.

**Theorem 2 (comparison, PROVEN, pen and paper).** For $1\le b\le A$ and an absolute $c>0$,
$$
 \Delta \ll \rho+b\left(G_A+\frac{1+\log(HK)}A\right)+\exp(-c b e^b).
 \tag{3}
$$
In particular, when $z=G_A+(1+\log(HK))/A$ is sufficiently small, one obtains $\Delta\ll \rho+z\log\log(1/z)$ by taking $b=2\log\log(1/z)$.

**Theorem 3 (converse, PROVEN, pen and paper).** For every integer $2\le r\le(\log T)/A$,
$$
 G_A\ll\frac1A+\frac{r}{\log(2r)}(\rho+\Delta_A)^{1-1/r}.
 \tag{4}
$$

## 1. Sums of the Jordan totient

The identity $\sum_{d\mid m}J_s(d)=m^s$ holds by telescoping $J_s(p^a)=p^{as}-p^{(a-1)s}$ for $a\ge1$ and multiplying over primes. We use the prime sums in [Lemma 2, equations (3) and (4), of the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) and the bound $\sum_{p\le z}\log p\ll z$ in its proof. The latter also gives $\pi(z)\ll z/\log z$ for $z\ge2$ by counting primes above and below $\sqrt z$ separately.

**Lemma 4 (PROVEN, pen and paper).** Uniformly for $x\ge1$,
$$
 \sum_{2\le d\le x} J_s(d)\ll s x^{1+s},\qquad
 \sum_{d\le x}\frac{J_s(d)}d=x^s(1+O(s)).
 \tag{5}
$$

*Proof.* For the first bound,
$$
 \sum_{m\le x}\frac{\eta_s(m)}m
 \le \prod_{p\le x}\left(1+\frac{1-p^{-s}}{p-1}\right)
 \ll 1+s\log x.
$$
Indeed split the logarithm at $p=e^{1/s}$. Up to that point use $1-p^{-s}\le s\log p$ and $\sum_{p\le z}(\log p)/p=\log z+O(1)$. Above it use $\sum_{p\le z}1/p=\log\log z+O(1)$, absorbing the convergent denominator corrections. Expand $\log d$ by exact powers $p^a\Vert d$, using $\eta_s(p^a m)=\eta_s(p)\eta_s(m)$ when $p\nmid m$. By $\sum_{p^a\le z}a\log p\ll z$,
$$
 \sum_{d\le x}\eta_s(d)\log d
 \le \min(1,s\log x)\sum_{m\le x}\eta_s(m)\sum_{p^a\le x/m}a\log p
 \ll s x\log x.
$$
The prime-power estimate follows from $\sum_{p\le z}\log p\ll z$ for the first powers and $O(\sqrt z(1+\log z)^2)$ for the others. Divide by $\log(x/2)$ on the upper half when $x\ge4$, and sum over dyadic halves, treating $d=2,3$ separately. Multiplying by at most $x^s$ proves the first bound. For the second, let $N=\lfloor x\rfloor$. Then
$$
 N\sum_{d\le N}\frac{J_s(d)}d
 =\sum_{m\le N}m^s+O\left(\sum_{2\le d\le N}J_s(d)\right).
$$
There is no rounding error at $d=1$. The sum of powers lies between $N^{1+s}/(1+s)$ and $N^{1+s}$, and $(x/N)^s=1+O(s)$. This proves (5). $\square$

## 2. Shorter intervals

*Proof of Theorem 1.* The divisor identity normalizes the sampling rule. For (1) put $x=Te^{-u}$. Replacing $M_d$ by $T/d$ up to $x$ costs $O(s x^{1+s})$ in the numerator by (5), and $Z=T^{1+s}(1+O(s))$.

For each $1\le i\le T$ with $X_i=s_T(n+i)\le T$ give each $d\mid X_i$ mass $J_s(d)/T^{1+s}$. This uses at most $1/T$ per position. The total mass used is at least $1-\rho-G_A$, by $1-e^{-z}\le\min(1,z)$ for $z\ge0$. Write $n+i=dv$ and retain $r_d<v\le r_d+M_d$ and $X_i/d<M_d$. At most one multiple is outside that interval for each $d$. The extra exclusion $X_i/d=M_d$ implies $dM_d\mid n+i$, costing at most two positions because $dM_d>T/2$. Summed over $d$ the loss is $O(s)$ by (5), including $O(1/T)$ for $d=1$. Every prime of $d$ is below $T$ because $d\mid X_i$. On all retained pairs $X_i/d=s_T(v)=s_{M_d}(v)$. The mass at such a pair is at most $J_s(d)/Z$, so we may couple the two remaining marginals arbitrarily.

For each $d$ count distinct retained parent labels and multiply their number by $J_s(d)/T^{1+s}$. The sum over $d$ lies below both quantities in (2), since dividing by $d$ preserves distinctions and the total weight at any one parent label is at most $1/T$. Its deficit from the parent count, normalized by $T$, is at most the total unused mass in that marginal. To see this choose one representative for each parent label. The weight retained for that label is at least the weight retained at its representative. The child deficit is bounded in the same way by choosing one representative for each pair of a divisor and a child label. This proves (2). $\square$

## 3. Recovering exact large prime factors

*Proof of Theorem 2.* Set $s=b/A$. Given an event of the observed triple, let $F_d(w,i)$ be its indicator on $(d,w\bmod h_d,B_d(i))$. With $\mu$ the Möbius function, define
$$
 C_m(w,i)=\frac1{\eta_s(m)}\sum_{k\mid m}\mu(k)k^{-s} F_{m/k}(w,i),
 \qquad
 W(m)=\sum_{p\mid m}p^{-s}.
$$
For every positive integer $x$ and fixed $(w,i)$ we have the exact identity
$$
 T^{-s}\sum_{t\mid x}J_s(t) C_{D_A(t)}(w,i)
       =(x/T)^s F_{D_A(x)}(w,i).
 \tag{6}
$$
Indeed, summing $J_s$ on the small-prime part gives $(x/D_A(x))^s$. Write $u=D_A(x)$. The remaining sum over $m\mid u$ is
$$
 \sum_{m\mid u}m^s\sum_{k\mid m}\mu(k)k^{-s}F_{m/k}
 =\sum_{d\mid u}d^s F_d\sum_{k\mid u/d}\mu(k)=u^s F_u.
$$
The absolute coefficient sum of $C_m$ is
$$
 B(m)=\prod_{p\mid m}\frac{1+p^{-s}}{1-p^{-s}}\le e^{4W(m)}
$$
for rough $m$, since $p^{-s}\le e^{-b}\le e^{-1}$.

Apply (6) with $x=X\le T$, $(w,i)=(n+I,I)$, omitting rows $X>T$. For the reference use $x=U$, $(w,i)=(U,V)$. Undoing both tilts and the omission costs $O(\rho+bG_A+s)$, using $Z/T^{1+s}\ge1/(1+s)$. To bound the remaining difference, consider the two enlarged measures on divisor and position, summing over $t\le T$ with $t\mid n+I$ or $t\mid U$ respectively and weighting each such divisor by $J_s(t)/T^s$. The reference expansion is already the whole enlarged reference measure. The actual expansion is a positive submeasure before applying the functions $C$. The enlarged actual mass differs from the reference by $O(s)$, by the unit counting error for each $t$ and (5). Hence the extra actual mass is $O(\rho+bG_A+s)$.

For $W(D_A(t))\le1$, the cost of that extension is at most $e^4$ times its extra mass. In comparing the enlarged measures, fix $t$ and one term $F_d$ of $C_{D_A(t)}$. For $h=h_d$ the residues compatible with being divisible by $t$ are the multiples of $\gcd(t,h)$ modulo $h$. In a bin of length $L$ each such residue has count $L\gcd(t,h)/(th)+O(1)$ in the actual interval, and the reference count multiplied by $L/T$ has the same main term with error $O(L/T)$. The sum over bins and residues, divided by $T$, is $O(HK/T)$. A crude bound is $O(1/t)$ since $t\le T$. Sum over the terms with their absolute coefficients, which total at most $e^4$, then use
$$
 T^{-s}\sum_{t\le T} J_s(t)\min(HK/T,1/t)
       \ll s(1+\log(HK)).
$$
For $2\le t\le T/(HK)$ use (5) directly. Above $T/(HK)$ use (5) on dyadic ranges with $t\ge2$. For $t=1$ use $s\ge1/\log T$ and split at $HK=\sqrt T$.

It remains to bound terms with $W(D_A(t))>1$ in both original expansions. For fixed $t$ the enlarged actual mass is at most twice the reference mass, since the translated count is at most $\lceil T/t\rceil$. For the reference, $t\mid U$ implies $W(D_A(t))\le W(D_A(U))$, and the sum of weights at $U$ is $(U/T)^s\le1$. It therefore suffices to bound $\mathbb E[e^{4Y}\mathbf 1_{Y>1}]$ for $Y=W(D_A(U))$.

For $\lambda>0$ expand the Euler product for the exponential and use $\mathbb P(d\mid U)\le1/d$ to obtain
$$
 \mathbb E e^{\lambda Y}\le
 \exp\left(\sum_{p>e^A}\frac{e^{\lambda p^{-s}}-1}{p}\right)
 \le\exp\left(C(e^{\lambda e^{-b}}-1)/b\right).
$$
The last estimate uses convexity on $[0,e^{-b}]$ and $\sum_{p>e^A}p^{-1-s}\ll e^{-b}/b$. The latter follows by summing over $e^{A+j}<p\le e^{A+j+1}$ for integers $j\ge0$, using the elementary prime bound $\pi(x)\ll x/\log x$ and $0<s\le1$. For large $b$ take $\lambda=b e^b/2$, giving
$$
 \mathbb E[e^{4Y}\mathbf 1_{Y>1}]\le e^{4-\lambda}\mathbb E e^{\lambda Y}\ll e^{-c b e^b}.
$$
For bounded $b$ use $\lambda=4$ and enlarge the constant. This proves (3). For the stated choice of $b$ when $z$ is small, $A\ge 1/z$ makes $1\le b\le A$ and $b e^b=2\log\log(1/z)\log^2(1/z)$ makes the last error $O(z)$. $\square$

## 4. A converse from moments

*Proof of Theorem 3.* Choose a new coupling of $I$ and $U$ with the same uniform marginals so that $D_A(X)=D_A(U)$ outside an event of probability $\Delta_A$. This is possible by matching the smaller mass at every common value and then sampling positions conditionally. Put
$$
 S=\sum_{p\le e^A,\ p\mid n+I}\log p,\qquad Y=\log(T/D_A(U)).
$$
As $e^A\le\sqrt T$, ordinary divisibility counts give $\mathbb E S=A+O(1)$. Also
$$
 \mathbb E Y\le \mathbb E\log(T/U)+\sum_{p\le e^A}\frac{\log p}{p-1}\le A+O(1).
$$
Let $B$ be the union of the mismatch event and $\{X>T\}$. On its complement $Y\ge S+g$. Since $Y\ge0$ everywhere, we obtain
$$
 G_A\le \Delta_A+\frac{O(1)+\mathbb E[S\mathbf1_B]}{A}.
$$

Take independent Bernoulli variables $Z_p$ with means $1/p$ and let $S_0=\sum_{p\le e^A}Z_p\log p$. On expanding the $r$th power of $S$, every product of indicators asks for divisibility by a squarefree integer at most $e^{rA}\le T$. Its probability is at most twice the reciprocal of that integer. Thus $\mathbb E S^r\le 2\mathbb E S_0^r$. By convexity, for $\lambda>0$,
$$
 \mathbb E e^{\lambda S_0/A}\le
 \exp\left(\sum_{p\le e^A}\frac{e^{\lambda\log p/A}-1}{p}\right)
 \le\exp(C(e^\lambda-1)).
$$
Apply $x^r\le(r/(e\lambda))^r e^{\lambda x}$ for $x\ge0$ with $\lambda=\log(2r)$. This yields $\|S\|_r\ll A r/\log(2r)$. Hölder's inequality on $B$ now proves (4). $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| P1. Prime sums and the elementary upper bound for primes | PROVEN (paper) | ✅ done | [Lemma 2 and its proof](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| J1. Divisor identity, normalization and uniform bounds in $s$ | PROVEN (paper) | ✅ done | §1, Lemma 4 and start of §2 |
| J2. Residual tail and position coupling, including endpoints | PROVEN (paper) | ✅ done | §2, first two paragraphs |
| J3. Distinct labels in both marginals | PROVEN (paper) | ✅ done | §2, representative argument |
| J4. Inversion, both observations and rounding | PROVEN (paper) | ✅ done | §3, identity (6) and enlarged measures |
| J5. Exponential tail for the inversion coefficients and choice of $b$ | PROVEN (paper) | ✅ done | §3, exponential moment |
| J6. Converse by coupling and higher moments | PROVEN (paper) | ✅ done | §4 |
| L1. Formal proofs of P1 and J1–J6 | CONJECTURED | ⬜ open | No formalization claimed |

**Remaining question.** The [selection theorem](rough-divisors.md#7-selection-of-shorter-intervals) controls the gap relative to $\log T$. On any sequence with $f(n,T)/T\to0$, however, $G_A\to1$ for every fixed $A\ge1$. Indeed, each label at least $Te^{-A}$ occurs at most $1+e^A$ times by the [threshold criterion](logarithmic-atom.md), so the fraction of positions with $g<A$ tends to zero. Ruling out such sequences remains open.

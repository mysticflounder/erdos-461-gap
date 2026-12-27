# Joint divisor tests at prescribed shifts in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and notes](https://www.erdosproblems.com/461)

The uniform linear bound remains **CONJECTURED**. We study a relaxation in which the base point has an arbitrary probability law and the shifts to be tested are prescribed in advance. All the smooth parts in a sample come from the same base point. The law may depend on the entire set of shifts.

Let $T\ge 2$ be an integer and write
$$
\mathcal D_T=\{1\le d\le T: d\text{ is an integer and every prime dividing }d\text{ is below }T\}.
$$
Given integers $h_1,\ldots,h_H$ and $d_i\in\mathcal D_T$, call the tuple compatible if $\gcd(d_i,d_j)$ divides $h_i-h_j$ for all $i,j$. All logarithms are natural.

**Theorem 1 (PROVEN, pen and paper).** Fix any sequence of positive integers $H=H(T)$ with $\log H=o(\log T)$. For every set of $H$ distinct shifts $h_1,\ldots,h_H$ in $\{0,\ldots,T\}$ there is a finitely supported random positive integer $U$ such that the labels $F_i=s_T(U+h_i)$ have identical distributions and satisfy
$$
\mathbb P(d_i\mid F_i\text{ for all }i)=
\begin{cases}
1/\operatorname{lcm}(d_1,\ldots,d_H)&\text{if the tuple is compatible},\\
0&\text{otherwise}
\end{cases}
\qquad(d_i\in\mathcal D_T).
\tag{1}
$$
The laws can be chosen so that for each fixed $\epsilon>0$,
$$
\max_{1\le i\le H}\mathbb P(F_i\ge\epsilon T)\longrightarrow 0
\tag{2}
$$
uniformly over the prescribed shifts. There is no restriction on the least common multiple in (1).

**Proposition 2 (PROVEN, pen and paper).** For every sufficiently large $T$, suppose (1) holds for a law of $U$ for each pair of shifts $\{0,h\}$ with $1\le h\le T$. If the distribution of the label at shift $0$ is the same across all those pairs, then $\mathbb P(s_T(U)>T)\ge c$ for an absolute $c>0$ under that common distribution.

**Proposition 3 (PROVEN, pen and paper).** Fix $0<\alpha\le1$ and $0<\delta<1$. For every sufficiently large $T$ and every set of $H\ge T^\alpha$ distinct shifts in $\{0,\ldots,T\}$, any law of $U$ satisfying (1) has
$$
\mathbb P(s_T(U+h_i)>T)\ge c_{\alpha,\delta}
$$
for all but $O_{\alpha,\delta}(H^\delta)$ indices $i$, where $c_{\alpha,\delta}>0$ depends only on $\alpha,\delta$. No agreement of the label distributions is required.

### Relation to intervals

**PROVEN (pen and paper).** If $U$ is uniform on $T$ consecutive positive integers, an incompatible tuple has probability zero. A compatible tuple prescribes one residue class of $U$ modulo $D=\operatorname{lcm}(d_1,\ldots,d_H)$ by the Chinese remainder theorem. Indeed at each prime the congruence at maximal exponent contains all the restrictions at smaller exponents. The count in the interval is either $\lfloor T/D\rfloor$ or $\lceil T/D\rceil$, so its probability differs from $1/D$ by at most $1/T$. For $D>T$ the error allowance exceeds the main term. Both propositions rely on tests with $D>T$.

For a fixed nonnegative integer $n$ take $U$ uniform on $\{n+1,\ldots,n+T\}$. A label $l$ occurs at most $1+T/l$ times by divisibility. At most $\epsilon T$ positive integer labels lie below $\epsilon T$. Hence
$$
\mathbb P(s_T(U)\ge\epsilon T)\le(1+1/\epsilon)f(n,T)/T,
\qquad
f(n,T)/T\le\epsilon+\mathbb P(s_T(U)\ge\epsilon T).
$$
Thus a fixed positive tail at some fixed fraction of $T$ would yield a linear bound in the question, and any linear bound would yield such a tail.

The [one-row construction](divisor-marginals.md) gives exact divisor probabilities with vanishing tails and at most $T$ labels. Theorem 1 addresses joint probabilities. Its weights are real and it imposes no bound of $T$ on the number of possible outcomes. It also leaves out the requirement that $U$ be uniform on a single interval. Proposition 2 explains the importance of choosing the shifts before the law. Proposition 3 gives the restriction on the number of shifts even when the law can depend on the shift set.

### Construction

For any prime $p$ dividing no shift difference, at most one row may be divisible by $p$. Independent draws from the one-row law can violate this condition. We remove all collisions at each such large prime by a linear transformation. This transformation preserves every compatible test but uses negative coefficients. To prove positivity of the transformed law we first bound the mass of an integer in terms of the mass of its quotient by a prime power.

## 1. Controlling single-row masses

**Lemma 4 (PROVEN, pen and paper).** For integers $K\ge 1$ and sufficiently large $T$ depending on $K$, put $a=K/\log T$, $s=1-a$ and $m_p=\lfloor\log T/\log p\rfloor$ for every prime $p\le T$. There is a law $G$ on positive integers with the following description.

* It places mass $A(k)/T$ at each $1\le k\le T$, where, for an absolute $c_0>0$,
  $$
  c_0 a (T/k)^s\le A(k)\le 2 a (T/k)^s.
  \tag{3}
  $$
* It adds mass $C T^{-a}$ for a constant $0<C\le1$ distributed as $\prod_{p\le T}p^{V_p}$. The exponents $V_p$ are independent, with values in $\{0,\ldots,m_p\}$ and $\mathbb P(V_p\ge j)=p^{-js}$ for $0\le j\le m_p$.
* It satisfies $\mathbb P_{Y\sim G}(d\mid Y)=1/d$ for every positive integer $d\le T$.

For any subset $\mathcal B$ of the primes below $T$, let $w$ be the mass function after keeping just the prime factors in $\mathcal B$ with multiplicity. On the finite set
$$
\mathcal X=\left\{\prod_{p\in\mathcal B}p^{v_p}: 0\le v_p\le m_p,\quad v_p\in\mathbb Z\right\}
$$
all masses $w(x)$ are positive. For an absolute $D_0$,
$$
w(xp^j)\le D_0 p^{-js} w(x)
\qquad (x\in\mathcal X,\ p\in\mathcal B,\ p\nmid x,\ 1\le j\le m_p).
\tag{4}
$$

*Proof.* Use [Lemma 2, Proposition 3 and the finite law in the one-row note](divisor-marginals.md#power-sum-estimates) with $N=T$, before removing any factor $T$ when $T$ is prime and before reducing the support. That construction gives $C\in[1-a,1-a/2]$ and
$$
\sum_{\substack{k\le T\\d\mid k}} A(k)=T/d-C(T/d)^s.
$$
Adding the second component contributes $CT^{-a}d^{-s}$ to the probability, so the total is $1/d$. This also proves normalization by taking $d=1$.

To verify (3), the proof of that proposition gives, with $x=T/k$,
$$
\frac{A(k)}{ax}=x^{-a}+E_a(x),\qquad
E_a(x)=\frac{1}{x}\sum_{m\le x}\mu(m)u_a(x/m),
$$
where $\mu$ is the Möbius function. The error tends to zero as $x\to\infty$ uniformly over $0<a\le1/2$. For fixed $B>1$, Lemma 2 of that note gives $|u_a(y)|\le1-\delta_B$ on $[1,B]$ for some $0<\delta_B<1$, hence $|E_a(x)|\le1-\delta_B$ there.

Choose an absolute $B$ so that $|E_a(x)|\le1/4$ for $x\ge B$. For fixed $K$ take $X_0(K)\ge B$ so that $|E_a(x)|\le e^{-K}/2$ for $x\ge X_0(K)$. For sufficiently large $T$ we have $x^{-a}\ge\max(1/2,1-\delta_B/2)$ on $[1,X_0(K)]$. On $[1,B]$ this gives $|E_a(x)|\le(1-\delta_B/2)x^{-a}$ since $(1-\delta_B/2)^2\ge1-\delta_B$. On $[B,X_0(K)]$ we have $|E_a(x)|\le x^{-a}/2$, and the latter estimate holds from $X_0(K)$ to $T$ since $x^{-a}\ge e^{-K}$. This proves (3) with $c_0=\min(1/2,\delta_B/2)$.

The independent component has positive mass on all of $\mathcal X$. For the first component, every summand $A(xp^j b)/T$ in the projection, with $b$ supported outside $\mathcal B$ and $xp^jb\le T$, has a corresponding summand $A(xb)/T$ in $w(x)$. By (3) the ratio is at most $(2/c_0)p^{-js}$. In the second component the ratio of the mass at exponent $j$ to that at exponent zero is $p^{-js}$ if $j<m_p$, and $p^{-js}/(1-p^{-s})$ if $j=m_p$. Since $s\ge1/2$ the latter is at most $4p^{-js}$. Taking $D_0=\max(4,2/c_0)$ proves (4). $\square$

## 2. Removing collisions at large primes

**PROVEN (pen and paper).** For the rest of the proof of Theorem 1 set
$$
R=\left\lceil(H+1)^3(\log T)^2\right\rceil.
$$
Since $\log R=o(\log T)$, for each fixed $K$ we may choose a threshold beyond which Lemma 4 holds, $a\le1/16$ and $a\log R\le1/K$. Take these thresholds strictly increasing in $K$ and use the largest $K$ whose threshold has been reached. Then $K\to\infty$ and $a\log R\to0$. For now assume $T$ sufficiently large.

Let $\mathcal S$ contain the primes below $T$ that are at most $R$ or divide some nonzero difference $h_i-h_j$, and let $\mathcal B$ contain all the other primes below $T$. Take $\mathcal X$ and $w$ from Lemma 4. Start with the product probability measure $w^{\otimes H}$ on $\mathcal X^H$.

For a prime $p\in\mathcal B$ consider the exponent vector $v=(v_1,\ldots,v_H)$ of $p$ in the rows. Write $r=\#\{i:v_i>0\}$ and $e_i$ for the $i$th unit vector. Holding every other prime fixed, apply the following linear map on point masses at this prime.
$$
\delta_v\ \longmapsto\
\sum_{i:v_i>0}\delta_{v_i e_i}+(1-r)\delta_0.
\tag{5}
$$
The maps commute as they act on different primes. Let $W$ be the signed measure obtained after applying all of them. Each map preserves total mass and every test depending on just one entry of $v$. Indeed if that entry is positive, the one term retaining it has coefficient $1$ and the total coefficient at zero for that entry is $0$. If the entry is zero, all the output terms keep it zero.

In particular each row still has law $w$, as an indicator of any one value in a row is a product of such tests over the primes. Suppose that $b_1,\ldots,b_H\le T$ are positive integers supported on $\mathcal B$ and no prime divides two of them. The event that $b_i$ divides row $i$ for every $i$ has $W$-mass $\prod_i b_i^{-1}$. Each local test involves at most one row, so the mass is unchanged from the independent product, where Lemma 4 gives the asserted formula. If a prime divides two of the $b_i$, the mass is zero because every output of (5) has at most one positive entry at that prime.

### Positivity

Fix a target tuple $x\in\mathcal X^H$ having at most one positive entry at each prime. Call a prime in $\mathcal B$ occupied if it occurs in $x$, and empty otherwise. At an occupied prime every input vector contributing to $x$ must match the unique positive entry, and the other entries may be arbitrary. Each such vector contributes with coefficient $1$ in (5).

Fix one choice of these vectors at all occupied primes. Complete it to a base tuple $b$ by assigning the zero vector at all empty primes. Its contribution is $w^{\otimes H}(b)>0$. Any other contributing input with the same choices must have at least one empty prime assigned a nonzero vector. At such a prime the vector must have $r\ge2$ positive entries, with coefficient $1-r$.

Insert these nonzero vectors one prime at a time. For each inserted exponent $j$ in a row, (4) bounds the ratio of new to old mass by $D_0p^{-js}$, uniformly in all the other primes. Thus the sum of the absolute values of the other contributions for the fixed choices, divided by $w^{\otimes H}(b)$, is at most
$$
\prod_{p\in\mathcal B}(1+U_p)-1,\qquad
U_p=\sum_{r=2}^H (r-1)\binom Hr
       \left(D_0\sum_{j=1}^{m_p}p^{-js}\right)^r.
\tag{6}
$$
Indeed the product expansion over empty primes sums the bounds over all choices of the inserted primes. Subtraction of one omits the base tuple, and including the occupied primes only increases this upper bound.

We have $H R^{-s}=(H/R)R^a\to0$ and $\sum_{j=1}^{m_p}p^{-js}\le 2p^{-s}$ for $p>R$ and large $T$. Using $\binom Hr\le H^r/r!$ in (6), the series starting at $r=2$ gives $U_p\ll H^2p^{-2s}$. Consequently
$$
\sum_{p\in\mathcal B}U_p\ll H^2 R^{1-2s}=(H^2/R)R^{2a}=o(1),
$$
by comparison with the integral of $t^{-2s}$ and the choices of $R$ and $a$. The product in (6) is at most $\exp(\sum_p U_p)$ before subtraction of one. Hence the relative error is less than one for large $T$. Summing the positive totals over all choices at occupied primes proves $W(x)\ge0$. All other targets have mass zero, so $W$ is a probability measure.

## 3. Realization by a common base point

**PROVEN (pen and paper).** Draw $(X_1,\ldots,X_H)$ from $W$. Independently of this draw and of one another, choose residues $z_p$ uniformly modulo $p^{m_p+1}$ for $p\in\mathcal S$. Let
$$
B_i=\prod_{p\in\mathcal S}p^{\min(v_p(z_p+h_i),m_p+1)},\qquad
F_i=X_i B_i,
$$
where $v_p$ is the exponent of $p$ and $v_p(0)=\infty$. This expression does not depend on the representatives of $z_p$. The $B_i$ have identical distributions because each $z_p+h_i$ is uniform. The $X_i$ all have distribution $w$, and the two arrays are independent, giving identical distributions of the $F_i$.

For $d_i\in\mathcal D_T$, all exponents tested at $p$ are at most $m_p$. At $p\in\mathcal S$ the congruences for $z_p$ have probability zero if incompatible. Otherwise the test of largest exponent determines the joint test and gives probability $p^{-\max_i v_p(d_i)}$. At $p\in\mathcal B$ no difference of two shifts is divisible by $p$. Thus the tests on $\mathcal B$ are compatible precisely when no prime in $\mathcal B$ is required in two different rows. Section 2 gives the joint probability on these primes. Multiplying by the factors from $\mathcal S$ gives (1).

To realize each sample by one integer $U$, for $p\in\mathcal S$ lift $z_p$ to a residue modulo $p^{m_p+2}$. Since $p^{m_p+1}>T$, at most one row reaches the cap. If a row does, omit the unique digit that would raise its exponent further. Every exponent below the cap is unchanged by the lift. For an occupied $p\in\mathcal B$ with exponent $j>0$ in row $i$, prescribe
$$
U\equiv-h_i+p^j\pmod{p^{j+1}}.
$$
Every other row then has exponent zero at $p$. For an empty $p\in\mathcal B$, choose a residue of $U$ modulo $p$ outside the $H$ forbidden classes, possible because $p>R>H$. Combine the prescriptions by the Chinese remainder theorem, taking the least positive representative after fixing the digit and residue choices. This realizes all $F_i=s_T(U+h_i)$. The construction has finitely many samples, so $U$ has finite support.

For the remaining finitely many $T$ where the large-$T$ construction has not been applied, put all primes below $T$ in $\mathcal S$ and use just the uniform residues and lifts of this section. This gives (1) and identical distributions for those $T$ as well.

## 4. The tail estimate

**PROVEN (pen and paper).** For each row, uniformity of the residues gives
$$
\mathbb E\log B_i\le\sum_{p\in\mathcal S}\frac{\log p}{p-1}
\ll \log R+\frac{H^2\log T}{R}\ll\log R.
\tag{7}
$$
Indeed the expected capped exponent is at most $\sum_{j\ge1}p^{-j}=1/(p-1)$. For $p\le R$ use [Lemma 2, (3) in the gap-dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) and $1/(p-1)\le 2/p$. For $p>R$ in $\mathcal S$, charge $\log p$ to one nonzero difference it divides. Each of the fewer than $H^2$ differences costs at most $\log T$ in total.

Set $b=\sqrt{(\log R)/a}$, so $ab\to0$ and $(\log R)/b\to0$. Markov's inequality and (7) give $\mathbb P(\log B_i>b)=o(1)$. Projection onto $\mathcal B$ can only decrease the original integer. Thus, using the marginal $w$ from Section 2 and the law $G$ in Lemma 4, we obtain for fixed $\epsilon>0$
$$
\begin{aligned}
\mathbb P(F_i\ge\epsilon T)
&\le o(1)+\mathbb P_{Y\sim G}(Y\ge\epsilon T e^{-b})\\
&\le o(1)+Ce^{-K}+2a\sum_{\epsilon T e^{-b}\le k\le T}\frac1k\\
&\le o(1)+Ce^{-K}+2a(1+b+|\log\epsilon|)\to0.
\end{aligned}
$$
Here (3) gives $A(k)/T\le 2a/k$ since $s\le1$, and the harmonic sum is bounded by its first term plus an integral. The estimates are uniform in the row and the set of shifts. This completes Theorem 1. $\square$

## 5. Limits on the choice of shifts

**Lemma 5 (PROVEN, pen and paper).** Fix an integer $L\ge2$. Suppose $\mathcal P$ is a set of primes below $T$, each larger than $T^{1/L}$, with
$$
\lambda_T=\sum_{p\in\mathcal P}1/p\ \longrightarrow\ \lambda\in(0,1).
$$
Suppose a positive integer-valued random variable $F$ satisfies
$$
\mathbb P(p_1\cdots p_r\mid F)=\frac1{p_1\cdots p_r}
\tag{8}
$$
for any $r$ distinct primes of $\mathcal P$ and $r\in\{L,L+1\}$. Then
$$
\liminf_{T\to\infty}\mathbb P(F>T)
\ge \frac{\lambda^L}{L!}\left(1-\frac{L\lambda}{L+1}\right)>0.
\tag{9}
$$
The estimates depend on $F$ only through (8).

*Proof.* Let $Z$ count distinct primes of $\mathcal P$ dividing $F$. For $r\in\{L,L+1\}$, summing (8) over ordered distinct primes gives
$$
0\le\lambda_T^r-r!\,\mathbb E\binom Zr
\le\binom r2\lambda_T^{r-2}\sum_{p\in\mathcal P}p^{-2}=o(1).
$$
Each repeated tuple has two equal entries and $\sum p^{-2}\le T^{-1/L}\lambda_T$. For integers $z\ge0$,
$$
\mathbf1_{\{z\ge L\}}\ge\binom zL-L\binom z{L+1}.
$$
Both sides are zero below $L$ and one at $L,L+1$. For $z\ge L+2$ the right side is $\binom zL(1-L(z-L)/(L+1))\le0$. Taking expectations gives (9) since $Z\ge L$ forces $F>T$. $\square$

*Proof of Proposition 2.* Take $\mathcal P=\{p:T^{1/3}<p\le\sqrt T,\ p\text{ prime}\}$. By [Lemma 2, (4) of the gap-dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), $\lambda_T\to\log(3/2)$. For three or four distinct primes in $\mathcal P$, partition them into two nonempty groups of size at most two. Write $a,b$ for their respective products, both in $\mathcal D_T$. Use the law for shifts $0,b$ and test moduli $a,b$ respectively. The tuple is compatible because $a,b$ are coprime. These tests ask for $a\mid U$ and $b\mid U+b$, precisely the event $ab\mid s_T(U)$. By (1) its probability is $1/(ab)$. The common distribution at shift zero therefore satisfies (8) with $L=3$. Lemma 5 proves the claim. $\square$

*Proof of Proposition 3.* Choose an integer $L>4/(\alpha\delta)$ and put
$$
\mathcal P=\{p:H^{\delta/4}<p\le H^{\delta/2},\ p\text{ prime}\}.
$$
Since $T^\alpha\le H\le T+1$, these primes lie in $(T^{1/L},T)$ for large $T$. The same prime sum estimate gives $\lambda_T\to\log 2$ uniformly over this range of $H$.

For fixed $p\in\mathcal P$, call an index $i$ exceptional if fewer than $L+1$ other shifts are congruent to $h_i$ modulo $p$. Such an index lies in a residue class containing at most $L+1$ shifts, so at most $(L+1)p$ indices are exceptional for $p$. The number exceptional for any of these primes is at most
$$
(L+1)\sum_{p\in\mathcal P}p\le (L+1)H^\delta.
$$

Fix an index $i$ outside this union and any $r\in\{L,L+1\}$ distinct primes $p_1,\ldots,p_r$ in $\mathcal P$. For each $j$ choose an index $k_j\ne i$ with $h_{k_j}\equiv h_i\pmod{p_j}$, keeping the $k_j$ distinct. At each stage there are at least $L+1$ candidates and at most $L$ earlier choices. Take modulus $p_j$ at shift $h_{k_j}$ and modulus one everywhere else. The tuple is compatible, and each test $p_j\mid U+h_{k_j}$ holds precisely when $p_j\mid U+h_i$. Hence (1) gives (8) for $F=s_T(U+h_i)$. Lemma 5 gives the uniform positive lower bound for all such $i$. $\square$

## Completion matrix

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| O1 | Interval test errors and comparison of the tail with the label count | PROVEN (pen and paper) | ✅ done | Relation to intervals |
| O2 | Power-sum bound and uniform Möbius error in the one-row construction | PROVEN (pen and paper) | ✅ done | [Lemma 2 and Proposition 3](divisor-marginals.md#power-sum-estimates) |
| O3 | One-row law before prime removal and support reduction | PROVEN (pen and paper) | ✅ done | [Finite law](divisor-marginals.md#the-finite-law) |
| O4 | Two-sided bound for the masses and the insertion estimate after projection | PROVEN (pen and paper) | ✅ done | Lemma 4 |
| O5 | Choice of parameters and preservation of single-row and compatible joint tests | PROVEN (pen and paper) | ✅ done | Section 2, (5) |
| O6 | Positivity of the transformed law | PROVEN (pen and paper) | ✅ done | Section 2, (6) |
| O7 | Joint probabilities, identical distributions and finite realization for all $T$ | PROVEN (pen and paper) | ✅ done | Section 3 |
| O8 | Prime sums used in Sections 4 and 5 | PROVEN (pen and paper) | ✅ done | [Gap dispersion, Lemma 2, (3)–(4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| O9 | Uniform tail bound and Theorem 1 | PROVEN (pen and paper) | ✅ done | Section 4, O2–O8 |
| O10 | Positive tail under agreement at shift zero in Proposition 2 | PROVEN (pen and paper) | ✅ done | Section 5, Lemma 5 and its application |
| O11 | Factorial moment estimate and polynomial-size converse in Proposition 3 | PROVEN (pen and paper) | ✅ done | Section 5, Lemma 5 and its application |
| O12 | Lean formalization of the analytic inputs and joint construction | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| O13 | Uniform linear bound for actual intervals | CONJECTURED | ⬜ open | `{{NEEDS_PROOF}}` |

## Remaining interval question

Theorem 1 gives a separate law for each prescribed set of shifts. Neither a law uniform on an interval nor a single law for all shift sets is produced. The tests in Propositions 2 and 3 require exact probabilities for moduli with least common multiple larger than $T$. A way to obtain a positive tail using the available interval counts remains open.

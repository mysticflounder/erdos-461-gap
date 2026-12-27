# Quadratic congruences and distinct smooth parts in Erdős problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted question is **CONJECTURED**. Here are two sufficient conditions on the residues of $n$. There is no upper bound on $n$. We use $T=t$ and take $n\ge0$, $T\ge1$ integral. The height of an integer polynomial is the maximum absolute value of its coefficients. Irreducibility is over $\mathbb Q$. Put
$$
R_T(m)=\prod_{\substack{p<T\\p\mid m}}p,
$$
where $p$ always denotes a prime.

**Theorem 1 (quadratic criteria).** Fix $0<\delta<1$ and $\alpha>0$. There are positive constants $\eta,\kappa,c$ and $T_0$, depending only on $\delta,\alpha$, such that for $T\ge T_0$ either of the following hypotheses suffices.

1. A single irreducible integer quadratic $G$ of height at most $T^\eta$ satisfies
   $$
   \sum_{\substack{T^\delta<p<T\\p\mid G(n)}}\frac1p\ge\alpha.
   $$
2. For some set $\mathcal P\subset(T^\delta,\sqrt T]$ of primes with $\sum_{p\in\mathcal P}1/p\ge\alpha$, each $p\in\mathcal P$ divides $G_p(n)$ for an irreducible integer quadratic $G_p$ of height at most $T^\eta$. The polynomial may change with $p$.

Then at least $cT$ of the positions $1\le i\le T$ have a squarefree divisor of $n+i$ made of primes below $T$, of size at least $T^{1+\kappa}$. Their $R_T(n+i)$ and their $s_T(n+i)$ each occur exactly once in the whole interval. In particular $f(n,T)\ge cT$. The last conclusion extends to bounded $T$ by decreasing $c$.

**Corollary 2 (linear factors allowed).** In hypothesis 2 one may instead use arbitrary nonzero integer polynomials of degree at most two and the same height bound. The conclusion here is that at least $cT$ distinct values of $R_T(n+i)$ are at least $cT$, and $f(n,T)\ge cT$, after decreasing $c$ if necessary.

**Status.** Theorem 1 and Corollary 2 are **PROVEN** by pen and paper. [Proof audit](reviews/skeptic-quadratic-criteria-2026-12-26.md). The two arguments use an extra hypothesis beyond the question. For instance, an arbitrarily large $n$ may be divisible by every prime below $T$. None of these primes then divides $n^2+1$.

### Why these conditions enter

If a smooth part occurs at two different positions, it divides their difference. This explains the threshold $T$. An incidence count over divisors $D$ just above $T$ presents a difficulty. Counting multiples of $D$ one divisor at a time has error of order one, larger than the predicted count $T/D$.

[Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex), 22 December 2026, treats primes with a common rational congruence $bn\equiv a\pmod p$. We adapt the idea of averaging the error after separating off some smaller prime factors. Here a short pair $(r,s)$ with $r+ns\equiv0\pmod p$ and the quadratic congruence together specify $p$ by a binary quadratic form up to a small integer factor. This lets us sum over $r$ on an interval. A reciprocal phase survives modulo primes dividing $s$ and supplies cancellation even when the residues of $n$ at all the smaller primes are arbitrary.

To control how often the same position is counted, we count a second family of divisors with one extra small prime. This permits different quadratic polynomials for different primes up to $\sqrt T$.

## 1. Selecting primes

All constants in $\ll,\gg,\asymp$ may depend on $\delta,\alpha$ and the fixed parameters selected from them. In particular they are independent of $n$. Write $x_p=(\log p)/\log T$. We use
$$
\sum_{T^a<p\le T^b}\frac1p=\log(b/a)+o(1)
\quad (0<a<b\le 1)
\tag{1}
$$
uniformly for $a$ bounded away from zero. For completeness, $\sum_{p\le y}\log p=O(y)$ follows by summing over dyadic intervals the bound $\sum_{m<p\le2m}\log p\le\log\binom{2m}m\le 2m\log 2$. Consequently $\sum_{p^j\le y}\log p=O(y)$ by summing over $j\ge1$. In the prime factorization of $\lfloor y\rfloor!$ we can therefore replace each $\lfloor y/p^j\rfloor$ by $y/p^j$ at total cost $O(y)$. The higher powers contribute $O(y)$ by convergence of $\sum_{p}(\log p)/(p(p-1))$. Integral comparison for $\log(\lfloor y\rfloor!)$ now gives $\sum_{p\le y}(\log p)/p=\log y+O(1)$, and partial summation gives (1).

Choose $0<d<\min(\delta,1/8)$ so small that $\log(1/(1-d))<\alpha/8$. In either case keep only primes with $d<x_p\le1-d$. They have reciprocal sum at least $\alpha/2$ for large $T$. Call them the selected primes. In the first case use the same $G_p=G$ on all of them. Define
$$
\begin{aligned}
K&=\lceil16/d\rceil, &\nu&=d/100, &\sigma&=d/(10000K),\\
\rho&=\sigma/2^{K+5}, &h&=\rho/40, &\kappa&=h/10,\qquad \eta=dh/10000.
\end{aligned}
\tag{2}
$$
Partition $[d,1-d]$ into a bounded number of intervals of length at most $\kappa/5$. Restrict to one interval with reciprocal sum bounded below by a positive constant. Write $\lambda$ for its midpoint and use $\mathcal P$ for the retained primes in either case. Put
$$
M=\lceil 1/h\rceil,\qquad
\tau=(1+3\kappa/2-\lambda)/M,\qquad
\mathcal S=\{q\text{ prime}:|x_q-\tau|<\kappa/(10M)\}.
$$
For $q\in\mathcal S$ one has $dh/3<x_q<2h$. In particular $q$ differs from every $p\in\mathcal P$. By (1), $\sum_{q\in\mathcal S}1/q$ is bounded above and below by positive constants. The midpoint can have only finitely many values.

For each $p$ we will have a positive integer $s=s(p)\le 3\sqrt p$. Take an ordered tuple of $M$ distinct primes from $\mathcal S$, none dividing $s$. Group the last $\lfloor\nu/\tau\rfloor$ slots into one product $v$. Divide the remaining slots as evenly as possible into $K$ nonempty groups with products $Q_1,\dots,Q_K$. These groups exist since $M\tau\ge d$, $\nu=d/100$ and $h$ is as in (2). Write $Q=\prod_jQ_j$ and $D=pQv$. In the extended count adjoin one more distinct prime from $\mathcal S$ not dividing $s$ to the first group, leaving the other slots unchanged.

For both counts,
$$
T^{\nu/2}\le v\le T^{2\nu},\qquad Q_j\le T^{d/8},\qquad
T^{1+\kappa}\le D\le T^{1+2\kappa+2h}.
\tag{3}
$$
Indeed the exponent of $v$ differs from $\nu$ by at most $\tau+\kappa/10$. Each ordinary group has exponent at most $(1+3\kappa/2)/K+2\tau+\kappa/10$ even with the extra slot. Before adding the extra prime, $x_p+\sum x_q$ differs from $1+3\kappa/2$ by at most $\kappa/5$. Finally, in each count, with all tuple multiplicities included,
$$
\sum \frac1D\asymp1.
\tag{4}
$$
At most $4/(dh)$ primes from $\mathcal S$ divide $s$, by their sizes. Excluding them and previously used primes costs $O((M+4/(dh))T^{-dh/3})=o(1)$ in reciprocal sum at each slot. The number of slots is fixed as $T$ tends to infinity.

## 2. Turning the count into sums over an interval

Write $G_p(X)=AX^2+BX+C$ for the polynomial assigned to $p$. There are $O(T^{3\eta})$ possible triples of coefficients. Choose integers $r,s$ such that
$$
r+ns\equiv0\pmod p,\quad |r|\le\lceil\sqrt p\rceil,\quad
1\le s\le\lceil\sqrt p\rceil.
$$
Two of the pairs in $\{0,\dots,\lceil\sqrt p\rceil\}^2$ give the same value of $r+ns\bmod p$. Their difference has nonzero second coordinate since $\lceil\sqrt p\rceil<p$ for large $p$. Choose its sign so the second coordinate is positive. In particular $(s,p)=1$. Put
$$
F(r,s)=Ar^2-Brs+Cs^2=jp.
\tag{5}
$$
Here $j$ is integral since $p\mid G_p(n)$. It is nonzero by irreducibility, since $F(r,s)=s^2G_p(-r/s)$. Moreover $|j|\ll T^\eta$. For fixed polynomial, $r,s,j$ determine $p$. Fix just one such representation for every selected prime.

We prove, for both tuple counts and any fixed smooth compactly supported function $W$ on $\mathbb R$,
$$
\sum_{\text{tuples}}\ \sum_{\substack{i\in\mathbb Z\\D\mid n+i}} W(i/T)
  = T\widehat W(0)\sum_{\text{tuples}}\frac1D+o(T),
\qquad
\widehat W(y)=\int_{\mathbb R}W(x)e(-xy)\,dx,\quad e(x)=\exp(2\pi\mathrm i x).
\tag{6}
$$
Here and below a tuple includes the choice of $p$. We will only need (6) for nonnegative $W$. Write $\bar a_m$ for the inverse of a unit $a$ modulo $m$.

Set $si=r+p\ell$. The admissible integers $\ell$ form one residue class
$$
\ell\equiv(-r-sn)\bar p_{sQv}\pmod{sQv}.
$$
Indeed $sQv\mid r+p\ell+sn$ says both that $i$ is integral and that $Qv\mid n+i$. The condition $p\mid n+i$ follows from the representation and $(s,p)=1$. Conversely $D\mid n+i$ implies $p\mid si-r$ and yields exactly that congruence. Thus the progression in $i$ has step $D$, with residue divided by $D$ given modulo one by
$$
\Phi(r,s,v)=\frac{r}{sD}+\frac{(-r-sn)\bar p_{sQv}}{sQv}.
\tag{7}
$$
The inner sum of (6) is
$$
\sum_{z\in\mathbb Z} \frac TD\,\widehat W(zT/D)\ e(z\Phi(r,s,v)).
\tag{8}
$$
To see this, take the Fourier series in $x$ of the period-one function $\sum_{k\in\mathbb Z}W((k+x)D/T)$ at $x=\Phi$. Integrating term by term over one period gives the indicated coefficients. Repeated integration by parts gives absolute convergence and $|\widehat W(y)|\ll_W(1+|y|)^{-4}$. The zero frequency gives the main term in (6). With $Z=\lfloor T^{8h}\rfloor$, the tail $|z|>Z$ per tuple is $O_W((ZT/D)^{-3})=O_W(T^{-15h})$ by (3). There are $O(T^{1+2\kappa+2h})$ tuples by (3) and (4).

Fix $0<|z|\le Z$, a polynomial, the ordered $Q$ slots, and dyadic intervals $U<p\le2U$, $V<v\le2V$. Write $R=\sqrt U$. For every nonempty box,
$$
R\gg T^{d/2},\quad Q_jT^\sigma\le R,\quad
T^{\nu/2}/2\le V\le T^{2\nu},\quad T/(UQV)\ll1.
\tag{9}
$$
Our estimate for the sum of the terms of (8) in this box, including the factor $(T/D)\widehat W(zT/D)$, is
$$
O_W(UV T^{-\rho}).
\tag{10}
$$

### Removing the condition on $p$

Work first at a fixed $j$ in (5). We may discard $s<RT^{-\sigma}$ and $s$ with squarefull part exceeding $T^\sigma$. The squarefull part is the product of all exact powers $\ell^a\parallel s$ with $a\ge2$. In the latter case $s$ has a divisor $b^2$ with $b>T^{\sigma/3}$, obtained by taking $\lfloor a/2\rfloor$ copies of each such prime. At most $O(RT^{-\sigma/3})$ values of $s\le3R$ are discarded, by summing $3R/b^2$. As $|r|\le3R$ and there are at most $M!$ orderings for a given $v$, the discarded contribution is $O_W(UV T^{-\sigma/3})$ per $j$.

Fix one remaining $s$, necessarily coprime to $Q$. Work on
$$
|r|\le3R,\qquad U<F(r,s)/j\le2U,
$$
a union of a bounded number of intervals. On one interval $I$ the sum has the form
$$
\sum_{r\in I\cap\mathbb Z} a_r\sum_{V<v\le2V} b_v\, B(r,v)\, C(r,v).
\tag{11}
$$
Here $a_r\in\{0,1\}$ records the assignment of the prime and its chosen representation. The weight $b_v\le M!$ records ordered choices of the $v$ slots with $(v,sQ)=1$. They are nonnegative. In the following definitions use $p=F(r,s)/j$ even after the weight $a_r$ has been removed.
$$
B(r,v)=\frac{T}{pQv}\widehat W\!\left(\frac{zT}{pQv}\right)
 e\!\left(\frac{zr}{spQv}\right).
$$
The modular factor $C(r,v)$ is zero unless $j\mid F(r,s)$ and $(p,sQv)=1$. On the allowed classes it is $e(z(-r-sn)\bar p_{sQv}/(sQv))$. This convention defines (11) on the whole interval. No choice of $b_v$ depends on $r$ since $p$ and the small primes have disjoint ranges, and we explicitly test coprimality after removing $a_r$.

The smooth factor $B$ is bounded and has total variation $O_W(T^\sigma)$ as a function of real $r$ on $I$. Indeed $T/(pQv)$ is bounded by (9), and $|r|/s\le3T^\sigma$. The real functions $T/(pQv)$ and $r/(spQv)$ are rational of bounded degree with a bounded number of monotonicity intervals. The second is $O(T^\sigma/T)$. The transform and its first derivative are bounded, so the variation follows from $|z|\le T^{8h}\le T^\sigma$ and the product rule.

By Cauchy–Schwarz the square of (11) divided by $(RV)^2$ is at most a constant times
$$
\frac1V+\frac1{V^2}\sum_{\substack{v,w\\v\ne w,\ b_v b_w>0}}
\frac1R\left|\sum_{r\in I\cap\mathbb Z}
 B(r,v)\overline{B(r,w)}\,C(r,v)\overline{C(r,w)}\right|.
\tag{12}
$$
The diagonal uses only the bounded weights. For the off-diagonal set $P=Qvw$. On the joint units the modular phase is
$$
\frac{z(w-v)(-r-sn)\bar p_{sP}}{sP}.
\tag{13}
$$
This formula uses reduction of a common inverse to the two original moduli, so it holds even when $(v,w)>1$.

## 3. Cancellation in the variable $r$

Since $(j,P)=1$ by (2) and (3), modulo each component of $P$ we can use $p=F(r,s)\bar j$. The Chinese remainder theorem splits the exponential of (13), including its unit tests, into bounded factors with periods
$$
Q_1,\ldots,Q_K,\quad vw,\quad |j|s.
$$
The last factor includes the integrality test. Shifting $r$ by $|j|s$ preserves $j\mid F$ and, when integral, the residue of $F/j$ modulo $s$. This argument does not require $(j,s)=1$.

For an odd prime $\ell\parallel s$ with $\ell\nmid Aj$ the local factor modulo $\ell$ is
$$
\mathbf 1_{\ell\nmid r}\ e\!\left(\frac{c_\ell\bar r_\ell}{\ell}\right),
\qquad c_\ell\equiv -z(w-v)j\bar A_\ell\,\overline{(s/\ell)P}_{\ell}\pmod\ell.
\tag{14}
$$
Indeed $F(r,s)\equiv Ar^2$ and $-r-sn\equiv-r$ modulo $\ell$. The factor vanishes on the excluded residue. Splitting off any set of these primes leaves the integrality test entirely in the complementary factor, since they are coprime to $j$.

### Removing the $Q_j$ periods

Suppose $D_0$ is bounded by one and periodic of period $b$, and $E$ is bounded by a constant and supported on an interval of length $O(R)$. If $bL\le R$, then
$$
\left|\frac1R\sum_r D_0(r)E(r)\right|^2
\ll \frac1L+\frac1L\sum_{1\le k<L}
\left|\frac1R\sum_r E(r+bk)\overline{E(r)}\right|.
\tag{15}
$$
Average the sum over the translations $r\mapsto r+bm$ with $1\le m\le L$. Periodicity keeps $D_0(r)$ fixed. Apply Cauchy–Schwarz over the combined support of length $O(R)$ and expand the square. The $L$ diagonal terms yield the first bound. Each positive or negative difference occurs at most $L$ times, giving the second.

Apply (15) successively to $Q_1,\dots,Q_K$ with $L=\lfloor T^\sigma\rfloor$, permitted by (9). Products of translated periodic functions retain their period. The shifts are $a_b=Q_b k_b$ with $1\le k_b<L$. The surviving interval is an intersection of translates of $I$. The smooth weight has bounded sup norm and variation $O_{K,W}(T^\sigma)$ by the product inequality for variation.

Let $s_1$ be the product of the primes $\ell\parallel s$ with
$$
\ell>K,\qquad \ell\nmid Ajz(w-v)\prod_{b=1}^K k_b.
$$
None of the shifts vanishes modulo any prime of $s_1$, since $(s,Q)=1$. Write $s_2=s/s_1$. The squarefull part bound and these exclusions give
$$
s_2\ll_K T^\sigma |Ajz(w-v)|\prod_{b=1}^K k_b
\ll T^{(K+2)\sigma+2\nu+2\eta}.
\tag{16}
$$

### The remaining complete sums

For $\ell\mid s_1$, (14) has become the exponential of $c_\ell$ times the rational function
$$
\Delta_{a_1}\dots\Delta_{a_K}(1/r),\qquad
\Delta_a f(r)=f(r+a)-f(r)
$$
in $\mathbb F_\ell(r)$, away from the at most $2^K$ points excluded by the unit tests. Its coefficient of $r^{-K-1}$ at infinity is $(-1)^K K!\prod_b a_b$, nonzero in this field. Indeed one difference sends a leading term $u r^{-m}$ to $-mua r^{-m-1}$. The rational function tends to zero at infinity and all finite poles have order at most one. It must have a finite simple pole since otherwise it would be a polynomial tending to zero at infinity. This reasoning permits collisions among the translated poles. Adding a linear twist preserves the simple pole.

We use [Cochrane and Pinner, *Using Stepanov's method for exponential sums involving rational functions*, Theorem 1.1, condition (1.12) and formula (1.13)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf). For a rational function $f$ over $\mathbb F_\ell$ whose reduced denominator splits into $m_0$ distinct linear factors over $\mathbb F_\ell$, $1\le m_0\le b$, and whose polynomial part has degree at most one, the sum of $e(f(x)/\ell)$ over $x\in\mathbb F_\ell$ off the poles is $O_b(\sqrt\ell)$. In their notation take $g=1$, the nontrivial additive character, $n=1$, polynomial degree parameter $0$ or $1$, and all denominator multiplicities $1$. The stated restriction (1.12) holds and the number of terms in (1.13) is at most $2m_0\le2b$. The [journal article](https://doi.org/10.1016/j.jnt.2005.04.001) appeared in *Journal of Number Theory* **116** (2006), 270–292. Extra excluded points here cost $O_K(1)$ terms.

The remaining modular product, of period dividing $m=|j|svw$, therefore has all linearly twisted complete sums modulo $m$ bounded by
$$
O_K(1)^{\omega(s_1)}\sqrt{s_1}\,|j|s_2vw
\ll T^{o(1)}|j|\sqrt{s s_2}\,vw.
\tag{17}
$$
Here $\omega$ counts distinct prime factors. The Chinese remainder theorem factors each twisted sum since $(s_1,|j|s_2vw)=1$, and the complementary modulus is estimated by its length. To obtain the $T^{o(1)}$ factor, split the primes at a fixed cutoff so large that each constant attached to a larger prime is at most $\ell^\epsilon$, for arbitrary fixed $\epsilon>0$.

On any interval of length $O(R)$ the complete bound (17) incurs a factor $O(R/m+\log(2m))$ by Fourier expansion modulo $m$. Indeed the untwisted coefficient of the interval is $O(R/m)$ and the remaining absolute coefficients sum to $O(\log(2m))$ by the geometric series bound. Here $m\ge RT^{-\sigma}$. Partial summation with the smooth weight bounds the last differenced sum by
$$
\ll T^{2\sigma+o(1)}|j|\sqrt{s s_2}\,vw\ll R T^{-\sigma}.
\tag{18}
$$
For the last inequality the exponent beyond $\sqrt R$ is at most
$$
2\sigma+\eta+\tfrac12((K+2)\sigma+2\nu+2\eta)+4\nu+o(1)<d/4-\sigma
$$
by (2), (9) and (16).

Taking $K$ square roots in (15) yields $O_W(T^{-\sigma/2^K})$ for the absolute normalized off-diagonal sum in (12). The diagonal is $O(T^{-\nu/2})$. One more square root in (12), followed by summation over the $O(R)$ possible $s$ and inclusion of the discarded $s$, bounds (11) summed over $s$ by
$$
O_W(UV T^{-\sigma/2^{K+1}})
$$
per $j$. There are $O(T^\eta)$ possible $j$, which gives (10).

For each fixed choice of the $Q$ slots, summation over $O(\log^2 T)$ boxes uses $UV\le T^{1+2\kappa+2h}/Q$. The sum of $1/Q$ over ordered choices is bounded by a fixed power of $\sum_{q\in\mathcal S}1/q$. Summing over the polynomials and $0<|z|\le Z$ gives a total error
$$
O_W(T^{1+2\kappa+2h+3\eta+8h-\rho}\log^2 T)=o(T).
$$
This completes (6).

## 4. From incidences to positions

Let $I_i$ count ordinary tuples with $D\mid n+i$, and $J_i$ the extended ones. Choose a fixed nonnegative smooth function supported inside $(0,1)$, bounded by one and of positive integral. Equations (4) and (6) give $\sum_{i=1}^T I_i\gg T$. A fixed nonnegative smooth compactly supported majorant of $\mathbf 1_{[0,1]}$ gives $\sum_{i=1}^T J_i\ll T$ by the same equations. Such functions can be obtained by translating and rescaling the function $\exp(-1/(1-x^2))$ on $|x|<1$ extended by zero outside.

Let $Z_i$ be the number of primes of $\mathcal S$ dividing $n+i$ and $A_i$ the number from $\mathcal P$ dividing $n+i$. For each ordinary tuple we can append any unused prime counted by $Z_i$ except those dividing its $s$. The extended tuple records its additional slot, so
$$
J_i\ge I_i(Z_i-M-4/(dh)).
$$
Consequently for a sufficiently large fixed $B_0$ the sum of $I_i$ over $Z_i\le B_0$ is still $\gg T$. On this set $I_i\le A_i B_0^M$.

In hypothesis 1 each prime counted by $A_i$ divides the nonzero integer $G(-i)$, of absolute value at most $3T^{2+\eta}$. As the primes exceed $T^d$ this bounds $A_i$ by a constant. In hypothesis 2 we have
$$
\sum_{i=1}^T A_i^2\le
\sum_{p,p'\in\mathcal P}\left(\frac{T}{\operatorname{lcm}(p,p')}+1\right)\ll T.
$$
Indeed the diagonal and off-diagonal reciprocal sums are bounded by (1) and the number of ordered pairs is at most $T$ by the cutoff $\sqrt T$. This is the only step using that cutoff.

In either case Cauchy–Schwarz gives $\gg T$ different positions with $I_i>0$. At each, the squarefree integer $D$ divides $R_T(n+i)$ and satisfies $D\ge T^{1+\kappa}$ by (3). Any repetition of that radical or of the smooth part would force $D$ to divide a nonzero difference smaller than $T$. This proves Theorem 1. $\square$

## 5. Small linear and reducible polynomials

We prove Corollary 2. A nonzero constant of height at most $T^\eta$ cannot be divisible by $p>T^\delta$. For a reducible quadratic of this height, a selected prime $p>T^\delta$ dividing its value must divide the value of one of its primitive linear factors. To see the coefficient bounds directly, write its rational roots as reduced fractions. With nonzero constant coefficient, the numerator of each root divides the constant coefficient and its denominator divides the leading coefficient. With zero constant coefficient extract the factor $X$. In either case the product of the primitive factors differs from the polynomial by an integer content up to sign, by Gauss's lemma, and $p$ exceeds that content. We thus have a choice
$$
p\mid bn-a,\qquad (a,b)=1,\qquad 1\le b\le T^\eta,\quad |a|\le T^\eta
\tag{19}
$$
at each prime in this class.

At least half the reciprocal sum comes either from irreducible quadratics or from (19). The first case is the previous proof with a smaller constant in the initial sum, using the same $d$ since all primes here are at most $\sqrt T$. In the second case choose the exponent interval and the set $\mathcal S$ as before, and let $\beta>0$ be a fixed lower bound on $\sum_{q\in\mathcal S}1/q$. Suppose for some assigned fraction $a/b$ we have
$$
\sum_{\substack{q\in\mathcal S\\q\mid bn-a}}1/q\ge\beta/2.
\tag{20}
$$
We use the main theorem in [Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*, §1, first theorem](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L62-L72). Its hypotheses are reduced $a/b$ with $b\le\sqrt T$, $|a|\le T^K$ for fixed $K\ge2$, and a fixed positive reciprocal sum of primes in $(T^{\delta'},T)$ dividing $bn-a$. It gives $\gg T$ distinct $R_T(n+i)$ of size $\gg T$. Use $K=2$, $\delta'=dh/3$ and (19)–(20). This invocation of the manuscript is confined to this branch. A difference between two values of $R_T$ implies a difference between the smooth parts because the radical can be read from the smooth part.

Assume henceforth that (20) fails for every assignment. In the $v$ slots use only primes of $\mathcal S$ not dividing $a-bn$ for the assigned fraction. These have reciprocal sum at least $\beta/2$. All $Q$ slots, including the extra one, may still use all of $\mathcal S$ subject to distinctness. Take $r=-a$, $s=b$ in (7), so $r+ns\equiv0\pmod p$ and $(b,Qvp)=1$ by the size bounds. The estimates (3)–(4) and identities (7)–(8) remain valid. To prove (6) we modify the proof of (10).

For a fixed fraction and fixed $Q$ slots use the variable $p$ on $(U,2U]$. Its weight contains the primality condition and the assignment. The weight on $v$ records the additional restrictions for this fraction. Cauchy–Schwarz removes the weight on $p$ and leaves sums over all integers in the interval as in (12), now normalized by $U$. The remaining modular phase on the units is
$$
\frac{z(w-v)(a-bn)\bar p_{bQvw}}{bQvw}.
$$
The smooth weight has variation $O_W(T^\sigma)$ by the preceding argument with $|r|/s\le T^\eta$. The pairs with $\gcd(v,w)>T^{\nu/4}$, including the diagonal for large $T$, cost $O(T^{-\nu/4})$ in the normalized square. Indeed sum $O((V/m)^2)$ over the possible common divisors $T^{\nu/4}<m\le2V$.

Apply (15) to the $K$ periods $Q_j$ with the same shifts. The remaining modulus is $m=bvw\le T^{\eta+4\nu}$. Put
$$
g=\prod_{\substack{\ell\mid v\\ \ell\nmid wz\prod_j k_j}}\ell,
\qquad
g\ge\frac{v}{\gcd(v,w)|z|\prod_j k_j}
\ge T^{\nu/4-(K+1)\sigma}\ge T^{\nu/5}.
$$
The product is over primes, and $v$ is squarefree. Every such $\ell$ occurs exactly once in $m$, exceeds $K$ for large $T$, divides neither $w-v$ nor $a-bn$, and divides no shift. Thus at the primes dividing $g$ the modular phase before differencing is a nonzero multiple of the reciprocal of $p$ over the prime field. The same difference and simple-pole argument as in Section 3 yields complete sums bounded by $T^{o(1)}m/\sqrt g$, including all linear twists. Completion on an interval of length $O(U)$ and partial summation now give a normalized bound
$$
\ll T^{\sigma+o(1)}(1+m\log(2m)/U)/\sqrt g
\ll T^{-\sigma}
$$
since $U\gg T^d$. Taking square roots as in (12)–(18) proves (10) for this fraction. There are $O(T^{2\eta})$ choices of $a,b$. Hence the summation proving (6) carries over. The extended slot is unrestricted by (19), so the inequality for $J_i$ in Section 4 applies unchanged. The second moment for $A_i$ follows from $p\le\sqrt T$. This proves Corollary 2. $\square$

## Scope and remaining question

Theorem 1 allows $G$ to vary with the interval. For example, given primes $p\equiv1\pmod 4$ of the required reciprocal sum in that range, one can choose either root of $X^2+1$ independently modulo each $p$. Indeed pairing inverses gives $(p-1)!\equiv-1\pmod p$, so $(((p-1)/2)!)^2\equiv-1\pmod p$ for these primes. The Chinese remainder theorem gives a common $n$. A hypothetical sequence with $f(n,T)/T\to0$ would have to violate each criterion eventually for every fixed pair $(\delta,\alpha)$, with $\eta$ chosen as in (2).

The two criteria can fail simultaneously. Take $r=\lfloor T^{d/4}\rfloor$ and $n\equiv-r$ modulo every prime in $(T^\delta,T)$. No nonzero polynomial $G$ of degree at most two and height at most $T^\eta$ has $G(-r)=0$ for large $T$. Indeed, remove factors of $X$ and use that an integer root divides the nonzero constant coefficient, while $r>T^\eta$. Also $|G(-r)|\le3T^{\eta+d/2}<T^d$. Thus none of those primes divides $G(n)$. The same short pair $(r,1)$ works for all the primes. This example lies within Lopez's wider rational hypothesis.

The missing step is a lower bound for arbitrary residues. For each prime $p<T$ the class $-n\bmod p$ may be prescribed independently by the Chinese remainder theorem. Without a small polynomial relation, the short pair $r,s$ alone need not determine $p$ up to the few choices of $j$ in (5). Then the Cauchy–Schwarz step can no longer remove the dependence on the chosen residue in the way used here. A proof of the unrestricted question requires an argument covering those assignments.

## Completion matrix

The rows for potential Lean work are separate from the pen-and-paper claims. The audit covers this combined version.

| Obligation | Claim | Label | Status | Evidence |
|---|---|---|---|---|
| Q1 | Prime sums, choice of exponents and reciprocal weights | PROVEN (pen and paper) | ✅ done | §1 |
| Q2 | Integral representation and Fourier count | PROVEN (pen and paper) | ✅ done | §2 |
| Q3 | Cauchy–Schwarz, modular splitting and shifts | PROVEN (pen and paper) | ✅ done | §§2–3 |
| Q4 | Twisted rational-function sum | PROVEN (published proof) | ✅ done | Cochrane–Pinner, Theorem 1.1 |
| Q5 | Completion and box summation | PROVEN (pen and paper) | ✅ done | §3 |
| Q6 | Incidence truncation and singleton rows, Theorem 1 | PROVEN (pen and paper) | ✅ done | §4 |
| Q7 | Rational agreement input for (20) | PROVEN (pen and paper) | ✅ done | Lopez, §1, first theorem |
| Q8 | Other linear factors and Corollary 2 | PROVEN (pen and paper) | ✅ done | §5 |
| Q9 | Lean counterparts of Q4 and Q7 | | ⬜ open | {{NEEDS_RESEARCH}} |
| Q10 | Uniform bound for arbitrary $n,T$ | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

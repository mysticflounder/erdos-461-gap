# Arbitrary assignments to rational lines above the square root in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461)

The unrestricted lower bound is **CONJECTURED**. We treat primes in a fixed range just above $\sqrt T$. The [piecewise line theorem](piecewise-lines.md) allows a separate line on each of a small power of $T$ intervals per dyadic block. Here the primes assigned to each rational line can be arbitrary subsets. We also deduce a conclusion for [the inverse sieve](inverse-sieve.md) on this range without assuming convergence of the logarithms of the labels.

## 1. Statements

Let $T\ge2$ be an integer, $n\ge0$ an integer start and $R_i=\prod_{p<T,\,p\mid n+i}p$ for $1\le i\le T$. All logarithms are natural. The letters $p,q$ denote primes. Fix
$$
 1/2<\beta<17/33,\qquad
 \rho=\min\big(10^{-5},(17/33-\beta)/100\big).
$$
Let $\mathcal P$ be any set of primes in $(\sqrt T,T^\beta]$ and choose integers $0\le r_p\le T$ for $p\in\mathcal P$. A rational center $b/d$ with integer $b$, $d\ge1$ is assigned to $p$ when
$$
 d r_p\equiv b\pmod p .
$$
We choose just one assignment per prime. For an exponent $s>0$ require
$$
 \begin{gathered}
 1\le d\le T^s,\qquad |b|\le T^{1+s},\\
 \text{at most } T^s \text{ assigned pairs }(b,d)
 \text{ in each } [P,2P),\quad P\text{ a power of two}.
 \end{gathered} \tag{1}
$$
We may reduce each fraction to lowest terms since $d<p$ in all the applications. For instance, an integer point $(p,r)$ on $d r=a p+b$ with $a$ integral has the indicated center $b/d$.

**Theorem 1 (PROVEN, pen and paper).** With (1) at $s=\rho$ put
$$
 H(i)=\#\{p\in\mathcal P:p\mid i-r_p\},\qquad
 H_0(i)=\#\{p\in\mathcal P:p\mid i-r_p,\ i\ne b_p/d_p\},
$$
where $b_p/d_p$ is the assigned center. Then
$$
 \sum_{i=1}^T H_0(i)^2\ll_\beta T,\qquad
 \sum_{i\in E} H(i)\ll_\beta (T|E|)^{1/2}+T^\beta
 \quad(E\subseteq\{1,\ldots,T\}). \tag{2}
$$

For the remaining statements put $\lambda=1/32$ and let $\epsilon_0$ be the covering exponent of [Theorem 1 on selected progressions](selected-progressions.md) at $\delta=1/4$, $\lambda=1/32$, $D=2$, $K=3$. Set
$$
 \sigma=\min(\rho,\epsilon_0/2),\qquad \omega=\sigma/20.
$$

**Theorem 2 (PROVEN, pen and paper).** Assume (1) at $s=\sigma$, $p\mid n+r_p$ on $\mathcal P$ and $\sum_{p\in\mathcal P}1/p\ge\alpha>0$. For all sufficiently large $T$ there is a bound $f(n,T)\ge cT$ with $c>0$ depending only on $\alpha,\beta$. This conclusion also holds if in each block the points $(p,r_p)$ lie on the union of at most $T^\omega$ real straight lines or graphs $y=G(x)$ of real polynomials of degree at most two, with no bound on their coefficients.

**Corollary 3 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$. For every $\sqrt T<p\le T^\beta$ choose an arbitrary representative $0\le r_p\le T$ with $p\mid n+r_p$. Write $L=\log T$ and fix $a>0$, $b\ge0$ with $a+b\le\omega$. In each dyadic block partition these primes into at most $T^b$ groups. In each group $C$ fix an integer $2\le Q_C\le T^a$ and arbitrary sets $U_{C,q}\subseteq(\mathbb Z/q\mathbb Z)^2$ for $Q_C<q\le2Q_C$. Use the same weights as in [Theorem 1 of the inverse sieve](inverse-sieve.md), namely
$$
 M_C=Q_C^{-1}\sum_{Q_C<q\le 2Q_C}(\log q)|U_{C,q}|,\qquad
 \tau_C=100(L^2 M_C/Q_C^2)^{1/3},
$$
$$
 W_p=Q_C^{-1}\sum_{\substack{Q_C<q\le 2Q_C\\(p,r_p)\bmod q\in U_{C,q}}}\log q\qquad(p\in C).
$$
Then
$$
 \sum_C \sum_{\substack{p\in C\\ W_p\ge\tau_C>0}}\frac1p=o(1). \tag{3}
$$
In particular $\sum_{\sqrt T<p\le T^\beta}W_p/p=o(1)$ when $M_C=o(Q_C^2/L^2)$ uniformly. The same claims hold for lists of values of $(-n-r_p)p^{-1}\bmod q$ on replacing $|U_{C,q}|$ by $q-1$ times the size of the corresponding list.

The proof of (2) uses a trilinear estimate for Kloosterman fractions. For each pair of centers, the zero frequency contributes in proportion to the sizes of the two assigned sets, and the bound for the nonzero frequencies saves a power of $T$. To apply this to (3), we show that a curve from the interpolation argument of the inverse sieve either contains few of the points or gives a single rational center.

## 2. A trilinear estimate

Write $\mathrm e(x)=\exp(2\pi\mathrm i x)$, $\mathrm e_q(t)=\mathrm e(t/q)$. A bar denotes the inverse modulo the denominator in the character. For $d=1$ any character modulo $d$ is identically one.

We use [Bettin and Chandee, *Trilinear forms with Kloosterman fractions*, Theorem 1, (1.2)](https://www.sciencedirect.com/science/article/pii/S0001870815304965). The [preprint, page 2](https://arxiv.org/pdf/1502.00769#page=2) gives the same estimate. For any nonzero integer $\vartheta$, complex coefficients $u_m,v_n,w_j$ supported respectively on the positive integers in $[M/2,M]$, $[N/2,N]$, $[A/2,A]$, and any $\xi>0$, their bound is
$$
\begin{aligned}
 &\left|\sum_{\substack{m,n,j\\(m,n)=1}}
 u_m v_n w_j\,\mathrm e_n(\vartheta j\overline m)\right|\\
 &\quad\ll_\xi \|u\|_2\|v\|_2\|w\|_2
 \left(1+\frac{|\vartheta|A}{MN}\right)^{1/2}\\
 &\qquad\quad\times\left((AMN)^{7/20+\xi}(M+N)^{1/4}
 +(AMN)^{3/8+\xi}(A(M+N))^{1/8}\right).
\end{aligned} \tag{4}
$$
The norms are counting-measure norms. We will use $\xi=\rho$. In particular, the estimate allows the coefficients on the two longer intervals to select arbitrary subsets.

## 3. Counting collisions

*Proof of Theorem 1.* The reciprocal sum on $\mathcal P$ is bounded. Indeed each dyadic block contributes $O(1/\log T)$ by $\sum_{P<p\le2P}\log p\le P\log4$, obtained from $\binom{2P}P$. The blocks meeting the range have $P>\sqrt T/2$, and there are $O(\log T)$ of them. Consequently $\sum_i H(i)\le\sum_{p\in\mathcal P}(T/p+1)\ll T$.

Use reduced centers. At any position $i$ all primes counted by $H_0(i)$ with the same center $b/d$ divide the same nonzero integer $di-b$. Its magnitude is at most $2T^{1+\rho}<T^{3/2}$ for large $T$, so there are at most two such primes. Thus the same-center terms of $\sum_iH_0(i)^2$, including the diagonal, contribute at most $2\sum_iH(i)$.

Take two blocks $[P,2P)$ and $[Q,2Q)$, possibly the same, and two different centers $b/d$ and $f/e$ assigned in those blocks. Denote their respective assigned sets there by $S$ and $U$. Only pairs $p\in S$, $q\in U$ with $p\ne q$ occur. There is at most one common hit in $[1,T]$ since $pq>T$. Write
$$
 K=T/P,\quad B=PQ/T,\quad J=\max(1,\lfloor B/16\rfloor),\quad
 m_p=(d r_p-b)/p,\quad \Delta=df-eb\ne0.
$$
Here $B>1/4$, $J\asymp B$ and $|m_p|\le X=2T^{1+\rho}/P$. At a common hit $i=r_p+jp$ with $|j|\le K$, the congruence $ei\equiv f\bmod q$ gives
$$
 j\equiv \Delta\overline{de p}-m_p\overline d\pmod q . \tag{5}
$$
All denominators are units modulo $q$, since $d,e\le T^\rho$ and $p,q$ are distinct.

If $J>1$, then $JK/q\le 1/16$ and each term in $\sum_{u=1}^J\mathrm e_q(uj)$ has real part at least $1/2$. If $J=1$ the sum has magnitude one. The collision indicator is therefore bounded by
$$
 \frac4{J^2}\left|\sum_{u=1}^J
 \mathrm e_q\big(u(\Delta\overline{de p}-m_p\overline d)\big)\right|^2 .
$$

The constant term in the expansion gives at most $4|S||U|/J$. Summed over the centers, then over the blocks, this is
$$
 \ll T\left(\sum_{p\in\mathcal P}\frac1p\right)^2\ll T ,
$$
since the assignments partition each block and $J^{-1}\ll T/(PQ)$. This step counts actual pairs. There is no sieve factor depending on the common prime divisors of any coefficients.

### The nonzero frequencies

The negative frequencies are conjugates of the positive ones. Apart from an absolute constant the positive sum to bound for $S,U$ is
$$
 \sum_{p\in S}\sum_{q\in U}\sum_{1\le j<J}
 \frac{J-j}{J^2}
 \mathrm e_q(j\Delta\overline{de p})\,
 \mathrm e_q(-j m_p\overline d).
 \tag{6}
$$
For $J=1$ the sum is empty. Otherwise use
$$
 \mathrm e_q(-j m_p\overline d)
 =\mathrm e_d(j m_p\overline q)\,
   \mathrm e\left(\frac{-j m_p}{dq}\right).
$$
Indeed $d\overline d+q\overline q\equiv1\bmod dq$, using inverses modulo $q,d$ respectively. Split $p$ by $m_p\bmod d$ and $q$ by $q\bmod d$, into at most $d^2$ pairs of classes. On each pair the first factor on the right depends only on $j$.

Break the $j$ range into dyadic intervals $A/2<j\le A$ with $A\le 2J$, retaining $j<J$. To remove the remaining factor $F_q(x,y)=\mathrm e(-xy/(dq))$ at $x=m_p$, $y=j$, use the identity
$$
 F_q(x,y)=1+
 \int_{-X}^{X}\int_0^J
 I_x(t)\,\mathbf1_{\{s\le y\}}\,
 \partial_t\partial_s F_q(t,s)\,ds\,dt ,
$$
where $I_x(t)=\mathbf1_{\{0<t\le x\}}-\mathbf1_{\{x<t\le0\}}$. This is the fundamental theorem of calculus in both variables since $F_q(0,y)=F_q(x,0)=1$. The integral of the supremum over $q$ of the absolute mixed derivative is
$$
 \ll XJ\left(\frac1{dQ}+\frac{XJ}{d^2Q^2}\right)\ll T^{2\rho},
$$
using $J\ll PQ/T$. At fixed $t,s$ the two indicators are separate weights on $p,j$, and the mixed derivative is a weight on $q$. Thus the integral costs a factor $O(T^{2\rho})$ in (4) with all these weights normalized to have magnitude at most one. No regularity of $m_p$ as $p$ varies is needed.

In (4) take $M=2deP$, $N=2Q$, $\vartheta=\Delta$. The first coefficient selects the integers $de p$ and the second selects $q$, with the class restrictions just described. The third coefficient includes $(J-j)/J^2$ and the phase modulo $d$. The norms after normalization are $O(\sqrt P)$, $O(\sqrt Q)$ and $O(\sqrt A/J)$, respectively. The coprimality in (4) holds for every selected pair. Also
$$
 \frac{|\Delta|A}{MN}
 \ll\left(\frac{|b|}d+\frac{|f|}e\right)\frac J{PQ}
 \ll T^\rho,\qquad
 (AMN)^\rho\ll T^{2\rho}.
$$
The second estimate uses $AMN\ll T^{4\beta-1+2\rho}$.

For one choice of $A$, summing the class bounds and including the cost of the integral gives
$$
\begin{aligned}
 \ll_\beta T^{10\rho}\bigg(&
 (PQ)^{17/20}(P+Q)^{1/4}\frac{A^{17/20}}J\\
 &+(PQ)^{7/8}(P+Q)^{1/8}\frac AJ\bigg).
\end{aligned} \tag{7}
$$
Indeed the classes and integral cost at most $O(T^{4\rho})$ together. The two preceding estimates cost $O(T^{5\rho/2})$, and replacing $MN,M+N$ by $PQ,P+Q$ inside the two power products costs at most $O(T^{2\rho})$, since $de\le T^{2\rho}$. The exponents of $A$ include the factor $\sqrt A$ from the third norm.

With $A\le2J$ and $J\asymp PQ/T$, the first term in parentheses in (7) is
$$
 \ll T^{3/20}(PQ)^{7/10}(P+Q)^{1/4}\ll T^{3/20+33\beta/20},
$$
and the second is $O(T^{15\beta/8})$. Both exponents are less than $1-13\rho$ by the choice of $\rho$. There are at most $T^{2\rho}$ pairs of centers per pair of blocks and $O((\log T)^3)$ choices of $P,Q,A$ in all. Hence the entire contribution of the nonzero frequencies is $o(T)$.

Combining with the constant term and the same-center estimate proves the first part of (2). At most one position was excluded per prime, giving $\sum_i(H(i)-H_0(i))\le T^\beta$. Cauchy–Schwarz on $E$ proves the second part. $\square$

## 4. From rational centers to distinct labels

*Proof of Theorem 2 for (1).* We exhibit representatives for the [selected progression theorem](selected-progressions.md). They can differ from the original ones. All sets in the cover have step $d$, ordinate denominator $d$ and polynomial degree at most two.

For a fixed center $b/d$ in a block, work in each unit class modulo $d$. Take $0\le a<d$ so that $b+a p$ is divisible by $d$ throughout the class. Divide the integers of the class in $[P,2P)$ into successive pieces of $R=\lfloor T^\lambda\rfloor$ terms with a possibly shorter last piece, writing $p=u+dk$ with $1\le k\le R$.
On such a piece consider
$$
 g(k)=-\frac{b}{d(u+dk)}-\frac ad .
$$
Its second derivative has magnitude at most $2|b|d/P^3\ll T^{-1/2+2\sigma}$, using $P>\sqrt T/2$. Thus the linear Taylor polynomial at $1$ has error $o(1)$ throughout the piece. Round its two coefficients in $1,k-1$ to nearest integers and add $2R$ to the constant. The resulting integer polynomial $J_1$ satisfies
$$
 R\le J_1(k)-g(k)\le3R
$$
on the piece for large $T$. Use the new representative
$$
 r'_p=\frac{b+a(u+dk)+d(u+dk)J_1(k)}d
      =p\big(J_1(k)-g(k)\big).
$$
It is an integer by the choice of class and is congruent to $r_p$ modulo $p$, since $d$ is a unit there. Also $3Rp\le T$ for large $T$ since $\lambda+\beta<1$. The numerator has degree at most two and coefficient magnitudes at most $T^3$ for large $T$. Indeed $|u|\le 2P+d$, the constant and slope of $J_1$ are $O(T^{1+\sigma}/P+R)$ and $O(1+T^{1+\sigma}/P^2)$, respectively, and $a,d\le T^\sigma$. The denominator times the square of the step is $d^3\le\sqrt T$.

There are $O(P/R+d)$ pieces per center, counting all classes. The total per block is $O(T^\sigma P/R)\le P T^{-\lambda+\epsilon_0}$ for large $T$, as $\sigma\le\epsilon_0/2$. Thus this is the required cover, with the last piece allowed to extend to $R$ terms as only coverage is required.

If the claimed lower bound fails, take a sequence with $T\to\infty$ and $f(n,T)/T\to0$ satisfying the mass assumption. Let $E=\{i:R_i>T\}$. Each such position has $s_T(n+i)>T$ and its label occurs only once, since equal labels divide the difference of their positions. Thus $|E|\le f(n,T)=o(T)$. By [Theorem 1, (2) on selected progressions](selected-progressions.md), all our primes apart from a set of reciprocal sum $o(1)$ hit at least $c_0 T/p$ positions of $E$, for some fixed $c_0>0$. The range $(\sqrt T,T^\beta]$ lies in $(T^{1/4},T^{3/4}]$ as required. Therefore
$$
 c_0(\alpha-o(1))T\le\sum_{i\in E} H(i)=o(T)
$$
by (2) here. This contradiction proves the claim for rational centers. $\square$

### Lines and quadratic graphs

We record the conversion for polynomial graphs of degree at most two, to use it also in Corollary 3. In each block suppose the points are on at most $T^\omega$ such graphs or vertical lines. Assign each point to one graph or line and discard those assigned to sets with fewer than $P T^{-2\omega}$ points each. This costs $O(T^{-\omega}\log T)=o(1)$ in total reciprocal sum and removes the vertical lines.

Consider a remaining graph $y=G(x)$ with $m\ge P T^{-2\omega}$ assigned points. In the ordered list of abscissas there are three in a span $O(P/m)$, since the sum of all consecutive two-step gaps is at most $2P$. Interpolating through those three integer points gives $G$ rational coefficients with a common denominator $d$ at most $O((P/m)^3)$ by the Vandermonde determinant. Interpolating instead at the first, middle and last points, whose pairwise distances are at least $m/3$ for large $m$, gives
$$
 |G(0)|\ll T(P/m)^2
$$
by the three-term Lagrange interpolation formula. Hence $d\ll T^{6\omega}$ and $|b|=|dG(0)|\ll T^{1+10\omega}$. These satisfy (1) at $s=\sigma$ for large $T$. For every assigned point, $d r_p-b$ is divisible by $p$ since $dG$ has integer coefficients. The conclusion for real straight lines follows from the rational-center case with mass at least $\alpha/2$, and the argument also proves that conclusion for the stated quadratic graphs. $\square$

## 5. The inverse sieve above the square root

*Proof of Corollary 3.* Let $\mathcal A$ be the primes in (3). We show that up to a set of reciprocal sum $o(1)$ their points lie on at most $T^\omega$ quadratic graphs per block.

Use the [sampling and interpolation argument in §1 of the inverse sieve](inverse-sieve.md#1-sampling-and-interpolation) on each $C\cap\mathcal A$ and then on any remaining points there. The argument uses only the bounds $p,r_p\le T$ and the definitions of $W_p,M_C,\tau_C$. For each nonempty remaining set it supplies a nonzero polynomial of degree $O(Q_C/L)$ vanishing at at least half of the set. Repeating at most $\lceil3\log_2 L\rceil$ times covers all but a fraction at most $L^{-3}$ per group. Since the sum of prime reciprocals is bounded and each group's primes differ by a factor of at most two, the lost reciprocal sum is $o(1)$. We have $O(T^b\log L)$ polynomials per block of degree $O(T^a/L)$ each.

### A polynomial graph on a short interval

Take one real irreducible factor $G(x,y)$ of degree $h\ge1$. A factor in $x$ alone costs at most $h$ abscissas to discard, and a factor in $y$ alone with any real root gives a horizontal line. Assume both variables occur. We use the [derivative and interpolation arguments of §4 of the inverse sieve](inverse-sieve.md#4-arbitrary-representatives) with order $D=2$, horizontal margin $U=T^{2/5}$ and block length $V=\lfloor T^{1/100}\rfloor$. These are auxiliary parameters for this step only.

Here are the bounds with these choices. Cut $[P,2P]$ at its endpoints, where $G(x,0)G(x,T)=0$, at abscissas of common zeros of $G,G_y$, and at abscissas where the numerator of the fourth derivative on a graph vanishes together with $G$, unless $G$ divides that numerator. The numerator has degree $O(h)$ by the implicit differentiation recurrence in that proof. The [determinant bound of Lemma 3 there](inverse-sieve.md#2-counting-points-off-the-lines) gives $O(h^2)$ cuts. Between consecutive cuts the roots in $(0,T)$ give at most $h$ smooth graphs, each with monotone third derivative, by the same continuation argument. Discard selected points within horizontal distance $U$ of a cut. There are $O(h^2 U)$ of them since the first coordinates are distinct integers. The third derivative of each remaining branch is $O(T/U^3)$ at distance greater than $U$ from the cuts, by the forward or backward third differences with step $U/3$ used in (5) of that proof.

Partition the integer abscissas in $[P,2P)$ into blocks of length $V$ with a possibly shorter last block. Each block's surviving points on this factor lie in one interval between cuts since $V<U$. On any one branch in the block with at least three such points, interpolate at three of them to obtain a quadratic or lower degree polynomial $g(x)$ with rational coefficients and common denominator at most $V^3$. The derivative bound applies throughout the span of the surviving points, so the error after multiplying by the denominator is
$$
 O(TV^6/U^3)=O(T^{-7/50})=o(1)
$$
by the interpolation remainder formula, as in (6) there. This forces equality at every surviving integer point on the branch in this block.

If there are more than $2h$ such points, the polynomial $G(x,g(x))$ has more than $2h$ distinct roots and degree at most $2h$, hence vanishes identically. Division by the monic polynomial $y-g(x)$ in $\mathbb R[x][y]$ shows that $G$ is a scalar multiple of $y-g(x)$ by irreducibility. In particular this single graph covers the factor throughout the entire dyadic block.

Every factor that is not such a graph has at most $2h$ surviving points per branch per short block, hence contributes at most
$$
 O\big(h^2(U+1+P/V)\big)
$$
points to discard, including the cut neighborhoods. For a polynomial the sum of the squares of its factor degrees is at most the square of its degree. Thus over all blocks the total discarded reciprocal sum is
$$
 \ll L(\log L)T^{b+2a}\big(T^{-1/10}+T^{-1/100}\big)=o(1),
$$
using $P>\sqrt T/2$ and $b+2a\le2\omega$. The total number of retained polynomial graphs per block is at most the sum of the degrees, which is $O(T^{a+b}(\log L)/L)\le T^\omega$ for large $T$.

A positive lower bound on the reciprocal sum along any subsequence of $\mathcal A$ would therefore contradict the quadratic-graph case of Theorem 2. This proves (3). For the weighted conclusion use $0\le W_p\le\log 4$ by the binomial bound used in §3, and $W_p\le\tau_C=o(1)$ outside $\mathcal A$ when $M_C=o(Q_C^2/L^2)$ uniformly. Finally $q<p$ for large $T$, and a listed value $v$ for $(-n-r_p)p^{-1}$ prescribes $r_p\equiv-n-pv\bmod q$ for each nonzero choice of $p\bmod q$. This gives exactly $q-1$ residue pairs per listed value, with no overlap, proving the last assertion. $\square$

## 6. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Trilinear estimate (4) | PROVEN (paper) | ✅ done | §2, [Bettin–Chandee, Theorem 1](https://doi.org/10.1016/j.aim.2018.01.026) |
| Collision reduction, Fourier expansion and separation of coefficients | PROVEN (paper) | ✅ done | §3 |
| Power saving and Theorem 1 | PROVEN (paper) | ✅ done | (7) |
| Large radical count for covered primes | PROVEN (paper) | ✅ done | [Selected progressions, Theorem 1](selected-progressions.md) |
| Cover from rational centers, lines and quadratic graphs | PROVEN (paper) | ✅ done | §4 |
| Theorem 2 | PROVEN (paper) | ✅ done | §§3–4 |
| Sampling, determinant and derivative arguments | PROVEN (paper) | ✅ done | [Inverse sieve, §§1, 2 and 4](inverse-sieve.md) |
| Rigidity on short intervals and Corollary 3 | PROVEN (paper) | ✅ done | §5 |
| Lean formalization of the external trilinear estimate | CONJECTURED | ⬜ open | Outside the pen-and-paper proof, {{NEEDS_PROOF}} |
| Uniform linear bound for arbitrary starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## 7. Remaining questions

The uniform lower bound in Erdős Problem #461 remains **CONJECTURED**. The restriction $\beta<17/33$ comes from the first term in (7). It would be useful to control these collisions on a larger range of primes. A separate question is whether few labels force the prime representatives to concentrate on lists small enough for Corollary 3.

[Mathematical audit](reviews/skeptic-affine-band-2026-12-26.md)

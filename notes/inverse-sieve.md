# An inverse sieve for residue pairs in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted bound is **CONJECTURED**. We give a necessary condition on the pairs $(p,r_p)$ if the bound fails. After partitioning the primes into a small power of $T$ groups, test the pairs in each group against a different list of residue pairs for each small prime $q$. We bound the average success of these tests when each list uses a sufficiently small fraction of the $q^2$ possibilities.

Let $T\to\infty$ through integers, with integer starts $n\ge0$. Use natural logarithms and put
$$
 L=\log T,\qquad X_i=s_T(n+i),\qquad R_i=\prod_{\substack{p<T\\p\mid n+i}}p
 \quad(1\le i\le T),
$$
where $p,q$ denote primes. Fix $0<\delta<1/2$.
Use the constants $\epsilon,\kappa,c$ of [Theorem 1 on selected progressions](selected-progressions.md) with $\lambda=\delta/8$, $D=1$, $K=3$. In particular, with $J=\lceil 4/\lambda\rceil$ we take
$$
 \epsilon=\frac{\lambda}{300000 J 2^J},\qquad \kappa=5\epsilon,\qquad
 \theta=2-\frac{12\epsilon}{\delta} .
$$
For each $T^\delta<p\le T^{1-\delta}$ choose any integer
$$
 0\le r_p\le\min(T,p^\theta),\qquad p\mid n+r_p .
$$
Since $5/4<\theta<2$, this permits the least nonnegative representatives throughout and every representative in $[0,T]$ for $p\ge T^{1/\theta}$, in particular for $p\ge T^{4/5}$.

Fix $a>0$, $b\ge0$ with $a+b\le\epsilon$. For each power of two $P$ partition the primes in our range in $[P,2P)$ into at most $T^b$ groups. Each group $C$ has its own integer $2\le Q_C\le T^a$ and, for each $Q_C<q\le 2Q_C$, a set $U_{C,q}\subseteq(\mathbb Z/q\mathbb Z)^2$. Define
$$
 M_C=\frac1{Q_C}\sum_{Q_C<q\le2Q_C}(\log q)|U_{C,q}|,\qquad
 \tau_C=100\left(\frac{L^2 M_C}{Q_C^2}\right)^{1/3} . \tag{1}
$$
For $p\in C$ put
$$
 W_p=\frac1{Q_C}\sum_{\substack{Q_C<q\le2Q_C\\(p,r_p)\bmod q\in U_{C,q}}}\log q .
$$
Let $\mathcal A$ consist of the primes $p$ in our range satisfying $W_p\ge\tau_C>0$ in their group $C$.

**Theorem 1 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$. Let $\mathcal B$ consist of the primes in our range with
$$
 \#\{1\le i\le T:p\mid n+i,\ R_i>T^{1+\kappa}\}<cT/p .
$$
Then for every choice of the representatives, groups and lists,
$$
 \sum_{p\in\mathcal A\cap\mathcal B}\frac1p=o(1),\qquad
 \sum_{\substack{p\in\mathcal A\\p\le\sqrt T}}\frac1p=o(1). \tag{2}
$$
At a uniform position $i$ we have, with $u_+=\max(u,0)$,
$$
 c\delta\sum_{p\in\mathcal A}\frac1p
 \le \mathbb E\left(1-\frac{\log X_i}L\right)_++o(1). \tag{2a}
$$
If also $\log X_i/L\to1$ in probability, then
$$
 \sum_{p\in\mathcal A}\frac1p=o(1). \tag{3}
$$
The [selection theorem](rough-divisors.md#7-selection-of-shorter-intervals) supplies a sequence satisfying both assumptions if the unrestricted bound fails.

**Corollary 2 (PROVEN, pen and paper).** If $M_C=o(Q_C^2/L^2)$ uniformly, then (2) and (3) hold with $\mathbf1_{\{p\in\mathcal A\}}/p$ replaced by $W_p/p$. This includes lists of size $o(Q_C^2/L^2)$ uniformly for all $C,q$.

One may also condition on $(p,r_p)\bmod m$ for a fixed integer $1\le m\le T^{b/2}$ in each block. For each such class $C$ and each $Q_C<q\le 2Q_C$ give a list $V_{C,q}$ of residues modulo $q$. Theorem 1 and the weighted conclusion above apply with $|U_{C,q}|$ in (1) replaced by $(q-1)|V_{C,q}|$ and with the test in $W_p$ replaced by
$$
 v_q(p)=(-n-r_p)p^{-1}\bmod q\ \in V_{C,q}. \tag{4}
$$
Here $p^{-1}$ denotes inversion modulo $q$. More generally the groups in Theorem 1 can serve as the conditioning information in (4). The weighted conclusion holds in particular for $|V_{C,q}|=o(Q_C/L^2)$ uniformly.

The progression theorem applies when many of the pairs already lie on short polynomial progressions. We derive such a cover for the primes in $\mathcal A$ after discarding a set of reciprocal sum $o(1)$. We sample points in each group, interpolate an integer polynomial through the sample and use divisibility by many $q$ to force more points onto its zero set. A count of integer points on the curved parts leaves a union of lines.

## 1. Sampling and interpolation

Write $Q=Q_C$ in a single group. We use
$$
 \sum_{Q<q\le 2Q}\log q\le Q\log4
$$
since all these primes divide $\binom{2Q}Q\le4^Q$. In particular $0\le W_p\le\log 4$. Applied at powers of two this bound gives $\sum_{T^\delta<p\le T^{1-\delta}}1/p=O_\delta(1)$, since each block contributes $O_\delta(1/L)$ and there are $O(L)$ blocks.

In a group $C$ take any nonempty subset $A$ of $C\cap\mathcal A$ and put $\tau=\tau_C$. We show that a nonzero polynomial in $\mathbb Z[x,y]$ of degree $O(Q/L)$ vanishes at $(p,r_p)$ for at least half of $A$. All constants are uniform in $C$ and $A$.

For $p\in A$ we have $M_C\ge W_p\ge\tau>0$. Draw $s=\lceil 8M_C/\tau\rceil$ independent uniform members of $A$ with replacement. For each $q$, a pair in $U_{C,q}$ occupied by a fraction $u$ of $A$ contributes $u(1-u)^s\le 1/(s+1)$ to the expected fraction of $A$ in that pair when the sample misses it. The inequality follows by maximizing on $[0,1]$. Summing over pairs and using weights $(\log q)/Q$, the expected average missed weight per member of $A$ is at most $M_C/(s+1)\le\tau/8$. Fix a sample attaining at most this average. At least half of $A$ has missed weight at most $\tau/2$. For each of these points, the primes $q$ at which its residue pair agrees with a sampled point have total logarithm at least $\tau Q/2$.

Take $d=\lceil 2\sqrt{s}\rceil$ and $N=(d+1)(d+2)/2>2s$. Since $s\le 9M_C/\tau$ and $d\le3\sqrt{s}$, we have
$$
 6dL\le 54 L\sqrt{M_C/\tau}=\frac{54}{1000}\tau Q<\frac12\tau Q .
$$
In particular $d=O(Q/L)$ since $\tau\le W_p\le\log4$. Use the $N$ monomials of total degree at most $d$ with integer coefficients between $0$ and $H=T^{3d}$. The resulting $(H+1)^N$ polynomials have at most $(1+NHT^d)^s$ different evaluation vectors on the sample since both coordinates lie in $[0,T]$. For large $T$, $1+NHT^d<H^2$ because $N\le(2d+2)^2<T^{2d}/2$. Subtracting two distinct polynomials with the same vector gives a nonzero polynomial $F$ vanishing on the sample and satisfying
$$
 |F(p,r_p)|\le NHT^d\le \exp(6dL)
$$
on $A$. Whenever a point agrees with a sampled point modulo $q$, this integer is divisible by $q$. For the half of $A$ identified above the product of these distinct primes is at least $\exp(\tau Q/2)>\exp(6dL)$ for large $T$. Thus $F$ vanishes there.

## 2. Counting points off the lines

**Lemma 3 (PROVEN, pen and paper).** Given a nonzero real polynomial of degree $d\ge1$, consider integer points of its zero set in $[0,X]\times[0,Y]$ with distinct first coordinates, $X,Y\ge1$. Apart from $O(d^3(XY)^{1/3})$ of the points, they lie on at most $d$ lines. The implied constant is absolute.

*Proof.* Factor the polynomial over $\mathbb R$ and retain the lines given by its linear factors. Consider one nonlinear irreducible factor $G$ of degree $h$. A factor depending on $x$ alone has at most $h$ possible abscissas. A factor depending on $y$ alone with a real root would have a linear factor. We may thus assume $G$ depends on both variables.

For a polynomial $B$ of degree $O(h)$ coprime to $G$ there are $O(h^2)$ possible abscissas of common zeros. Here is the determinant argument. In $\mathbb R(x)[y]$ write $u=\deg_y G$ and $v=\deg_y B$. The linear map
$$
 (A,D)\longmapsto AG+DB,\qquad \deg_y A<v,\qquad\deg_y D<u
$$
into the polynomials of $y$-degree $<u+v$ is injective. Indeed, an identity $AG=-DB$ after clearing denominators forces $G$ to divide the cleared $D$ by unique factorization in $\mathbb R[x,y]$, which forces $D=0$ by its $y$-degree. Then $A=0$. When $v=0$ the first domain factor is zero. Thus the square matrix in monomial bases has a nonzero determinant in $\mathbb R[x]$ of degree $O(h^2)$. At a common zero the specialized image consists of polynomials vanishing at its ordinate, so the determinant vanishes at its abscissa.

Apply the bound with $B=G_x$ and $B=G_y$, both nonzero and of smaller degree. Off the excluded abscissas the zero set consists locally of graphs $y=g(x)$ with
$$
 g'=-G_x/G_y,\qquad
 g''=-K/G_y^3,\qquad
 K=G_{xx}G_y^2-2G_{xy}G_xG_y+G_{yy}G_x^2 .
$$
These formulas follow by implicit differentiation. If $G$ divides $K$, each such local graph is a line segment. Substituting the equation of the line in $G$ would give a polynomial in $x$ vanishing on an interval, so the line would divide $G$. Thus in this case there are no remaining points. Otherwise apply the determinant bound also to $B=K$.

Discard the abscissas $0,X$ and all zeros of $G(x,0)G(x,Y)$, a nonzero polynomial since $G$ has no linear factor. In total we discarded $O(h^2)$ abscissas and hence at most that many selected points. Each of the $O(h^2)$ open intervals between consecutive discarded abscissas in $[0,X]$ has at most $h$ graphs of roots in $0<y<Y$. Indeed the roots at each interior $x$ are simple and lie away from the two boundary ordinates. They continue locally by the implicit function theorem. No other roots can enter locally, since a sequence of such roots would have a convergent subsequence in $[0,Y]$ giving either a boundary root or a violation of local uniqueness. Thus the number of roots is constant on the interval and ordering them gives the graphs throughout.

Each graph is strictly monotone and strictly convex or strictly concave since $g'$ and $g''$ never vanish. With the integer points ordered by $x$, successive chord slopes are strictly ordered by the mean value theorem. The chord vectors are therefore distinct and both coordinates of each are nonzero integers. Their total length in the norm $\|(u,v)\|=|u|/X+|v|/Y$ is at most $2$ by monotonicity. For $z=(XY)^{-1/3}$ at most $4\lfloor Xz\rfloor\lfloor Yz\rfloor\le 4(XY)^{1/3}$ such vectors have length at most $z$. There are at most $2/z$ longer chords. This bounds the number of points by $O((XY)^{1/3})$ per graph. Summing over intervals and roots gives $O(h^3(XY)^{1/3})$. Summing over factors uses $\sum h^3\le d^3$. $\square$

## 3. From lines to progressions

Select the primes of $\mathcal A$. Apply §1 to these primes in each group, then repeatedly to those still outside the zero sets already found. Each step captures at least half the remaining primes. Stop when there are none left or after $\lceil 3\log_2 L\rceil$ steps. At most $L^{-3}$ of the initial number in each group remain. Their total reciprocal sum is at most $2L^{-3}$ times that on $\mathcal A$, hence $o(1)$ by §1, since each group lies in one dyadic block.

Each polynomial has degree $O(T^a/L)$ and there are at most $T^b$ groups per block. The points lie in $[0,2P]\times[0,(2P)^\theta]$ since $r_p\le p^\theta$. By Lemma 3, apart from
$$
 O\big((\log L)T^{b+3a}P^{(1+\theta)/3}\big)
$$
points per block, the captured points lie on $O(T^{a+b}(\log L)/L)=o(T^{a+b})$ lines. The omitted points have total reciprocal sum $O_\delta(L(\log L)T^{b+3a-\delta(2-\theta)/3})=o(1)$ because every occupied block has $P>T^\delta/2$ and $b+3a\le3\epsilon<4\epsilon=\delta(2-\theta)/3$.

Discard lines containing at most one selected point. Every other line has a primitive integer direction $(w,v)$ with $w\ge1$, and all its integer points differ by integer multiples of this direction, by coprimality. A line with $w>\sqrt T$ contributes at most $1+P/\sqrt T$ points. Discard these lines too. The total reciprocal sum lost in these two steps is
$$
 O_\delta\big(L T^{a+b}(T^{-\delta}+T^{-1/2})\big)=o(1).
$$

Put $R=\lfloor T^\lambda\rfloor$. For each remaining line, enumerate the lattice points from the first selected point to the last in steps $(w,v)$ and split them into successive pieces of $R$ terms with a possibly shorter last piece. Their number per line is $O(1+P/R)$ since $w\ge1$. On a piece starting at $(x_1,y_1)$ use
$$
 (x_1-w+wk,\ y_1-v+vk),\qquad 1\le k\le R,\qquad P\le x_1-w+wk<2P .
$$
Only coverage of the remaining captured points is required. We have $|v|\le T$ from the two selected points on the line, so the ordinate coefficients have absolute value at most $2T\le T^3$ for large $T$. The step $w\le\sqrt T$ qualifies with denominator one. Since $P>T^\delta/2$ and $\lambda<\delta$, all pieces together number
$$
 o\big(T^{a+b}(1+P/R)\big)\le P T^{-\lambda+\epsilon}
$$
per block. This is the cover required in [Theorem 1 on selected progressions](selected-progressions.md).

Apply that theorem to the captured primes remaining after the discards. Its large radical count fails on $\mathcal B$, so its (2) bounds the reciprocal sum on the remaining primes in $\mathcal B$ by $o(1)$. Its (2a) controls the entire remaining sum. Restoring the omitted reciprocal weight $o(1)$ gives the first assertion of (2) and gives (2a) here. Under logarithmic convergence the positive part in (2a) tends to zero in probability and is bounded by one, so its expectation tends to zero. This gives (3).

For the second assertion of (2), let $E=\{i:R_i>T\}$. Every such position has $X_i>T$ and its label occurs only once, since two equal labels divide the difference of their positions. Hence $|E|\le f(n,T)=o(T)$. At a uniform position count the primes $T^\delta<p\le\sqrt T$ dividing $n+i$, with count $H$. Its second moment is bounded since each single prime or distinct pair has product $d\le T$, hit probability at most $2/d$, and the sum of prime reciprocals is bounded. By Cauchy–Schwarz,
$$
 c\sum_{\substack{T^\delta<p\le\sqrt T\\p\notin\mathcal B}}\frac1p
 \le \mathbb E[H\mathbf1_E]=o(1).
$$
Together with the first assertion of (2) this gives the second.

For Corollary 2, if $M_C=o(Q_C^2/L^2)$ uniformly then $\max_C\tau_C=o(1)$. Since $M_C=0$ forces $W_p=0$ in that group, we have
$$
 W_p\le\tau_C+(\log4)\mathbf1_{\{p\in\mathcal A\}} .
$$
Use the bounded reciprocal sum in §1 to get the weighted conclusions. The sufficient uniform bound on $|U_{C,q}|$ uses $\sum_q\log q\le Q_C\log4$ in each group.

Finally, reducing $(p,r_p)$ modulo $m$ gives at most $m^2\le T^b$ groups. For large $T$ we have $q<p$. In (4) each choice of $p\bmod q$ different from zero and of a listed $v$ prescribes $r_p\equiv-n-pv\bmod q$. This gives exactly $(q-1)|V_{C,q}|$ residue pairs. The same conversion works for any of the allowed groups, and the uniform size bound on $V_{C,q}$ suffices because $q\le2Q_C$. This proves Corollary 2. $\square$

## 4. Arbitrary representatives

**Corollary 4 (PROVEN, pen and paper).** Theorem 1 and Corollary 2 hold with every choice of integers $0\le r_p\le T$, $p\mid n+r_p$, under the following change of constants. In [Theorem 1 on selected progressions](selected-progressions.md) take
$$
 D=\lceil 4/\delta\rceil,\quad \lambda=\delta^2/100,\quad K=3,\quad
 J=\max(D,\lceil 4/\lambda\rceil)
$$
and use its constants $\epsilon=\lambda/(300000 J2^J)$, $\kappa=5\epsilon$, $c$. Require $a>0$, $b\ge0$, $a+b\le\epsilon$ with this new $\epsilon$.

*Proof.* The interpolation in §1 used only that the two coordinates were integers in $[0,T]$. Apply §1 repeatedly as in the first paragraph of §3, keeping the same stopping rule. The missed primes still have reciprocal sum $o(1)$. We explain how to cover the selected points on the resulting curves by polynomial progressions, allowing further discards of reciprocal sum $o(1)$. In this section write
$$
 H=T^{\delta/2},\qquad R=\lfloor T^\lambda\rfloor .
$$

### Derivatives on one component

Take a polynomial obtained in a block $[P,2P)$ and one of its real irreducible factors $G$ of degree $h$. A factor in $x$ alone costs at most $h$ discarded abscissas. A factor in $y$ alone with any selected points gives a constant integer ordinate and can be covered by one constant polynomial on each block of $R$ consecutive integers. Assume $G$ depends on both variables.

On a graph $y=g(x)$ with $G(x,g(x))=0$ and $G_y\ne0$, implicit differentiation gives
$$
 g^{(j)}(x)=A_j(x,g(x))/G_y(x,g(x))^{2j-1},\qquad A_1=-G_x .
$$
Indeed, putting $\mathcal D B=G_y B_x-G_x B_y$ for any polynomial $B$ gives
$$
 A_{j+1}=G_y\mathcal D A_j-(2j-1)A_j\mathcal D G_y .
$$
Each step increases the degree by at most $2h$, so $A_{D+2}$ has degree $O_D(h)$ if nonzero.

Cut $[P,2P]$ at its endpoints, the zeros of $G(x,0)G(x,T)$, and the abscissas of common zeros of $G$ and $G_y$. If $G$ does not divide $A_{D+2}$, add the abscissas of common zeros of $G$ and $A_{D+2}$. This makes $O_D(h^2)$ cuts by the determinant argument in Lemma 3. The boundary polynomial is nonzero since $G$ has no horizontal line factor. On each open interval between cuts the ordered roots in $(0,T)$ give at most $h$ smooth graphs by the continuation argument of Lemma 3. Along each, $g^{(D+2)}$ vanishes identically or never vanishes, so $g^{(D+1)}$ is monotone.

Discard all points within horizontal distance $H$ of any cut, costing $O_D(h^2 H)$ points since the abscissas are distinct integers. For any $x$ farther than $H$ from the cuts put $j=D+1$ and $s=H/j$. Either on $[x,x+H]$ or on $[x-H,x]$ the derivative $g^{(j)}$ has constant weak sign and absolute value at least $|g^{(j)}(x)|$, by monotonicity. If this value is zero there is nothing to bound. At the left endpoint $u$ of the chosen interval, repeated application of the fundamental theorem of calculus gives
$$
 \sum_{\ell=0}^j(-1)^{j-\ell}\binom j\ell g(u+\ell s)
 =\int_{[0,s]^j}g^{(j)}(u+t_1+\cdots+t_j)\,dt_1\cdots dt_j .
$$
The left side has absolute value at most $2^j T$. The right side has absolute value at least $s^j|g^{(j)}(x)|$. Consequently
$$
 |g^{(D+1)}(x)|\ll_D T H^{-(D+1)} . \tag{5}
$$

### Interpolation on short intervals

Partition the integer abscissas in $[P,2P)$ into consecutive blocks of $R$ terms with a possibly shorter last block, writing $x=u_0+k$ with $1\le k\le R$ locally. For each factor the surviving abscissas in such a block lie in a single interval between cuts since $R<H$. Every point between the first and last surviving abscissas in the block is farther than $H$ from the cuts. Hence (5) holds there on each of the at most $h$ graphs.

On a graph containing selected points in this block after the discards, interpolate their ordinates at $m$ distinct surviving abscissas, with $m$ the smaller of $D+1$ and the number of these points. Use a polynomial $F(k)/B$ of degree at most $m-1$ with integer numerator coefficients and $B$ the absolute Vandermonde determinant. Then
$$
 1\le B=\prod_{i<j}|k_j-k_i|\le R^{D(D+1)/2},\qquad
 \max_\ell |[k^\ell]F|\le (D+1)!\,T R^{D(D+1)/2}.
$$
The coefficient bound follows by expanding the determinants in Cramer's rule, with the column of ordinates bounded by $T$ and each other column of powers $k^\ell$ bounded by $R^\ell$.

If further surviving points remain on the graph then $m=D+1$. At any such abscissa the interpolation error after multiplication by $B$ is bounded by
$$
 \left|B g(u_0+k)-F(k)\right|
 \ll_D T H^{-(D+1)}R^{(D+1)(D+2)/2}=o(1). \tag{6}
$$
Indeed subtract from $g(u_0+t)-F(t)/B$ a constant multiple of $\prod_{i=1}^{D+1}(t-k_i)$ making the difference zero also at $k$. Applying Rolle's theorem $D+1$ times shows that the constant is $g^{(D+1)}(\xi)/(D+1)!$ at some intermediate abscissa $\xi$. Now use (5), $|k-k_i|\le R$ and the bound on $B$.

For the estimate in (6) note that $\delta(D+1)\le5$ and $\delta(D+2)\le 11/2$ by $0<\delta<1/2$. Thus $\lambda(D+1)(D+2)/2\le 11/80$ while $(D+1)\delta/2\ge2$. These inequalities also give $B\le\sqrt T$ and coefficient height at most $T^3$ for large $T$. The left side of (6) is an integer in absolute value and must vanish. The surviving selected integer points on each graph are therefore covered on the block by one allowed polynomial progression with step $w=1$.

### Counting the discarded points and progressions

For a polynomial of degree $d$ the sum of $h^2$ over factors is at most $d^2$. Since $d=O(T^a/L)$, the number discarded per dyadic block is $O_\delta((\log L)T^{b+2a} H)$, counting at most $T^b$ groups and $O(\log L)$ rounds per group. Their total reciprocal sum is
$$
 O_\delta\big(L(\log L)T^{b+2a-\delta/2}\big)=o(1)
$$
by $b+2a\le 2\epsilon<\delta/2$. Each block of $R$ consecutive abscissas uses at most $d$ progressions for this polynomial, since $\sum h\le d$. Thus per dyadic block the total number of progressions is
$$
 O_\delta\big(T^{a+b}(\log L)(1+P/R)/L\big)\le P T^{-\lambda+\epsilon}
$$
for large $T$, using $a+b\le\epsilon$ and $P>T^\delta/2$. Applying the selected progression theorem with the constants above and repeating the deductions in §3 after the cover proves all assertions. $\square$

## 5. Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Capture by sampling and interpolation | PROVEN (paper) | ✅ done | §1 |
| Integer points on nonlinear components | PROVEN (paper) | ✅ done | Lemma 3 |
| Cover by progressions with the required parameters | PROVEN (paper) | ✅ done | §3 |
| Large radical count and mean gap bound for covered primes | PROVEN (paper) | ✅ done | [Selected progressions, Theorem 1](selected-progressions.md) |
| Theorem 1 and Corollary 2 | PROVEN (paper) | ✅ done | §3 |
| Higher derivatives and short interpolation for arbitrary representatives | PROVEN (paper) | ✅ done | Corollary 4, §4 |
| Selection if the unrestricted bound fails | PROVEN (paper) | ✅ done | [Rough divisors, Theorem 4](rough-divisors.md#7-selection-of-shorter-intervals) |
| Uniform linear bound for all starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## 6. Remaining question

Corollary 2 tests concentration on lists of weighted average size $o(Q_C^2/L^2)$. A list of the permitted size can depend on $q$ and the group. The partition must be fixed across the primes tested in each group. For example, with $b>0$ and $Q=\lfloor T^a\rfloor$, allowing a fresh partition at each $q$ would let one split all $q^2$ pairs into $\lfloor T^b\rfloor$ lists of size at most $\lceil q^2/\lfloor T^b\rfloor\rceil$ and group points by their list at that $q$. These sizes give $M_C=o(Q^2/L^2)$ by §1 and every point would pass every test.

The unrestricted problem remains **CONJECTURED**. The missing step here is to deduce sufficiently small lists from the distribution of the smooth components, or to rule out a weaker bias than concentration on such lists.

[Mathematical audit](reviews/skeptic-inverse-sieve-2026-12-26.md)

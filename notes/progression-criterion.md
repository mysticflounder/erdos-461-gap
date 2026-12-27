# A progression criterion for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement and additional notes](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted question is **CONJECTURED**. The theorem below assumes that for a set of primes of positive reciprocal weight, the residues of the starting point can be described on short arithmetic progressions. The description may change from one progression to the next.

Let $n\ge0$ and $T\ge2$ be integers. Write $R_T(m)=\prod_{p<T,\ p\mid m}p$, $s_T(m)=\prod_{p<T}p^{v_p(m)}$ and $f(n,T)=\#\{s_T(n+i):1\le i\le T\}$. The letters $p,q,z,\ell$ used as prime factors denote primes. Let $D\ge1$ and $K\ge2$ be fixed integers. Fix $0<\delta<1/2$, $\alpha>0$ and $0<\lambda<\delta/4$.

**Theorem 1 (PROVEN, pen and paper).** There are positive $\epsilon,c,T_0$ depending only on these parameters with the following property. Suppose $T\ge T_0$ and a set of primes $\mathcal P\subset (T^\delta,\sqrt T]$ has $\sum_{p\in\mathcal P}1/p\ge\alpha$. For each $p\in\mathcal P$ choose an integer $0\le r_p\le T$ such that $p\mid n+r_p$. Put $R=\lfloor T^\lambda\rfloor$. Suppose that in each dyadic block $[P,2P)$, with $P$ a power of two, the chosen points $(p,r_p)$ lie in the union of at most $P T^{-\lambda+\epsilon}$ sets
$$
\left\{\left(u_0+wk,\frac{F(k)}b\right):1\le k\le R,\quad P\le u_0+wk<2P\right\}. \tag{1}
$$
Here $k$ is integral, $u_0,w,b$ are integers, $w,b\ge1$, $bw^D\le\sqrt T$, and $F(X)=\sum_{l=0}^D c_l X^l$ is an integer polynomial with $|c_l|\le T^K$. The parameters can change from set to set. Then at least $cT$ distinct values of $R_T(n+i)$ are at least $cT$ on $1\le i\le T$. In particular $f(n,T)\ge cT$.

A value of $s_T$ determines $R_T$ by taking its squarefree kernel. Thus the radical conclusion implies the stated bound for $f$. For each prime, one may choose any representative of the required congruence in $[0,T]$. For instance, the least nonnegative residue of $-n\bmod p$ is always in that interval. The restriction concerns how these choices fit together.

## 1. Lines and curves

Use the choice of $\epsilon$ in §3, so $0<\epsilon<\lambda$.

**Lattice lines (PROVEN, pen and paper).** One can take $D=1$ and $b=1$ for dense clusters along lattice lines even when each cluster has its own slope and intercept. Suppose each block is partitioned into groups of at least $R T^{-\epsilon/2}$ selected points, each group lying on a lattice line in a span of $R$ consecutive lattice points. There are at most $2P T^{\epsilon/2}/R$ such groups. For large $T$ each has two selected points, so the positive abscissa step of a primitive direction is at most $\sqrt T$ and the ordinate step has absolute value at most $T$. Reindex the first selected point at $k=1$ to see that the coefficients satisfy the height bound.

**Corollary 2 (PROVEN, pen and paper).** In each dyadic block allow up to $T^{\epsilon/4}$ real functions $g$ on $[P,2P]$ with two continuous derivatives and $\sup|g''|\le R^{-4}$. With the other hypotheses of Theorem 1, replace the covering by (1) with the following assumption. Every chosen point satisfies $|r_p-g(p)|\le T^{\epsilon/4}$ for one of these functions. Then the conclusion holds with the constants for $D=1$. In particular this covers $r_p=\lfloor\vartheta p+\beta\rfloor$ in $[0,T]$, with real parameters allowed to vary between blocks. It also covers $r_p=\lfloor P g_0(p/P)\rfloor$ in $[0,T]$ when $g_0$ has a continuous second derivative on $[1,2]$.

**Proof.** Partition $[P,2P)$ into $O(P/R^2)$ intervals of length at most $R^2$, using $P>T^\delta/2$. On each interval the tangent at the left endpoint approximates $g$ within $1/2$. For its slope $\vartheta$ choose integers $1\le w\le R$, $a_0$ with $|w\vartheta-a_0|\le1/R$ by the pigeonhole principle applied to the fractional parts of $0,\vartheta,\ldots,R\vartheta$. In each residue class modulo $w$ split the integer abscissae into consecutive pieces of at most $R$ terms. There are $O(R)$ pieces in total per interval. On a piece $u_0+wk$, the quantity $g(u_0+wk)-a_0k$ lies in an interval of bounded length. Therefore the selected integer ordinates have only $O(T^{\epsilon/4})$ possible values of $r_p-a_0k$. Each such value gives a line of the form (1). If it contains only one selected point use a constant polynomial there. Otherwise $|a_0|\le T$ and $|r_p-a_0k|\le (R+1)T\le T^K$ for large $T$. The total number of sets in the block is $O(P T^{-\lambda+\epsilon/2})$, as required. For the scaled example $\sup|g''|\ll1/P=o(R^{-4})$ as $4\lambda<\delta$. $\square$

## 2. Proof strategy and inputs

For a prime $p$ on a chosen progression, we extend its congruence by imposing divisibility by a product $e$ of much smaller primes. The product $pe$ is slightly below $T$, leaving room for many positions satisfying both congruences. At many of those positions we seek an additional prime $z$ that raises $pez$ above $T$. The prime $z$ may depend on the position.

The [Foundation-0 argument, *Proofs for Erdős #461*, §5](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md) starts with primes assigned to a small set of centers and reaches a product above $T$ using nine additional primes. We use its construction of positions and count of additional primes. Here the center can change at every step of a progression. In §5 we vary $k$ in (1) and apply the periodic differencing method from [*Quadratic congruences and distinct smooth parts*, §3](quadratic-criteria.md#3-cancellation-in-the-variable-r). After enough differences the polynomial terms disappear and a reciprocal term survives. The mixed moments in §4 control how often the same position is counted.

We use three pen-and-paper inputs.

1. [Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*, Theorem 1](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex) gives the following result. Suppose $\sum 1/p$ over $T^{\delta'}<p<T$ with $p\mid Bn-A'$ is bounded below by a fixed positive number. Here $0<\delta'<1$ is fixed, $(A',B)=1$, $|A'|\le T^{K'}$ for fixed $K'\ge2$ and $1\le B\le\sqrt T$. Then at least $c'T$ distinct values of $R_T(n+i)$ are at least $c'T$ for some $c'>0$ depending only on the fixed parameters.
2. [*A necessary logarithmic atom*, Lemma 6.1](logarithmic-atom.md#6-from-exponent-lists-to-windows) gives $\sum_{T^c<p\le T^d}1/p=\log(d/c)+o(1)$ at fixed $0<c<d$.
3. [Cochrane and Pinner, *Using Stepanov's method for exponential sums involving rational functions*, Theorem 1.1, (1.7), (1.12) and (1.13)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf) supply the complete sum estimate used in §5. For a rational function over $\mathbb F_\ell$ tending to zero at infinity whose reduced denominator splits into $b_0\ge1$ distinct linear factors of multiplicity one, the sum of its nontrivial additive character over the field off the poles is $O_{b_0}(\sqrt\ell)$. In the theorem take $g=1$, $n=1$, polynomial part zero and all pole multiplicities one. Then (1.12) holds and (1.7) gives $L=2b_0$ in their notation. See also the [journal article](https://doi.org/10.1016/j.jnt.2005.04.001).

## 3. Parameters and reduction

**Proof of Theorem 1.** All implicit constants may depend on the fixed parameters. Put
$$
J=\max(D,\lceil4/\lambda\rceil),\quad
\rho=\lambda/(30J2^J),\quad \gamma=\rho/1000,\quad a=\gamma^2,\quad a'=a+a^2,\quad \epsilon=\gamma/10.
$$

If the conclusion fails, take $c=1/j$ and $T_0=j$ for successive positive integers $j$. This gives a sequence with $T\to\infty$ satisfying the hypotheses such that for each fixed $c>0$ the number of distinct radical values at least $cT$ is $o(T)$, since for $1/j<c$ the number is less than $T/j$. A radical exceeding $T$ cannot occur twice since it divides the difference of two positions. Hence
$$
E=\{1\le i\le T:R_T(n+i)>T\},\qquad |E|=o(T). \tag{2}
$$
For every fixed $K'$ and $\delta'>0$, the reciprocal sum in the agreement theorem tends to zero uniformly over its allowed coefficients. Otherwise a subsequence contradicts the choice of sequence.

Partition $[\delta,1/2]$ into a fixed finite number of intervals of width at most $\gamma/10$. After taking a subsequence, one such interval $[x,x']$ retains a positive lower bound on the reciprocal sum of selected primes with exponents $\log p/\log T$ in that interval. Write $\mathcal B$ for the retained primes. Define
$$
h=\lfloor(1-x-\gamma)/a\rfloor,\quad
\mathcal B_0=\{q:T^a<q\le T^{a'}\},\quad
\mathcal B_1=\{z:T^{2\gamma}<z\le T^{3\gamma}\}.
$$
These prime sets are disjoint. Let $\mathcal E$ consist of products $e$ of $h$ distinct members of $\mathcal B_0$. Its reciprocal sum tends to $(\log(a'/a))^h/h!>0$ by expanding the power and discarding terms with repeated primes. For $p\in\mathcal B$ and $e\in\mathcal E$,
$$
T^{1-1.1\gamma}\le pe\le T^{1-0.8\gamma}, \tag{3}
$$
since $ha>1-x-\gamma-a$ and $ha'\le1-x-\gamma+a$.

## 4. Overlap and admissibility

For a uniform position $i$ let $H_0,H_{\mathcal B}$ be the counts of primes from $\mathcal B_0,\mathcal B$ dividing $n+i$. Put $m_0=\min(2h+2,\lfloor(1-\gamma/3)/a'\rfloor)$ and $m_2=2h+2-m_0$. Then $m_2\ge0$, $m_0 a'<1$ and $m_2a'+2x'\le1$. For $m_2=0$ use $x'\le1/2$. Otherwise
$$
m_2a'+2x'\le 2(1-x-\gamma+a)+3a'-(1-\gamma/3)+2x'<1.
$$
Thus $\mathbb E H_0^{m_0}$ and $\mathbb E H_0^{m_2}H_{\mathcal B}^2$ are bounded. In each expansion the product of distinct prime factors is at most $T$, so its hit probability is at most twice its reciprocal. Grouping repeated slots leaves a fixed finite number of products of bounded reciprocal sums. Since $m_0+m_2=2h+2$, Cauchy–Schwarz applied to $H_0^{m_0/2}$ and $H_0^{m_2/2}H_{\mathcal B}$ bounds $\mathbb E H_0^{h+1}H_{\mathcal B}$. The second moment $\mathbb E H_{\mathcal B}^2$ is also bounded. On $H_0\le L$ bound the binomial coefficient by $L^h$ and use Cauchy–Schwarz with $\mathbf1_E$. On $H_0>L$ bound it by $H_0^{h+1}/L$. These give
$$
\mathbb E\left[\mathbf1_E\binom{H_0}hH_{\mathcal B}\right]
\ll L^h\sqrt{|E|/T}+L^{-1}. \tag{4}
$$
Thus the left side tends to zero, first letting $T\to\infty$ and then $L\to\infty$.

### Nondegenerate pairs

Assign each $p\in\mathcal B$ to one set (1) containing its chosen point. For the parameters of that set put
$$
A=bw^D n+\sum_{l=0}^D c_l(-u_0)^l w^{D-l}.
$$
Call $e$ admissible for this set if $(e,bwA)=1$. The reciprocal sum of inadmissible $e$ is $o(1)$ uniformly in the set. Indeed $|u_0|\le2P+wR$ for nonempty sets, so the constant term of $A$ is polynomially bounded in $T$. Primes dividing $bw$ have reciprocal sum $o(1)$ in $\mathcal B_0$ by their size and the polynomial bound for $bw$. For the other primes divide the coefficients of $A$ by their common gcd and apply the uniform consequence of the agreement theorem with denominator at most $bw^D\le\sqrt T$. The remaining $h-1$ slots cost a bounded reciprocal sum. Each prime uses a single assigned set. Hence the total weight lost is at most $o(1)\sum_{p\in\mathcal B}1/p=o(1)$. The admissible assigned pairs $(p,e)$ retain total weight $\sum 1/(pe)$ bounded below by a positive constant.

## 5. Distribution of a residue on one progression

Fix a set (1), an admissible $e$, and a sign $\sigma\in\{1,-1\}$. Write $u=u_0+wk$, and let $I$ be the interval of $k$ in (1). Write $\overline{bu}$ for the multiplicative inverse of $bu$ modulo $e$ when $(u,e)=1$. In that case let $v=v(k)$ be the representative in $[0,e)$ of
$$
-\sigma(bn+F(k))\overline{bu}\pmod e.
$$
For an integer $1\le Q\le T^{12\gamma}$ coprime to $e$ and any complex function $G$ of two residues modulo $Q$, $|G|\le1$, we claim
$$
\sum_{\substack{k\in I\\(u,e)=1}}\left(G(k,v)-\frac1Q\sum_{y\bmod Q}G(k,y)\right)
\ll R T^{-\rho/2}. \tag{5}
$$

Factor $e=e_1\cdots e_J m$ with pairwise coprime factors, $e_j\le T^{\lambda/2}$ and $T^{\lambda/3}\le m\le T^{\lambda/2}$. To do this multiply primes into $m$ until its lower bound holds, then fill each block greedily to its upper bound. Each filled block before the last has exponent greater than $\lambda/2-a'$. Since $\log e/\log T<1$ and $J\ge4/\lambda$, this fits, allowing empty blocks of value one.

### Fourier expansion

Split $k$ modulo $Q$, writing $k=k_0+Qt$ and $X=R/Q$. For each $y\bmod Q$ Fourier expand the indicator $v\equiv y\bmod Q$ on $0\le v<e$ in characters $\exp(2\pi i l v/e)$, $0\le l<e$. The constant coefficient is $1/Q+O(1/e)$. For $l\ne0$ the coefficient is bounded by $1/(2|lQ|_e)$ by a geometric sum, where $|\cdot|_e$ is least absolute residue. Thus total absolute weight is $O(\log(2e))$ and the weight restricted to nonzero multiples of $d$ for $d\mid e$ is $O(\log(2e)/d)$, since multiplication by $Q$ permutes those residues. The nonzero frequencies with $(l,m)>T^{\lambda/30}$ therefore cost $O(2^h T^{-\lambda/30}\log(2e))$ in weight.

### Removing periods

For the other nonzero frequencies the summand, including the unit test, factors by the Chinese remainder theorem into bounded periodic functions of $t$ of periods $e_1,\ldots,e_J,m$. Set $L=\lfloor T^{\lambda/(30J)}\rfloor$. Remove successively the first $J$ factors by the periodic differencing inequality
$$
\left|X^{-1}\sum_t U(t)V(t)\right|^2
\ll L^{-1}+
\frac1L\sum_{1\le d<L}\left|X^{-1}\sum_t V(t+cd)\overline{V(t)}\right|. \tag{6}
$$
Here $U$ has period $c$ and absolute value at most one, $V$ has absolute value at most one and support in an interval of length $O(X)$, and $cL\le X$. The inequality follows by averaging the sum over translations by $c,2c,\ldots,Lc$, applying Cauchy–Schwarz and expanding. Each step is allowed by $e_j L\le X$. Intersections of translated intervals still have length $O(X)$.

### Complete sums

The remaining shifts are $e_j d_j$, $1\le d_j<L$. Let $m_*$ be the product of primes dividing $m$ and not dividing $l\prod_j d_j$. Then
$$
m_*\ge T^{\lambda/3-2\lambda/30}.
$$
For each $\ell\mid m_*$, before differencing the local phase as a rational function of $t$ is a polynomial of degree at most $D-1$ plus a nonzero constant times $1/(t-t_\ell)$, where $t_\ell$ is the root of $u$ modulo $\ell$. Indeed $u$ has nonzero slope $wQ$ modulo $\ell$, and at its root the numerator $bn+F(-u_0/w)=A/w^D$ is nonzero. Before multiplying by the character coefficient, the reciprocal coefficient is $-\sigma A/(b w^{D+1}Q)$. The character coefficient is nonzero since $\ell\nmid l$. The $J$ differences annihilate the polynomial. Every shift is nonzero modulo $\ell$. In the Laurent expansion at infinity of the differenced reciprocal the coefficient of $t^{-J-1}$ is $(-1)^J J!\prod_j e_jd_j$, nonzero for large $T$ since $\ell>T^a>J$. Indeed a difference with step $d$ sends a leading term $ct^{-j}$ to $-jdc\,t^{-j-1}$ plus lower powers of $t$. All remaining poles are simple. There is at least one, since a rational function with no finite poles is a polynomial, and a nonzero polynomial cannot tend to zero at infinity. There are at most $2^J$ translated exclusions from the unit tests. By the complete rational sum bound cited above the complete sum modulo $\ell$ is $O_J(\sqrt\ell)$, including these exclusions.

The absolute value of the normalized complete average modulo $m$ is consequently $O_{J,h}(m_*^{-1/2})$ by the Chinese remainder theorem and the bound of one for the remaining local averages. Splitting the interval into complete periods and a remainder gives a normalized bound $O(m_*^{-1/2}+m/X)\ll T^{-\lambda/8}$. Taking the $J$ square roots in (6) bounds the original normalized sum by $O(T^{-\rho})$. For a fixed $y$ sum the Fourier weights and include the constant coefficient error. Summing over the $Q$ classes of $k$ costs $QX=R$ in place of $X$, and the further $Q$ possible values of $y$ cost at most $T^{12\gamma}$. Since $e\ge T^{0.49}$ by (3) and $p\le\sqrt T$, these bounds give (5).

## 6. Additional primes on the progression

For $P,e$ fixed put $M=\lfloor T/(16Pe)\rfloor$, with $M\gg T^{0.8\gamma}$ by (3) for a block meeting $\mathcal B$. In such a block $P\le p<2P$ for some $p\in\mathcal B$, so (3) also gives $M\ll T^{1.1\gamma}$. For $M\le j<2M$ count
$$
H_j=\#\{z\in\mathcal B_1:z\nmid bu,\ z\mid bn+F(k)+\sigma bu(v+ej)\},\qquad
Z_s=M^{-1}\sum_j H_j^s\quad(s=1,2).
$$
In a comparison model for each fixed $k$, replace $v$ by uniform independent residues modulo every $z\in\mathcal B_1$. Write $\mu=\sum_{z\in\mathcal B_1}1/z\to\log(3/2)$ and $\mu_1=\mu$, $\mu_2=\mu+\mu^2$. In this model
$$
\mathbb E[(Z_s-\mu_s)^2]\ll M^{-1}+T^{-2\gamma}\qquad(s=1,2), \tag{7}
$$
uniformly in $k$. Indeed the excluded $z\mid bu$ contribute $O(T^{-2\gamma})$ to the reciprocal sum by $bu\le 2P\sqrt T$. For each $j$ the surviving indicators are independent with means $1/z$. This gives the stated expectations up to $O(T^{-2\gamma})$, using $\sum_{z\in\mathcal B_1} 1/z^2\ll T^{-2\gamma}$, and bounded fourth moments by grouping repeated slots. For distinct $j,j'$ one has $|j-j'|<M<z$ by (3) and $p<2P$. A single surviving prime requires different residues of $v$ in the two rows. In the expansion of $H_j^sH_{j'}^s$, terms with disjoint sets of primes factor and those sharing any prime vanish. Thus the covariance is nonpositive, proving (7).

Expand $(Z_s-\mu_s)^2$ in the actual model. Each term uses at most four primes and is a bounded function of $k,v$ modulo their squarefree product $Q\le T^{12\gamma}$. The sums over one or two row indices carry their normalizing factors. There are at most $T^{3\gamma}$ choices for each prime slot, so the sum of absolute coefficients is $O(T^{12\gamma})$. Applying (5) to each term and then (7) gives
$$
\sum_{\substack{k\in I\\(u,e)=1}} (Z_s-\mu_s)^2
\ll R (M^{-1}+T^{-2\gamma}+T^{12\gamma-\rho/2})
\ll R T^{-0.8\gamma}.
$$
For both signs together, at most $O(R T^{-0.8\gamma})$ unit parameters fail at least one of $Z_1\ge\mu/2$, $Z_2\le 2+\mu_2$ for large $T$. Summed over all sets in the block, for fixed $e$ this loses $O(P T^{\epsilon-0.8\gamma})$ possible assigned primes on sets where $e$ is admissible. The total lost reciprocal weight of pairs is $o(1)$ by summing over $O(\log T)$ blocks and using $\sum_e1/e=O(1)$.

For each surviving assigned pair take $\sigma=1$ if $r_p\le T/2$ and $-1$ otherwise. The distinct integers
$$
i_j=r_p+\sigma p(v+ej)
$$
lie in $[1,T]$, since $0<p(v+ej)<2peM\le T/4$. Both $p$ and $e$ divide $n+i_j$, by the assigned congruence and the definition of $v$. Every prime counted by $H_j$ divides $n+i_j$ as it does not divide $b$. By Cauchy–Schwarz at least $M Z_1^2/Z_2\gg M$ rows have $H_j>0$. These rows lie in $E$ by $pez\ge T^{1-1.1\gamma+2\gamma}>T$. As $M\gg T/(pe)$, each surviving pair contributes $\gg1/(pe)$ to (4). At each position the factor $\binom{H_0}{h}H_{\mathcal B}$ counts all possible pairs there, so summing these contributions gives a lower bound for (4). Their total reciprocal weight is bounded below, contradicting (4). This proves Theorem 1. $\square$

## 7. Comparison of the hypotheses

**Proposition 3 (PROVEN, pen and paper).** The following family satisfies Theorem 1 with $D=1$ and avoids the three conditions quantified below. The comparison concerns sufficient hypotheses for the bound.

Fix $0<\delta<1/2$, $0<\lambda<\delta/4$. For each prime $p<T$, take the dyadic power $P$ with $P\le p<2P$. Set
$$
L=2^{\lfloor(\log_2 P)/3\rfloor},\qquad r_p=\lfloor p/L\rfloor,\qquad s_p=p-Lr_p.
$$
Prescribe $n\equiv-r_p\bmod p$ at every such prime by the Chinese remainder theorem. Arbitrarily large positive representatives are available. Since $p$ is prime and $L<p$, one has $(s_p,L)=1$ and $L n\equiv s_p\pmod p$.

### The segment hypothesis

Select every prime $T^\delta<p\le\sqrt T$. Their reciprocal sum tends to $\log(1/(2\delta))>0$ by the prime estimate in §2. Thus one may take any fixed $0<\alpha<\log(1/(2\delta))$. On a dyadic block, the integer graph $u\mapsto\lfloor u/L\rfloor$ consists of $O(P/L+1)$ horizontal runs with $w=1$ and constant ordinate. Chop each into segments of at most $\lfloor T^\lambda\rfloor$ integers. As $P\ge T^\delta/2$, the count is $O(P T^{-\lambda}+P/L+1)=O(P T^{-\lambda})$, within $P T^{-\lambda+\epsilon}$ for every fixed $\epsilon>0$ and large $T$. All selected centers lie in $[0,T]$. Each horizontal run uses coefficients of size at most $T$.

### Small polynomial relations, even with a fresh polynomial at each prime

Write $H$ for the maximum absolute value of the coefficients of an integer polynomial. For every sufficiently large $p<T$, no nonzero integer polynomial $G$ of degree at most two and height $H\le p^{1/3}/4$ satisfies $p\mid G(n)$. Indeed such a divisibility would imply
$$
p\mid L^2 G(s_p/L),\qquad |L^2 G(s_p/L)|\le 3L^2H\le 3p/4.
$$
Thus $G(s_p/L)=0$. A nonzero constant has no root. For a polynomial of positive degree $d$, multiply the root equation by $L^d$ and reduce modulo $L$. Since $(s_p,L)=1$, the nonzero leading coefficient must be divisible by $L$, impossible since $L>P^{1/3}/2>p^{1/3}/4$. This excludes all the polynomial tests of [the quadratic criteria](quadratic-criteria.md) on $p>T^{\delta'}$ for any fixed $\delta'>0$ and height exponent $\eta<\delta'/3$. The exponent $1/3$ here cannot be increased uniformly. For any integer $n$, two distinct triples of coefficients in $\{0,\dots,\lfloor p^{1/3}\rfloor\}^3$ give the same value modulo $p$, since the number of triples exceeds $p$. Their difference gives a nonzero polynomial of height at most $p^{1/3}$.

### One common rational alignment

Fix $K\ge2,\ \delta'>0$. Uniformly in $1\le b\le T^K,\ |a|\le T^K$, an aligned prime $T^{\delta'}<p<T$ with $p\mid bn-a$ satisfies $p\mid b s_p-aL$. Within one dyadic block, each $0\le s<L$ with $bs-aL\ne0$ contributes at most $O_{K,\delta'}(1)$ such primes because $|bs-aL|\le 2T^{K+1}$. At most one $s$ gives zero and then $p\equiv s\bmod L$, accounting for at most $P/L+1$ integers. The reciprocal sum is $O_{K,\delta'}(L/P+1/L)$ per block, hence $O_{K,\delta'}(T^{-\delta'/3})$ overall by geometric summation over $P>T^{\delta'}/2$. This excludes any fixed positive reciprocal weight in the hypothesis of the Lopez theorem in §2.

### Prescribed centers

In the band $[T^{0.4991},T^{0.4992}]$, allow any integer center $r\in[0,T]$, including lifts different from $r_p$. In the preceding count set $b=1,\ a=-r$ and include the lower endpoint. This bounds the reciprocal sum for one center by $O(T^{-0.4991/3})$, with an absolute implied constant. Taking a union over at most $T^{0.0001}$ centers still gives $o(1)$. This excludes the hypothesis of [Foundation-0, Theorem 3](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md#5-theorem-3-many-possible-centres). $\square$

## 8. Completion matrix

The proof is by pen and paper. The Lean entries record separate formalization work. No formalization is used in the argument.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| P1 | A common rational alignment gives linearly many large radical values | PROVEN (paper) | ✅ done | Lopez, Theorem 1, §2 |
| P1L | Lean counterpart of the alignment theorem | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| P2 | Prime reciprocal sums on fixed exponent intervals | PROVEN (paper) | ✅ done | Logarithmic atom, Lemma 6.1, §2 |
| P2L | Lean counterpart of the prime estimate | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| P3 | Complete sum for a rational phase with simple poles | PROVEN (published proof) | ✅ done | Cochrane–Pinner, Theorem 1.1, §2 |
| P3L | Lean counterpart of the complete sum estimate | | ⬜ open | `{{NEEDS_RESEARCH}}` |
| P4 | Reduction to few large radical positions and uniform absence of alignment | PROVEN (paper) | ✅ done | §3, (2) |
| P5 | Selection of the prime intervals, auxiliary divisors and scales | PROVEN (paper) | ✅ done | §3, (3) |
| P6 | Mixed moments and negligible contribution of the exceptional set | PROVEN (paper) | ✅ done | §4, (4) |
| P7 | Positive reciprocal weight of admissible pairs | PROVEN (paper) | ✅ done | §4 using P1 |
| P8 | Factorization, Fourier weights and periodic differencing | PROVEN (paper) | ✅ done | §5, (6) |
| P9 | Surviving simple pole and uniform distribution estimate | PROVEN (paper) | ✅ done | §5, (5) using P3 |
| P10 | Comparison moments, transfer and weight of discarded pairs | PROVEN (paper) | ✅ done | §6, (7) |
| P11 | Construction of positions, contradiction and Theorem 1 | PROVEN (paper) | ✅ done | §6 using P6 and P7 |
| P12 | Lattice lines and the curve covering in Corollary 2 | PROVEN (paper) | ✅ done | §1 using Theorem 1 |
| P13 | Explicit family and all three comparisons in Proposition 3 | PROVEN (paper) | ✅ done | §7 |
| P14 | A uniform linear bound for arbitrary starts | CONJECTURED | ⬜ open | `{{NEEDS_PROOF}}` |

## 9. Remaining question

Theorem 1 gives a linear bound when a positive reciprocal weight of primes has representatives covered by (1). Proposition 3 shows where the criterion applies beyond the three particular hypotheses in §7. Erdős Problem #461 remains open.

1. The main open step in this approach is to handle arbitrary assignments of representatives. In §6 the number of sets in (1) controls the sum of the errors from (5). Taking a separate set for each assigned prime loses that estimate.
2. A narrower question is whether the count of exceptional primes in §6 can be bounded for a larger class of functions of the prime. The polynomial argument in §5 uses a surviving simple pole after differencing.

[Mathematical audit](reviews/skeptic-progression-criterion-2026-12-26.md)

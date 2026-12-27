# Removing the field restriction in the cubic criterion for Erdős #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The uniform lower bound is **CONJECTURED**. We use $T=t$ and write $R_T(m)$ for the product of the distinct primes below $T$ dividing $m$. The letters $p,\ell$ denote primes.

**Addendum theorem (PROVEN, pen and paper).** [Proof audit](reviews/skeptic-all-cubics-2026-12-26.md). In [Theorem A and Corollary B of the fixed-field criterion](./cubic-fields.md), one may omit the fixed list of fields and allow all irreducible integer cubics. The constants of Theorem A then depend only on $\delta,\alpha$. The second-moment version still allows dependence on its given moment bound.

In particular fix $0<\delta<1$ and $\alpha>0$. Suppose primes $T^\delta<p<T$ of reciprocal mass at least $\alpha$ divide $G_p(n)$ for irreducible integer cubics of height at most $T^\eta$, where $\eta>0$ is sufficiently small in terms of $\delta,\alpha$. The height is the largest absolute coefficient. For sufficiently large $T$, the linear bound $f(n,T)\gg_{\delta,\alpha}T$ holds if all these primes are at most $\sqrt T$ or if the same cubic is used for all of them. In the first case the polynomial and the number field it defines may change at every prime. In the second case both may change with the interval.

We supply the two changes needed in [the cubic criterion](./cubic-criterion.md). First we find primes where the cubic has a root, with constants independent of the field. Then we let the number of coordinate changes grow with $T$. This makes the exceptional estimates summable over all the cubics of sufficiently small height and lets us omit the norm sieve.

## 1. Uniform reciprocal mass of roots

Let $F(X)=X^3+uX+v$ be an irreducible integer polynomial with $|u|,|v|\le H$, $H\ge2$. Write $\rho(\ell)$ for its number of roots modulo the prime $\ell$. There exist absolute constants $0<\xi<0.01$ and $b_0>0$ such that for all sufficiently large $R$ and $H\le R^{b_0}$,
$$
 \sum_{R^\xi<\ell\le R^{0.01}}\frac{\rho(\ell)}{\ell}\gg1. \tag{A}
$$

### Characters of order two and three

Write $\Delta=-4u^3-27v^2\ne0$. If $\Delta$ is not a square, take the nonprincipal quadratic Dirichlet character $\chi$ attached to its squarefree part, of modulus $q\le4|\Delta|$. More explicitly, on odd primes $\ell\nmid 2\Delta$ this is the Legendre symbol $(\Delta/\ell)$. Quadratic reciprocity and its supplements give the character modulo $4|d|$ for the signed squarefree part $d$ of $\Delta$. It is nonprincipal by varying a residue at an odd prime dividing $d$, keeping the residue fixed modulo 8 and at other odd prime divisors. For $d=-1,2,-2$ the supplements give this directly. For $\ell\nmid2\Delta$ the sign of Frobenius on the three roots is $\chi(\ell)$ by taking the product of their pairwise differences and raising it to the $\ell$-th power. An odd permutation of three letters fixes one. Thus
$$
 \rho(\ell)\ge (1-\chi(\ell))/2.
$$

If $\Delta$ is a square, we construct a Dirichlet character $\chi$ of exact order three and modulus $q\ll H$ for which
$$
 \rho(\ell)=1+2\operatorname{Re}\chi(\ell)\qquad (\ell\nmid 6u\Delta). \tag{B}
$$
All three roots $x_0,x_1,x_2$ are real since a nonreal conjugate pair would give a negative discriminant. Let $\omega=\exp(2\pi\mathrm i/3)$,
$$
 U=x_0+\omega x_1+\omega^2 x_2,\qquad U\overline U=-3u=m>0.
$$
The product follows by expansion and the sum of the roots is zero. Also $U^3+\overline U^3=-27v$ by multiplying the three expressions $3x_j=\omega^{-j}U+\omega^j\overline U$. Thus
$$
 U^3=(-27v\pm 3\sqrt{-3}\sqrt\Delta)/2\in\mathbb Z[\omega],
 \qquad |U^3|^2=m^3 .
$$
For integrality use $\sqrt{-3}=1+2\omega$ and $\Delta\equiv v^2\bmod4$.

The Eisenstein integers $\mathbb Z[\omega]$ have unique factorization by Euclidean division for the norm $|z|^2$. Rounding both basis coefficients of a quotient leaves squared distance at most $3/4$. The units are $\pm\omega^j$ by the norm formula. A prime $l\equiv2\bmod3$ stays prime because $X^2+X+1$ has no root modulo $l$, while $3$ is a unit times $(1-\omega)^2$. A prime $l\equiv1\bmod3$ splits into two distinct conjugate factors since the quadratic splits with distinct roots. We identify these factors by Gauss sums.

For such a split prime choose a character $\psi_l$ of order three on $\mathbb F_l^\times$, using cyclicity, and put $\psi_l(0)=0$. Define
$$
 g_l=\sum_{x\bmod l}\psi_l(x)\zeta_l^x,\qquad
 J_l=\sum_{x\bmod l}\psi_l(x)\psi_l(1-x),\qquad
 \zeta_d=\exp(2\pi\mathrm i/d).
$$
Here $|g_l|^2=l$ by grouping the product by the ratio of the nonzero arguments. For ratio 1 the additive sum is $l-1$ and for other ratios it is $-1$, with the nonprincipal character summing to zero. Grouping $g_l^2$ by the sum of the two arguments gives $J_l\overline{g_l}$, since $\psi_l(-1)=1$ and the contribution from sum zero vanishes by nontriviality of $\psi_l^2$. Hence $g_l^3=l J_l$ and $|J_l|^2=l$. Thus $J_l$ and $\overline{J_l}$ are the two prime factors of $l$, and conjugating the character interchanges them.

In $U^3$ every prime above 3 or above an inert prime has exponent divisible by three by taking norms. The exponents above a split prime sum to a multiple of three. If they are not both multiples of three, their residues are 2 and 1 in some order. Choose the character so that $lJ_l$ has just those two exponents, and extract that factor from $U^3$. We obtain
$$
 U=C\zeta_9^j\prod_{l\in S}g_l,\qquad C\in\mathbb Z[\omega],
 \qquad q=9\prod_{l\in S} l\le9m ,
$$
where $S$ consists of those split primes with the indicated nonzero residues. Here a cube root of a unit is a sign times a ninth root of unity, and a sign is absorbed in $C$.

For a unit $b\bmod q$, set $r=b$ or $-b$ so $r\equiv1\bmod3$. Define
$$
 \chi(b)=\omega^{j(r-1)/3}\prod_{l\in S}\psi_l(r)^{-1}.
$$
This is multiplicative since the choice of $r$ respects products, and the map $r\mapsto (r-1)/3\bmod3$ is additive under products of numbers congruent to 1 modulo 3. It is nonprincipal by varying one component modulo $l$ at fixed residue 1 modulo 9 when $S\ne\varnothing$. If $S$ is empty, then $3\nmid j$ since $U\in\mathbb Z[\omega]$ would give rational $x_0=(U+\overline U)/3$, contradicting irreducibility. The factor modulo 9 is then nonprincipal.

For $\ell\nmid6u\Delta$, reduce the expressions for $3x_i$ in $\mathbb Z[\zeta_q]$ modulo any maximal ideal over $\ell$ and divide by 3. Such an ideal exists since $1/\ell$ is not an algebraic integer. The reduced roots are distinct by the discriminant. Frobenius replaces roots of unity in those expressions by their $\ell$-th powers. Replacing each exponent $\ell$ by $r=\pm\ell\equiv1\bmod3$ does not change the result, since the expressions for $3x_i$ are invariant under complex conjugation. The substitution of $r$ fixes $\omega$ and $C$, and multiplies $g_l$ by $\psi_l(r)^{-1}$ by changing variables in the sum. It therefore multiplies $U$ by $\chi(\ell)$ and $\overline U$ by its inverse. This cyclically permutes the three roots and fixes all of them exactly when $\chi(\ell)=1$. Thus (B) holds.

### A bound near 1

We give the required estimates for the Dirichlet series $L(s,\chi)=\sum_{n\ge1}\chi(n)n^{-s}$ of either nonprincipal character above. There are absolute $c,C>0$ such that, for $0<t\le c/\log(2q)$,
$$
 \operatorname{Re}\frac{L'}{L}(1+t,\chi)\ge-C\log(2q),\qquad
 \left|\operatorname{Re}\frac{L'}{L}(1+t,\chi)\right|\le C\log(2q)
 \quad\text{in the order-three case}. \tag{C}
$$
The first inequality applies in both cases.

Partial summation using $|\sum_{n\le x}\chi(n)|\le q$ gives an analytic function on $\operatorname{Re}s>0$ bounded by $O(q)$ on $|s-2|\le7/4$. The Euler product gives $|L(2,\chi)|\gg1$ and no zeros to the right of 1. Thus there are $O(\log(2q))$ zeros counted with multiplicity in $|s-2|\le3/2$. Indeed for each zero $2+a$ there multiply $L(2+z,\chi)$ by
$$
 \frac{r^2-\bar a z}{r(z-a)},\qquad r=7/4.
$$
This preserves the boundary modulus and multiplies the absolute value at zero by at least $7/6$ per zero. The maximum modulus principle gives the count.

The resulting analytic function $g(z)$ is nonzero on $|z|<3/2$ and has $|g(0)|\gg1$. Its logarithmic derivative on $|z|\le1$ is $O(\log(2q))$. In fact choose the branch $h=\log(g(z)/g(0))$ with $h(0)=0$. Its real part is at most $A=C_1\log(2q)$ for a sufficiently large absolute constant $C_1$. Applying Schwarz's lemma to $h/(2A-h)$ gives $|h|\ll A$ on $|z|\le5/4$, and Cauchy's derivative estimate gives the desired bound. Each logarithmic derivative of $r^2-\bar a z$ is bounded there. Thus for $0<t<1$, writing $\rho_0$ for these zeros,
$$
 \operatorname{Re}\frac{L'}L(1+t,\chi)
  =\sum_{|\rho_0-2|\le3/2}\operatorname{Re}\frac1{1+t-\rho_0}+O(\log(2q)).
$$
All terms of the sum are nonnegative, giving the lower bound.

In the order-three case, the logarithmic derivative of $\zeta(s)L(s,\chi)L(s,\bar\chi)$ at $s=1+t$ is nonpositive since $1+2\operatorname{Re}(\chi(l)^k)\ge0$ on each prime power. Hence
$$
 2\operatorname{Re}\frac{L'}L(1+t,\chi)
 \le -\frac{\zeta'}\zeta(1+t)=\frac1t+O(1).
$$
The last estimate follows by subtracting the integral from the series for $\zeta$, leaving an analytic function near 1. At $t_0=c/\log(2q)$ with $c$ sufficiently small, the sum over zeros is therefore at most $0.6/t_0$. No zero can have $|1-\rho_0|\le t_0/10$, since its term alone would be at least $1/(1.21t_0)$. For $0<t\le t_0$, each term at $t$ is at most 121 times its value at $t_0$. Its numerator $1+t-\operatorname{Re}\rho_0$ is smaller or equal, and $|1+t_0-\rho_0|\le11|1+t-\rho_0|$ by the zero exclusion. This proves (C).

### Extracting the range

The logarithmic derivative series at $1+t$ lose $O(1)$ on restricting to prime terms since $\sum_\ell(\log\ell)/(\ell(\ell-1))<\infty$. The bad primes omitted in the respective character formulas contribute $O(\log(2H))$ by their product bound. Since $q\ll H^3$, (C) yields
$$
 \sum_{\ell}\frac{\rho(\ell)\log\ell}{\ell^{1+t}}\ge
 \frac1{2t}-C_2\log(2H).
$$
Take $t=A_0/\log R$. Choose $A_0$ so large that the tail $\ell>R^{0.01}$ is at most $1/(16t)$, by partial summation from $\sum_{\ell\le x}\log\ell\ll x$, giving a tail $O(e^{-0.01A_0}/t)$. Next choose $0<\xi<0.01$ so small that $3\sum_{\ell\le R^\xi}(\log\ell)/\ell\le1/(16t)$ for large $R$. The prime bounds used here are in [Quadratic congruences, §1](./quadratic-criteria.md#1-selecting-primes). Finally take $b_0$ sufficiently small that $t\le c/\log(2q)$ and $C_2\log(2H)\le1/(16t)$ for $H\le R^{b_0}$. This leaves $\gg\log R$ in the desired interval. Removing $\log\ell$ and increasing the weights by $\ell^t$ proves (A).

## 2. Simultaneous lattice selection

Here and below references to numbered sections or equations of the **base proof** mean [the fixed cubic criterion](./cubic-criterion.md). We give the dependence on all growing parameters.

Use (A) in place of the base proof's (2). The short-interval pigeonhole argument of its §3 now gives (4) with absolute upper and positive lower bounds for $\omega_0$, and an absolute upper bound $m_0$ on the number of prime factors of $D$. Indeed we may partition $[\xi,0.01]$ as there once for all. The lower bound uses (A), and the upper bound uses $\rho(\ell)\le3$ and the elementary prime reciprocal sum. The chosen interval may depend on $F,R$.

Choose $d_0,K,J_*,\nu,\sigma,\rho_*,h_*,\kappa$ as in §5 of the base proof with this $m_0$. In particular $d_0<\min(\delta/2,1/10)$ and $-\log(1-d_0)<\alpha/4$. Fix
$$
 0<\tau_0<\min\{d_0b_0/10,\ d_0\xi/10^6,\ d_0/10^9,\ d_0h_*/1000,\ \rho_*/1000\},
 \qquad \eta=\tau_0/100,\qquad S=T^{\tau_0}.
$$
On each dyadic block $U<p\le2U$ meeting $(T^\delta,T^{1-d_0}]$ put $R=U^{1/3}\ge T^{d_0/3}$. Thus
$$
 S\le R^{b_0},\qquad S^{1000}<R^\xi,\qquad S<R^{10^{-7}}.
$$
For one assigned polynomial $G=aX^3+bX^2+cX+d$ of height at most $T^\eta$, use the depressed cubic $F(X)=27a^2G((X-b)/(3a))=X^3+uX+v$ from §1 of the base proof. We have $\max(2,|u|,|v|)\ll T^{3\eta}$ and therefore $\max(2,|u|,|v|)\le S$ for large $T$, so (A) applies. The evaluation $\theta\mapsto3an+b$ still exists for each assigned prime and yields an original triple in the box $[-3R,3R]^3$.

Set $M=\lfloor S\rfloor$ in the transformations $\beta\mapsto (1+k\theta)\beta$ of that proof. For an original triple in the box, the transformed coordinates $r_k,s_k,t_k$ are at most $RS^3$ in magnitude from their explicit formulas. Every complex root of $F$ has magnitude at most $1+S$, so for the original and transformed triples respectively
$$
 |N\beta|\le R^3 S^7,\qquad |N\beta_k|\le R^3 S^{20},
 \qquad |W_k|\le R^3 S^{11}\le R^4 .
$$
In particular distinct primes in the block cannot share an original nonzero triple. The linear forms from (1) for different $k$ remain independent at all primes used in $D$, because these primes exceed $R^\xi>S^{1000}$ and $0<|k^3F(-1/k)|\le S^5$.

### The unweighted variance

Use $X_k$ from §3, setting it to zero on the corresponding kernel line as there. It is bounded by an absolute constant, since $|W_k|\le R^4$, $\xi$ is fixed and $m_0$ is absolute. We claim that for $k\ne k'$ and $V=(6R)^3$, summing over the original box,
$$
 \sum 1=V+O(R^2),\qquad
 \sum X_k=V\omega_0+O(R^{2.8}),\qquad
 \sum X_kX_{k'}=V\omega_0^2+O(R^{2.8}) . \tag{D}
$$
All constants are uniform. The indices of the single and paired lattices before the line exclusions are $D$ and $DE$, including when $D$ and $E$ share prime factors, by the linear independence just checked.

For a single congruence use the primitive kernel vector first in the boundary estimate (6) of the base proof. The map to $(s_k,t_k)$ has operator norm at most $S^3$ and every vector of the lattice outside its kernel has $|(s_k,t_k)|\ge D^{1/3}/S$ by the size of the nonzero multiple $W_k$ of $D$. Thus the projected shortest length is at least $D^{1/3}/S^4$. In (6) this gives error $O(R+R^2S^4/D^{1/3})$ using $a_1\ge1$ and $a_3\ge\sqrt3\,a_2/2$. Summing over $D\le R^{1.12}$ and the boundedly many roots per $D$ costs $O(R^{2.76}S^4)$ since $D\ge R^{1.08}$.

For paired lattices the shortest length is $O(R^{2.24/3})$ by pigeonholing. Every nonzero vector up to this length occurs in at most a bounded number of them, as in §3 of the base proof, because each nonzero form value is bounded by $R^4$. To check the two exceptional kernel lines uniformly, a primitive vector along the first has length at most $S^6$ by taking the cross product of the two rows of the first map. The second map has norm at most $S^3$, so its form value on that primitive vector is a nonzero integer of magnitude at most $S^{30}$. Nonvanishing uses distinctness of the two kernel lines, as in the base proof. Thus the squarefree $E$ is coprime to this value and must divide the scalar on the first line, impossible for the length bound. On the second line interchange $D,E$.

As in the paired count in §3, summing the boundary errors by dyadic shortest length gives $O(R^{2+2.24/3})$. The line exclusions cost $O(R^{2.12}+R^{2.24})$ by counting nonzero points on each line and the origin separately. This proves (D). Consequently the sum of $(\sum_{k\le M}(X_k-\omega_0))^2$ is $O(MR^3+M^2R^{2.8})$ by expansion. Since $\omega_0\gg1$, at most
$$
 O(R^3/S+R^{2.8}) \tag{E}
$$
original triples have no successful transform. This estimate uses no primality weights.

### Other exceptions

We track (8) of the base proof on transformed triples with $|r|,|s|,|t|\le R S^3$, retaining $\epsilon_0=1/1000$. The number of triples with nonzero $W$ failing any of the bounds in (8), with $p$ in the block dividing the norm when the test concerns $p$, is
$$
 O(S^{50} R^{3-1/12000+o(1)}). \tag{F}
$$
Here the $o(1)$ is uniform. For $|W|<R^{3-\epsilon_0}$ one linear factor $s-y t$, $F(y)=0$, has magnitude below $R^{1-\epsilon_0/3}$, costing $O(R^{3-\epsilon_0/3}S^6)$ triples. If $p\mid W$, for each $s,t$ only boundedly many primes in the block are possible since $0<|W|\le R^4$. The monic norm polynomial in $r$ allows at most three residues per prime and $R S^3=o(U)$, costing $O(R^2S^6)$ triples.

The pairs with $g=\gcd(s,t)>R^{\epsilon_0/12}$ number $O(R^{2-\epsilon_0/12}S^6)$ by summing over common divisors. For smaller $g$ and primitive coordinates $s',t'$ use the square divisor argument of §4 of the base proof. Failure of the squarefull bound requires
$$
 b_1^2\mid W(s',t'),\qquad R^{2\epsilon_0/9}\le b_1\le R^{3/2}S^6.
$$
There are at most $3^{\omega(b_1)}|\Delta|^3\le R^{o(1)}S^{15}$ roots modulo $b_1^2$. Indeed the Bézout constant in the argument of §4 can be taken to be the discriminant up to sign by the adjugate of the resultant matrix for $F,F'$. At a prime $\ell\mid\Delta$ with $a_0=v_\ell(\Delta)$, the Taylor argument there allows at most $\ell^{2a_0+1}$ roots independently of the exponent. The factor $3^{\omega(b_1)}$ is $R^{o(1)}$ uniformly by splitting at a large fixed prime cutoff.

For each root the corresponding lattice has shortest length at least $b_1^{2/3}/S$ by divisibility of the nonzero binary form. The bound for primitive pairs at fixed $g,b_1$ per root is therefore
$$
 \ll R^2S^6/(g^2 b_1^2)+R S^4/(g b_1^{2/3})+1.
$$
Summing over $g,b_1$ and the root choices costs at most
$$
 S^{30}R^{o(1)}
 \left(R^{2-2\epsilon_0/9}+R^{3/2+\epsilon_0/12}\right).
$$
Multiplying the pair counts by $O(RS^3)$ choices of $r$ proves (F).

There are $O(T^{4\eta})$ possible cubics. For each, use (E) once and (F) for at most $M$ transforms, each injective on the original triples. Distinct assigned primes for a given cubic have distinct original triples. Thus at most
$$
 O\left(T^{4\eta}\left(R^3/S+R^{2.8}+S^{51}R^{3-1/12000+o(1)}\right)\right)
$$
primes in the block are lost. This is $O(U T^{-c_1})$ for some fixed $c_1>0$ by $T^{4\eta}=S^{0.04}$, $S<R^{10^{-7}}$ and $R\ge T^{d_0/3}$. Summing reciprocal weights over all blocks loses $o(1)$. As in §4 of the base proof we can now assign a successful representation and a divisor $D_1$ to every remaining prime, with
$$
 R^{1.079}\le D_1\le R^{1.12},\qquad
 R^{1.879}\le |W|/D_1\le R^{1.921}S^{11}.
$$
The divisor has at most $m_0$ prime factors, all in $(R^\xi,R^{0.01}]$, each dividing $W$ exactly once.

## 3. The weighted count

After the deletion of the primes above $T^{1-d_0}$ and the exceptions of §2 of this addendum, at least $\alpha/2$ reciprocal mass remains for large $T$. Select the exponent interval and the auxiliary primes and tuples of §5 of the base proof. Define $B=|3aW|$ and $C(r)=\operatorname{sgn}(3aW)(bW-A(r,s,t))$ using each assigned polynomial. Then $p\nmid B$, $Bn+C(r)\equiv0\bmod p$ and $B\le R^3S^{13}$. Thus still only boundedly many primes of the auxiliary range divide $B$, and (10) and the Fourier expansion (12) there apply to both tuple counts.

We prove (11) of that proof with the new assignments. The zero frequency and tail are unchanged. For a nonzero frequency $|z|\le T^{8h_*}$, first fix the cubic as well as the $Q$ slots and dyadic box $U,Y$. Fix the transformed data $s,t,j$ with $N(r,s,t)=jp$ for an assigned prime, $(B,Q)=1$, and choose one eligible $D_1$ for the pair $s,t$. Then
$$
 |s|,|t|,|r|\le R_*=RS^3,\qquad 0<|j|\le S^{20},
 \qquad |C(r)|\le R^3 S^{15}.
$$
The last bound follows on the whole real $r$ interval from the formulas in §1 of the base proof. In particular $|C(r)|/B\le R^{0.001}S^{15}$. With $T/(UQY)\ll1$, the smooth factor in §6 there is bounded and of variation $O_\psi(T^\sigma)$ by the same bounded-degree monotonicity argument. The real phase before multiplication by $z$ is $O(R^{0.001}S^{15}/T)$.

Apply its Cauchy–Schwarz inequality (14) with $R_*$ in place of $R$. The modular product (15) has the same splitting, since the removed primes in $D_1$ exceed $S^{1000}$ and the auxiliary primes exceed $T^{d_0h_*/3}>S^{20}$. Thus $j$ is coprime to every removed period, and $3a$ is coprime to $D_1$. All removed periods $q_i$ have $q_i T^\sigma\le R_*$. The reciprocal identity and pole calculation in §6 are unchanged, excluding $\ell\mid3aj$ just as there.

For $B'=B/D_1$ and $B_2$ defined in §6 of the base proof the new bounds are
$$
 R^{1.879}\le B'\le R^{1.921} S^{13},\qquad
 B_2\ll R^{0.001} S^{25} T^{(J_*+1)\sigma+2\nu}.
$$
Indeed primes of $3a$ cost at most $|3a|^2$ beyond the squarefull part of $W$, to account for both the multiplier and a possible single factor of $W$. The further cost from $j$ is at most $S^{20}$, with the other exclusions unchanged. The modulus $|j|B'yw$ exceeds $R_*$, so the completion and partial summation in §6 give the final differenced sum the bound
$$
 \ll_\psi T^{\sigma+o(1)} |j|\sqrt{B' B_2}\,yw
 \ll_\psi R^{0.961} S^{40} T^{(J_*+3)\sigma+6\nu+o(1)}
 \ll_\psi R_* T^{-\sigma}.
$$
The last inequality uses $40\tau_0+(J_*+4)\sigma+6\nu<0.039d_0/3$. The $o(1)$ here is uniform since $J_*$ is fixed and each complete sum uses the same bound depending only on the number of differences.

Taking successive square roots as in §6 bounds the sum at fixed $s,t,j$ by $O_\psi(R_*Y T^{-\rho_*})$. There are $O(R_*^2 S^{20})$ choices of these data per cubic, so after summing also over cubics we obtain in place of (13)
$$
 O_\psi\left(UY S^{29} T^{4\eta-\rho_*}\right).
$$
Summing over boxes, $Q$ slots and nonzero frequencies as there costs $o(T)$ because
$$
 2\kappa+10h_*+29\tau_0+4\eta<\rho_* .
$$
This proves (11) for both counts.

## 4. Conclusion

The [row argument of the fixed-field criterion](./cubic-fields.md#counting-distinct-rows) uses only the two counts (11), the tuple properties (10), the bounded number of auxiliary primes dividing $B$, and the lower bound $p>T^\delta$. Accordingly its truncation and (17) apply to these assignments. With arbitrary $G_p$, a positive proportion of the rows have $s_T(n+i)\le T^{1-c_0}$ for some $c_0>0$ depending only on $\delta,\alpha$. In addition, if a single $G$ is used, each row has boundedly many contributing primes since they divide the same nonzero integer $G(-i)$ of magnitude at most $4T^{3+\eta}$. If $p\le\sqrt T$ is required instead, the same second moment calculation applies. In either case, or under the stated second moment bound, a positive proportion have $R_T(n+i)>T^{1+\kappa}$, with singleton radicals and smooth parts. This gives the asserted extension of Theorem A. The proof of Corollary B now applies without the field restriction. $\square$

## 5. All degrees up to three on selected intervals

**Corollary (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$ and $\log s_T(n+i)/\log T\to1$ in probability for a uniform position. These are the two properties supplied by [Rough divisors, Theorem 4](./rough-divisors.md#7-selection-of-shorter-intervals) if the unrestricted bound fails. For every fixed $\delta>0$ and $H(T)=T^{o(1)}$ the prime set
$$
 \{T^\delta<p<T:\ p\mid G_p(n)\text{ for some nonzero integer polynomial }G_p
        \text{ of degree at most three and height at most } H(T)\}
$$
has reciprocal mass tending to zero.

If this fails, pass to a subsequence on which the mass is bounded below by a positive constant. The primes exceed the content of every allowed polynomial eventually. By Gauss's lemma choose at each prime an irreducible factor whose value it divides. Its height is at most $O((1+H(T))^4)$ since its leading coefficient divides the original one and its roots have absolute value at most $1+H(T)$ by the geometric series bound. Some single degree carries positive mass along a further subsequence. Degree three is excluded by the addendum.

For the other two degrees use [Quadratic congruences](./quadratic-criteria.md), writing $\alpha>0$ for a lower bound on the retained mass. Apply its §1 deletion of the exponents near one first, leaving mass at least $\alpha/2$ in $(T^\delta,T^{1-d}]$ when $\delta<1-d$. If $\delta\ge1-d$, the deletion itself contradicts the mass bound. The subpower heights are eventually below the fixed power in its (2).

For irreducible quadratics its §§1–4 prove both weighted counts (6) and the truncation $I_i\le A_i B_0^M$ on rows carrying $\gg T$ incidences. These steps use the upper cutoff $T^{1-d}$ and permit the polynomial to vary. The cutoff $\sqrt T$ first enters in bounding $\sum_i A_i^2$ after that truncation. For linear factors use its §5. Case (20) there would give $f(n,T)\gg T$ by the cited rational agreement theorem, impossible on this sequence. The other case gives those same two counts and truncation. Indeed the restrictions on the auxiliary primes apply only to the $v$ slots, the extra slot remains available, and the completion estimate uses $U\gg T^d$ for the block of assigned primes. No second moment for $A_i$ is needed.

Each incidence here has $R_T(n+i)\ge T^{1+\kappa}$ by (3) of that proof, for fixed $\kappa>0$. Thus $\sum_{i:R_T(n+i)\ge T^{1+\kappa}} A_i\gg T$, and $\log R_T(n+i)\ge A_i\delta\log T$. The argument following (17) in [the fixed-field criterion](./cubic-fields.md#counting-distinct-rows) applies with this weak inequality at the threshold. It gives a positive proportion of rows with $s_T(n+i)\le T^{1-c}$ for some $c>0$, contradicting convergence in probability. $\square$

In lattice terms, for every fixed $\alpha,\delta>0$ there is an $\eta>0$ depending only on $\alpha,\delta$ such that on every such sequence, eventually the primes $T^\delta<p<T$ for which
$$
 \Lambda_p=\{(a_0,a_1,a_2,a_3)\in\mathbb Z^4:\ \textstyle\sum_{j=0}^3 a_j n^j\equiv0\bmod p\}
$$
has a nonzero vector of maximum norm at most $T^\eta$ have reciprocal mass below $\alpha$. Otherwise for each $k$ take a sequence violating the eventual bound with $\eta=1/k$. From it select a violating interval of length $T_k>T_{k-1}$ with $f(n,T_k)/T_k<1/k$ and $\mathbb P(|\log s_{T_k}(n+i)/\log T_k-1|>1/k)<1/k$. Such intervals exist arbitrarily late, and their lengths grow since $f\ge1$. The selected intervals still satisfy both limits. Taking $H(T_k)=T_k^{1/k}$ and $H(T)=1$ elsewhere contradicts the corollary.

**Corollary for primes up to $\sqrt T$ (PROVEN, pen and paper).** Fix $0<\delta<1/2$ and $\alpha>0$. There exist $\eta,c>0$ depending only on these data with the following property for all sufficiently large integers $T$ and all integers $n\ge0$. Suppose a set of primes $T^\delta<p\le\sqrt T$ of reciprocal mass at least $\alpha$ admits, for each $p$, a nonzero integer polynomial $G_p$ of degree at most three and height at most $T^\eta$ with $p\mid G_p(n)$. Then at least $cT$ distinct values of $R_T(n+i)$ for $1\le i\le T$ are at least $cT$, and $f(n,T)\ge cT$.

Take $\eta$ less than $\delta$ and less than one fifth of the two height exponents supplied at $\delta,\alpha/2$ by the addendum theorem and by [Quadratic congruences, Corollary 2](./quadratic-criteria.md). By the factor argument above, the assigned irreducible factors have height $O((1+T^\eta)^4)$, eventually within both bounds. If the degree-three factors carry reciprocal mass at least $\alpha/2$, apply the addendum theorem. Otherwise the factors of degrees one and two together carry at least $\alpha/2$, so apply that quadratic corollary. Each case gives the stated distinct radicals, which are determined by the smooth parts. $\square$

The unrestricted question remains open.

## Completion matrix

| Obligation | Claim | Label | Status | Evidence |
|---|---|---|---|---|
| A1 | Character descriptions of roots | PROVEN (pen and paper) | ✅ done | §1 through (B) |
| A2 | Logarithmic derivatives and uniform root mass | PROVEN (pen and paper) | ✅ done | §1, (C) and (A) |
| A3 | Uniform lattice selection and truncated representations | PROVEN (pen and paper) | ✅ done | §2 |
| A4 | Growing parameters in the weighted count | PROVEN (pen and paper) | ✅ done | §3 |
| A5 | Fixed cubic inputs | PROVEN (pen and paper) | ✅ done | [Base proof](./cubic-criterion.md) and [audit](reviews/skeptic-cubic-criterion-2026-12-26.md) |
| A6 | Row argument under the weighted count | PROVEN (pen and paper) | ✅ done | [Fixed-field criterion](./cubic-fields.md) and [audit](reviews/skeptic-cubic-fields-2026-12-26.md) |
| A7 | Addendum theorem, selected intervals and the cutoff corollary | PROVEN (pen and paper) | ✅ done | §§4–5 |
| A5L | Lean counterpart of the twisted sum input | | ⬜ open | {{NEEDS_RESEARCH}} |
| A8 | Uniform bound for arbitrary $n,T$ | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

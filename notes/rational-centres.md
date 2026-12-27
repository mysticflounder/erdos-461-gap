# Several rational centres above the square root for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted question remains **CONJECTURED**. We allow different rational centres in different dyadic blocks of primes. Within a block the centre may also vary with the residue of the prime modulo a common integer. We first prove an estimate for arbitrary assignments from a short list, with a larger bound on the height.

Let $n\ge0$ and $T\ge2$ be integers. For $1\le i\le T$ write
$$
 X_i=s_T(n+i),\qquad R_i=\prod_{\substack{p<T\\p\mid n+i}}p .
$$
Fix $0<\delta<1/6$, put $\sigma=\delta/100$ and take a set $\mathcal P$ of primes in the dyadic blocks
$$
 [P,2P),\qquad T^{1/2+\delta}\le P\le T^{1-\delta},
 \qquad P\text{ a power of two}.
$$
All results are for sufficiently large $T$, so $2P<T$. Each $p\in\mathcal P$ in the block is assigned a reduced fraction $a/b$, with $b\ge1$, such that
$$
 p\mid bn-a,\qquad H=H(a,b)=\max(|a|,bT).
$$
In particular $p\nmid b$. The centre describes $n\bmod p$.

**Theorem 1 (PROVEN, pen and paper).** Fix $\alpha>0$ and a positive integer $L$. Suppose that for some integer $1\le J\le T^\sigma$ the assignments use at most $L$ different fractions in each block and each residue class modulo $J$. Suppose also that
$$
 H\le P T^{1/2-\delta},\qquad \sum_{p\in\mathcal P}1/p\ge\alpha .
 \tag{1}
$$
Then at least $cT$ distinct values of $R_i$ are at least $cT$, where $c>0$ and the threshold for $T$ depend only on $\alpha,\delta,L$. In particular $f(n,T)\ge cT$. Indeed, the squarefree kernel of $X_i$ gives $R_i$.

For $J=1$ there may be a bounded number of centres per block, with no relation between blocks. For growing $J$ the number of centres per block can grow as a power of $T$. In each case $b$ can be as large as $P T^{-1/2-\delta}$. The [varying-intercept theorem](varying-intercepts.md) uses a bounded number of real lines per block. The congruence $b r_p\equiv-a\bmod p$ for a representative of $-n\bmod p$ allows $r_p=(-a+j_p p)/b$ with a different integer $j_p$ at each prime. Our result places no restriction on these slopes. The [single-centre theorem](large-denominators.md) allows greater heights for one fraction of positive reciprocal mass.

For a fraction $a/b$ write $M=\max(|a|,|a+bT|)$ and let $\zeta\in\{-1,1\}$ send $(a,a+bT)$ to $(M-bT,M)$ by multiplication. A position is retained for this fraction if
$$
 \left|\zeta(a+bi)-(M-bT/4)\right|<bT/16 .
 \tag{2}
$$
This is an interval of length $T/8$ inside $(0,T)$. On it $|a+bi|\asymp H$ since $M\ge\max(|a|,bT/2)$. Retention for $p$ always uses its assigned fraction.

**Theorem 2 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$. Allow at most $T^\sigma$ fractions per block, with no rule for their assignment, and assume
$$
 H\le P^2 T^{-\delta}. \tag{3}
$$
There exists $c_\delta>0$ such that, apart from primes of total reciprocal mass $o(1)$, each $p\in\mathcal P$ satisfies
$$
 \#\{i:\ 1\le i\le T,\ p\mid n+i,\ i\text{ retained for }p,\
                   R_i>T^{1+\sigma}\}\ge c_\delta T/p .
 \tag{4}
$$
Consequently if also $\log X_i/\log T\to1$ in probability at a uniform position, then $\sum_{p\in\mathcal P}1/p=o(1)$.

The last conclusion applies on [selected quotient intervals](rough-divisors.md#7-selection-of-shorter-intervals) whenever their assignments satisfy (3). We prove Theorem 2 by counting extra prime factors on the multiples of the assigned primes. The key estimate averages characters over products of extra primes. For Theorem 1 a sieve bounds pairs of different assigned primes using the same position. Together these estimates force linearly many distinct positions.

## 1. Additional prime factors

For the proof of (4) it suffices to assume that for each fixed $c>0$ there are $o(T)$ distinct values of $R_i$ at least $cT$. This follows from $f(n,T)/T\to0$ and will also be useful in proving Theorem 1.

Fix a block and put
$$
 x=\frac{\log P}{\log T},\qquad h=\lceil 3/\sigma\rceil,\qquad
 z_0=\frac{1-x+2\sigma}{h},\quad z_1=\frac{1-x+3\sigma}{h}.
$$
For each fraction $a/b$ satisfying (3) define
$$
 \mathcal Q=\{T^{z_0}<q\le T^{z_1}:q\text{ prime},\ q\nmid b(bn-a)\}.
$$
Uniformly in these choices $\sum_{q\in\mathcal Q}1/q\asymp_\delta 1$. Indeed the full interval has reciprocal mass $\log(z_1/z_0)+o(1)$ by [the prime sum (4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). Here $z_0\ge\delta/h$ and $z_1<\sigma$. Primes dividing $b\le T$ cost $o(1)$.

To see that primes dividing $bn-a$ also cost $o(1)$ uniformly, write $z_q=\log q/\log T$ and $k=\lceil (1-2\delta)/z_q\rceil$. There are boundedly many possible $k$, and by (3) we have $b\le T^{1-3\delta}$, $|a|\le T^2$. Hence
$$
 \max(1/2,\log b/\log T)+\delta\le k z_q\le 1-\delta .
$$
If this excluded mass failed to tend to zero, a single $k$ on a subsequence would give $cT$ distinct radicals at least $cT$ for some fixed $c>0$, by [Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*, Theorem 2](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L81-L93). This contradicts the assumption at the start of this section and also covers $bn-a=0$.

For $j=h,h+1$ let $\mathcal D_j$ consist of products of $j$ distinct primes of $\mathcal Q$. Then
$$
 \sum_{d\in\mathcal D_j}\frac1d\asymp_\delta 1,\qquad
 T^{1-x+2\sigma}\le d\le D:=T^{1-x+4\sigma}.
 \tag{5}
$$
Expanding the $j$th power of the prime sum, repeated primes cost $O_\delta(T^{-z_0})$, and the size bounds follow from $h z_0=1-x+2\sigma$ and $z_1<\sigma$.

Use the smooth function $w$ of [the single-centre proof, §2](large-denominators.md#2-prime-products-and-the-weight), with $0\le w\le1$, support compactly inside $(-1/16,1/16)$ and integral $c_w>0$. For this fraction put
$$
 F(y)=w\!\left(\frac{y-M+bT/4}{bT}\right),\qquad
 Q_i=\#\{q\in\mathcal Q:q\mid n+i\}.
$$
For any subset $\mathcal A$ of the primes assigned to this fraction in the block we will show
$$
 \begin{aligned}
 B_j&:=\sum_{p\in\mathcal A}\,
 \sum_{\substack{1\le i\le T\\p\mid n+i}} F(\zeta(a+bi))\binom{Q_i}{j} \\
 &= c_w T\sum_{p\in\mathcal A}\frac1p\sum_{d\in\mathcal D_j}\frac1d
       +O_\delta(T^{1-3\sigma}) .
 \end{aligned}\tag{6}
$$
Constants may depend on the fixed choice of $w$. The uniformity over subsets will let us apply (6) to the primes failing (4).

## 2. Two character estimates

Characters vanish off the units and $\varphi$ is Euler's totient. A star on a character sum means primitive characters only. For a subset $\mathcal A_0\subseteq\mathcal A$ lying in a real interval of length $U$, and $E\ge2$, we use
$$
 \sum_{\substack{E\le e<2E\\(e,b)=1}}
 \frac1{\varphi(e)\varphi(b)}
 \sum_{\psi\bmod e}^{*}\sum_{\chi\bmod b}
 \left|\sum_{p\in\mathcal A_0}\chi(p)\psi(p)\right|^2
 \ll \left(E+\frac{U}{bE}\right)|\mathcal A_0| .
 \tag{7}
$$
Orthogonality in $\chi$ splits the square into squares on classes $p=r+bk$, with $k$ in an interval of length $U/b$. Write $\mathrm e(y)=\exp(2\pi i y)$. For primitive $\psi$ the Gauss sum formula expresses $\psi(p)$ as $\sum_{v\bmod e}\overline{\psi(v)}\mathrm e(vp/e)$ divided by a number of absolute value $\sqrt e$. This follows from the Fourier transform calculation in [the single-centre proof, §1](large-denominators.md#1-character-estimates). After this substitution enlarge the character sum to all characters in the numerator square, then apply orthogonality in $v$. For fixed $r$ the contribution is bounded by
$$
 \frac1E\sum_{\substack{E\le e<2E\\(e,b)=1}}
 \ \sum_{\substack{v\bmod e\\(v,e)=1}}
   \left|\sum_{k:\ r+bk\in\mathcal A_0}\mathrm e(vbk/e)\right|^2.
$$
The frequencies $vb/e\bmod1$ are distinct reduced fractions with mutual circle distance at least $1/(4E^2)$. To bound this sum translate the $k$ interval to begin at zero, preserving absolute values. For the resulting polynomial $S(t)$, on disjoint arcs of length $1/(4E^2)$ centred at the frequencies, bound each centre value of $|S|^2$ by its arc average plus the integral of $2|S S'|$ over that arc. Parseval and Cauchy–Schwarz give a total at most $(4E^2+4\pi U/b)\int_0^1 |S|^2$. Summing over $r$ proves (7).

We also need an interval bound for a nonprincipal character $\rho$ modulo $m_0\le T^2$. For $l\le T$ and any interval $I$,
$$
 \left|\sum_{m\in I,\ (m,l)=1}\rho(m)\right|
 \le T^{o(1)}\sqrt{m_0}. \tag{8}
$$
For a primitive character of conductor $c>1$ use the same Gauss sum formula. The geometric sums over $m$ at $1\le v<c$ have absolute value $O(c/\min(v,c-v))$, giving $O(\sqrt c\log(2c))$ after division by $\sqrt c$. For the primitive character inducing $\rho$, insert $(m,lm_0)=1$ by inclusion-exclusion. On the multiples of each divisor the character factors, so the loss is at most the divisor count $\tau(lm_0)=T^{o(1)}$ by [the elementary divisor bound](varying-intercepts.md#1-sieve-estimates).

## 3. Proof of the moment estimate

Expand the binomial in (6) over $d\in\mathcal D_j$. For fixed $p,d$, write $\zeta(a+bi)=pm$. The contribution equals the sum of $F(pm)$ over positive integers $m$ with
$$
 pm\equiv\zeta a\bmod b,\qquad pm\equiv \zeta(a-bn)\bmod d .
 \tag{9}
$$
Since $a+bi\equiv b(n+i)\bmod p$ and $p\nmid b$, divisibility by $p$ holds on both sides together. The second congruence says $d\mid n+i$ since $(b,d)=1$. The support enforces (2) and $1\le i\le T$. Both prescribed classes are units, and $(p,bd)=1$.

Expand the second congruence by characters modulo $d$. Since $d$ is squarefree, each such character is a primitive character $\psi$ modulo $e\mid d$ times the principal character modulo $l=d/e$. This follows by taking $e$ to be the product of the primes on which the character is nonprincipal. For $e=1$ this is the principal character. Its contribution for fixed $p,d$ is
$$
 \frac1{\varphi(d)}
 \sum_{\substack{m\ge1,\ (m,d)=1\\pm\equiv\zeta a\bmod b}} F(pm)
 = \frac{c_w T}{pd}+O\left(\frac{\tau(d)}{\varphi(d)}\right).
$$
To see this, impose divisibility by each divisor of $d$ in inclusion-exclusion. For a divisor $v$ the step in $m$ is $bv$ and the error from replacing the sum by $\int F/(pbv)$ is at most the total variation of $F$, bounded uniformly.

For $1<e\le T^{\delta/3}$ keep the first congruence in (9). For each primitive $\psi$ insert $(m,l)=1$ by inclusion-exclusion. On multiples of $v\mid l$ the step $bv$ is coprime to $e$, so the sum of $\psi(m)$ over a period vanishes. Partial summation costs $O(e\tau(l))$ for each character. Thus after summing over $\psi$ and dividing by $\varphi(d)$ the bound is $O(e^2\tau(l)/\varphi(d))$. Relative to $T/(pd)$ all these errors together are at most $T^{o(1)}T^{2\delta/3}P/T\ll T^{-\delta/3+o(1)}$, since $d/\varphi(d)\le\tau(d)$. Their sum is acceptable by (5) and $\sum_{p\in\mathcal A}1/p\ll1$.

For $e>T^{\delta/3}$ use dyadic ranges $E\le e<2E$ and expand the first congruence too. Apart from factors of absolute value one, the sum for $d=el$ averages
$$
 \sum_{p\in\mathcal A}\chi(p)\psi(p)G(p),\qquad
 G(y)=\sum_{m\ge1,\ (m,l)=1}\chi(m)\psi(m) F(ym)
$$
over $\chi\bmod b$ and primitive $\psi\bmod e$ with denominator $\varphi(b)\varphi(d)$. Put $\Lambda=H/(bT)\ge1$. For $P\le y\le2P$,
$$
 |G(y)|\le T^{o(1)}\sqrt{bE},\qquad
 |G'(y)|\le T^{o(1)}\sqrt{bE}\,\Lambda/P .
 \tag{10}
$$
Indeed the product character is nonprincipal modulo $be$, so use (8) and partial summation. As functions of $m$, the weights $F(ym)$ and $mF'(ym)$ have total variations $O(1)$ and $O(\Lambda/P)$ respectively. For the latter integrate $|F'(ym)|+ym|F''(ym)|$ over $m$, using $ym\asymp H$ on the support and the derivative bounds $O((bT)^{-1})$ and $O((bT)^{-2})$.

Split $[P,2P)$ into $\lceil\Lambda\rceil$ intervals of length at most $U=P/\Lambda$. Fix one such interval $I$ and put $A_I=|\mathcal A\cap I|$. With $l$ fixed, sum over $e$ in the range with $el\in\mathcal D_j$. For every prefix of $I$, the sum of absolute values of the character sums on that prefix, over $e,\psi,\chi$ with weights $1/(\varphi(e)\varphi(b))$, is
$$
 \ll \sqrt{E\left(E+\frac{U}{bE}\right) A_I}.
$$
This is Cauchy–Schwarz and (7), since the total weight is at most $2E$. Partial summation in $p$ using (10) multiplies this bound by at most $T^{o(1)}\sqrt{bE}$, as $U\Lambda/P=1$. Here the bound on prefixes is applied after summing absolute values at each point of integration.

There are at most $D/E$ choices of $l$, and $1/\varphi(d)\le1/\varphi(e)$. Sum over $l$ and use $\sum_I\sqrt{A_I}\le\sqrt{2\Lambda|\mathcal A|}$. The total bound in this range of $e$ is
$$
 \begin{aligned}
 &T^{o(1)}\frac DE\sqrt{bE}
 \sqrt{E\left(E+\frac{P}{\Lambda bE}\right)2\Lambda|\mathcal A|}\\
 &\qquad\ll T^{o(1)}D\sqrt{(b\Lambda E+P/E)|\mathcal A|}.
 \end{aligned}
$$
By (3) and (5),
$$
 DP=T^{1+4\sigma},\qquad
 \frac{b\Lambda E}{P}\le\frac{HD}{TP}\le T^{-\delta+4\sigma},
 \qquad \frac1E\le 2T^{-\delta/3}.
$$
Since $|\mathcal A|\le 2P$, even summing $O(\log T)$ ranges costs at most $T^{1+4\sigma-\delta/6+o(1)}$. This proves (6).

## 4. From moments to positions

Take any subset $\mathcal B\subseteq\mathcal P$. Sum (6) over blocks and fractions with $\mathcal A$ given by the corresponding part of $\mathcal B$. We may allow $L T^\sigma$ fractions per block for any fixed $L$, since the total error is $O_{\delta,L}(T^{1-2\sigma}\log T)=o(T)$. Write $S_j$ for the resulting sum of $B_j$, and $W=\sum_{p\in\mathcal B}1/p$. By (5), for some $c_1,c_2>0$ depending only on $\delta$,
$$
 S_h\ge c_1 T W-o(T),\qquad S_{h+1}\le c_2 T W+o(T).
$$
Choose a fixed integer $K>h$ with $(h+1)c_2/(K-h)\le c_1/2$. The identity
$(j-h)\binom jh=(h+1)\binom j{h+1}$ shows that the contribution to $S_h$ from $Q_i>K$ is at most $(h+1)S_{h+1}/(K-h)$. For $h\le Q_i\le K$ each term is at most $\binom Kh$. Each positive term here gives a retained position where $R_i$ is divisible by $p d$ for some $d\in\mathcal D_h$, so $R_i\ge T^{1+2\sigma}$ by (5). Thus the sum of the counts in (4) over $p\in\mathcal B$ is at least $2c_\delta T W-o(T)$ with $c_\delta=c_1/(4\binom Kh)$. Applying this to the primes failing (4) proves the exceptional mass bound.

For the final assertion of Theorem 2 use the [deficit estimate in the proof of the selected progressions theorem](selected-progressions.md#counting-on-one-progression-of-multiples). With $S=\log R_i/\log T$ at a uniform position, its elementary estimates give
$$
 \mathbb E S\le1+O(1/\log T),\qquad
 \mathbb E(1-S)_+\le\mathbb E(1-\log X_i/\log T)_++O(1/\log T).
$$
Under the convergence assumption the right side tends to zero by boundedness. Consequently $\mathbb E(S-1)_+=o(1)$ and $\mathbb E[S\mathbf1_{\{S>1+\sigma\}}]=o(1)$. Each prime in (4) contributes at least $1/2$ to $S$ on the indicated positions, so (4) gives $\sum_{p\in\mathcal P}1/p=o(1)$.

## 5. Bounding pairs at a retained position

Under the hypotheses on the assignments in Theorem 1 let
$$
 A(i)=\#\{p\in\mathcal P:p\mid n+i,\ i\text{ retained for }p\}.
$$
We claim
$$
 \sum_{i=1}^T A(i)^2\ll_{\delta,L}T. \tag{11}
$$
There is no assumption on $f$ here. The diagonal is $O(T)$ by $\sum_{p\in\mathcal P}(T/p+1)\ll T$ from the prime reciprocal estimate. For the other terms we adapt [the sieve for two rational slopes](varying-intercepts.md#4-both-denominators-small). We include the counts for classes modulo $J$, since a bound independent of $J$ requires two savings.

Fix blocks $P,Q$, units $r,s\bmod J$, and fractions $a/b,c/d$ assigned in these classes. All indicated primes are units since $J<P,Q$. Write $H_1=H(a,b)$, $H_2=H(c,d)$ and
$$
 U=H_1/P,\qquad V=H_2/Q,\qquad
 T^\delta\le U/b,\ V/d,\qquad U,V\le T^{1/2-\delta}.
$$
For a pair of distinct primes $p,q$ at a common retained position,
$$
 a+bi=mp,\qquad c+di=lq,\qquad |m|\asymp U,\quad |l|\asymp V.
$$
Here $m,l$ are nonzero integers of either sign and $(m,b)=(l,d)=1$. Put $W=da-bc$. If $W=0$ the reduced fractions coincide, and $pq$ divides $a+bi$, impossible since $0<|a+bi|\le2H_1<PQ$ for large $T$.

Suppose $W\ne0$. Put $t=(b,d)$, $g=(m,l)>0$, $u=m/g$, $v=l/g$. Then $(g,bd)=1$, $(u,v)=1$ and
$$
 (d/t)u p-(b/t)v q=Z,\qquad Z=W/(tg)\in\mathbb Z\setminus\{0\}.
 \tag{12}
$$
Indeed $tg$ divides both coefficients of $dmp-blq=W$. The two coefficients in (12) are coprime by $(u,b)=(v,d)=1$. At primes $\ell\nmid bd$ dividing $Z$, both $u,v$ are units. For example if $\ell\mid u$ then $\ell\mid q$, impossible since $0<|u|\ll T^{1/2-\delta}<q$. The other case uses $p$.

For fixed $m,l$ integer solutions of (12) advance by $((b/t)v,(d/t)u)$ in $(p,q)$. The condition $mp\equiv a\bmod b$ restricts the parameter to one class modulo $t$, if soluble, since $(mv,t)=1$. The steps become $bv,du$. Put $J_*=(J,b,d)$. We have $(J,bv,du)=J_*$. Indeed at a prime dividing $d$, the factor $v$ is a unit, and at a prime dividing $b$, the factor $u$ is a unit. At any other prime use $(u,v)=1$. Hence prescribing $p\equiv r$ and $q\equiv s\bmod J$ restricts the parameter to at most one class modulo $J/J_*$. The steps become $(J/J_*)bv,(J/J_*)du$. Each pair determines $i$.

The interval $1\le i\le T$ confines $p$ to an interval of length at most $bT/|m|$. Dividing by the absolute step $(J/J_*)b|v|$ puts the final parameter in an interval of length at most
$$
 X=C_0\frac{TgJ_*}{JUV}
$$
with an absolute constant $C_0$. For large $T$, $X\ge T^\delta$ by the upper bounds for $U,V,J$, and $X\ll T$ since $J_*\le J$, $g\ll V$ and $U\ge1$.

Use the [two sieve estimates from the varying-intercept theorem](varying-intercepts.md#1-sieve-estimates), writing
$$
 \omega_B(y)=\prod_{\substack{\ell\mid y,\ \ell\nmid B\\\ell\text{ odd prime}}}
     \frac{\ell-1}{\ell-2},\qquad \omega(y)=\omega_1(y)
$$
for nonzero integers $y$. The upper sieve there applies since $p,q>X^{c_0}$ for its constant $c_0<1/100$. Put $B=Jbd$. For the sieve take only odd primes $\ell\le X^{c_0}$. When $\ell\nmid B$ at least one class of the parameter is forbidden by primality, since $(u,v)=1$. Unless $\ell\mid uvZ$, both linear forms have a root and their roots are distinct by (12). At primes outside $J$ dividing exactly one of $b,d$ the other step is a unit by $(u,b)=(v,d)=1$. At primes dividing both, or dividing $J$, allow all classes. Relative to forbidding two classes, losing one costs $(\ell-1)/(\ell-2)$ and losing two costs at most its square. The sieve and the prime reciprocal sum therefore bound the count for fixed $m,l$ by
$$
 \ll_\delta \frac{TgJ_*}{JUV(\log T)^2}
 \omega_J(b)\omega_J(d)\omega(J)^2
 \omega_B(Z)\omega_B(u)\omega_B(v).
 \tag{13}
$$

### The second saving from the residue classes

For $g>T^{\delta/4}$ there are $O(UV/g^2)$ possible pairs $m,l$, since both are nonzero multiples of $g$. In (13) all weights are $T^{o(1)}$ by the same sieve estimates. Since $g\mid |W|/t$ and $|W|\le T^{10}$, the divisor bound gives a total
$$
 \ll T^{1-\delta/4+o(1)}.
$$
Even after summing over $\varphi(J)^2 L^2$ choices of classes and fractions this is $o(T/(\log T)^2)$ per pair of blocks.

For $g\le T^{\delta/4}$ we have the extra relation
$$
 (d/t)u r-(b/t)v s\equiv Z\bmod J .
$$
Let $J_0$ be the largest divisor of $J$ coprime to $bd$, put $F_0=(J_0,Z)$, and let $b_0,d_0$ be the largest divisors of $b,d$ coprime to $J$. We bound the number of pairs of classes $u\bmod Jb$, $v\bmod Jd$ by
$$
 \frac{Jbd}{J_*}\,
 \frac{\varphi(F_0)}{F_0}\,
 \frac{\varphi(b_0)\varphi(d_0)}{b_0d_0}.
 \tag{14}
$$
Outside $J$ use $(u,b)=(v,d)=1$. Modulo $J_0$ the displayed congruence determines $v$ given $u$, and $u$ is coprime to $F_0$ by the unit condition after (12). This gives at most $J_0\varphi(F_0)/F_0$ pairs there.

At a prime $\ell$ dividing both $J$ and $bd$ write $A,B_1,B_2$ for its exponents in $J,b,d$ respectively. Suppose $B_1\le B_2$. Since $gup\equiv a\bmod b$ and $p\equiv r\bmod J$, the class of $u$ modulo $\ell^{\min(A,B_1)}$ is fixed when the exponent is positive, as $g,r$ are units there. Given $u\bmod\ell^A$, the displayed congruence determines $v\bmod\ell^A$ because $(b/t)s$ is a unit. Thus there are at most $\ell^{A-\min(A,B_1)}$ pairs modulo $\ell^A$. For $B_2<B_1$ use $gvq\equiv c\bmod d$ and exchange the roles. Lifting to the required moduli costs at most $\ell^{B_1+B_2}$. Multiplying the local bounds gives (14).

For each such pair of classes apply [the weighted sieve (2)](varying-intercepts.md#1-sieve-estimates) separately to $u$ and $v$, using $B=Jbd$ as the excluded modulus and $|Z|$ as the integer whose prime divisors outside $B$ must be avoided. The intervals have lengths $O(U/g), O(V/g)$ and can be enlarged to constant multiples of these sizes. Dividing by $Jb,Jd$ respectively leaves lengths $\gg T^{\delta-\delta/4-\sigma}$, sufficient for that estimate. All integers involved have absolute value at most $T^{10}$. Summing over the classes gives
$$
 \sum_{u,v}\omega_B(u)\omega_B(v)
 \ll \frac{Jbd}{J_*}\frac{\varphi(F_0)}{F_0}
       \frac{\varphi(b_0)\varphi(d_0)}{b_0d_0}
       \frac{UV}{g^2 J^2 b d\,\omega_B(Z)^2}.
$$
This sum is over admissible $u,v$ at the fixed $g$. We have $\omega(y)\varphi(y)/y\ll1$ for positive integers $y$, by the convergent product of the factors $1+O(\ell^{-2})$ at odd primes. We have $\omega_J(b)=\omega(b_0)$ and likewise for $d$. Also $\omega_{bd}(Z)=\omega_B(Z)\omega(F_0)$. Substitution in (13) and summation over $g$ give at most
$$
 \ll_\delta \frac{T\omega(J)^2}{J^2(\log T)^2}
   \sum_{\substack{g\mid |W|/t\\(g,bd)=1}}\frac1{g\,\omega_{bd}(W/(tg))}
 \ll_\delta \frac{T}{\varphi(J)^2(\log T)^2}.
$$
Indeed the divisor sum is at most two, as in [the calculation after (13)](varying-intercepts.md#summing-over-gml). At odd primes $\ell\nmid bd$ of multiplicity $j\ge1$ in $|W|/t$ its local factor is $(\ell-2)/(\ell-1)\sum_{k=0}^{j-1}\ell^{-k}+\ell^{-j}\le1$, and at two it is at most two.

There are at most $L^2\varphi(J)^2$ choices per pair of blocks and $O((\log T)^2)$ block pairs. This proves (11).

## 6. Proof of Theorem 1

Suppose the conclusion fails. For fixed $\delta,\alpha,L$ choose counterexamples with $T\to\infty$ and proposed constants $c\to0$. Then for each fixed $c'>0$ there are $o(T)$ distinct radicals at least $c'T$. The hypothesis used at the start of §1 holds. The height in (1) implies (3), and the number of fractions per block is at most $L T^\sigma$. Thus §§1–4 give (4) outside primes of reciprocal mass $o(1)$.

On $E=\{i:R_i>T^{1+\sigma}\}$ the radicals are distinct since each repeated radical divides a nonzero difference smaller than $T$. Hence $|E|=o(T)$. But (4), (1), Cauchy–Schwarz and (11) give
$$
 c_\delta T(\alpha-o(1))\le\sum_{i\in E} A(i)
   \le |E|^{1/2}\left(\sum_i A(i)^2\right)^{1/2}=o(T),
$$
a contradiction.

**Corollary 3 (PROVEN, pen and paper).** In Theorem 1, each block may instead use a list of triples $(r_j,M_j,a_j/b_j)$ with
$$
 (r_j,M_j)=1,\qquad 1\le M_j\le T^{\sigma/2},\qquad
 \sum_j\frac1{\varphi(M_j)}\le L.
$$
Assign each prime to one triple for which $p\equiv r_j\bmod M_j$ and the fraction agrees. Retain (1).

**Proof.** Each block has at most $L T^{\sigma/2}$ triples, sufficient for §§1–4. For each pair of triples use $J=\operatorname{lcm}(M_j,M_k)\le T^\sigma$ in §5. Each class lifts to $\varphi(J)/\varphi(M_j)$ or $\varphi(J)/\varphi(M_k)$ unit classes by surjectivity of reduction on units. The small $g$ estimate thus costs $O_\delta(T/(\varphi(M_j)\varphi(M_k)(\log T)^2))$ for this pair. The large $g$ estimate remains negligible, since even $\varphi(J)^2\le T^{2\sigma}$ times $T^{1-\delta/4+o(1)}$ satisfies the same bound. Summing over the lists gives (11) and the preceding contradiction applies.

## 7. Completion matrix

[Independent two-pass review](reviews/skeptic-rational-centres-2026-12-26.md)

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Prime reciprocal estimates | PROVEN (paper) | ✅ done | [Gap dispersion, Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| Excluding agreement on the auxiliary primes | PROVEN (paper) | ✅ done | [Lopez, Theorem 2](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L81-L93) |
| Primitive character transform | PROVEN (paper) | ✅ done | [Single-centre proof, §1](large-denominators.md#1-character-estimates) |
| Divisor bound and sieve estimates | PROVEN (paper) | ✅ done | [Varying intercepts, §1](varying-intercepts.md#1-sieve-estimates) |
| Auxiliary products and the two character estimates | PROVEN (paper) | ✅ done | §§1–2, (5), (7), (8) |
| Principal and small conductor terms | PROVEN (paper) | ✅ done | §3, (9) |
| Large conductor terms and moment estimates | PROVEN (paper) | ✅ done | §3, (10), (6) |
| Incidence estimate (4) | PROVEN (paper) | ✅ done | §4 |
| Deficit estimate | PROVEN (paper) | ✅ done | [Selected progressions, proof of Theorem 1](selected-progressions.md#counting-on-one-progression-of-multiples) |
| Theorem 2 | PROVEN (paper) | ✅ done | §§1–4 |
| Pair sieve, residue classes and second moment (11) | PROVEN (paper) | ✅ done | §5 |
| Theorem 1 and Corollary 3 | PROVEN (paper) | ✅ done | §6 |
| Local Lean proof of Theorems 1 and 2 and Corollary 3, including the use of Lopez's agreement criterion | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Uniform linear bound for arbitrary starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## 8. Remaining questions

Theorem 2 allows arbitrary choices among the centres in each block. In Theorem 1 the proof of (11) uses the distribution into classes modulo $J$ twice. It remains open here whether merely bounding the number of centres by $T^\sigma$ suffices for the conclusion of Theorem 1. The original problem also includes assignments without any small list of rational centres.

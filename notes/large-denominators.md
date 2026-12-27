# Larger denominators in the rational agreement criterion for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted question remains **CONJECTURED**. This note treats agreement with one rational number on a set of primes of positive reciprocal mass.

Write $n\ge0$ and $T\ge2$ for integers. For coprime integers $a,b$ with $b\ge1$, put
$$
 H=\max(|a|,bT),\qquad x_p=\frac{\log p}{\log T},\qquad
 R_i=\prod_{\substack{p<T\\p\mid n+i}}p\quad (1\le i\le T),
$$
where $p$ runs over primes. We say $p$ agrees if $p\mid bn-a$. In particular $p\nmid b$. All logarithms are natural.

**Theorem 1 (PROVEN, pen and paper).** Fix $0<\delta<1$, $\alpha>0$ and $0<\epsilon<3/4$. Suppose
$$
 H\le T^{7/4-\epsilon},\qquad
 \sum_{\substack{T^\delta<p<T\\p\mid bn-a}}\frac1p\ge\alpha .
 \tag{1}
$$
Then at least $cT$ distinct values of $R_i$ are at least $cT$, for some $c>0$ and all sufficiently large $T$ depending only on $\delta,\alpha,\epsilon$. In particular $f(n,T)\ge cT$ since the squarefree kernel of the smooth component gives $R_i$.

For larger denominators we give a separate criterion on the exponents of the agreeing primes.

**Theorem 2 (PROVEN, pen and paper).** Fix an integer $r\ge2$ and constants $\alpha,\eta>0$. Suppose there is a set $\mathcal P$ of agreeing primes $p<T$ with $\sum_{p\in\mathcal P}1/p\ge\alpha$ satisfying
$$
 p^{r-1}\le b,\qquad p^r\ge T^{1+\eta}
 \qquad(p\in\mathcal P).
 \tag{2}
$$
We require at least one of the following two bounds.
$$
 H\le T^{7/4-\eta}, \tag{3}
$$
or
$$
 H\max_{p\in\mathcal P}p^r\le T^{3-\eta}. \tag{4}
$$
Then at least $cT$ positions have $R_i>T$, for some $c>0$ and all sufficiently large $T$ depending only on $r,\alpha,\eta$. Their radicals are distinct, since a repeated radical divides the difference between two positions.

### Comparison and proof idea

[Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*, Theorems 1 and 2](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L62-L93) covers $b\le\sqrt T$ in arbitrary fixed exponent ranges, with $|a|\le T^K$ for fixed $K\ge2$. His Theorem 2 allows larger denominators when a fixed integer $k\ge1$ and a fixed $\xi>0$ give
$$
 \max\!\left(\frac12,\frac{\log b}{\log T}\right)+\xi
 \le kx_p\le 1-\xi
 \tag{5}
$$
on agreeing primes of positive reciprocal mass. Section 4 uses this second result. For $b>\sqrt T$ the new case in (1) concerns bands where a product of agreeing primes passes $T$ before a shorter product clears $b$.

For instance, take $b=\lfloor T^{4/5}\rfloor$, any reduced $a/b$ with $|a|\le bT$, and exponents in $[0.52,0.55]$. On this band (2) and (4) hold for $r=2$ and $\eta=0.03$ for large $T$. No integer $k$ satisfies (5) there. The [common-intercept](large-prime-lines.md) and [varying-intercept](varying-intercepts.md) criteria assume bounded errors from lines for representatives of $-n\bmod p$. Here $b r_p\equiv-a\bmod p$ allows $r_p=(-a+j_p p)/b$ with the integer $j_p$ depending on $p$. We impose no line approximation. The [affine band criterion](affine-band.md) allows many centers, with smaller denominators, between $\sqrt T$ and $T^\beta$ for $\beta<17/33$.

The proof counts products $u v$ of $r$ agreeing primes, split into one prime $u$ and a product of $r-1$ primes $v$. Each factor is at most $b$. We count multiples $u v m$ in the progression $a+bi$, up to sign, by characters modulo $b$. The two short factors permit separate mean squares with no loss from coincident residues. Mellin inversion leaves the third factor $m$ unrestricted, so its character sum becomes a Dirichlet $L$-function. On the critical line the Weyl bound gives an error of order $H^{2/3}T^{-1/6}$ up to arbitrarily small powers of $T$. A line close to real part zero gives the alternative in (4).

## 1. Character estimates

We give the ingredients for Theorem 2. A Dirichlet character modulo $b$ is extended by zero off the units. Write $\chi_0$ for the principal character, $\varphi$ for Euler's totient, $s=\sigma+it$ for a complex variable, and $\tau(b)$ for the divisor count. For $b\ge2$, $\chi\ne\chi_0$ and $Q=b(1+|t|)$ we use, for $0<\nu<1/4$,
$$
 |L(1/2+it,\chi)|\ll_\nu Q^{1/6+\nu},\qquad
 |L(\nu+it,\chi)|\ll_\nu Q^{1/2+\nu}.
 \tag{6}
$$

For primitive characters the first bound is [Petrow and Young, *The fourth moment of Dirichlet $L$-functions along a coset and the Weyl bound*](https://doi.org/10.1215/00127094-2022-0069), [preprint Theorem 1.1, (1.1)](https://arxiv.org/pdf/1908.10346v3#page=1). It has no restriction on the conductor. For both estimates use the primitive character $\chi^*$ inducing $\chi$, with conductor $q\mid b$. It is nonprincipal since $\chi$ is nonprincipal. By [DLMF (25.15.4)](https://dlmf.nist.gov/25.15.E4),
$$
 L(s,\chi)=L(s,\chi^*)\prod_{\ell\mid b,\ \ell\ \mathrm{prime}}
 (1-\chi^*(\ell)\ell^{-s}).
$$
On $\sigma\ge0$ the product is bounded by $\tau(b)\ll_\nu b^{\nu/2}$. For this divisor bound, $j+1\le2^j\le\ell^{j\nu/2}$ for sufficiently large primes $\ell$ and all $j\ge0$. For each of the finitely many smaller primes the ratios $(j+1)\ell^{-j\nu/2}$ have finite supremum. This proves the extension of the first bound on taking the primitive estimate with exponent loss $\nu/2$.

For the second bound put $Q_*=q(1+|t|)$. On the line of real part $1-\nu$, summing absolutely up to $Q_*$ costs $O_\nu(Q_*^\nu)$. The tail costs $O_\nu(q(1+|t|)Q_*^{\nu-1})$ by partial summation since the nonprincipal character has zero sum over a period. Apply the [primitive functional equation](https://dlmf.nist.gov/25.15.E5) with argument $1-\nu-it$ and [Stirling's formula on vertical lines](https://dlmf.nist.gov/5.11.E9). The gamma factor times the sum of exponentials there has size $O_\nu((1+|t|)^{1/2-\nu})$, with bounded $t$ covered by continuity. The remaining factors have size $q^{1/2-\nu}$, using the primitive Gauss sum magnitude $\sqrt q$. Thus $|L(\nu+it,\chi^*)|\ll_\nu Q_*^{1/2}$. The same Euler factor estimate proves (6).

For the Gauss sum magnitude, the discrete Fourier transform of $\chi^*$ has constant absolute value on the units by changing variables. It vanishes at a frequency $j$ with $(j,q)>1$ since multiplication by some unit congruent to $1$ modulo $q/(j,q)$ preserves the exponential and changes the character. Such a unit exists by primitivity, as otherwise $\chi^*$ factors through reduction to this proper divisor. Reduction on units is surjective by the Chinese remainder theorem. Parseval gives the square of the common magnitude as $q\varphi(q)/\varphi(q)=q$.

## 2. Prime products and the weight

Assume the hypotheses of Theorem 2. Put
$$
 P=\max\mathcal P,\qquad D=P^r,\qquad
 \theta=\min(\eta,1/4),\qquad \Lambda=\frac{H}{bT}.
$$
Under (3) we have $b\le T^{3/4-\eta}$. Under (4) we have $b\le T^{1-2\eta}$ since $D\ge T^{1+\eta}$. In both cases $H\le T^2$, $1\le\Lambda\le T$, and
$$
 2\le P\le b\le T^{1-\theta},\qquad
 D\le bP\le bT^{1-\theta}.
 \tag{7}
$$

Split $\mathcal P$ into $r$ disjoint groups, each with reciprocal mass at least $\alpha/(2r)$. Indeed each weight is at most $T^{-(1+\eta)/r}$, so filling the first $r-1$ groups greedily up to the threshold leaves enough for the last one. Let $\mathcal U$ be the first group and $\mathcal V$ the set of products of one prime from each other group. Factorization recovers the choices uniquely. Both sets consist of units modulo $b$ in $[1,b]$. For $u\in\mathcal U$ and $v\in\mathcal V$,
$$
 T^{1+\eta}\le uv\le D,\qquad
 \sum_{u,v}\frac1{uv}\ge\left(\frac{\alpha}{2r}\right)^r .
 \tag{8}
$$
Here and below the two indices range independently over these sets.

Take $M=\max(|a|,|a+bT|)$ and choose $\zeta\in\{-1,1\}$ so that multiplication by $\zeta$ carries the open interval $(a,a+bT)$ to $(M-bT,M)$. We have $H/2\le M\le 2H$ and $M\ge bT/2$. Put $C=M-bT/4$. Fix a smooth function $w$ with compact support in $(-1/16,1/16)$, $0\le w\le1$ and $\int w>0$. Define
$$
 F(y)=w\left(\frac{y-C}{bT}\right),\qquad
 \widetilde F(s)=\int_0^\infty F(y)y^{s-1}\,dy .
$$
The support of $F$ lies inside $(M-bT,M)$ with $y\asymp H$. This choice keeps the support away from zero even when the progression changes sign. Every integer $y$ with $F(y)>0$ and $y\equiv\zeta a\bmod b$ gives $\zeta y=a+bi$ for some $1\le i\le T$.

For $\nu\le\sigma\le 2$ and every integer $j\ge0$,
$$
 |\widetilde F(\sigma+it)|
 \ll_{w,j} \frac{H^\sigma}{\Lambda}
          \left(1+\frac{|t|}{\Lambda}\right)^{-j}.
 \tag{9}
$$
The support length gives the bound for $|t|\le\Lambda$. For $|t|>\Lambda$, integrate by parts $j$ times using $|F^{(j)}|\ll_{w,j}(bT)^{-j}$ and $|s(s+1)\cdots(s+j-1)|\ge |t|^j$. Taking $j=4$ in (9) and scaling $t$ by $\Lambda$ gives, for $0\le\gamma\le1$,
$$
 \int_{\mathbb R} |\widetilde F(\sigma+it)|
     \big(b(1+|t|)\big)^\gamma\,dt
 \ll_w H^\sigma (b\Lambda)^\gamma
 =H^\sigma(H/T)^\gamma .
 \tag{10}
$$

## 3. Counting multiples in the progression

Consider the weighted count
$$
 N=\sum_{u,v}\ \sum_{\substack{m\ge1\\uvm\equiv\zeta a\bmod b}} F(uvm)
  =\frac1{\varphi(b)}\sum_{\chi\bmod b}\overline{\chi(\zeta a)}
       \sum_{u,v}\sum_{m\ge1}\chi(uvm) F(uvm).
$$
This is orthogonality on the group of units. Since $(a,b)=1$, a nonunit $m$ cannot meet the congruence and contributes zero on both sides.

For each $u,v$, the principal character gives
$$
 \frac1{\varphi(b)}\sum_{\substack{m\ge1\\(m,b)=1}}F(uvm)
 =\frac{\int_0^\infty F(y)\,dy}{buv}
   +O_w\left(\frac{\tau(b)}{\varphi(b)}\right).
$$
Indeed, apply inclusion-exclusion over divisors $e$ of $b$. For step $uve$ the sum over positive multiples differs from the integral divided by $uve$ by at most the total variation of $F$, bounded in terms of $w$. The main term is $T\int w/(uv)$. By (7) and $b/\varphi(b)\le\tau(b)$, the ratio of the error bound to this main term is
$$
 \ll_w \tau(b)^2\frac{uv}{bT}\le T^{-\theta+o(1)}.
$$
Consequently (8) gives a principal contribution $\gg_{r,\alpha,w}T$.

For each character put
$$
 U_\chi(s)=\sum_{u\in\mathcal U}\chi(u)u^{-s},\qquad
 V_\chi(s)=\sum_{v\in\mathcal V}\chi(v)v^{-s}.
$$
Each set has distinct residues modulo $b$. Orthogonality gives
$\varphi(b)^{-1}\sum_\chi |U_\chi(s)|^2=\sum_u u^{-2\sigma}$ and the corresponding identity for $V_\chi$. By Cauchy–Schwarz,
$$
 \frac1{\varphi(b)}\sum_\chi |U_\chi(s)V_\chi(s)|
 \le
 \begin{cases}
  1+\log b,&\sigma=1/2,\\
  \sqrt D,&\sigma=\nu.
 \end{cases}
 \tag{11}
$$
The second bound uses $|\mathcal U|\le P$ and $|\mathcal V|\le P^{r-1}$.

For $\chi\ne\chi_0$ the inner sum in $N$ is, by [Mellin inversion](https://dlmf.nist.gov/2.5.E2) and absolute convergence,
$$
 \frac1{2\pi i}\int_{\Re s=2}
     \widetilde F(s)U_\chi(s)V_\chi(s)L(s,\chi)\,ds.
$$
We may shift the line to either $\sigma=1/2$ or $\sigma=\nu$. Partial summation using the period bound $b$ gives holomorphy of $L(s,\chi)$ on $\Re s>0$ and growth $O_\nu(b(1+|t|))$ in the strip. The two finite sums are bounded there for fixed $T$, so (9) makes the horizontal integrals tend to zero.

Take $\nu=\theta/20$. Under (3), shift to $\sigma=1/2$. By (6), (10) and (11), the absolute value of the total nonprincipal contribution is
$$
 \ll_{\nu,w} (1+\log b) H^{1/2}(H/T)^{1/6+\nu}
 \ll_{\nu,w} (\log T)T^{1-2\eta/3+\nu}=o(T).
$$
Under (4), shift to $\sigma=\nu$. The same estimates give the bound
$$
 \ll_{\nu,w} \sqrt D\, H^\nu(H/T)^{1/2+\nu}
 \le T^{3\nu}\sqrt{DH/T}
 \le T^{1-\eta/2+3\nu}=o(T).
$$
Thus $N\gg_{r,\alpha,\eta}T$.

Every triple of positive weight gives $a+bi=\zeta uvm\ne0$. Each prime dividing $uv$ agrees and is coprime to $b$, so it divides $n+i$. Since $uv$ is squarefree, $R_i\ge uv>T$. The number of primes of $\mathcal P$ dividing a given nonzero $a+bi$ is $O_r(1)$ since $|a+bi|\le 2T^2$ and each prime is at least $T^{(1+\eta)/r}$. Hence a position gives only $O_r(1)$ choices for $u,v$ and then $m$ is determined. Each weight is at most one, proving Theorem 2.

## 4. Covering all fixed exponent ranges

Assume (1) and put $\beta=\log b/\log T$ and $K_0=\lfloor1/\delta\rfloor$. By [Gap dispersion, Lemma 2, (4)](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), uniformly in $\delta\le x\le y\le1$,
$$
 \sum_{T^x\le p\le T^y}\frac1p
 =\log(y/x)+O_\delta(1/\log T).
$$
For each agreeing prime counted in (1) take $k=\lfloor1/x_p\rfloor$. Then $1\le k\le K_0$, $1/2<kx_p\le1$ and $(k+1)x_p>1$.

Discard primes for which $kx_p$ lies within $\xi$ of $1/2$, $1$ or $\beta$, or $(k+1)x_p$ lies within $\xi$ of $1$. For a given $k$ each discarded interval of exponents has length at most $2\xi$. The total discarded reciprocal mass is $O_\delta(\xi+1/\log T)$, uniformly in $\beta$. Choose $\xi>0$ sufficiently small in terms of $\delta,\alpha$, so that at least $\alpha/2$ remains for all large $T$.

For some $k$ and one of the two cases below, the remaining mass is at least $\alpha/(4K_0)$.

1. If $kx_p>\beta+\xi$, the primes satisfy (5). Apply Lopez's Theorem 2 with $K=2$ since $|a|\le T^2$.
2. If $kx_p<\beta-\xi$, put $r=k+1$. Then $p^{r-1}\le b$, $p^r\ge T^{1+\xi}$ and Theorem 2 of this note applies under (3) with $\eta=\min(\xi,\epsilon)$.

In both cases the constants can be chosen uniformly over the finitely many $k$. The argument also covers $n=0$, since adding a positive multiple of $\prod_{p<T}p$ to $n$ preserves all agreements and all $R_i$. This proves Theorem 1.

## 5. Completion matrix

[Independent two-pass review](reviews/skeptic-large-denominators-2026-12-26.md)

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Primitive Weyl estimate | PROVEN (paper) | ✅ done | [Petrow and Young, Theorem 1.1](https://arxiv.org/pdf/1908.10346v3#page=1) |
| Induction of characters | PROVEN (paper) | ✅ done | [DLMF (25.15.4)](https://dlmf.nist.gov/25.15.E4) |
| Primitive functional equation | PROVEN (paper) | ✅ done | [DLMF (25.15.5)](https://dlmf.nist.gov/25.15.E5) |
| Stirling bound | PROVEN (paper) | ✅ done | [DLMF (5.11.9)](https://dlmf.nist.gov/5.11.E9) |
| Mellin inversion | PROVEN (paper) | ✅ done | [DLMF (2.5.2)](https://dlmf.nist.gov/2.5.E2) |
| Imprimitive bounds and estimate near real part zero | PROVEN (paper) | ✅ done | §1, (6) |
| Prime products and the signed weight | PROVEN (paper) | ✅ done | §2, (7)–(10) |
| Principal term, character mean squares, contour shifts and multiplicity | PROVEN (paper) | ✅ done | §3 |
| Theorem 2 | PROVEN (paper) | ✅ done | §§1–3 |
| Agreement criterion (5) | PROVEN (paper) | ✅ done | [Lopez, Theorem 2](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L81-L93) |
| Prime reciprocal sums | PROVEN (paper) | ✅ done | [Gap dispersion, Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| Exponent partition and Theorem 1 | PROVEN (paper) | ✅ done | §4 |
| Lean formalization of the primitive Weyl estimate | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Lean formalization of the induction formula | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Lean formalization of the functional equation | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Lean formalization of the Stirling bound | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Lean formalization of Mellin inversion | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Lean formalization of Lopez's agreement criterion | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Uniform linear bound for arbitrary starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## 6. Remaining questions

Theorem 1 leaves open whether analogous agreement with $b\le T^{1-\epsilon}$ and $|a|\le bT$ always suffices. At these larger denominators (4) requires the product of $r$ primes to stay sufficiently close to $T$. The unrestricted problem would also require a way to treat starts with no substantial agreement with any rational of the stated height.

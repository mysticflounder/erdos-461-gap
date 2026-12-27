# Counting typical fibres in the upper bound for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. Here we study the minimum $F(T)=\min_{n\ge0}f(n,T)$ for integer $T$ and integer starts $n$. We refine [the first upper bound](upper-bound.md#parameters-and-a-more-precise-bound) and [the later prime-power estimate](prime-powers.md).

Write $L=\log T$, $W=\log L$, $h=\log 2$, with natural logarithms. Let $Q_0$ be the largest product of consecutive odd primes starting at $3$ that does not exceed $T$, and put
$$
 H_0=\prod_{p\mid Q_0}\frac{2p}{p+1}.
$$
For $H$ in the range used below define
$$
 Y(H)=TL/H,\qquad X(H)=T\lfloor T/H\rfloor,\qquad
 u(H)=\frac{\log(2X(H))}{\log Y(H)},\qquad
 R(w)=1-\log w+\frac12\int_1^{w-1}\frac{\log(w-t)}t\,dt
 \quad(2\le w\le3).
$$

**Theorem 1 (PROVEN, pen and paper).** As $T\to\infty$ through integers,
$$
 \frac{F(T)}T\le R(u(H_0))-\frac{h}{\sqrt L\,W^2}
                            +O\!\left(\frac{1}{\sqrt L\,W^3}\right).
 \tag{1}
$$

The first construction gives $R(u(H_0))+O(1/L)$. The prime-power refinement saves a term of order $L^{a-1}/W^2$, where $a=\log(4/3)/h<1/2$. All three bounds have leading constant $1-\log 2$. Theorem 2 below retains two further contributions that would be hidden in the error in (1).

The idea is to choose a residue $x(d)\bmod d$ for every large difference $d$. A position with that residue has the form $x(d)+jd$. For fixed $j$, inputs that give the same output modulo an auxiliary modulus form a fibre. Counting all possible outputs gives equal weight to very small and very large fibres. Here we count only outputs with large fibres and pay separately for the few actual pairs $(d,j)$ with small fibres. For a prime square, as the prime tends to infinity, the new factor in the size of a typical fibre, beyond the first digit, tends to $\sqrt 2$ on the geometric mean scale. The corresponding factor in the earlier full image count tends to $4/3$.

## The finite distributions and the cutoff

Start with $Z_0=1$. Given $Z_r=m$, take $Z_{r+1}$ to have law $2\operatorname{Bin}(m,1/2)$. Define
$$
 b_r=\mathbb E[Z_r\log Z_r]\quad(0\le r\le4),\qquad
 \alpha_r=\frac{b_r-b_{r-1}}{h}\quad(1\le r\le4),
$$
where $0\log 0=0$ and $b_0=0$. We have $\mathbb E Z_r=1$. For checking the constants, the rows below list $m\mathbb P(Z_r=m)$ for $m=2,4,\ldots,2^r$, in that order.

| $r$ | Numerators | Common denominator |
| --- | --- | --- |
| 1 | 1 | 1 |
| 2 | 1, 1 | 2 |
| 3 | 5, 7, 3, 1 | 16 |
| 4 | 445, 723, 477, 267, 95, 33, 7, 1 | 2048 |

Indeed, a mass at $m$ in the original law gives relative mass $2^{-m}\binom mi$ at $2i$ in the next law. Thus
$$
 \alpha_1=1,\qquad \alpha_2=1/2,\qquad
 0.359<\alpha_3<0.360,\qquad 0.283<\alpha_4<0.284 .
 \tag{2}
$$
For instance these rational bounds follow by using
$\log m=2\sum_{i=0}^{99}v^{2i+1}/(2i+1)+E_m$,
$v=(m-1)/(m+1)$, $0\le E_m\le 2v^{201}/(201(1-v^2))$, obtained by integrating the geometric series.

For $1\le k\le4$ take the following sums over odd primes.
$$
 C_k(z)=\sum_{r=1}^k\sum_{3\le p\le z^{\alpha_r}}\log p,\qquad
 G_k(z)=\sum_{r=1}^k\sum_{3\le p\le z^{\alpha_r}}h\alpha_r .
$$
For large $T$ let $z_k$ be the last jump point of $C_k$ at which $C_k(z_k)\le L$, and write $g_k=G_k(z_k)$. The modulus $Q$ for the construction has $\log Q=C_4(z_4)$, with $p$ present once per level at which it occurs. Since the levels are nested, $g_4=\sum_{p^r\parallel Q} b_r$, summing once per prime at its exact exponent.

**Theorem 2 (PROVEN, pen and paper).** With these explicit cutoffs,
$$
 \frac{F(T)}T\le R(u(e^{g_4}))+O(L^{-3/4}).
 \tag{3}
$$
For $k=2,3,4$ the successive changes of the main term are
$$
 R(u(e^{g_{k-1}}))-R(u(e^{g_k}))
  =\frac{h}{2\alpha_k}\frac{L^{\alpha_k-1}}{W^2}
   +O\!\left(\frac{L^{\alpha_k-1}}{W^3}\right).
 \tag{4}
$$
Even the last displayed saving exceeds $L^{-3/4}$ in order of magnitude by (2). The comparisons in (4) use exact preceding cutoffs. Replacing them all by their leading asymptotic values would lose this precision.

## The costs at consecutive cutoffs

**Lemma 3 (PROVEN, pen and paper).** For $1\le k\le4$ we have $0\le L-C_k(z_k)=O(W)$, $z_k=L+O(L/W^3)$ and $g_k\sim hL/W$. Also $g_1=\log H_0+O(W)$, and for $2\le k\le4$,
$$
 g_k-g_{k-1}=\frac{h}{\alpha_k}\frac{L^{\alpha_k}}{W^2}
                   +O(L^{\alpha_k}/W^3).
 \tag{5}
$$

*Proof.* We use the prime number estimates in [Lemma 3 of the first construction](upper-bound.md#sizes-of-the-parameters), in particular
$$
 \vartheta(v)=v+O(v/\log^3 v),\qquad
 \pi(v)=v/\log v+v/\log^2 v+O(v/\log^3 v)
$$
with $\vartheta(v)=\sum_{p\le v}\log p$. Each $z_k$ tends to infinity. The next jump is at most $2z_k$ for large $T$, since $\vartheta(2z_k)>\vartheta(z_k)$. It costs at most $4\log(2z_k)$. Since $C_k(z_k)=\vartheta(z_k)-h+O(\sqrt{z_k})$, we get $z_k\sim L$, then the claimed remainder and slack. The first level dominates $g_k$ by (2) and the estimate for $\pi$. At $k=1$ the difference $g_1-\log H_0$ is $\sum_{p\mid Q_0}\log(1+1/p)=O(W)$, even by summing over all integers up to $z_1$.

Fix $k\ge2$, put $\alpha=\alpha_k$ and $v=z_k^\alpha$. The new level costs
$\vartheta(v)-h=L^\alpha+O(L^\alpha/W^3)$, more than the previous slack. Thus $z_k<z_{k-1}$. The older levels lose items $(r,p)$ with $z_k^{\alpha_r}<p\le z_{k-1}^{\alpha_r}$ in going from $z_{k-1}$ to $z_k$. Their **combined** cost is
$$
 C_{k-1}(z_{k-1})-C_{k-1}(z_k)
 =\vartheta(v)-h+O(W)=L^\alpha+O(L^\alpha/W^3).
$$
Each such item has gain per unit cost $h\alpha_r/\log p=h/W+O(W^{-5})$, by the two cutoff estimates. The combined loss in gain is therefore $hL^\alpha/W+O(L^\alpha/W^4)$. The new level contributes
$$
 h\alpha(\pi(v)-1)=hL^\alpha/W+(h/\alpha)L^\alpha/W^2+O(L^\alpha/W^3).
$$
Subtracting gives (5) without estimating the number of primes in any of the short intervals separately. $\square$

## Random choices at a prime power

Let $p$ be odd and $1\le r\le4$. For the standard base-$p$ digits $d_0,\ldots,d_{r-1}$ of $d\bmod p^r$, write $w_i=(d_0,\ldots,d_{i-1})$, the empty string at $i=0$. For each possible prefix $w$ of length less than $r$ choose $B_w,C_w$ independently and uniformly in $\{0,\ldots,p-1\}$, with all choices independent. Put
$$
 x_p(d)=\sum_{i=0}^{r-1}p^i(d_i^2+B_{w_i}d_i+C_{w_i})\pmod {p^r}.
 \tag{6}
$$
We use the indicated integers before reduction, allowing carries. For integers $d,j$ set
$$
 M_p(d,j)=\#\{e\bmod p^r:x_p(e)+je=x_p(d)+jd\bmod p^r\}.
$$

**Lemma 4 (PROVEN, pen and paper).** Uniformly in the two fixed integers $d,j$,
$$
 1\le M_p(d,j)\le 2^r,\qquad
 \mathbb E\log M_p(d,j)=b_r+O(1/p).
 \tag{7}
$$
Here the average is over the coefficients in (6).

*Proof.* After $i$ digits let $N_i$ be the number of matching prefixes modulo $p^i$. One is the distinguished prefix $w_i$ of $d$. We have $N_0=1$. Conditional on all earlier choices, the next output digit of any matching prefix $w$ extended by the digit $t$ is
$$
 t^2+(B_w+j)t+C_w+c_w\bmod p,
$$
where the carry $c_w$ is known, even for negative $j$. In the distinguished prefix the target digit is this value at $t=d_i$. A second preimage exists unless $2d_i+B_w+j=0\bmod p$, so that the number of children there is two with probability $1-1/p$ and one otherwise.

Reveal the distinguished coefficients. For each other matching prefix the target is now fixed and the independent uniform constant term makes the discriminant uniform, since $4$ is invertible. Thus the numbers of children there are independent with probabilities $(p-1)/(2p),1/p,(p-1)/(2p)$ at $0,1,2$. These probabilities are independent of the revealed target. In particular $1\le N_i\le 2^i$.

At each prefix the child count can be coupled to its limiting law with probability of mismatch at most $1/p$. Indeed for an ordinary prefix replace the count one by a fresh uniform choice of zero or two, and at the distinguished prefix replace one by two. The chance of a discrepancy by depth $r$ is at most $(2^r-1)/p$ by summing up to the first discrepancy. The resulting limiting chain starts at one and sends $m$ to $2+2\operatorname{Bin}(m-1,1/2)$.

At time $i$ this limiting chain has probability $m\mathbb P(Z_i=m)$ at $m$. The assertion holds initially, and the transition for $m\ge1$ satisfies
$$
 m\cdot 2^{1-m}\binom{m-1}{a-1}
   =2a\cdot 2^{-m}\binom ma \qquad (1\le a\le m),
$$
which proves the induction at $2a$. The expected logarithm in this law is $b_i$. As $\log N_r$ and its coupled counterpart lie between $0$ and $4h$, the discrepancy bound gives (7) for $N_r=M_p(d,j)$. $\square$

## Covering the actual positions

Write $Q=Q_1Q_2$, where $Q_1$ consists of primes of exact exponent one in $Q$, and $Q_2$ contains the remaining prime powers. Choose the maps (6) independently over the prime factors of $Q$, each at its exact exponent. Let $x(d)$ be the representative in $[0,Q)$ with these residues. Set
$$
 H=\exp(g_4-D L^{1/4}),\qquad Y=Y(H),
$$
for a sufficiently large absolute constant $D$. By Lemma 3, $\log H\sim hL/W$, so $1<Y<T$ and $H/L\to\infty$.

**Lemma 5 (PROVEN, pen and paper).** There is a choice of maps such that
$$
 \#\{0\le i<T:\ \exists d\in\mathbb Z,\ Y<d<T,\ i\equiv x(d)\pmod d\}
       \ll T/L ,
 \tag{8}
$$
where $i$ ranges over integers.

*Proof.* Let $g'=\sum_{p^r\parallel Q,\,r\ge2} b_r$. For any fixed integers $d,j$, say the pair is exceptional when
$$
 \sum_{p\mid Q_2}\log M_p(d,j)<g'-(D/2)L^{1/4}.
 \tag{9}
$$
There are $N=\pi(\sqrt{z_4})-1\asymp\sqrt L/W$ independent terms in this sum with values in $[0,4h]$. Their total expectation is $g'+O(W)$ by (7) and the harmonic sum. The probability of (9) is at most $L^{-4}$ for large $T$. To see this directly, for each term subtract its value from its mean to get a centred variable $A$ with $|A|\le4h$. Taylor's formula gives $\mathbb E e^{tA}\le\exp(Kt^2)$ for $0\le t\le1$ with absolute $K$. With $s=(D/3)L^{1/4}$ and $t=s/(2KN)=o(1)$, Markov's inequality and independence give an upper bound
$\exp(-s^2/(4KN))$ for the chance that the sum of these centred variables exceeds $s$. The exponent is at most $-4W$ when $D$ is sufficiently large, and (9) requires such an excess.

Since $Q\le T$, every position counted in (8) can be written $i=x(d)+jd$ with integer $|j|<T/d$. There are at most
$$
 \sum_{Y<d<T} (1+2T/d)\ll TL
$$
candidate integer pairs in this range, before any choices of maps. The expected number of exceptional pairs among them is $O(T/L^3)$. Fix one realization achieving at most this bound. Each such pair contributes at most one position.

For fixed $j$, the map $d\mapsto x(d)+jd\bmod Q_2$ is defined on all residues modulo $Q_2$. Each output of a nonexceptional pair has at least $\exp(g'-(D/2)L^{1/4})$ preimages among those residues by the Chinese remainder theorem. Its preimages need not lie in the actual interval of differences. Since the fibres are disjoint, there are at most
$Q_2\exp(-g'+(D/2)L^{1/4})$ such outputs. Modulo each $p\mid Q_1$, completing the square gives exactly $(p+1)/2$ possible outputs. Combining these bounds gives at most
$$
 Q\exp\left(-g_4+(D/2)L^{1/4}+\sum_{p\mid Q_1}\log(1+1/p)\right)
 \le Q/H
$$
residues modulo $Q$ from the nonexceptional pairs, since the last sum is $O(W)$. Each residue occurs at most $T/Q+1\le 2T/Q$ times. There are $O(H/L)$ possible $j$ since $|j|<T/Y$. Summing over $j$ and adding the exceptional positions proves (8). $\square$

## Returning to the interval

*Proof of Theorems 1 and 2.* Let $X=X(H)$ with $H$ as in Lemma 5. We have $\log Y\sim L$. For $H$ as here, or $H=H_0,e^{g_1},\ldots,e^{g_4}$, expansion of the floor gives
$$
 u(H)=1+\frac{L-W+h}{L+W-\log H}+O(e^{-L/2})
     =2+h/W+o(1/W),
 \tag{10}
$$
since $\log H\sim hL/W$. For large $T$ we have $2<u(H)<3$.

By [Lemma 5 and its proof in the first construction](upper-bound.md#counting-the-fully-smooth-positions), the proportion of integers in $(X,2X]$ all of whose prime factors are at most $Y$ is $R(u(H))+O(1/L)$, using just the size conditions above. The interval partitions into consecutive blocks of length $T$, so some block starting at $b$ has at most that proportion.

For every prime $p\le Y$, choose a power $p^{e_p}>2X$ and prescribe $n+1\equiv b\bmod p^{e_p}$. For each prime $Y<p<T$ prescribe $n+1\equiv-x(p)\bmod p$, using Lemma 5. The Chinese remainder theorem gives infinitely many positive choices of $n+1$. For $0\le i<T$ the exponents at primes $p\le Y$ in $n+1+i$ and $b+i$ coincide, since $0<b+i\le2X$. Outside (8), $n+1+i$ has no prime factor in $(Y,T)$. If also $b+i$ has a prime factor greater than $Y$, the label $s_T(n+1+i)$ is at most $2X/Y\le 2T/L$. A prime equal to $T$ never enters the label. We have thus counted at most $2T/L$ different small values, and we charge one further label per remaining position. This proves
$$
 F(T)/T\le R(u(H))+O(1/L).
$$

The fraction in (10) has derivative $(1+O(1/W))/L$ in $\log H$ throughout the relevant range. Also $R'(w)=(\log(w-1)-1)/w$ on $(2,3)$ by differentiation of the defining integral, so the derivative is $-1/2+O(1/W)$ here. Replacing $\log H$ by $g_4$ costs $O(L^{-3/4})$, proving (3). Applying the mean value theorem with (5), keeping the exponentially small errors in (10) separate, gives (4). Finally $g_1-\log H_0=O(W)$ contributes $O(W/L)$. In (4) the terms for $k=3,4$ are $o(L^{-1/2}/W^3)$, and the term for $k=2$ gives (1). $\square$

## Completion matrix

The claims below are **PROVEN** by pen and paper at the scope shown, with a [separate two-pass audit](reviews/skeptic-typical-fibres-2026-12-26.md).

| Obligation | Argument | Scope |
| --- | --- | --- |
| Ordered gains in (2) | Finite binomial recurrence and logarithm bounds | Four levels |
| Comparison (5) | Lemma 3 and the [prime number estimates](upper-bound.md#sizes-of-the-parameters) | Actual cutoffs including unused budget |
| Mean logarithm in (7) | Lemma 4, conditioning on the distinguished digit | Any fixed $d,j$ |
| Exceptional positions | First half of Lemma 5 | One common choice of the maps |
| Typical outputs | Second half of Lemma 5 | Counted for each $j$ using the entire input space |
| Bound (3) | Lemma 5, [smooth count](upper-bound.md#counting-the-fully-smooth-positions) and residue prescriptions | All sufficiently large $T$ |
| Refinements (4), (1) | Lemma 3 and (10) | Exact $g_k$ in (4), exact $H_0$ in (1) |

The upper bounds leave the existence of a uniform positive lower bound for $F(T)/T$ **CONJECTURED**.

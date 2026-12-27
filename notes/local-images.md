# Full images modulo a prime square in the construction for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

**Theorem 1 (PROVEN, pen and paper).** For every prime $p$ and every function $x$ from $\mathbb Z/p^2\mathbb Z$ to itself,
$$
 \frac1{p^2}\sum_{j\bmod p^2}
 \frac{\#\{x(d)+jd\bmod p^2:d\bmod p^2\}}{p^2}
 \ \ge\ c,\qquad c=\frac13+\frac1{6912}.
 \tag{1}
$$

We use this estimate to bound the gain from counting full images separately at each slope in the [prime-power construction](prime-powers.md#a-bound-for-the-construction). The uniform lower bound in the question remains **CONJECTURED**. A bound on the full images leaves open the effects of restricting the differences $d$ or taking a union over $j$.

Use natural logarithms. For a sufficiently large integer $T$ put $L=\log T$, $W=\log L$ and $h=\log 2$. Let $Q_0$ be the largest product of an initial segment of the odd primes with $Q_0\le T$, and set
$$
 H_0=\prod_{p\mid Q_0}\frac{2p}{p+1},
 \qquad \beta=\frac{\log(1/(2c))}{h}.
$$
For a positive odd integer $Q\le T$ choose any local map $x_p$ modulo each exact prime power $p^k\Vert Q$. Define $x$ modulo $Q$ by these maps via the Chinese remainder theorem. Write
$$
 D_Q(j)=\frac1Q\#\{x(d)+jd\bmod Q:d\bmod Q\},\qquad
 B(Q,x,J)=-\log\left(\frac1{|J|}\sum_{j\in J}D_Q(j)\right).
$$

**Corollary 2 (PROVEN, pen and paper).** As $T\to\infty$, uniformly over these choices and intervals $J$ of $M$ consecutive integers with $\log M\ge hL/(3W)$ and $p^k\le\sqrt M$ for every $p^k\Vert Q$,
$$
 B(Q,x,J)\le \log H_0+O\left(\frac{L^\beta}{W^2}\right).
 \tag{2}
$$

The elementary collision estimate at a prime square gives a limiting lower bound of $1/3$. To approach it, most inputs would have to lie in fibres of size three. We first rule out a pattern this would impose on a single digit over $\mathbb F_p$. The proof compares two polynomials at slopes where most occupied values have one preimage, then at slopes where most have three.

## A graph over the prime field

**Lemma 3 (PROVEN, pen and paper).** Let $p\ge5$ be prime, $B:\mathbb F_p\to\mathbb F_p$, and $U\subseteq\mathbb F_p$. For $b,t\in\mathbb F_p$ put
$$
 \ell_b(t)=B(b)+tb,\qquad n(t,b)=\#\{a:\ell_a(t)=\ell_b(t)\}.
$$
With $t,b$ independent and uniform,
$$
 \alpha=\mathbb E_{t,b}\left|n(t,b)-1-2\mathbf1_U(t)\right|>\frac1{64}.
 \tag{3}
$$

*Proof.* Suppose $\alpha\le1/64$. Each ordered pair of different indices meets at one slope, so $\mathbb E n=2-1/p$. Consequently
$$
 \left|2|U|-(p-1)\right|\le\alpha p.
 \tag{4}
$$
Write $S=\mathbb F_p\setminus U$. A point $(t,y)$ has multiplicity $m=\#\{b:\ell_b(t)=y\}$. We use lowercase $t,y$ for field elements and uppercase $X,Y$ for indeterminates.

Choose a nonzero $F(X,Y)$ of total degree at most $D=\lfloor2p/9\rfloor$ satisfying two sets of vanishing conditions.

* At points with $t\in S$ and $m\ge2$, require vanishing to order at least $m$.
* At points with $t\in U$ and $m\ge4$, require vanishing to order at least $m-3$.

Vanishing to order $r$ sets all coefficients of total degree less than $r$ in $F(t+X,y+Y)$ to zero, imposing at most $r(r+1)/2$ linear conditions. At an $S$ point the cost is at most $3m(m-1)/2$, and at a $U$ point it is at most $m(m-3)/2$ when $m\ge4$. Each such point contributes $m|m-1-2\mathbf1_U(t)|$ to $\alpha p^2$. Hence the cost is at most $3\alpha p^2/2\le3p^2/128$, less than
$$
 \binom{D+2}{2}>\frac{2p^2}{81}.
$$
This proves existence by linear algebra.

Define
$$
 H(X)=\prod_{t\in U}(X-t),\qquad
 R(X,Y)=\prod_b(Y-\ell_b(X)),\qquad
 P_b(X)=\prod_{a\ne b}(\ell_b(X)-\ell_a(X)).
$$
Each $P_b$ has degree $p-1$ and all its factors are linear over the field. At $t$ its order of vanishing is $n(t,b)-1$. The functions
$$
 V_b(X)=\frac{H(X)^2 F(X,\ell_b(X))}{P_b(X)}
$$
are polynomials of degree at most $D+2|U|-p+1$. Indeed, restricting $F$ to a line through a point preserves at least the required order there. At $t\in U$ the factor $H^2$ supplies two more zeros counted with multiplicity.

Let $G(X,Y)$ be the quotient on dividing $F(X,Y)(Y^p-Y)$ by $R(X,Y)$ in the variable $Y$. Since $R$ is monic of degree $p$ in $Y$ and has total degree $p$, division gives total degree at most $D$ for $G$. At each subtraction a term $a(X)Y^j$ of the dividend is removed using $a(X)Y^{j-p}R$, of no higher total degree than that term. Division also commutes with specializing $X=t$. In particular $G(t,Y)=0$ as a polynomial only when $F(t,Y)=0$, since otherwise the specialized dividend has degree at least $p$ in $Y$.

For $t\in S$ the specialized division is exact. The factor $Y^p-Y$ has a simple zero at each field element, and $F(t,Y)$ supplies at least $m$ further zeros at every repeated root of $R(t,Y)$. At a simple root $y=\ell_b(t)$, cancel $Y-y$ and evaluate, using $(Y^p-Y)'=-1$. This gives $G(t,y)=-F(t,y)/P_b(t)$. At a repeated root $G(t,y)=0$, and $V_b(t)=0$ because the order imposed on $F$ exceeds the order of $P_b$. Thus
$$
 V_b(t)=-H(t)^2 G(t,\ell_b(t))\qquad(t\in S).
$$
For every $b,a$ the polynomial
$$
 V_b(X)G(X,\ell_a(X))-V_a(X)G(X,\ell_b(X))
 \tag{5}
$$
vanishes on $S$. Its degree is at most $2D+2|U|-p+1\le(4/9+1/64)p$ by (4), less than $|S|\ge63p/128$. Therefore (5) is identically zero.

Take $t\in U$ at which more than $D$ distinct values $y$ have multiplicity three. If $G(t,Y)$ is the zero polynomial, we already have $F(t,Y)=0$. Otherwise there is an index $a$ with $G(t,\ell_a(t))\ne0$, because $\deg_Y G\le D$. By (5), $V_b(t)$ has the same value for all indices $b$ in any one triple.

For a triple of indices $b_1,b_2,b_3$ meeting at $(t,y)$, cancel $(X-t)^2$ in $V_{b_i}$ and specialize. For $\{i,j,k\}=\{1,2,3\}$ the result is
$$
 V_{b_i}(t)=
 \frac{\displaystyle\prod_{v\in U\setminus\{t\}}(t-v)^2\,F(t,y)}
 {(b_i-b_j)(b_i-b_k)\displaystyle\prod_{a\notin\{b_1,b_2,b_3\}}(y-\ell_a(t))}.
$$
If $F(t,y)\ne0$, equality of the three values forces $b_1+b_2=2b_3$ and $b_1+b_3=2b_2$. This gives $3(b_2-b_3)=0$, impossible for $p\ge5$. Thus $F(t,Y)$ vanishes at more than $D$ values of $Y$ and is identically zero.

Each remaining $t\in U$ has at most $3D$ inputs in triples, so contributes at least $p-3D$ to $\alpha p^2$. The number of slopes at which $F(t,Y)=0$ identically is therefore at least
$$
 |U|-\frac{\alpha p^2}{p-3D}
 \ \ge\ \left(\frac{63}{128}-\frac3{64}\right)p-\frac12>D
$$
for $p\ge5$. Every coefficient of $F$ in $Y$ has degree at most $D$ in $X$, so this would give $F=0$, a contradiction. $\square$

## From two digits to one

Represent inputs and slopes modulo $p^2$ by $d=a+pb$ and $j=t+pu$ with digits in $\{0,\ldots,p-1\}$. All four digits are independent and uniform. We identify a digit with its class in $\mathbb F_p$ when doing arithmetic in that field. Write
$$
 N_x(d,j)=\#\{e\bmod p^2:x(e)+je=x(d)+jd\bmod p^2\}.
$$
Call $x$ triangular when it has the form
$$
 x(a+pb)=A(a)+pB_a(b)\pmod {p^2}
$$
with arbitrary digit maps $A,B_a$.

**Lemma 4 (PROVEN, pen and paper).** For $p\ge5$ and triangular $x$,
$$
 2\mathbb E|N_x-3|>\frac1{64}.
 \tag{6}
$$

*Proof.* Abbreviate $N=N_x$. Let $m=m(a,t)$ be the number of digits $a'$ with $A(a')+ta'=A(a)+ta$ in the field. Let $n=n(a,b,t)$ be the multiplicity of $B_a(b)+tb$ among the high digits at $a$. For fixed $a,b,t$, the output has low digit $A(a)+ta\bmod p$ and high digit
$$
 B_a(b)+tb+ua+\left\lfloor\frac{A(a)+ta}{p}\right\rfloor\bmod p .
$$
Thus the $n$ inputs with the same low input digit contributing to $N$ are independent of $u$. Each other matching low digit $a'$ contributes one input on average over $u$, since the relative translation has nonzero coefficient $a'-a$. In particular
$$
 \mathbb E_u N=m+n-1,\qquad N=n\quad\text{when }m=1.
$$

Write $q_i=\Pr(m=i)$ and $Z_i=\mathbb E[|N-3|\mathbf1_{\{m=i\}}]$. We claim $q_2\le2Z_2$. When $m=2$ and $n\ne2$, the inequality $\mathbb E_u|N-3|\ge|n-2|$ gives a contribution of at least one. When $m=n=2$ a contribution of at least one holds unless $N=3$. Hence
$$
 Z_2\ge q_2-\Pr(m=n=2,\ N=3).
$$
In the exceptional event, the other matching digit $a'$ contributes exactly one input. As $u$ varies, the required value of $B_{a'}(b')+tb'$ is uniform. The probability of a singleton value is precisely the fraction of inputs $b'$ that occupy singleton fibres. For each $t$, exchanging the two matching low digits permutes the digits with $m=2$. Averaging over them and dropping the restriction $n=2$ on the first digit gives
$$
 \Pr(m=n=2,\ N=3)\le\Pr(m=2,n=1)\le Z_2.
$$
This proves the claim.

Apply Lemma 3 to each $B_a$ with $U_a=\{t:m(a,t)=1\}$. Both $\mathbb E m$ and $\mathbb E n$ are $2-1/p$ by the ordered pair count in that lemma. Put $w_+=\max(w,0)$. Since $n\ge1$ and $N=n$ on $m=1$,
$$
 \begin{aligned}
 \frac1{64}
 &<\mathbb E|n-1-2\mathbf1_{\{m=1\}}|\\
 &=1-\frac1p-2q_1+2\mathbb E[(3-N)_+\mathbf1_{\{m=1\}}]\\
 &\le q_2+2Z_1\le2\mathbb E|N-3|.
 \end{aligned}
$$
Here $1-1/p-2q_1\le q_2$ follows by expanding $\mathbb E m\ge q_1+2q_2+3(1-q_1-q_2)$ and using its value. $\square$

## Arbitrary maps modulo a prime square

*Proof of Theorem 1.* Let $x$ be arbitrary and write $N=N_x$. Averaging $1/N$ over inputs counts each occupied output once, divided by $p^2$. Thus the left side of (1) is $1/3+\eta$ for $\eta=\mathbb E(1/N)-1/3$. Define
$$
 w_{a,z}=\frac1p\#\{b:x(a+pb)\equiv z\bmod p\},
 \qquad \rho=\mathbb E_a\sum_z w_{a,z}^2.
$$
For a fixed input, every other input with a different low digit collides at exactly one slope modulo $p^2$. A different input with the same low digit collides at $p$ slopes if its low output digit agrees and at none otherwise. The contributions to the mean fibre size from the input itself, different low digits, and the rest therefore give
$$
 \mathbb E N=1+(1-1/p)+(\rho-1/p)=2+\rho-2/p.
$$
Expanding the square yields
$$
 9\eta=1-\rho+\frac2p+\mathbb E\frac{(N-3)^2}{N}.
 \tag{7}
$$
For $p=2,3$ the term $2/p$ already proves (1).

For $p\ge5$, at each $a$ choose a digit $z$ maximizing $w_{a,z}$. Replace every low output digit there by $z$ and keep the high output digits. This gives a triangular map $x'$ and changes a fraction
$$
 \varepsilon=1-\mathbb E_a\max_z w_{a,z}\le1-\rho
$$
of all inputs, since $\sum_z w_{a,z}=1$. Write $N'=N_{x'}$. On changed inputs $(3-N')_+\le2$. On unchanged inputs the increase in $(3-N)_+$ is at most the number of old collisions with changed inputs. Summed over all unchanged inputs this counts pairs with one input of each kind. A changed input cannot collide under $x$ with an unchanged input sharing its low digit, since their old low output digits differ. Each of the at most $p^2-p$ inputs with another low digit collides with it for just one slope. Hence the mean increase from unchanged inputs, with denominator all inputs, is at most $\varepsilon$.

Using $(3-N)_+\le2(N-3)^2/N$ for positive integers $N$ and (7), we obtain
$$
 \mathbb E(3-N')_+\le\mathbb E(3-N)_++3\varepsilon
 \le 2(9\eta-\varepsilon)+3\varepsilon\le27\eta.
$$
Since the triangular map has $\rho'=1$, its mean fibre size is $3-2/p$. Thus $\mathbb E|N'-3|\le2\mathbb E(3-N')_+\le54\eta$. Lemma 4 gives $1/64<108\eta$, proving (1). $\square$

## Averaging the small square coordinates

**Lemma 5 (PROVEN, pen and paper).** Under the hypotheses of Corollary 2,
$$
 B(Q,x,J)\le\sum_{p^k\Vert Q}w_{p,k}+o(1),\qquad
 w_{p,k}=
 \begin{cases}
 -\log c & k=2,\ p\le L^{3/5},\\
 \log(k+1)&\text{otherwise}.
 \end{cases}
 \tag{8}
$$

*Proof.* We give the argument for small moduli in [Lemma 7 and (11) of the prime-power construction](prime-powers.md#an-upper-bound-on-the-gain-from-counting-full-images) with the present hypotheses. Put
$$
 P=\prod_{\substack{p^2\Vert Q\\p\le L^{3/5}}}p^2.
$$
The bound $\log P=O(L^{3/5}W)$ from counting integers gives $LP/\sqrt M=o(1)$. For uniform $j\in J$, condition on any residue modulo $P$. The remaining slopes form an arithmetic progression of step $P$ and length $M/P+O(1)$. For each $q=p^k\Vert Q$ outside $P$, we have $\gcd(q,P)=1$ and $q\le\sqrt M$. Thus each slope residue modulo $q$ has conditional probability at most $(1+2P/\sqrt M)/q$ for large $T$.

Let $C_q(j)$ denote the mean fibre size seen by a uniform input to $x_p(d)+jd\bmod q$. For uniform slopes modulo $q$, each pair $d,e$ collides at at most $\gcd(d-e,q)$ slopes. Averaging the gcd over independent uniform inputs gives
$$
 \mathbb E_{d,e}\gcd(d-e,q)
 =1+\sum_{r=1}^k(p^r-p^{r-1})p^{-r}=1+k(1-1/p).
$$
Consequently $\mathbb E[C_q(j)\mid j\bmod P]\le(1+2P/\sqrt M)(k+1)$. The local image fraction $D_q(j)$ is the mean reciprocal of the input fibre size, so $D_q(j)\ge1/C_q(j)$ by convexity. Concavity of the logarithm now gives
$$
 \mathbb E[-\log D_q(j)\mid j\bmod P]\le\log(k+1)+2P/\sqrt M.
$$
There are at most $L/\log3$ coordinates, so the sum of the errors is $o(1)$.

The Chinese remainder theorem gives $D_Q(j)=\prod_{q\Vert Q}D_q(j)$, where the product is over the exact prime powers. In the conditional mean the factors for $q\mid P$ are fixed. For the other factors, the mean of their product is at least the exponential of its mean logarithm. The resulting lower bound is uniform in the conditioning residue. Every residue modulo $P$ occurs with relative frequency error at most $P/M$. Averaging the fixed factors over uniform residues modulo $P$ gives the product of their local arithmetic means by the Chinese remainder theorem. Each is at least $c$ by (1). Taking negative logarithms gives (8). $\square$

## Bounding the sum of the local contributions

*Proof of Corollary 2.* We record the prime estimates used here. Put $\vartheta(v)=\sum_{p\le v}\log p$ and $\pi(v)=\#\{p\le v\}$. The product of primes in $(n,2n]$ divides $\binom{2n}{n}\le 4^n$, so summing over dyadic intervals gives $\vartheta(v)=O(v)$. Conversely, the largest term of $(1+1)^{2n}$ is at least $4^n/(2n+1)$. For each prime power $p^r\le2n$ the difference $\lfloor2n/p^r\rfloor-2\lfloor n/p^r\rfloor$ is zero or one, and summing over $r$ gives the exponent of $p$ in the central binomial coefficient by counting multiples in the factorials. Hence
$$
 2nh-\log(2n+1)\le\log\binom{2n}{n}
 \le\vartheta(2n)+O(\sqrt n\log n),
$$
using the upper estimate on $\vartheta((2n)^{1/r})$ for each $r\ge2$. Thus $\vartheta(v)\asymp v$ for large $v$. Counting the primes up to $\sqrt v$ separately yields $\pi(v)=O(v/\log v)$.

Let $z$ be the largest prime in $Q_0$ for large $T$. The next prime is $O(z)$, since $\vartheta(Cz)>\vartheta(z)$ for a sufficiently large constant $C$. Therefore
$$
 L-\log Q_0=O(\log z),\qquad z\asymp L,\qquad \log z=W+O(1),
$$
by $\log Q_0=\vartheta(z)-h$ and the maximality of $Q_0$. Set $\lambda=h/\log z$. Since $\log Q\le L$,
$$
 \sum_{p^k\Vert Q}w_{p,k}
 \le \lambda L+\sum_{p^k\Vert Q}(w_{p,k}-k\lambda\log p).
$$
For each coordinate reserve $(h-\lambda\log p)_+$ on the right and sum this allowance over all odd primes. Including the first term costs
$$
 \lambda L+\sum_{p\ge3}(h-\lambda\log p)_+
 =h(\pi(z)-1)+\lambda(L-\log Q_0)
 =\log H_0+O(W).
 \tag{9}
$$
The last equality uses $\sum_{p\le z}\log(1+1/p)\le\sum_{n\le z}1/n=O(W)$.

For $k=1$ this covers the entire contribution. For $k=2$ and $p>L^{3/5}$ it also suffices, since $\lambda\log p>\log(3/2)$ for large $T$ by $(3/2)^5<2^3$. For the other squares $-\log c=h+\beta h$, so the total excess is at most
$$
 \sum_{p\le z^\beta}(\beta h-\lambda\log p)
 =\lambda\int_2^{z^\beta}\frac{\pi(v)}{v}\,dv
 =O\left(\frac{L^\beta}{W^2}\right).
$$
The identity comes from integrating $1/v$ from each prime to $z^\beta$. For the bound, split at $z^{\beta/2}$, use $\pi(v)\le v$ on the first part, and use $\pi(v)=O(v/W)$ on the second.

For $k\ge3$ we have $\log((k+1)/2)\le(k-1)h/2$. Equality holds at $k=3$, and the ratio $(k+2)/(k+1)$ is at most $5/4<\sqrt2$ thereafter. Hence only primes $p\le\sqrt z$ can require a further allowance. Each such contribution is $O(W)$ since $k\le L/\log3$, and there are $O(\sqrt z/\log z)$ such primes. Their total is $O(\sqrt L)$, absorbed by the error in (2) since $2c<1/\sqrt2$ gives $\beta>1/2$. Together with (8) and (9) this proves (2). $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| L1. Exclude almost all singletons and triples on complementary sets of slopes | PROVEN (pen and paper) | ✅ done | Lemma 3 |
| L2. Reduce triangular maps to the one-digit estimate | PROVEN (pen and paper) | ✅ done | Lemma 4 |
| L3. Pass from arbitrary maps to triangular ones and prove (1) | PROVEN (pen and paper) | ✅ done | (7) and the proof of Theorem 1 |
| L4. Use arithmetic means on the selected square coordinates | PROVEN (pen and paper) | ✅ done | Lemma 5 |
| L5. Bound the remaining sum under the size constraint on $Q$ | PROVEN (pen and paper) | ✅ done | (9) and the proof of Corollary 2 |

Theorem 1 bounds the mean image fraction over a full period of slopes modulo a prime square. Corollary 2 bounds the gain from counting full images under its interval and coordinate size hypotheses.

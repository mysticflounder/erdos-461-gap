# Shifting progressions by differences between repeats in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We study what must happen if $f(n,T)/T\to0$. We sample many positions having one label, then use their pairwise differences to translate a single progression on which every label is large. Almost every entry of the resulting array must have a distinct label in a smaller range.

Let $T\to\infty$ through integers, $n=n(T)\ge0$ be an integer, and use natural logarithms. Put
$$
 L=\log T,\qquad W=\log L,\qquad X_i=s_T(n+i),\qquad
 m_y=\#\{1\le i\le T:X_i=y\}.
$$
For an integer $v$ write $[v]_N$ for its representative in $\{1,\ldots,N\}$ modulo $N$. For positive integer length $N$, integer start $a\ge0$ and real $A>0$ define
$$
 \begin{aligned}
 \mathcal D(N,A)&=\{d\in\mathbb N:N e^{-A}<d\le N e^{-A/2},
             \quad p>e^A\text{ for each prime }p\mid d\},\\
 H_d(a,N)&=\{1\le m\le N:d\mid a+m\}.
 \end{aligned}
$$
Use $H_d=H_d(a,N)$ when the window is understood. Choose $d\in\mathcal D(N,A)$ with probability $|H_d|/\sum_{u\in\mathcal D(N,A)}|H_u|$. This is the law of the first coordinate of a uniform pair $(d,m)$ with $d\in\mathcal D(N,A)$ and $m\in H_d$. Section 1 bounds the denominator below in the ranges we use.

**Theorem 1 (PROVEN, pen and paper).** Suppose $f(n,T)/T\to0$. Take $W=o(A)$, $A=o(W^2)$, a fixed $0<c<1/4$ and $K=\lfloor e^{cA}\rfloor$. Choose $d$ as above for $(a,N)=(n,T)$. Independently of $d$, draw a uniform position $I$ and set $Y=X_I$. Conditional on $Y$, sample $I_1,\ldots,I_K$ independently and uniformly from the positions with label $Y$, independently of $d$.

1. Let $\mathcal F$ be any prescribed nonempty family of $\exp(o(A))$ functions $F:\{1,\ldots,T\}\to\mathbb C$ with $|F|\le1$. They can depend on $T,n,A$ and are fixed before the draws. For each fixed $0<\eta<1/4-c$, with probability $1-o(1)$ the samples are distinct and satisfy
   $$
    \max_{\substack{j\ne k\\F\in\mathcal F}}
    \left|\frac1{|H_d|}\sum_{m\in H_d}F([m+I_j-I_k]_T)
               -\frac1T\sum_{v=1}^T F(v)\right|\le e^{-\eta A}. \tag{1}
   $$
   In particular $H_d$ lies entirely in $\{i:X_i\ge T e^{-A}\}$, while the fraction of each of these translated copies in the same set is $o(1)$ simultaneously with probability tending to one.
2. Partition $[1,T]$ into $\lceil A\rceil$ consecutive blocks of integer positions with sizes differing by at most one. Keep just the sample indices $J$ in a block containing the most samples, breaking ties by the first block. Then $|J|\ge K/\lceil A\rceil$. With probability $1-o(1)$ one may discard a fraction $o(1)$ of the entries of the array
   $$
     m+I_j-I_k,\qquad m\in H_d,\quad j,k\in J,\quad j<k, \tag{2}
   $$
   so that every remaining entry lies in $[1,T]$ and its label lies in $[e^{10A},T e^{-A})$. All these remaining labels are pairwise distinct, including between different columns $(j,k)$.

In part 2 the entries are ordinary integer positions. The discarded fraction may be bounded by a deterministic quantity tending to zero. The theorem uses the [lower scale for the logarithmic gap, Corollary 2](gap-scale.md#preamble). In §2 we also give a mixing estimate for two samples without the assumption on $f$. Section 5 treats a fixed label by working inside its progression of multiples.

### Proof idea

Averaging over $d$ bounds the absolute value of every nonconstant Fourier coefficient of the uniform measure on $H_d$. The absence of small prime divisors of $d$ is used for frequencies near fractions of small denominator. For two samples, the probability of a given nonzero difference is bounded by a divisor count. These facts give (1). To compare labels between two different columns of (2), expose every sample except one occurring only in the second column. A collision requires that last sample to satisfy an additional congruence. Its modulus is large, and we control how much it can share with $Y$.

## 1. The Fourier estimate

Write $e(u)=\exp(2\pi\mathrm i u)$ and $\|u\|=\min_{b\in\mathbb Z}|u-b|$. Let $\nu_d$ denote uniform probability on $H_d$. For $F$ on $\{1,\ldots,N\}$ put
$$
 \widehat\nu_d(k)=\frac{1}{|H_d|}\sum_{m\in H_d}e(km/N),\qquad
 \bar F=\frac1N\sum_{m=1}^N F(m),\qquad
 Z_d(h)=\frac1{|H_d|}\sum_{m\in H_d}F([m+h]_N)-\bar F.
$$

**Lemma 2 (PROVEN, pen and paper).** Let $N\to\infty$, $A\to\infty$, $A=o(\log N)$. Uniformly in integer starts $a\ge0$,
$$
 \sum_{d\in\mathcal D(N,A)}|H_d|\asymp N,\qquad
 \mathbb E_d|\widehat\nu_d(k)|\le\beta=C A^2e^{-A/2}
 \quad (k\not\equiv0\bmod N), \tag{3}
$$
with an absolute $C$. If $|F|\le1$ and $\mu(h)\ge0$ is any fixed weight on the residues $h\bmod N$ then
$$
 \begin{aligned}
  \mathbb E_d\sum_h\mu(h)|Z_d(h)|
      &\le\sqrt\beta\left(N\sum_h\mu(h)^2\right)^{1/2},\\
  \sum_h\mu(h)|\mathbb E_d Z_d(h)|
      &\le\beta\left(N\sum_h\mu(h)^2\right)^{1/2}. \tag{4}
 \end{aligned}
$$

**Proof.** By [Lemma 2 on prime sums and sieving](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), for $N e^{-A}\le x\le N e^{-A/2}$ the count up to $x$ of integers with no prime factor at most $e^A$ is $(1+o(1))xP(e^A)$ uniformly, where
$$
 P(z)=\prod_{p\le z}(1-1/p),\qquad A P(e^A)\longrightarrow c_0>0.
$$
Indeed $\lfloor x\rfloor\ge N^{1/2}$ for large $N$ and $A=o(\log N)$. Partial summation gives
$$
 \sum_{d\in\mathcal D(N,A)}1/d
   = (1+o(1))(A/2)P(e^A)+O(P(e^A))\longrightarrow c_0/2.
$$
Since $|H_d|=N/d+O(1)$, the total rounding error is $O(Ne^{-A/2})$. This proves the first part of (3).

For the second part we bound the sum of the absolute values of the unnormalized exponential sums. Take $\alpha=k/N\notin\mathbb Z$. Split the range of $d$ into $O(A)$ pieces lying in dyadic intervals $(B,2B]$, where $R=N/B$ satisfies $e^{A/2}\le R\le2e^A$. There are coprime integers $b,q$ with
$$
 1\le q\le\lceil4B\rceil,\qquad |\alpha-b/q|\le1/(4Bq).
$$
To see this, place the fractional parts of $j\alpha$ for $0\le j\le\lceil4B\rceil$ into $\lceil4B\rceil$ equal intervals, subtract a pair in one interval, and reduce the resulting fraction. For a single $d$ in the piece write $\ell=|H_d|$. Summing a geometric series with step $d$ bounds the magnitude by
$$
 \min(2R,1/(2\|\alpha d\|)),
$$
using $\ell\le N/d+1$ and $|\sin(\pi u)|\ge2\|u\|$. At a zero denominator use the first bound.

If $q=1$, put $\theta=\alpha-b$. Then $\theta\ne0$, $|\theta d|\le1/2$ and $N\theta$ is integral. As $|d\ell-N|\le d$, the magnitude is at most
$$
 \frac{|\sin(\pi\theta d\ell)|}{|\sin(\pi\theta d)|}
 \le\frac{\pi|\theta|\,|d\ell-N|}{2|\theta|d}\le\pi/2 .
$$
Thus this piece costs $O(B)$.

If $q\ge2$, split $(B,2B]$ into $O(1+B/q)$ consecutive blocks of at most $\lfloor q/2\rfloor$ integers each. Distinct $d,d'$ in a block satisfy $q\nmid d-d'$ and $|d-d'|\le B$. Hence $\|\alpha(d-d')\|\ge 1/q-1/(4q)\ge1/(2q)$. For $q\le e^A$ every $d\in\mathcal D(N,A)$ has $q\nmid d$, so $\|\alpha d\|\ge1/q-2B/(4Bq)=1/(2q)$.

In each block the fractional parts of $\alpha d$ are thus separated by $1/(2q)$ on the circle. Apart from the closest point to zero, the $j$th next closest is at distance at least $j/(4q)$, since an arc of length $2r$ contains at most $1+4qr$ separated points. The remaining terms cost at most a constant times
$$
 \sum_{j=1}^q \min(R,q/j)\ll q\log(2R),
$$
by splitting at $q/R$. The closest point costs $O(q)$ when $q\le e^A$ and $O(R)$ otherwise. Multiplying by the number of blocks, using $q\ll B$ and dividing by $N$, bounds the contribution of this dyadic piece by
$$
 O\left(\frac{\log(2R)}R+\frac{\mathbf1_{\{q>e^A\}}}{q}\right).
$$
This bound also holds for the piece with $q=1$. Summing over the pieces and using the lower bound on the total weight gives (3).

Finally put $\widehat F(k)=N^{-1}\sum_v F(v)e(-kv/N)$. The functions $e(kv/N)$ for $k\bmod N$ are an orthonormal basis for the uniform measure by summation of geometric series. Thus
$$
 Z_d(h)=\sum_{k\ne0}\widehat F(k)\widehat\nu_d(k)e(kh/N),\qquad
 \sum_k|\widehat F(k)|^2\le1.
$$
The average of $|Z_d(h)|^2$ over uniform $h$ and the chosen $d$ is at most $\beta$ since $|\widehat\nu_d(k)|^2\le|\widehat\nu_d(k)|$. Averaging over $d$ first gives $N^{-1}\sum_h|\mathbb E_d Z_d(h)|^2\le\beta^2$ by (3). Cauchy–Schwarz against the weights $\mu$ gives (4). $\square$

## 2. Two occurrences of one label

**Proposition 3 (PROVEN, pen and paper).** Take $(a,N)=(n,T)$, $A\to\infty$, $A=o(L)$ and choose $d$ and two samples $I_1,I_2$ by the sampling rule of Theorem 1. There is no assumption on $f(n,T)$. With $\Delta=I_1-I_2$ and $|F|\le1$,
$$
 \mathbb E\left[\mathbf1_{\{I_1\ne I_2\}}|Z_d(\Delta)|\right]\ll L^{3/2}\sqrt\beta . \tag{5}
$$
Given $d$, choose $M$ uniformly on $H_d$ independently of the samples. Then the total variation distance of $[M+\Delta]_T$ from uniform on the window is at most
$$
 \frac{f(n,T)}T+O(L^{3/2}\beta).
$$

**Proof.** The probability of sampling label $y$ is $m_y/T$. The conditional probability of $I_1=I_2$ is $1/m_y$ for each active $y$, so $\mathbb P(I_1=I_2)=f(n,T)/T$. Let $\mu(h)$ be the probability of $\Delta\equiv h\bmod T$ and $I_1\ne I_2$. For $0<h<T$,
$$
 \mu(h)\le\frac{\tau(h)+\tau(T-h)}{T}, \tag{6}
$$
where $\tau(v)$ counts the positive divisors of $v$. Indeed any contributing label divides the ordinary difference $h$ or $h-T$. For each $I_2$ there is at most one possible $I_1$ in the window with that displacement. Thus each contributing label accounts for at most $(m_y/T)/m_y=1/T$.

Also
$$
 \sum_{v\le T}\tau(v)^2
 \le T\sum_{r\le T}\frac1r\left(\sum_{b\le T}\frac1b\right)^2\ll T L^3 .
$$
To obtain this bound, count ordered pairs of divisors and write them as $ru,rv'$ with $\gcd(u,v')=1$. The number of their common multiples up to $T$ is at most $T/(ruv')$. Dropping the coprimality condition in the upper bound gives the displayed sum. Now $T\sum_h\mu(h)^2\ll L^3$ by (6). The first inequality in (4) gives (5) since $d$ is independent of $\Delta$. For any indicator $F$, the contribution of equal samples to the difference from $\bar F$ has magnitude at most $f(n,T)/T$. Apply the second inequality in (4) to the remaining displacements. Taking the supremum over indicators proves the total variation bound. $\square$

## 3. Simultaneous shifts

We first record the estimates on multiplicities used in Theorem 1. By [Corollary 2 on the logarithmic gap](gap-scale.md#preamble), for each fixed $C_1>0$ we have
$$
 \mathbb P\big(Y<Te^{-C_1 A},\quad m_Y>e^{C_1 A}\big)\longrightarrow1. \tag{7}
$$
In addition, writing $g_y^*=\log(T/y)$ for $1\le y\le T$, we have for every $s\ge0$
$$
 \mathbb P\left(Y\le T,\quad m_Y<
       \frac{T/Y}{(1+g_Y^*)\log^2(2+g_Y^*)e^s}\right)\ll e^{-s}. \tag{8}
$$
Indeed the probability from each label counted here is $m_y/T$. In each unit band $r\le g_y^*<r+1$ the reciprocal sum of possible $y$ is $O(1)$ by integral comparison. Summing the bound on $m_y/T$ uses the convergence of $\sum_{r\ge0}1/((1+r)\log^2(2+r))$. Taking $s=W$ and using $g_y^*\le L$, (7) and (8) give with probability $1-o(1)$
$$
 Y\le T,\qquad m_Y\ge e^{10A},\qquad m_Y\ge(T/Y)e^{-O(W)}. \tag{9}
$$
Here the last estimate means there is a fixed absolute $C_2$ with $m_Y\ge(T/Y)e^{-C_2 W}$ on this event.

**Proof of Theorem 1, part 1.** Given a label satisfying (9), the probability of a repeated sample position is at most $\binom K2/m_Y=o(1)$. Each ordered pair of distinct sample indices has the law used in (5), without conditioning on (9). For simultaneous estimates we use higher moments in (6). For any fixed integer $r\ge2$,
$$
 \sum_{v\le T}\tau(v)^r\le T(1+L)^{2^r-1}.
$$
To see this, encode each ordered list of $r$ divisors of $v$ by a factorization of $v$ into $2^r$ ordered positive factors, one slot for each subset of $\{1,\ldots,r\}$. For every prime of exponent $u$ in $v$, let $u_i$ be its exponent in divisor $i$. For each $1\le j\le u$ place a copy of the prime in the slot $\{i:u_i\ge j\}$, allowing the empty set. The product of all slots containing $i$ recovers divisor $i$. Summing over the first $2^r-1$ factors, the last has at most $T$ divided by their product possible values. The harmonic sum bound proves the inequality.

Let $U$ be a uniform residue modulo $T$ independent of $d$. By (6) we have $\mathbb E[(T\mu(U))^r]\le L^{O_r(1)}$. For each fixed test, the mean square estimate in the proof of Lemma 2 gives $\mathbb P(|Z_d(U)|>e^{-\eta A})\le\beta e^{2\eta A}$. By Hölder's inequality,
$$
 \begin{aligned}
 \mathbb P(I_j\ne I_k,\ |Z_d(I_j-I_k)|>e^{-\eta A})
 &=\mathbb E\left[T\mu(U)\mathbf1_{\{|Z_d(U)|>e^{-\eta A}\}}\right]\\
 &\le L^{O_r(1)}(\beta e^{2\eta A})^{1-1/r}.
 \end{aligned}
$$
Choose $r$ large enough that $(1-1/r)(1/2-2\eta)>2c$, possible by $\eta<1/4-c$. Multiplying this bound by $|\mathcal F|K^2$ gives $o(1)$ since $W=o(A)$. This proves (1). The indicator of $\{i:X_i\ge Te^{-A}\}$ has mean $o(1)$ by (7), and every $m\in H_d$ satisfies $d\mid X_m$ since $d<T$. Adding that indicator to the family proves the last assertion in part 1. $\square$

## 4. Distinct labels in the array

**Proof of Theorem 1, part 2.** Every retained shift has absolute value at most $T/A+1$. Discard $m$ within that distance of either endpoint of the window. Since the spacing in $H_d$ is $d$ and $|H_d|=T/d+O(1)$, the discarded fraction is $O(1/A+1/|H_d|)=o(1)$. The remaining entries of (2) lie in $[1,T]$.

The fraction of positions with label below $e^{10A}$ is $O(A/\sqrt L)=o(1)$. For each $x\le e^{10A}$, the quotients $(n+i)/x$ for multiples of $x$ form an interval of length $T/x+O(1)\ge T^{1/2}$ for large $T$. Label $x$ requires that the quotient have no prime factor at most $e^{\sqrt L}<T$. By [Lemma 2 on prime sums and sieving](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), with $\sqrt L=o(L)$, this counts at most $O(T/(x\sqrt L))$ positions. Sum over $x$. The fraction with labels at least $Te^{-A}$ is $o(1)$ by (7). Using (1) for the indicators of both sets shows that deleting these labels costs a fraction $o(1)$ in every column simultaneously with probability $1-o(1)$. The estimate holds after the block selection because it held for all columns beforehand.

For each fixed nonzero integer $v$ with $|v|\le T$,
$$
 \mathbb P_d(\gcd(d,v)>1)\ll A L e^{-A}. \tag{10}
$$
Every prime $p\mid v$ that can occur in $d$ exceeds $e^A$. In each dyadic interval $(B,2B]$ the reciprocal sum of multiples of $p$ is at most $(2B/p)/B=2/p$. Use $|H_d|\le 2T/d$, (3) and the $O(A)$ dyadic intervals. There are at most $L/\log 2$ prime factors to consider. This proves (10). Since $d$ is independent of the samples and $Y$, with probability tending to one we have (9), all sample positions distinct, and
$$
 \gcd(d,Y)=1,\qquad \gcd(d,I_j-I_k)=1\quad(j\ne k).
$$
Here the union bound costs $O((1+K^2)ALe^{-A})=o(1)$ in (10). Within one column any label appearing at two different remaining entries divides $td$ for $0<|t|\le e^A$, by subtraction. It is coprime to $d$ since $n+m+I_j-I_k\equiv I_j-I_k\bmod d$. Thus that label would be at most $e^A$ and has already been deleted.

We next remove rows where an output label could share a large divisor with $Y$. For $\gcd(d,Y)=1$ and $Y\le T$,
$$
 \frac1{|H_d|}\sum_{m\in H_d}\log\gcd(Y,n+m)
 \le \sum_{p\mid Y}\frac{\log p}{p-1}+\frac{\log Y}{|H_d|}
 \ll W . \tag{11}
$$
Indeed for each prime power $p^j\mid Y$ the fraction of these positions with $p^j\mid n+m$ is at most $p^{-j}+1/|H_d|$. Sum with weights $\log p$. The prime sum up to $L$ is $O(W)$ by [the prime sum estimate](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). The sum above $L$ is $O((\log Y)/L)$, and $|H_d|\ge e^{A/2}-1$ gives $L/|H_d|=o(1)$. Discarding $m$ with $\gcd(Y,n+m)>e^A$ therefore costs a fraction $O(W/A)=o(1)$. For each remaining entry with label $x$,
$$
 \gcd(Y,x)\le e^A
$$
because $Y$ divides every difference $I_j-I_k$ and $x\mid n+m+I_j-I_k$.

Finally compare entries in different columns. Before making the sample-dependent block selection or any deletions, bound the probability that two entries in $[1,T]$ give the same label $x$ with
$$
 x\ge e^{10A},\qquad \gcd(Y,x)\le e^A .
$$
Condition only on $d,Y$ with $Y$ satisfying (9). Fix $m,m'\in H_d$ and two different columns indexed by pairs $j<k$ and $j'<k'$. There is an index of the second pair absent from the first. Reveal all samples except the one at that index. If the first entry is in range its label $x$ is now fixed. For the second entry to have label $x$, the unexposed sample must belong to one prescribed class modulo $x$ since its coefficient is $1$ or $-1$. It already lies in the class $-n$ modulo $Y$. Any two integers satisfying these congruences differ by a multiple of $xY/\gcd(x,Y)$. The unexposed sample is still uniform among $m_Y$ positions. Thus the conditional probability of the collision with these restrictions is at most
$$
 \frac{1+T\gcd(x,Y)/(xY)}{m_Y}
 \le e^{-10A}+e^{-9A+O(W)}.
$$
The union bound over at most $|H_d|^2 K^4\ll e^{(2+4c)A}$ choices of entries gives probability $o(1)$. This estimate applies before conditioning on any event involving the sampled positions. Together with the preceding deletions and the within-column argument it proves part 2. $\square$

## 5. Resampling on the multiples of one label

**Proposition 4 (PROVEN, pen and paper).** Fix an active label $y$ of the original window. Put
$$
 a=\lfloor n/y\rfloor,\qquad
 N=\lfloor(n+T)/y\rfloor-a,\qquad
 B_y=\{1\le b\le N:X_{y(a+b)-n}=y\}.
$$
Suppose $A\to\infty$ and $A=o(\log N)$. Choose $d$ using $(a,N)$, take any integer $b_0$ and any nonempty $B\subseteq B_y$, and choose $b$ uniformly from $B$ independently of $d$. For every fixed $F$ on the quotient window with $|F|\le1$,
$$
 \mathbb E_{d,b}|Z_d(b-b_0)|\le\sqrt{\beta N/|B|}. \tag{12}
$$
The original positions corresponding to $H_d(a,N)$ all have label at least $(T-y)e^{-A}$. The translation by $b-b_0$ in the quotient circle changes the original positions by multiples of $y$.

Under the hypotheses of Theorem 1, with probability $1-o(1)$ over $Y=X_I$, (12) for $y=Y$ has right side at most $\exp((-1/8+o(1))A)$ whenever $|B|\ge e^{-A/4}|B_Y|$.

**Proof.** The shift distribution in (4) is uniform on $|B|$ distinct residues, proving (12). For $m\in H_d(a,N)$, the number $y(a+m)$ is divisible by $yd$. All primes in $yd$ are below $T$ since $y$ is an active label and $d<N\le T$. Hence its label is at least $yd>yNe^{-A}\ge (T-y)e^{-A}$. All original positions in the quotient window are congruent modulo $y$, even if the quotient shift wraps around.

For the last assertion use (7) for every fixed $C_1>0$. This gives $\log N/A\to+\infty$ in probability. Hence one can choose a deterministic $C_3(T)\to\infty$ such that $\log N\ge C_3(T) A$ with probability $1-o(1)$, by taking successive integer thresholds after their failure probabilities are at most the inverse threshold. The estimates of Lemma 2 hold uniformly on this event, since any violating sequence would have $A=o(\log N)$. Also $|B_Y|=m_Y\ge N e^{-O(W)}$ with probability $1-o(1)$ by (9) and $N\le T/Y+1$. Substitution in (12) gives
$$
 \sqrt{\beta N/|B|}\ll A\exp(-A/8+O(W))=\exp((-1/8+o(1))A),
$$
as claimed. $\square$

In particular one can restrict $B$ by a prescribed congruence if the resulting set is large enough for the bound to be useful. When the modulus divides $N$, reduction of the translated quotient to $[1,N]$ preserves the chosen displacement modulo that modulus.

## 6. Completion matrix

| Obligation | Status | Completion | Location |
| --- | --- | --- | --- |
| P1. Total progression weight and averaged Fourier bound | PROVEN (pen and paper) | ✅ done | §1, (3) |
| P2. Weighted mean estimates for a prescribed shift law | PROVEN (pen and paper) | ✅ done | §1, (4) |
| P3. Repeat increments and total variation | PROVEN (pen and paper) | ✅ done | §2 |
| P4. Multiplicities and simultaneous tests | PROVEN (pen and paper) | ✅ done | §3 |
| P5. Block restriction, two label cutoffs and within-column separation | PROVEN (pen and paper) | ✅ done | §4 up to (10) and its application |
| P6. Common factors and separation between columns | PROVEN (pen and paper) | ✅ done | §4, (11) and the last sample |
| P7. The progression of a fixed label | PROVEN (pen and paper) | ✅ done | §5 |
| E1. Elementary prime sums and uniform rough-number estimate | PROVEN (pen and paper) | ✅ done | [Lemma 2 on gap dispersion](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| E2. Small-gap and multiplicity estimates under $f/T\to0$ | PROVEN (pen and paper) | ✅ done | [Corollary 2 on the gap scale](gap-scale.md#preamble) |
| L1. Lean formalization of P1–P7 | CONJECTURED | ⬜ open | No formalization claimed |
| L2. Lean inputs for E1 and E2 | CONJECTURED | ⬜ open | Require verified imports or formal proofs |
| Q1. Uniform linear lower bound for #461 | CONJECTURED | ⬜ open | Theorem 1 concerns a single initial progression |

## 7. Remaining question

The array in Theorem 1 has at most $|H_d|K^2=T^{o(1)}$ entries. To obtain a lower bound of order $T$ by combining the arrays, one would have to control reuse of labels across different initial progressions. In particular, the argument exposing one more sample in §4 does not apply to two copies of the same column on different progressions.

There is a related issue in §5. After choosing a uniform row's label $Y$, choosing a uniform multiple of $Y$ in the original window gives position $i$ the probability
$$
 \frac1T\sum_{\substack{y\mid X_i\\m_y>0}}\frac{m_y}{|H_y(n,T)|}.
$$
This follows by summing the products of the label probability $m_y/T$ and the conditional probability $1/|H_y(n,T)|$ over labels dividing $n+i$. Proposition 4 leaves open how much of this probability can concentrate on the large labels.

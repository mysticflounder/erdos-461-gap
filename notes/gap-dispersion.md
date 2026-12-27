# Dispersion of the logarithmic gap in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement and notes](https://www.erdosproblems.com/461) · [Erdős Problem #461](https://www.erdosproblems.com/461)

**Theorem 1 (gap dispersion, PROVEN, pen and paper).** Fix real numbers $C\ge 1$ and $A\ge 0$. There are positive constants $\delta,y_0,T_0$, depending only on $C,A$, with the following property. Let $T\ge T_0$ be an integer and $L$ a positive integer-valued random variable satisfying
$$
\left|\mathbb P(d\mid L)-\frac1d\right|\le\frac A T
\qquad(1\le d<T,\ d\in\mathbb Z).
\tag{1}
$$
Then for every real $y\ge y_0$,
$$
\mathbb P\left(y\le\log(T/L)\le Cy\right)\le 1-\delta .
\tag{2}
$$
All logarithms are natural. The law of $L$ may have arbitrary weights and support size.

**Application to the question (PROVEN, pen and paper).** Let $n\ge0$ be an integer, take $I$ uniform on $\{1,\ldots,T\}$ and let $L=s_T(n+I)$. For each $d<T$, every prime factor of $d$ is below $T$. Thus $d\mid L$ precisely when $d\mid n+I$. The interval contains either $\lfloor T/d\rfloor$ or $\lceil T/d\rceil$ multiples of $d$, so (1) holds with $A=1$.

If $f(n,T)/T\to0$ along a sequence, then $\log(T/L)$ tends to positive infinity in probability. Indeed, any common label $l$ divides the difference of two positions with that label. For each $b>0$ any label $l\ge bT$ therefore occurs at most $1+1/b$ times, giving
$$
\mathbb P(L\ge bT)\le (1+1/b)f(n,T)/T .
$$
Conversely, at most $bT$ positive integer labels are smaller than $bT$, so $f(n,T)/T\le b+\mathbb P(L\ge bT)$. Hence convergence of the gap to positive infinity in probability would give $f(n,T)/T\to0$ by letting $b$ decrease to zero.

Theorem 1 rules out a gap lying with probability tending to one in any interval $[y,Cy]$ of fixed endpoint ratio with $y\to\infty$. The uniform linear lower bound in Problem #461 remains **CONJECTURED**.

### Relation to the other bounds

The [additional notes](https://www.erdosproblems.com/461#additional-notes) report the bound $f(n,T)\gg T/\log T$ of Erdős and Graham. The [logarithmic atom theorem](logarithmic-atom.md) concerns the distribution of the logarithm after division by $\log T$. The scales in (2) include $y=o(\log T)$. The [fractional divisor-marginal construction](divisor-marginals.md) gives real-weight laws satisfying (1) with $A=0$ for which $L/T\to0$ in probability. Theorem 1 restricts how such laws can approach zero. The proof below is independent of those results.

### Proof idea

If the gap lies in $[y,Cy]$ on almost every outcome, remove from $L$ all prime factors at most $Y=\exp(zy)$, for a large fixed $z$. A remaining divisor $d>T/Y$ with no prime factor at most $Y$ must be the entire remaining part of $L$ on these outcomes. We count such divisors together with any fixed number of prescribed smaller prime factors. The estimates for the total count come from (1).

The outcomes outside the band can contribute many divisors each. We prove that these outcomes must supply a positive fraction of the count even after prescribing arbitrarily many smaller primes. The fraction is uniform in the number prescribed. To use this uniformity, we add a random collection of prescribed primes in the limiting model. Given the combined collection, the original prime factors are a random sample of it. We test the sum of their logarithms with a Lipschitz function. Its conditional expectation approaches its unconditional expectation in mean, uniformly over shifts of the test by a gap in the band. This will contradict the lower bound on the contribution from outside the band.

## 1. Prime sums, a sieve estimate and the scale of the gap

**Lemma 2 (PROVEN, pen and paper).** There is a constant $c>0$ such that
$$
\sum_{p\le X}\frac{\log p}{p}=\log X+O(1),\qquad
P(Y)\log Y\longrightarrow c,\qquad
P(Y)=\prod_{p\le Y}(1-1/p).
\tag{3}
$$
Here and below $p$ runs over primes. If $Y\to\infty$ and $\log Y=o(\log T)$, the fraction of integers with no prime factor at most $Y$ in any interval of $X\ge T^{1/2}$ consecutive positive integers is $(1+o(1))P(Y)$, uniformly in the interval.

**Proof.** The product of primes in $(m,2m]$ divides the central binomial coefficient $\binom{2m}{m}\le4^m$. Hence $\sum_{p\le X}\log p=O(X)$ by dyadic summation. In the prime-power expansion of $\log(\lfloor X\rfloor!)$, powers with exponent at least two contribute at most $X\sum_p\log p/(p(p-1))=O(X)$. Replacing floors by $X/p$ at the primes costs $O(X)$. Integral comparison for the log factorial gives the first estimate of (3). Partial summation gives
$$
\sum_{p\le Y}1/p=\log\log Y+c_0+O(1/\log Y)
\tag{4}
$$
for a real constant $c_0$, since the bounded error in the first estimate is integrated against $1/(t\log^2t)$, which is integrable at infinity. Expanding $\log P(Y)$ proves the second assertion of (3).

Partition the primes up to $Y$ into blocks
$$
Y^{2^{-j-1}}<p\le Y^{2^{-j}},\qquad j=0,1,\ldots
$$
stopping when the upper endpoint is below $2$. Each reciprocal sum is bounded by an absolute constant $A_1$ by (4). For a random integer in the interval, let $N_j$ count its prime divisors in block $j$. Write $I_j=\mathbf1_{\{N_j=0\}}$. Fix a positive even integer $K$. The alternating binomial sum gives
$$
0\le U_j-I_j\le V_j,\qquad
U_j=\sum_{k=0}^{K+2j}(-1)^k\binom{N_j}{k},\qquad
V_j=\binom{N_j}{K+2j+1}.
$$
Indeed, for $N_j>0$ the even partial sum is $\binom{N_j-1}{K+2j}$, bounded by $V_j$. Taking products and telescoping gives
$$
0\le\prod_jU_j-\prod_jI_j\le\sum_jV_j\prod_{\ell\ne j}U_\ell .
$$
Each product involving only $U$ and $V$ expands over squarefree integers at most $Y^{2K+6}$, since $\sum_{j\ge0}(K+2j+1)2^{-j}=2K+6$. Each coefficient has absolute value at most one by the disjointness of the blocks. The average of each product differs by $O(Y^{2K+6}/X)$ from its expectation for independent prime hits of probabilities $1/p$. There are $O(1+\log\log Y)$ products to estimate.

In the independent model $\mathbb E I_j\ge e^{-2A_1}$ by $\log(1-1/p)\ge-2/p$, and $\mathbb E V_j\le A_1^{K+2j+1}/(K+2j+1)!$ by expanding the binomial coefficient. Put
$$
R_K=e^{2A_1}\sum_{j\ge0}\frac{A_1^{K+2j+1}}{(K+2j+1)!}.
$$
Independence of the blocks gives $1\le\mathbb E\prod_j U_j/P(Y)\le e^{R_K}$ and $\mathbb E\sum_j V_j\prod_{\ell\ne j}U_\ell/P(Y)\le R_K e^{R_K}$. For each fixed $K$ the total error from interval counting is $o(P(Y))$, by (3) and $Y=T^{o(1)}$. Letting $K$ tend to infinity proves the sieve estimate. $\square$

**Reduction to $y=o(\log T)$ (PROVEN, pen and paper).** If Theorem 1 fails for fixed $C,A$, then taking $T_0=y_0=j$ and $\delta=1/j$ gives a sequence with $T,y\to\infty$ and probability in (2) tending to one. Suppose $y\ge\lambda\log T$ along a subsequence, for some $0<\lambda<1$. Choose an integer $k$ large enough that $(1-\lambda)/k<1/(k+1)$ and numbers
$$
\frac{1-\lambda}{k}<a<b<\frac1{k+1}.
$$
Let $N$ count the primes in $(T^a,T^b]$ dividing $L$. For $1\le j\le k+1$ its falling factorial $(N)_j=N(N-1)\cdots(N-j+1)$ counts ordered selections of distinct primes. Their products are below $T$, so (1) gives a total error at most $AT^{jb-1}=o(1)$. The reciprocal main term tends to $\log(b/a)^j$ by (4), with coincident primes negligible since $\sum_{p>T^a}1/p^2\to0$. In particular $\mathbb E N^{k+1}=O(1)$ and $\mathbb E(N)_k$ tends to a positive constant. Hölder's inequality applied to $N^k\mathbf1_{\{N\ge k\}}$ bounds $\mathbb P(N\ge k)$ away from zero. On this event $L\ge T^{ka}>T^{1-\lambda}$, so the gap is below $y$. This contradiction proves $y=o(\log T)$ on the assumed sequence.

## 2. The logarithms of the small prime factors

In the rest of the proof take this sequence, fix $z>0$, and write
$$
Y=\exp(zy),\qquad x_p=\frac{\log p}{y},\qquad
B_T=\sum_{p\le Y}v_p(L)x_p,\qquad H_T=\frac{\log(T/L)}{y}.
$$
Here $v_p(L)$ is the exponent of $p$ in $L$. Let $\Pi_T$ consist of one mark $x_p$ per distinct prime $p\le Y$ dividing $L$. Call an outcome good when $1\le H_T\le C$ and exceptional otherwise.

**Lemma 3 (PROVEN, pen and paper).** The marks $\Pi_T$ converge on compact subintervals of $(0,z]$ to a Poisson point process $\Pi$ of intensity $dx/x$. This means that counts on disjoint subintervals are independent Poisson variables with means equal to the integrals of $dx/x$. Jointly with the marks,
$$
B_T\ \longrightarrow\ B(\Pi)=\sum_{x\in\Pi}x
\quad\text{in distribution}.
$$
The law of $B(\Pi)$ has constant density $c/z$ on $(0,z)$.

**Proof.** For disjoint subintervals bounded away from zero, expand the joint factorial moments of the counts. At total order $k$ all products are at most $Y^k<T$ eventually, with error at most $AY^k/T=o(1)$ by (1). Formula (4) gives the required product of powers of the means, as in §1. These moment bounds give tightness of the counts and preserve every fixed moment on subsequences by the next higher moment bound. The limiting factorial moments determine the count law. Indeed, expanding $\prod_j(1+t_j)^{N_j}$ for $t_j\ge0$ by nonnegative sums gives the exponential generating function of the independent Poisson counts, finite in a neighborhood of zero. This establishes convergence of the count vectors. Approximating positions on finer partitions then gives convergence of the point configurations on each compact interval. All fixed count moments there remain bounded.

Repeated prime factors with $\exp(\epsilon y)<p\le Y$ occur with probability at most $\sum_{p>\exp(\epsilon y)}1/p^2+AY/T=o(1)$, since $Y^2<T$ eventually. For $0<\epsilon<z$, the mean contribution from primes $p\le\exp(\epsilon y)$ and their powers $p^k<T$ is at most
$$
\frac1y\sum_{p\le\exp(\epsilon y)}\frac{\log p}{p-1}
+O_A\left(\frac{\exp(\epsilon y)\log T}{Ty}\right)
\le \epsilon+o(1)
$$
by (3). For each $p\le Y$ its largest power strictly below $T$ is at least $T/p$. By testing these smaller powers in (1), the probability that any $p\le Y$ has a power at least $T$ dividing $L$ is at most $\sum_{p\le Y}(p+A)/T=o(1)$. The limiting mean sum below $\epsilon$ is $\int_0^\epsilon x\,dx/x=\epsilon$. Truncating at $\epsilon$, then letting $\epsilon$ decrease to zero, proves the joint convergence.

To identify the law of $B(\Pi)$ we may use the same limit for an auxiliary integer uniform on $\{1,\ldots,T\}$, which satisfies (1) with $A=1$. Fix $0<a<b<z$. Every integer $m$ between $\exp(ay)$ and $\exp(by)$ has all prime factors at most $Y$. The small part of the auxiliary integer equals $m$ precisely when the integer is divisible by $m$ and the quotient avoids all primes up to $Y$. The conditional quotient interval has length $T/m+O(1)$. Lemma 2 gives probability $(1+o(1))P(Y)/m$ for this exact small part, uniformly in $m$. Summing gives $c(b-a)/z+o(1)$. Applying this calculation to step approximations of continuous functions supported in $(0,z)$ identifies the density there. $\square$

## 3. Counting divisors with prescribed smaller factors

Clip $H_T$ to $[1,C]$ on exceptional outcomes, whose probability tends to zero. Pass to a subsequence on which the clipped value and the marks converge jointly to $(H,\Pi)$, with $H\in[1,C]$. Such a subsequence exists by compactness. One may list the marks in decreasing order padded with zeros and use the compact metrizable product $[1,C]\times[0,z]^{\mathbb N}$. The count bounds in Lemma 3 exclude infinitely many limiting marks above any positive cutoff, and the count laws identify the process on each compact subinterval. The truncation argument of Lemma 3 also gives joint convergence with $B_T$. We allow arbitrary dependence between $H$ and $\Pi$.

Call a positive integer $d$ rough if all its prime factors exceed $Y$, and put $u=\log(T/d)/y$. For $k\ge0$ use ordered tuples $S=(x_1,\ldots,x_k)$ of distinct marks, with all orders allowed. Write
$$
s=\sum_{j=1}^k x_j,\qquad d\mu_k(S)=\prod_{j=1}^k\frac{dx_j}{x_j}.
$$
The empty tuple has sum zero and measure one. The region of interest is
$$
0<x_j<z,\qquad s<u<z .
\tag{5}
$$
An incidence consists of a rough divisor $d$ of $L$ and an ordered tuple $S$ of distinct marks in $\Pi_T$. We use the expected counting measure on $(u,S)$, so each outcome contributes once per incidence, weighted by its probability.

**Lemma 4 (PROVEN, pen and paper).** On (5) the incidence measures converge against continuous compactly supported tests to
$$
d\nu_k(u,S)=\frac c z\, du\,d\mu_k(S).
\tag{6}
$$
The limiting measure from good outcomes acts on such a test $F$ by
$$
\mathbb E\sum_{S\subseteq\Pi}^{\mathrm{ordered},\,k} F(B(\Pi)+H,S).
\tag{7}
$$

**Proof.** On a compact subset of (5), $u-s\ge a$ for some fixed $a>0$. For the small primes $p_j$ giving the marks in $S$, the tested product is $d\prod_jp_j\le T\exp(-ay)$. Each integer product occurs with at most $k!$ assignments, since its primes at most $Y$ determine the tuple up to order. By (1) the total error before multiplication by the supremum of the test is at most $Ak!\exp(-ay)$. The reciprocal main terms factor over $d$ and the small primes.

For a fixed $[a',b']\subset(0,z)$, the sum of $1/d$ over rough $d$ with $a'\le u\le b'$ tends to $c(b'-a')/z$. In fact the endpoints for $d$ are $T\exp(-b'y)$ and $T\exp(-a'y)$, both larger than $T^{1/2}$ eventually. Partial summation of the cumulative sieve estimate in Lemma 2 gives $P(Y)(b'-a')y+o(1)$, since its relative error is uniform throughout this range. The prime reciprocal measures tend to $dx/x$ by (4), with repeated primes negligible. Approximation by boxes proves (6).

On a good outcome $L<T$. If a rough divisor $d>T/Y$ omitted any prime factor above $Y$, including an additional copy of a prime already in $d$, then $L>dY>T$. Thus $d$ must be the entire product of powers at primes above $Y$ in $L$. For that product,
$$
u=\frac{\log(T/L)}{y}+\frac{\log(L/d)}{y}=H_T+B_T .
$$
This identifies every good incidence in (5). On a compact support the number of tuples is bounded by the $k$th power of a count on a compact mark interval. The higher moment bounds of Lemma 3 give uniform integrability. Hence the expectation for the good incidences converges to (7), since including clipped exceptional outcomes in the expression for this single product changes it by $o(1)$. The actual incidence count on an exceptional outcome can be much larger. $\square$

By subtracting (7) from (6), we obtain a nonnegative limiting measure for the exceptional incidences, bounded above by $\nu_k$. Write its density relative to $\nu_k$ as $D_S(v)$, where
$$
v=u-s .
$$
The density exists by absolute continuity and is defined up to a null set. We have $0\le D_S(v)\le 1$. For $v<1$ the good measure is zero because $H\ge1$ and $B(\Pi)\ge s$ in (7). Thus $D_S(v)=1$ almost everywhere in this range.

## 4. A uniform lower bound for the exceptional incidences

**Lemma 5 (PROVEN, pen and paper).** For each $V>1$ there is $\kappa(V)>0$, independent of $z$ and the tuple length $k$, such that
$$
D_S(v)\ge\kappa(V)
\quad\text{for almost every }(S,v)\text{ with }0<v<V,\quad s+v<z.
\tag{8}
$$
One can take $\kappa(V)\ge\exp(-A_2V)$ for an absolute $A_2>0$.

**Proof.** Suppose the bound holds for every $k$ with constant $\kappa$ on $0<v<\beta$. The initial values are $\beta=\kappa=1$. For $\beta<v<3\beta/2$, count additional distinct prime hits with marks in $(0.36v,0.45v)$, excluding the prescribed ones. Denote the count by $N$ and put $\lambda=\log(0.45/0.36)$.

Let $w$ be any nonnegative continuous weight supported on a compact subset of this band in (5). Use $\int_T$ for integration over the original incidences, with their probability weights. Appending one mark $x$ leaves $0<v-x<\beta$. Thus the induction hypothesis at length $k+1$ gives
$$
\lim_{T\to\infty}\int_T wN\mathbf1_{\mathrm{exceptional}}
\ \ge\ \kappa\lambda\int w\,d\nu_k .
$$
Appending two marks still leaves $v-x-x'>0$. Applying (6) to the one-mark and two-mark counts in $N^2=N+N(N-1)$ gives
$$
\lim_{T\to\infty}\int_T wN^2=(\lambda+\lambda^2)\int w\,d\nu_k .
$$
The extra marks lie in compact subintervals bounded away from zero. The moving endpoint equalities have zero measure in (6) and hence also in the limiting exceptional measure. Approximating the interval indicators by continuous functions justifies both limits.

By Cauchy–Schwarz,
$$
\left(\int_T wN\mathbf1_{\mathrm{exceptional}}\right)^2
\le \left(\int_T w\mathbf1_{\mathrm{exceptional}}\right)\left(\int_T wN^2\right).
$$
Passing to the limit gives $\int wD_S(v)\,d\nu_k\ge\kappa^2\lambda(1+\lambda)^{-1}\int w\,d\nu_k$. Testing all such weights yields the same lower bound for $D_S(v)$ almost everywhere on the band. The endpoints are null. Iteration proves (8).

For the exponential estimate use a different interval in each step. At step $j\ge0$ let $\eta=1/(j+2)^2$ and replace the range multiplier $3/2$ by $2-\eta$. Use the extra-mark interval
$$
\big((1/2-\eta/8)v,\ (1/2-\eta/16)v\big).
$$
The one-mark residual is below $\beta$ since $(1/2+\eta/8)(2-\eta)<1$, and the two-mark residual stays positive. The integral of $dx/x$ over the interval is at least $\eta/8$, by dividing its length by its upper endpoint. The new lower bound is therefore at least the square of the previous one times $\eta/16$. After $j$ steps the negative logarithm of this bound is $O(2^j)$ because $\sum_{\ell\ge0}2^{-\ell}\log(\ell+2)$ converges. The covered range has length at least a positive constant times $2^j$ because $\prod_{\ell\ge0}(1-1/(2(\ell+2)^2))>0$. Taking the first step reaching $V$ proves the exponential estimate. $\square$

## 5. Inserting prescribed marks

For a configuration $\Lambda$, write $H(\Lambda)$ for a draw from the conditional law of $H$ given $\Pi=\Lambda$. Each draw uses only $\Lambda$ and independent randomness. One can construct this law by taking the densities of the measures $\mathbb P(\Pi\in\cdot,\ H\le r)$ relative to the law of $\Pi$ for rational $r$. Outside a single null set the densities are nondecreasing in $r$, vanish below $1$ and equal one above $C$. Taking their right limits gives the conditional distribution function, by continuity of the probabilities from above. Assign any law on $[1,C]$ on the null set.

Fix $V>C+2$, set $\kappa=\kappa(V)$ and take $z>V$. Choose a nonnegative Lipschitz function $g\le1$ supported on a compact subinterval of $(C,V)$ with $J=\int g(t)\,dt>0$, for instance a triangular function on $[C+1,C+2]$. Let $\Pi'$ be a Poisson process of intensity $dx/x$ on $(0,V]$.

**Lemma 6 (PROVEN, pen and paper).** For every $k$ and almost every $S$ with $s<z-V$,
$$
\mathbb E g\big(B(\Pi')+H(\Pi'+S)\big)
   \le (1-\kappa)cJ/V .
\tag{9}
$$
Addition of an ordered tuple here means adjoining its points to the configuration.

**Proof.** For nonnegative functions of a Poisson configuration and an ordered selection of $k$ distinct marks, the expected sum over selections equals the integral against $d\mu_k(S)$ of the expectation with $S$ adjoined to an independent copy of the process. To see this first require the selected marks to lie in an interval bounded away from zero. Conditional on the count $m$ there, the points are independent with density proportional to $dx/x$. The $(m)_k$ choices cancel the factorial in the Poisson probability $e^{-a}a^m/m!$ down to $(m-k)!$, where $a$ is the intensity measure of the interval. This leaves the original Poisson law for the unselected points and the factor $d\mu_k(S)$ for the selection. The process outside the interval is independent. Exhaustion proves the identity on $(0,z]$.

Apply this identity to (7) with the test $g(u-s)$ multiplied by any nonnegative continuous function of $S$ compactly supported in $s<z-V$ and $0<x_j<z$. The good measure is at most $(1-\kappa)\nu_k$ there by (8). Subtracting $s$ from $B(\Pi+S)$ leaves $B(\Pi)$. Consequently for almost every such $S$,
$$
\mathbb E g\big(B(\Pi)+H(\Pi+S)\big)\le (1-\kappa)cJ/z .
$$
This also holds directly for the empty tuple. The expression vanishes if the residual process $\Pi$ contains any mark above $V$. The probability of no such mark is $\exp(-\int_V^z dx/x)=V/z$, and conditionally the residual process has law $\Pi'$. Dividing by $V/z$ proves (9). $\square$

## 6. Recovering the sum of the original marks

**Lemma 7 (PROVEN, pen and paper).** Take $0<\epsilon<V$ and let $S$ be an independent Poisson process of intensity $m\,dx/x$ on $(\epsilon,V]$, with its points put in random order. Write $K_g$ for the Lipschitz constant of $g$. Then
$$
\mathbb E g\big(B(\Pi')+H(\Pi'+S)\big)
\ge cJ/V-2K_g\epsilon-o_{m\to\infty}(1)
\tag{10}
$$
for each fixed $\epsilon$, uniformly in $z$ and in the conditional law used to draw $H$ on $[1,C]$.

**Proof.** Let $\Lambda$ be the combined configuration of $\Pi'$ and $S$ above $\epsilon$. The process $\Lambda$ has intensity $(m+1)dx/x$ there. Conditional on $\Lambda$, the points coming from $\Pi'$ are selected independently with probability $1/(m+1)$. Indeed, on any subinterval the two independent Poisson counts conditioned on their sum split binomially with this probability, and their conditional point densities agree. This gives the independent assignments by conditioning on the locations. The assignments are independent of the marks below $\epsilon$ and, given $\Lambda$ and those smaller marks, independent of the draw of $H$. Only the combined configuration is used in that draw.

Let $W$ be the sum of the selected points above $\epsilon$. For fixed $h\in[1,C]$, put
$$
Q_h(\Lambda)=\mathbb E\big[g(W+h)\mid\Lambda\big],\qquad
q_h=\mathbb E g(W+h).
$$
We claim $\operatorname{Var} Q_h(\Lambda)\to0$. Make two independent selections given $\Lambda$, with sums $W_1,W_2$. The covariance of $g(W_1+h)$ and $g(W_2+h)$ equals the variance in the claim by conditional independence. The points selected twice have expected count $\log(V/\epsilon)/(m+1)$. The two sets of points selected exactly once, one for each selection, are independent Poisson processes of intensity $\frac{m}{m+1}dx/x$. This splitting follows by multiplying the multinomial assignment probabilities by the Poisson count probabilities, which factor over the categories. Removing the twice-selected points changes the two evaluations only on an event of probability at most $\log(V/\epsilon)/(m+1)$. Since $g$ is bounded, their covariance tends to zero.

Both $Q_h$ and $q_h$ are Lipschitz in $h$ with constant $K_g$. For a fixed finite net in $[1,C]$ the expected maximum of $|Q_h-q_h|$ over the net tends to zero by the variance bound. Every $h$ differs from some net point by at most the mesh size, so refining the net gives
$$
\mathbb E\sup_{h\in[1,C]}|Q_h(\Lambda)-q_h|\longrightarrow0 .
$$
Conditional on the combined configuration and on $H$, the assignments above $\epsilon$ still have the stated independent law. The last display therefore gives
$$
\mathbb E g(W+H(\Pi'+S))\ge\inf_{h\in[1,C]}q_h-o_{m\to\infty}(1).
$$
The sum of the residual marks below $\epsilon$ has expectation $\epsilon$. Restoring this sum both on the left and inside $q_h$ costs at most $2K_g\epsilon$. Lemma 3 for $z=V$ gives, for every $h\in[1,C]$,
$$
\mathbb E g(B(\Pi')+h)=\frac c V\int_0^V g(t+h)\,dt=\frac{cJ}{V}.
$$
The support of $g$ is contained in $(C,V)$, so no part of its integral is lost. This proves (10). $\square$

**Proof of Theorem 1 (PROVEN, pen and paper).** For the random $S$ of Lemma 7, the tuple at each positive length has a density with respect to $\mu_k$. Its expected sum is $m(V-\epsilon)$. The empty tuple is covered by Lemma 6. Thus (9), averaged over these tuples and using $g\le1$ on the event $s\ge z-V$, gives
$$
\mathbb E g\big(B(\Pi')+H(\Pi'+S)\big)
\le (1-\kappa)cJ/V+\frac{mV}{z-V}.
\tag{11}
$$
We may first choose $\epsilon$ so that $2K_g\epsilon<\kappa cJ/(4V)$, then $m$ so that the error tending to zero in (10) is below $\kappa cJ/(4V)$, then $z$ so that $mV/(z-V)<\kappa cJ/(4V)$. These choices are possible because $\kappa$ depends only on $V$, and the errors in (10) are uniform in $z$ and in the conditional law. For this fixed $z$ take the joint subsequence of §3. The bounds (10) and (11) contradict each other on its limiting distribution. This rules out the sequence from §1 and proves (2). $\square$

## 7. Completion matrix

The proof is by pen and paper. The comparison results in the preamble supply no premises for Theorem 1.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| O1 | Interval divisor counts and the implication of a vanishing distinct fraction for the gap | PROVEN (paper) | ✅ done | Preamble |
| O2 | Prime reciprocal estimates and the rough-number sieve | PROVEN (paper) | ✅ done | Lemma 2 |
| O3 | A concentration sequence must have $y=o(\log T)$ | PROVEN (paper) | ✅ done | §1, factorial moments |
| O4 | Small prime marks, control of prime powers and the density of their limiting sum | PROVEN (paper) | ✅ done | Lemma 3 |
| O5 | Joint subsequence, total incidence measure and uniqueness on good outcomes | PROVEN (paper) | ✅ done | §3, Lemma 4 |
| O6 | Exceptional incidence density bounded below uniformly in the prescribed tuple length | PROVEN (paper) | ✅ done | Lemma 5 |
| O7 | Conditional law and Poisson insertion for each tuple length | PROVEN (paper) | ✅ done | §5, Lemma 6 |
| O8 | Independent selection given the union and uniform control of translates | PROVEN (paper) | ✅ done | Lemma 7 |
| O9 | Contradiction and uniform dispersion for all sufficiently large $T,y$ | PROVEN (paper) | ✅ done | §6, (10)–(11) |
| O10 | Uniform linear lower bound on $f(n,T)$ | CONJECTURED | ⬜ open | Erdős Problem #461 |

## 8. Scope and next questions

Theorem 1 is **PROVEN (pen and paper)** for every law satisfying (1). The exponential estimate in Lemma 5 concerns the density of exceptional incidences. The final probability bound in Theorem 1 is qualitative.

1. Can the positions of the multiples of different divisors in a single interval force positive mass on gaps bounded above by an absolute constant? By the spacing calculation in the preamble, such a bound would settle the question.
2. Which distributions spread over many gap sizes can arise for actual intervals? The [fractional model](divisor-marginals.md) allows the gap to tend to infinity in probability under (1) alone. The interval imposes the additional requirement that all the divisor tests arise from the same consecutive integers.

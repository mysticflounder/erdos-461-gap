# A necessary logarithmic atom for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461, statement and additional notes](https://www.erdosproblems.com/461)

Write $T\ge2$ for the integer window length, $n\ge0$ for its integer start and $I$ for a uniform position in $\{1,\ldots,T\}$. For real $u>0$ put
$$
s_u(m)=\prod_{p<u}p^{v_p(m)},\qquad
S_{T,\theta}=\frac{\log s_{T^\theta}(n+I)}{\log T},\qquad S_T=S_{T,1}.
$$
Here $p$ runs over primes, $v_p$ counts multiplicity and logarithms are natural.

**Theorem 1 (PROVEN, pen and paper).** For each fixed $0<\theta\le1$ there is a $d_\theta>0$ with the following property. Along every sequence $T\to\infty$ with arbitrary starts $n=n(T)$ satisfying
$$
\mathbb P(S_T>1)\longrightarrow0, \tag{1}
$$
we have, for **every** $\epsilon>0$,
$$
\liminf_{T\to\infty}\mathbb P(1-\epsilon\le S_{T,\theta}\le1)\ \ge\ d_\theta. \tag{2}
$$
Every weak limit along a subsequence of these laws of $S_{T,\theta}$ has mass at least $d_\theta$ at $1$. In particular the conclusions hold along any sequence with $f(n,T)/T\to0$.

The [additional notes](https://www.erdosproblems.com/461#additional-notes) report the bound $f(n,T)\gg T/\log T$ of Erdős and Graham. The question asks for an absolute positive lower bound on $f(n,T)/T$. It remains open. Theorem 1 gives a necessary condition on a sequence that would disprove such a bound. The constant in (2) is independent of $\epsilon$. The starting points in (1) have no size or congruence restrictions.

For comparison, [Foundation-0, *Proofs for Erdős #461*, §3, Theorem 1](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md) gives $\mathbb P(S_{T,\theta}\ge1-\epsilon)\ge c(\epsilon,\theta)>0$ uniformly in $n$ for fixed $0<\epsilon\le1/2$ and $0<\theta<1$ and sufficiently large $T$. That estimate has no hypothesis (1). Its constant may depend on $\epsilon$. The proof below is independent of that result.

**Threshold criterion (PROVEN, pen and paper).** For every $c>0$,
$$
\mathbb P(s_T(n+I)\ge cT)\le (1+1/c) f(n,T)/T,\qquad
f(n,T)/T\le c+\mathbb P(s_T(n+I)\ge cT).
$$
Indeed, positions with a common value $s$ are multiples of $s$ after translation by $n$, so they are at least $s$ apart. At most $cT$ distinct positive integers lie below $cT$. These facts prove the two bounds, respectively. Thus $f(n,T)/T\to0$ forces $s_T(n+I)/T\to0$ in probability, which implies (1). Conversely, convergence to zero in probability forces $f(n,T)/T\to0$ by letting $c\downarrow0$. Any failure of the uniform conjecture gives a sequence with $f(n,T)/T\to0$ and necessarily $T\to\infty$, since $f\ge1$.

The distinction between the scales matters. For example $\log(T/\log T)/\log T\to1$ while $(T/\log T)/T\to0$. This numerical comparison makes no claim about the existence of windows with that behavior.

## 1. The geometric statement

A list $x$ is a finite set of distinct positive real numbers written as $x_1>\cdots>x_k>0$. Write $\sigma(x)=\sum_i x_i$. Our measure $\mu$ is $\prod_i dx_i/x_i$ on each such ordered simplex, summed over dimensions, with unit mass at the empty list. A **ternary row** in dimension $k$ is a vector in $\{-1,0,1\}^k$. We call $v\cdot x$ its signed sum.

**Theorem 2 (PROVEN, pen and paper).** Fix $0<\theta\le1$. There are $d_\theta>0$, $H_j\downarrow0$, $\eta_j\downarrow0$ with $0<\eta_j<1/8$, and families $D_j$ of nonempty lists of measure $\mu(D_j)\ge d_\theta$ such that

1. $1-H_j<\sigma(x)<1-H_j/2$ and $2H_j<x_i<\theta$ for every coordinate.
2. The ternary rows with $|v\cdot x|<\eta_j H_j$ span $\mathbb R^k$.
3. For every $z\in[-H_j,H_j]$ there is a ternary row with $|v\cdot x-z|<\eta_j H_j$.

Each $D_j$ is a finite union of disjoint half-open product boxes. Within each box the coordinate intervals have disjoint closures. The three properties hold on its closure, with a fixed spanning family in property 2.

Here is how the geometric statement enters the arithmetic argument. At an exponent list $x$ with $\sigma(x)<1$, the product of primes of sizes $T^{x_i}$ lies below $T$. Property 2 supplies integer multiplicity vectors on both sides of the all-ones vector while keeping the corresponding products below $T$. In §6 these give a moment bound for the number of lists at a position, allowing removal of the exceptional positions in (1). Property 3 permits additional primes to be counted on the remaining logarithmic scale. Theorem 3 in §7 describes their limiting law.

## 2. Signed sums and their local second moments

Take independent counts $N_l$ for $l\ge0$ with $\mathbb P(N_l=m)=e^{-1}/m!$ for $m\ge0$. Given the counts, take $N_l$ independent labeled samples from $(e^{-l-1},e^{-l}]$ with probability density $dx/x$, independently across shells. Enumerate these samples $X_i$ in shell order. We use the almost sure count estimate
$$
\sum_{0\le l<m}N_l=m+o(m). \tag{3}
$$
For this and later laws of large numbers the variables are independent and identically distributed with finite fourth moment. For centered variables $V_i$ the fourth moment of their sum through $m$ is $m\mathbb E V_1^4+3m(m-1)(\mathbb E V_1^2)^2$. The probability of deviation by more than $\epsilon m$ is therefore summable in $m$. The union bound on tails, then a countable sequence $\epsilon\downarrow0$, gives the assertion. In particular $N_l=O_N(1+l)$ for a fixed count sequence satisfying (3), so $\sum_i X_i<\infty$.

Let $J_m$ be the coordinates in shells $l<m$, let $h=e^{-m}$ and write $X^{(m)}$ for $X$ restricted to $J_m$ and padded with zeros. Independently choose digits $\xi_i$ uniformly in $\{-1,0,1\}$. For fixed $X$ put
$$
L=\sum_i X_i\xi_i,\quad L_m=\sum_{i\in J_m} X_i\xi_i,\quad
\beta=\mathbb E_\xi\xi_i^2=2/3,\quad W(w)=\sum_i w_i\xi_i\quad(w\in\ell^2).
$$
The last series converges in mean square by independence. For $a>0$ and $y\in\mathbb R$ set
$$
z=\frac{L_m-y}{ah},\qquad Q=\frac{\mathbf1_{\{|z|<1\}}}{2ah}.
$$
On the real Hilbert space $\mathbb R\oplus\ell^2\oplus\mathbb R$ define
$$
G_{m,a}(y)[r,w,u]
=\mathbb E_\xi Q\left(r+\sum_{i\in J_m} w_i\xi_i+uz\right)^2
+\beta(\mathbb E_\xi Q)\sum_{i\notin J_m} w_i^2.
$$
For a bounded quadratic form we use the operator norm of its associated symmetric operator.

**Lemma 2.1 (PROVEN, pen and paper).** For almost every $X$, the law of $L$ has a square-integrable density $g$. There is a deterministic subsequence $m\to\infty$ such that for almost every $X$ and then almost every $y$, simultaneously for every positive rational $a$,
$$
G_{m,a}(y)\ \longrightarrow\ G(y),\qquad
G(y)[r,w,u]=g(y)\mathbb E_\xi[(r+W(w))^2\mid L=y]+g(y)u^2/3 \tag{4}
$$
in operator norm. The limit differs from $\beta g(y)$ times the identity by a compact operator. On the same subsequence, for every rational $\alpha<\gamma$,
$$
h^{-1}\mathbb P_\xi(\alpha h<L_m-y<\gamma h)\longrightarrow(\gamma-\alpha)g(y). \tag{5}
$$
In (4) one first takes versions for finitely supported $w$ using the countably many coordinate moments. The quadratic form on arbitrary $w$ is their continuous extension. For each fixed $w$ it gives the indicated conditional moment almost everywhere.

**Proof.** Condition first on counts satisfying (3). For a finite signed measure $\nu$ use $\widehat\nu(t)=\int e^{ity}\,d\nu(y)$. The single-digit factor is $\phi(t)=(1+2\cos t)/3$. For $X_i$ in shell $l$,
$$
\mathbb E_X|\phi(tX_i)|^2\le 1/3+C e^l/|t|.
$$
The constant Fourier coefficient of $|\phi|^2$ is $1/3$. Integrating each nonconstant exponential against $dx/x$ by parts gives the stated error. Choose $A_0$ so large that $q=1/3+C e^{-A_0}<e^{-1}$. In the product over $J_m$, retain shells $l<\min(m,\log|t|-A_0)$ and bound other factors by one. Independence gives, even after deleting any two factors,
$$
\mathbb E_X\left|\prod_{i\in J_m\setminus E}\phi(tX_i)\right|^2
\le C_N(1+\min(|t|,e^m))^{-1-\delta},\qquad \#E\le2, \tag{6}
$$
where $0<\delta<-\log q-1$. Indeed the number retained through $s$ shells is $s+o(s)$, so $q^{s+o(s)-2}\le C_N e^{-(1+\delta)s}$. Rounding the shell threshold and bounded frequencies cost a constant. This also proves (6) for $m=\infty$ with all coordinates included.

Consider a vector of measures in the variable $L_m$, weighted respectively by
$$
1,\qquad \xi_i,\qquad \xi_i^2-\beta,\qquad \xi_i\xi_j\ (i\ne j).
$$
Use indices in $J_m$ and pad with zeros. Let $B_m(t)$ be the vector of their Fourier transforms with sum-of-squares norm, counting all ordered pairs. Define $B_\infty$ using $L$. Each marked coordinate contributes a centered factor of size at most $C\min(1,|t|e^{-l})$ by subtracting the constant term from the exponential. The sum of squares of these bounds over coordinates is $O_N(1+\log(2+|t|))$. Up to $\log|t|$ use (3), and beyond it sum the geometric tail with $N_l=O_N(1+l)$. Removing the one or two marked factors in (6) now gives
$$
\mathbb E_X\|B_m(t)\|^2
\le C_N(1+\log(2+|t|))^2(1+\min(|t|,e^m))^{-1-\delta}. \tag{7}
$$
At each fixed $t$ the centered bounds are square summable uniformly in the locations in their shells. Coordinatewise convergence from $L_m\to L$ thus gives convergence $B_m(t)\to B_\infty(t)$ also in mean square over those locations.

For clarity, the Fourier fact used here is that if $\widehat\nu\in L^2$, then $\nu$ has a density of squared $L^2$ norm $(2\pi)^{-1}\int|\widehat\nu|^2$. To see this, convolve with the centered Gaussian density $k_s$ of variance $s>0$. Integrating products of two Gaussian densities gives
$$
\langle k_s*\nu,k_r*\nu\rangle
=\iint k_{s+r}(x-y)\,d\nu(x)\,d\nu(y)
=\frac1{2\pi}\int e^{-(s+r)t^2/2}|\widehat\nu(t)|^2\,dt .
$$
The last identity uses $\int e^{-vt^2/2}e^{iut}\,dt=\sqrt{2\pi/v}\,e^{-u^2/(2v)}$, obtained by differentiating in $u$ and integrating by parts, with the value at zero given by squaring the integral and using polar coordinates. The convolutions are Cauchy in $L^2$ as $s\downarrow0$ and converge against continuous compactly supported tests to $\nu$. This identifies the density and its norm. Apply the identity also to differences of measures and sum over coordinates. In particular (7) at $m=\infty$ gives square-integrable densities for almost every $X$.

The smoothing with $Qz^p$ for $p=0,1,2$ multiplies $B_m(t)$ by
$$
\frac12\int_{-1}^1 u^p e^{-iahtu}\,du .
$$
The multipliers tend to $1,0,1/3$, respectively, and have size at most $C_a\min(1,1/(h|t|))$ by integration by parts. For (5) the multiplier is $\int_\alpha^\gamma e^{-ihtu}\,du$, with the same bound up to a constant and limit $\gamma-\alpha$. On $|t|\le e^m$, (7) gives an integrable majorant for the mean squared errors. On $|t|>e^m$, the contribution from the smoothed finite transforms is bounded by a constant times
$$
e^{-(1+\delta)m}e^{2m}\int_{e^m}^{\infty}(1+\log t)^2t^{-2}\,dt
=O((1+m)^2e^{-\delta m}).
$$
The infinite transforms have integrable squared tails. The Fourier identity therefore gives convergence in mean square over locations $X$ and Lebesgue measure in $y$ for each of the indicated vectors of densities.

The digit block in $G_{m,a}$ is the scalar $\beta\mathbb E_\xi Q$ times the identity plus the centered matrix just estimated. A matrix with square-summable entries has operator norm at most their sum-of-squares norm by Cauchy–Schwarz. It is compact by finite truncation in that norm. The other blocks involve only the scalar and vector terms. Hence convergence of the components suffices for (4), including compactness. For finite sums the digit-weighted densities divided by $g$ on $\{g>0\}$ give the conditional moments by integration on every Borel set. For fixed $w$ the squares of the finite sums with constant term converge in $L^1$ by mean-square convergence. Their conditional expectations converge in $L^1(g(y)\,dy)$ as well, since conditional expectation contracts the $L^1$ norm. Thus their continuous quadratic-form extension agrees with those moments almost everywhere on $\{g>0\}$.

Finally, take the integrated squared component error in $y$ for each rational choice, cap it at one and average over all $X$. These errors are measurable in $X$ by the Fourier norm identity, which expresses them as integrals of the measurable squared transform errors. The conditional estimates and bounded convergence give a limit of zero without integrating $C_N$. Enumerate the choices and choose the $j$th index so the first $j$ capped expectations are below $2^{-j}$. For almost every $X$ and each choice only finitely many errors need the cap, and the remaining integrated errors are summable. Integrating their nonnegative sum in $y$ gives the asserted almost everywhere convergence. The limiting densities can be chosen jointly measurable by taking these component limits. $\square$

## 3. Sampling finitely many targets

Fix an $X$ as in Lemma 2.1. Symmetry of the digits lets us choose $g$ even, with first moment densities odd and second moment densities even. Set $F=\{y>0:g(y)>0\}$, discarding null sets where (4) or (5) fails at either sign. Choose $g$ to vanish off $[-\sum_i X_i,\sum_i X_i]$. The bounded set $F$ has positive measure since $|L|\le\sum_i X_i$ and $L$ has a symmetric probability density. Write $F^\pm=F\cup(-F)$ and
$$
q_y(r,w)=G(y)[r,w,0],\qquad
a_w(y)=\mathbb E_\xi[W(w)\mid L=y]\quad(y\in F^\pm).
$$
Use the coefficient of $2r$ in $q_y(r,w)/g(y)$ for the definition of $a_w(y)$. This defines a linear function of $w$ for each such $y$, odd in $y$. For fixed $w$ it represents the conditional mean almost everywhere. Since $W(X)=L$, after deletion of one further null set $q_y(-y,X)=0$ throughout $F^\pm$.

Take independent $U_i$ uniform in $F$ given $X$. For each finite prefix $U=(U_1,\ldots,U_M)$ let
$$
\mathcal S_M=\{s\in\{-1,0,1\}^M\setminus\{0\}:s\cdot U\in F^\pm\}.
$$
Each nonzero signed combination has a density by conditioning on all but one participating coordinate. Thus the countably many combinations almost surely avoid the discarded null sets.

**Lemma 3.1 (PROVEN, pen and paper).** Almost surely for some finite $M$ and every longer prefix, the common zero space in $\mathbb R^M\oplus\ell^2$ of
$$
q_{s\cdot U}(-s\cdot v,w),\qquad s\in\mathcal S_M, \tag{8}
$$
is the line spanned by $(U,X)$.

**Proof.** We first record a compactness observation. If a nonnegative bounded symmetric operator $A=c\,\mathrm{Id}+K$ has $c>0$ and $K$ compact, its kernel is finite dimensional. Otherwise an orthonormal sequence in the kernel would have images under $K$ with no convergent subsequence. Further, its form is bounded below by a positive constant on unit vectors perpendicular to the kernel. Indeed, if the form tends to zero along such a sequence $d_l$, then $\|A d_l\|^2\le\|A\|\langle A d_l,d_l\rangle\to0$ by Cauchy–Schwarz for the nonnegative form. Compactness of $K$ gives a subsequence on which $d_l=(A d_l-Kd_l)/c$ converges to a unit kernel vector perpendicular to the kernel, a contradiction.

The equation for the singleton $U_1$ confines $w$ to the projection $V$ of the kernel of $q_{U_1}$ to $\ell^2$. This is finite dimensional by the observation and (4). For any singleton, completing the square in $r$ shows that its vanishing requires $v_i=a_w(U_i)$ and $q_{U_i}(-a_w(U_i),w)=0$. For each fixed $w$ this latter condition says that the conditional variance vanishes, up to a null set of targets. The vector $(U,X)$ satisfies every equation in (8).

Fix $U_1$ as well as $X$. On $V$, a basis and its pairwise sums suffice by polarization to make (4) agree with conditional moments for all $w\in V$ outside one null set in $y$. This avoids conditioning simultaneously on uncountably many vectors in $\ell^2$. Substitute the singleton values of $v_i$ into (8). We claim that almost surely every $w$ surviving all the sampled equations satisfies, for each $l$ and each nonzero ternary pattern $s$ of length $l$,
$$
q_{s\cdot y}\left(-\sum_{i=1}^l s_i a_w(y_i),w\right)=0
\quad\text{for almost every }y\in F^l\text{ with }s\cdot y\in F^\pm. \tag{9}
$$
To see this, set the form to zero outside the indicated condition and divide its matrix on $V$ by one plus its operator norm. Test the same pattern on infinitely many disjoint blocks of $l$ samples after $U_1$. The bounded matrices have averages converging entrywise to their expectation by the argument for (3). Every surviving vector is therefore in the kernel of the expected matrix. Each member of a basis of that kernel has expected quadratic form zero, so by nonnegativity the form vanishes on the basis almost everywhere. Its kernel then contains the entire subspace almost everywhere. The countably many choices of $l,s$ establish (9) simultaneously.

Fix a survivor and abbreviate $a_w$ to $a_*$. The singleton case of (9) gives zero conditional variance almost everywhere on $F$ and hence on $F^\pm$ by symmetry. The minimum of the quadratic in (9) is attained only when its first argument is $-a_*(s\cdot y)$. Thus
$$
a_*(s\cdot y)=\sum_i s_i a_*(y_i) \tag{10}
$$
for almost every tuple in (9). We give the details forcing linearity because $F$ need not contain an interval.

For independent uniform $P,Q'$ on $F$, the difference $r=P-Q'$ has density $|F\cap(F-r)|/|F|^2$, where vertical bars denote Lebesgue measure. This density is continuous and positive in a neighborhood $J=(-\tau,\tau)$ of zero. Indeed indicators of bounded measurable sets can be approximated in $L^1$ by indicators of finite unions of intervals, for which translation continuity follows by summing the changes at the endpoints. Use (10) with an additional independent uniform $Z$ in $F$ and target $Z+P-Q'$. Changing variables from $(P,Q')$ to $(r,Q')$ gives
$$
a_*(Z+r)-a_*(Z)=a_*(Q'+r)-a_*(Q')
$$
for almost every $r\in J$ and almost every pair $(Z,Q')$ in $(F\cap(F-r))^2$. The two sides must therefore be a constant $D(r)$ almost everywhere on that fiber. A measurable choice is obtained by averaging the arctangent of the increment over the fiber and taking the tangent.

Now use (10) with $Z$ and two independent difference pairs, with differences $r,s$. For almost all $r,s,r+s\in J$ the three relevant overlaps have positive measure, and the preceding fiber identities hold. Integrating over the two pairs and over $Z\in F\cap(F-r-s)$ gives
$$
D(r+s)=D(r)+D(s)
\quad\text{for almost every }(r,s)\text{ with }r,s,r+s\in J.
$$
To justify the local linearity of this measurable function, take a positive-measure subset $E\subset(-\tau/3,\tau/3)$ on which $|D|$ is bounded by some $C$. Then $|D(u-v)|\le2C$ for almost every $(u,v)\in E^2$. The difference density of $E$ is positive near zero, so $D$ is essentially bounded there. Take a smooth probability density $\psi$ supported sufficiently close to zero. On a smaller interval
$$
r\longmapsto\int (D(r+s)-D(s))\psi(s)\,ds
$$
is continuous by translation of $\psi$ and agrees almost everywhere with $D$. Its additivity holds everywhere on that interval whenever the sum also lies there, by continuity and the almost everywhere identity. Taking rational multiples of a fixed positive point inside the interval and using continuity proves $D(r)=\lambda r$ almost everywhere near zero.

Restrict each of $m'$ independent differences to a small symmetric interval on which this formula holds almost everywhere and the difference density is positive throughout. Their sum has positive density in the interior of the $m'$-fold interval sum, by integration over small neighborhoods of equal summands. Choose $m'$ large enough that this interior contains $F^\pm-F$. Apply (10) with $Z$ and all these pairs. The increment identity on each pair gives $a_*(y)-a_*(Z)=\lambda(y-Z)$ for almost every $Z\in F$ and $y\in F^\pm$, since the sum of the differences has positive density at $y-Z$. Thus $a_*(y)-\lambda y$ is a single constant on both signs almost everywhere. Oddness makes it zero.

The vanishing conditional variance now gives $W(w)=\lambda L$ almost surely. Taking the variance of the difference gives $\beta\|w-\lambda X\|^2=0$. After elimination of $v_i$ the kernels for successive prefixes are nested subspaces of the finite-dimensional $V$. Their intersection is the span of $X$, so they reach it after finitely many strict drops. Restoring the singleton values proves Lemma 3.1. $\square$

## 4. Full rank at the truncation scale

**Lemma 4.1 (PROVEN, pen and paper).** Fix a prefix as in Lemma 3.1 on the event of (4)–(5) at all its selected targets. Along the deterministic subsequence in Lemma 2.1, for each positive rational $a$ and all sufficiently large $m$, the rows
$$
(-s,\xi),\qquad s\in\mathcal S_M,\quad
\xi\in\{-1,0,1\}^{J_m},\quad |L_m-s\cdot U|<ah \tag{11}
$$
span $\mathbb R^M\oplus\mathbb R^{J_m}$.

**Proof.** Consider the forms
$$
A_m(v,w,u)=\sum_{s\in\mathcal S_M}G_{m,a}(s\cdot U)[-s\cdot v,w,u].
$$
By (4) their norm limit $A$ is the sum of (8) and a positive multiple of $u^2$. It is a positive scalar times the identity plus a compact operator, since its $\ell^2$ block has this property and the other blocks have finite rank. Its kernel is the line of $(U,X,0)$. Let $e$ be the unit vector in that direction, $Z_m=(U,X^{(m)})$ and $e_m=(Z_m,0)/\|Z_m\|$. For any unit vector $d$ perpendicular to $e_m$, the compactness observation in §3 gives
$$
A_m[d]\ge c(1-\|e-e_m\|^2)-\|A_m-A\|
$$
for some $c>0$, since $|\langle d,e\rangle|\le\|e-e_m\|$. This bound is positive for all sufficiently large $m$.

Suppose a finite vector perpendicular to all rows in (11) is written $(v,w)+\lambda Z_m$ with $(v,w)\perp Z_m$ and $w$ padded by zeros off $J_m$. Its dot product with each row is
$$
-s\cdot v+\sum_{i\in J_m} w_i\xi_i+\lambda ah z,
\qquad z=(L_m-s\cdot U)/(ah).
$$
Consequently $A_m(v,w,\lambda ah)=0$. The argument of this form is perpendicular to $e_m$. The positive lower bound forces $v=w=0$ and $\lambda ah=0$. Since $ah>0$, the original vector vanishes. This last coordinate resolves the direction lost in the limit. $\square$

## 5. Positive measure and a prescribed cutoff

We prove Theorem 2, tracking the cost of small $\theta$ for §8. Fix $0<\gamma<1/2$. Put $L_*=\sum_i X_i$ and $F_\gamma=F\cap((1-\gamma)L_*,L_*]$. This set has positive measure almost surely. Indeed, choose finitely many coordinates carrying all but less than $\gamma L_*/2$ of the total weight. The event that their digits are all $+1$ has positive probability and puts $L$ in that interval. The law of $L$ has a density supported on $F^\pm$ up to null sets.

By countable exhaustion choose a fixed $M_0$, constants $0<A_0'<B_0$, $0<\delta_0<\min(1,(1-\gamma)A_0')$, an integer $R_0$ and an event of probability $2p>0$ on which

* the first $M_0$ targets suffice in Lemma 3.1,
* $A_0'\le L_*\le B_0$, every initial target is at least $\delta_0$, and $|F_\gamma|\ge\delta_0$,
* at most $R_0$ of the $X_i$ are at least $\delta_0$.

These choices depend only on $\gamma$. Each realization with a sufficient prefix admits such bounds because all targets are positive and the weights are summable. For measurability, the line condition for a fixed prefix is the positivity of the lower bound on its perpendicular space in §3. One may test a rational lower bound on projections of a countable dense set, using the measurable components from §2.

Take
$$
l=\left\lfloor\frac1{(1-\gamma)\theta}\right\rfloor+1,\qquad
K=M_0+l,\qquad A=l(1-\gamma)A_0'/2,\qquad B=2(K+1)B_0.
$$
Append $l$ targets independent and uniform on $F_\gamma$ given $X$ and the initial targets. The old equations still confine their original coordinates and $w$ to the required line. The new singleton equations fix all remaining coordinates and the same line satisfies every new equation. The appended targets have densities, so nonzero combinations using them still avoid the exceptional sets almost surely. All marks are distinct almost surely because all shell samples have densities and, given $X$, the targets have a joint density.

Write $Z_m=(U,X^{(m)})$, omitting the padded zeros when treating it as a list. Its sum on the chosen event lies in $[A,B]$. Each mark is at most $L_*$ while the appended targets alone have total greater than $l(1-\gamma)L_*$. Thus $\max_i(Z_m)_i/\sigma(Z_m)<\theta$ for every $m$.

For fixed rational $0<\eta<1/8$ choose a rational $0<a<\eta A/(4B)$ and put $\omega=\eta A/(4B)$. Consider the set $E_m$ of raw lists $z$ satisfying the following conditions.

* Their sum lies in $[A,B]$, all marks lie in $(h,B_0]$, at most $R_0+K$ are at least $\delta_0$, and $\max_i z_i/\sigma(z)<\theta$.
* The ternary rows of discrepancy $|v\cdot z|<ah$ span the coordinate space.
* For each $u\in[-1/2,1/2]$ some ternary row satisfies $|v\cdot z/h-u|<\omega$.

On the chosen event these hold eventually almost surely along the subsequence. For the second condition apply Lemma 4.1. For the third, cover $[-1/2,1/2]$ by finitely many rational open intervals of lengths less than $\omega$. By (5) at $U_1$ with $g(U_1)>0$, the normalized differences $(L_m-U_1)/h$ hit each interval eventually. These differences use ternary rows. Thus for sufficiently large $m$ the probability of the chosen event together with $Z_m\in E_m$ is at least $p$.

**Measure comparison (PROVEN, pen and paper).** For such $m$,
$$
p\le C h\,\mu(E_m),\qquad C=(B_0/\delta_0)^K(R_0+K)^K. \tag{12}
$$
For fixed $X$, the target density multiplied by the indicator of the chosen event is bounded by $\delta_0^{-K}\mathbf1_{[\delta_0,B_0]^K}$, since both $|F|$ and $|F_\gamma|$ are at least $\delta_0$ there. We use this restricted measure without renormalizing. The upper bound with $\mathbf1_{E_m}$ included now depends only on the truncated samples and the targets. Converting the target integrals $du_i$ to $du_i/u_i$ costs at most $B_0^K$. The sorted shell sample above $h$ has density $h$ relative to $\mu$ on lists in $(h,1]$. Indeed within each of $m$ shells, sorting the independent coordinates cancels the factorial in the count probability, leaving a factor $e^{-1}$. After combining and sorting, there are at most $(R_0+K)^K$ assignments of the ordered targets to marks at least $\delta_0$. Integrating gives (12).

Put $H=h/(4B)$. For each $z\in E_m$, the dilation factors $r$ with
$$
1-H<r\sigma(z)<1-H/2
$$
form an interval of logarithmic length at least $H/2$ inside $[1/(2B),2/A]$ for large $m$. Indeed the length is $\int_{1-H}^{1-H/2} dt/t$, and $1/(2B)<r<1/A$. Every dilated mark exceeds $2H$ and is below $\theta$ by the ratio condition. The spanning rows now have discrepancy less than $ah/A<\eta H$. For $|y|\le H$ we have $|y/(rh)|\le1/2$. The third condition in $E_m$ therefore supplies a row with $|v\cdot(rz)-y|<rh\omega\le\eta H$.

Let $\mathcal D(H,\eta)$ be all lists satisfying properties 1–3 of Theorem 2 for these parameters. Integrating the dilation count against $dr/r$ and using invariance of $\mu$ under each fixed dilation gives
$$
\log(4B/A)\,\mu(\mathcal D(H,\eta))\ \ge\ (H/2)\mu(E_m)
\ \ge\ \frac{p}{8BC}. \tag{13}
$$
For a rational sequence $\eta_j\downarrow0$ choose successively larger $m$ so that (13) holds with $\eta=\eta_j$ and write $H_j$ for the resulting $H$. The lower probability $p$ is independent of $\eta_j$. The smoothing width and the required starting index may depend on $\eta_j$.

At a fixed scale the dimensions are bounded by $1/(2H)$ and the measure is finite. The three conditions are open on each ordered simplex. For property 3, the maximum over $|y|\le H$ of $\min_v|v\cdot x-y|$ varies continuously with $x$ since each signed sum changes by at most the sum of the absolute coordinate changes. Around each list choose a small box whose closure satisfies the three conditions with the same spanning rows and disjoint coordinate intervals. On successively finer nested dyadic grids, the union of half-open cells with this closure property increases to the set up to a null set. At some finite level its measure is at least
$$
d_\theta=\frac{p}{16BC\log(4B/A)}. \tag{14}
$$
This proves Theorem 2. We may fix $\gamma$ once for Theorems 1–3. Formula (14) is valid separately for every fixed $\gamma$ with the indicated choices. $\square$

## 6. From exponent lists to windows

**Lemma 6.1 (PROVEN, pen and paper).** For fixed $0<c<d$,
$$
\sum_{p\le u}\frac{\log p}{p}=\log u+O(1)\quad(u\ge2),\qquad
\sum_{T^c<p\le T^d}\frac1p\longrightarrow\log(d/c). \tag{15}
$$

**Proof.** Primes in $(m,2m]$ divide $\binom{2m}{m}\le4^m$. Summing this log bound over dyadic intervals up to the next power of two gives $\sum_{p\le u}\log p=O(u)$. In the expansion of $\log(\lfloor u\rfloor!)$ as $\sum_{p^a\le u}\lfloor u/p^a\rfloor\log p$, the terms with $a\ge2$ are bounded by $u\sum_p\log p/(p(p-1))=O(u)$. Replacing the first-power floors by $u/p$ costs $O(u)$ as well. Comparing the log factorial with the integral of $\log t$ gives $u\log u+O(u)$ and proves the first estimate. Partial summation against $1/\log u$ on $(T^c,T^d]$ now gives the second with error $O_c(1/\log T)$. $\square$

Write $x_p=\log p/\log T$. On any fixed compact interval in $(0,\infty)$, (15) gives convergence of the measures $\sum_p p^{-1}\delta_{x_p}$ to $dx/x$, with $\delta_x$ denoting unit mass at $x$. In fixed dimensions one may integrate bounded functions continuous except on a set of limiting measure zero against the product measures. Indeed (15) gives convergence on boxes, and upper and lower step sums on finer grids have the same limiting integral by almost everywhere continuity and boundedness. In particular one may discard diagonals of equal coordinates. The strict or non-strict choice of a fixed endpoint also has no effect on these limits.

**Lemma 6.2 (PROVEN, pen and paper).** Let a box have coordinate intervals $(c_i,d_i]$ with $0<c_i<d_i$. Let $B_i$ count distinct primes dividing $n+I$ with $x_p$ in interval $i$, and $Y=\prod_i B_i$. Suppose the convex hull of a finite set $\mathcal M$ of nonnegative integer vectors contains a neighborhood of the all-ones vector $\mathbf1$ and $m\cdot d<1$ for every $m\in\mathcal M$. Then $\sup_{T,n}\mathbb E Y^r<\infty$ for some $r>1$. Overlapping intervals are allowed.

**Proof.** Expand $\prod_i B_i^{m_i}$ into choices of primes and group slots that choose the same prime. For any fixed partition into groups, each distinct prime must satisfy the restrictions of every slot in its group. Their product $D$ is at most $T^{m\cdot d}$. The probability of divisibility by $D$ in a window is
$$
\mathbb P(D\mid n+I)=1/D+O(1/T) \tag{16}
$$
by counting a single residue class. Each integer product has only boundedly many assignments of its prime factors to the fixed groups, by unique factorization. The total error is $O_m(T^{m\cdot d-1})$. The reciprocal main terms are bounded by products of the sums in (15), using one slot per group. This also covers the empty product. Summing over finitely many partitions proves a uniform bound for every monomial. Choose $r>1$ with $r\mathbf1=\sum_{m\in\mathcal M}\lambda_m m$, $\lambda_m\ge0$, $\sum_m\lambda_m=1$. Hölder's inequality applied to the monomials with positive weights bounds $\mathbb E Y^r$ by $\prod_m(\mathbb E\prod_i B_i^{m_i})^{\lambda_m}$, omitting zero weights. Indeed divide each monomial by its expectation and bound the weighted geometric mean pointwise by the weighted arithmetic mean using concavity of $\log$. Taking expectations gives at most one. If a positive-weight factor has zero expectation then the product vanishes almost surely. $\square$

**Lemma 6.3 (PROVEN, pen and paper).** Write $H=H_j$ and $\eta=\eta_j$. For $x$ in the closure of a box of $D_j$, and any finite tuple $y$ of positive coordinates with
$$
\sigma(y)<1-\sigma(x)-\eta H, \tag{17}
$$
there is a neighborhood of $(x,y)$ on which a fixed finite family of nonnegative integer vectors $m$ satisfies $m\cdot(x',y')<1$ and whose convex hull contains a neighborhood of $\mathbf1$. This includes empty $y$ and allows ties in $y$.

**Proof.** Pad the spanning rows of $x$ with zeros on the new coordinates. Since $y_i<H$, property 3 supplies a row $v_i$ with $|v_i\cdot x-y_i|<\eta H$. Append the rows $(v_i,-e_i)$, where $e_i$ is the $i$th new unit vector. Their projections span the new coordinates, so all the rows together span the enlarged space. Each row $v$ has $|v\cdot(x,y)|<\eta H$. Thus $\mathbf1\pm v$ have nonnegative integer coordinates and dot product below one by (17). Choosing a basis of the rows, the convex hull of its positive and negative vectors is an invertible linear image of the unit ball for the sum-of-absolute-values norm. This contains a neighborhood of zero. Translating by $\mathbf1$ proves the convex hull assertion. Finitely many strict inequalities persist on a small box closure. $\square$

**Proof of Theorem 1.** Fix $j$ and abbreviate $H=H_j$, $\eta=\eta_j$. Let $Y_j$ be the total count of lists $x\in D_j$ of exponents of distinct primes dividing $n+I$. On each box the count is the product in Lemma 6.2 since coordinate intervals are disjoint. The fixed rows of property 2 give $m=\mathbf1\pm v$ with $m\cdot d<1$ even at the upper corner $d$, by $\sigma(d)<1-H/2$ and $\eta<1/8$. By Lemmas 6.2–6.3 and finiteness of the boxes there is $r_j>1$ with $\sup_{T,n}\mathbb E Y_j^{r_j}<\infty$. For the first moment, each product of the distinct primes is at most $T^{1-H/2}$, so summing (16) gives an error $O_j(T^{-H/2})$. The reciprocal main terms converge by (15), giving
$$
\mathbb E Y_j\ \longrightarrow\ \mu(D_j).
$$
On $\{S_T\le1\}$ there is at most one list. If two distinct sets were counted, one would contain a prime outside the other, adding more than $2H$ to a sum already above $1-H$. Their union would force $S_T>1$. The decreasing order and disjoint boxes exclude duplicate counts of the same set.

Define retention at scale $j$ by $E_{T,j}=\{S_T\le1,\ Y_j=1\}$. By (1) and Hölder,
$$
\mathbb E[Y_j\mathbf1_{\{S_T>1\}}]
\le (\mathbb E Y_j^{r_j})^{1/r_j}\mathbb P(S_T>1)^{1-1/r_j}\to0.
$$
Therefore
$$
\mathbb P(E_{T,j})\longrightarrow\mu(D_j)\ge d_\theta. \tag{18}
$$
Every retained position has $1-H_j<S_{T,\theta}\le S_T\le1$ because the counted primes are below $T^\theta$. Choosing $H_j<\epsilon$ proves (2). A subsequential weak limit gives each closed interval $[1-H_j,1]$ mass at least $d_\theta$. Indeed its indicator is the decreasing limit of continuous functions equal to one on the interval and falling linearly to zero within distance $1/m$ outside it. Testing each function first gives the bound. Continuity of measure on decreasing sets gives the atom at one. The threshold criterion proves the last assertion. $\square$

## 7. The primes on the remaining logarithmic scale

At a retained position write $x$ for the unique counted list and $R=1-\sigma(x)\in(H_j/2,H_j)$. For every other distinct prime $p<T$ dividing $n+I$, record the mark
$$
z_p=x_p/R.
$$
Write $Z_{T,j}$ for these marks. Each prime is represented once. Their sum is at most one since $S_T\le1$ and includes multiplicities.

Define a random collection $\mathcal Z$ from independent uniform $(0,1)$ variables $V_i$ by taking the marks
$$
V_i\prod_{l<i}(1-V_l),\qquad i\ge1.
$$
For a collection $Z$ write $Z|_b$ for the decreasing list of its marks in $[b,1]$. The total mass of $\mathcal Z$ is one almost surely. The first $m$ marks have sum $1-\prod_{l\le m}(1-V_l)$, and the decreasing residual product has expectation $2^{-m}$. Ties have probability zero by conditioning on the earlier uniforms.

**Theorem 3 (PROVEN, pen and paper).** Under (1), for each fixed $j$ the retention probability tends to $\mu(D_j)$ and
$$
\limsup_{T\to\infty}\mathbb E\left[\frac{1-S_T}{R}\ \middle|\ E_{T,j}\right]\le3\eta_j. \tag{19}
$$
For every fixed $0<b\le1$ and bounded continuous test $F_0$ of finite decreasing lists in $[b,1]$, with cardinalities treated separately,
$$
\lim_{j\to\infty}\limsup_{T\to\infty}
\left|\mathbb E[F_0(Z_{T,j}|_b)\mid E_{T,j}]-\mathbb E F_0(\mathcal Z|_b)\right|=0. \tag{20}
$$
For $k\ge1$ the expected sum over all $k$-element sublists of $\mathcal Z|_b$ is integration on decreasing lists against $\mathbf1_{\{\sigma(z)\le1\}}\,d\mu(z)$. The density of the **exact** list on $[b,1]$, including the empty list, relative to $\mu$ is
$$
\mathbf1_{\{\sigma(z)\le1\}}\rho\left(\frac{1-\sigma(z)}b\right),
$$
where $\rho$ is the Dickman function, extended by zero on negative arguments, equal to one on $[0,1]$ and satisfying $u\rho'(u)=-\rho(u-1)$ for $u>1$.

**Proof of the limiting law.** For clarity first count ordered choices of $k$ distinct marks, in every order. The proposed density on $(0,1]^k$ is
$$
\mathbf1_{\{\sigma(z)\le1\}}\prod_{i=1}^k dz_i/z_i .
$$
We verify it inductively, starting with the unit mass for $k=0$. Conditional on $V_1=v$, the remaining marks form an independent copy scaled by $1-v$. In the recursion for the expected sum, substitution of the proposed density into the term for choices omitting the first mark gives that density multiplied by $1-\sigma(z)$ on its support, since $0<v<1-\sigma(z)$ and the multiplicative measure is scale invariant. Choices using that mark in slot $i$ contribute the same density multiplied by $z_i$, by the induction hypothesis and $dv=dz_i$. The multipliers sum to one. To justify uniqueness, iterate the recursion for the difference between the true and proposed measures against tests supported in $[b,1]^k$. Only the term omitting the successive first marks remains. After $m$ iterations its test vanishes unless $\prod_{l\le m}(1-V_l)\ge b$, an event of probability at most $2^{-m}/b$. The true count on $[b,1]^k$ is bounded by $b^{-k}$ and the proposed mass by $(\log(1/b))^k$. The difference thus tends to zero. Restricting to decreasing coordinates counts each sublist once.

For any selected list $z$ in $[b,1]$, inclusion-exclusion over all additional marks gives the density for seeing exactly $z$. More explicitly, the multiplier on $\mathbf1_{\{\sigma(z)\le1\}}\,d\mu(z)$ is
$$
\sum_{l\ge0}\frac{(-1)^l}{l!}
\int_{\substack{w_i\ge b\\\sigma(w)\le1-\sigma(z)}}
\prod_{i=1}^l\frac{dw_i}{w_i}.
$$
The $l=0$ term is one. All sums are finite because at most $\lfloor1/b\rfloor$ marks are present. Each choice of the additional marks occurs in $l!$ orders. By rescaling with $1-\sigma(z)$ and applying the sublist formula to the probability of no large mark, the multiplier equals $\rho((1-\sigma(z))/b)$ where $\rho(u)=\mathbb P(\max\mathcal Z\le1/u)$ for $u>0$ and $\rho(0)=1$. Equality at a fixed positive endpoint has probability zero by the first moment formula. At zero remaining mass the sum is one. Conditioning on $V_1$ gives $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$ for $u>1$. This gives continuity also from the right at one, and differentiation yields the stated equation.

**Proof of the transfer.** Fix $b,k$ and a bounded continuous function $F_k$ of $k$ decreasing marks in $[b,1]$. We test sums of $F_k$ over $k$-element sublists. For $k>\lfloor1/b\rfloor$ both sums vanish. For the remaining $k\ge1$ fix $j$ and abbreviate $H=H_j,\ \eta=\eta_j$. First consider $\sigma(z)\le1-3\eta$. Before imposing retention, count all tuples of distinct primes dividing $n+I$ with original list $x\in D_j$ and additional decreasing exponents $y=Rz$, weighted by $F_k(z)$. On this region
$$
bH/2\le y_i\le H,\qquad
\sigma(y)\le R-3\eta R\le R-3\eta H/2.
$$
The added exponents are separated from the original ones, and (17) holds strictly even on the closure. In each of the finitely many dimensions the closure is compact. Lemma 6.3 supplies a finite cover by boxes, taking their interiors to cover the set and their upper corners to preserve the inequalities. Overlaps between coordinate intervals cause no difficulty by Lemma 6.2. The absolute weighted count is bounded by $\|F_k\|_\infty$ times the sum of the corresponding products of counts. It therefore has a bounded moment of some order greater than one for fixed $j,b,k$. As in (18), discarding $S_T>1$ changes its expectation by $o(1)$. On the remaining positions it counts exactly the desired sublists at retained positions, and is zero elsewhere.

The prime products in this region are at most $T^{1-3\eta H/2}$. Unique factorization again bounds the total error in (16) by $O_{j,k}(T^{-3\eta H/2})$. The reciprocal sums converge by (15) and the box approximation following it. The discontinuities lie on box boundaries, coordinate ties, or boundaries of the linear inequalities $bR\le y_i\le R$ and $\sigma(y)\le(1-3\eta)R$, all of limiting measure zero. For fixed $x$ the substitution $y_i=Rz_i$ preserves $\prod_i dy_i/y_i$. Dividing by (18) thus yields the conditional limit
$$
\int_{\substack{z_1>\cdots>z_k\ge b\\ \sigma(z)\le1-3\eta}}
F_k(z)\,d\mu(z). \tag{21}
$$
Taking $k=1$, $F_1(z)=z$ and $0<b<1-3\eta$ gives $1-3\eta-b$. The sum being tested is at most $(S_T-\sigma(x))/R=1-(1-S_T)/R$. Letting $b\downarrow0$ proves (19).

For $1-3\eta<\sigma(z)\le1$ the prime product $D$ is at most $T$. Its hit probability in (16) is at most $2/D$. Dropping the retention condition to bound the absolute numerator, using (15) and dividing by (18), bounds the upper limit of the absolute conditional contribution by
$$
2\|F_k\|_\infty\int_{\substack{z_1>\cdots>z_k\ge b\\1-3\eta<\sigma(z)\le1}} d\mu(z).
$$
This tends to zero as $j\to\infty$, since the measure on $[b,1]^k$ is finite and $\sigma(z)=1$ has measure zero. Together with (21) this proves convergence of all sublist tests in the order of limits of (20).

To pass to the full list, set $\Delta F_0(A)=\sum_{B\subseteq A}(-1)^{\#A-\#B}F_0(B)$. Then $F_0(Z)=\sum_{A\subseteq Z}\Delta F_0(A)$, because the coefficient of $F_0(B)$ is $(1-1)^{\#Z-\#B}$ for a proper subset and one for $B=Z$. Each nonempty cardinality gives one of the bounded continuous sublist tests just proved, and the empty term is constant. Only finitely many cardinalities occur. This proves (20) and finishes Theorem 3. $\square$

## 8. The rate for small cutoffs

Define
$$
D(\theta)=\inf_{\text{sequences satisfying (1)}}
\lim_{\alpha\downarrow0}\liminf_{T\to\infty}
\mathbb P(1-\alpha\le S_{T,\theta}\le1).
$$
The limits in $T$ are taken along each sequence. The limit in $\alpha$ exists by monotonicity. Theorem 1 gives $D(\theta)>0$, and $n=0$ gives an admissible sequence since $s_T(I)\le I\le T$.

**Theorem 4 (PROVEN, pen and paper).** As $\theta\downarrow0$,
$$
\log D(\theta)=-(1+o(1))\frac{\log(1/\theta)}{\theta}.
$$

**Proof.** For fixed $\gamma$ the parameters $p,B_0,\delta_0,R_0,M_0,A_0'$ in §5 are independent of $\theta$. In (14), $A$ and $B$ are both of order $K$ as $\theta\downarrow0$, and
$$
\log C=K\log(B_0/\delta_0)+K\log(R_0+K)=K\log K+O_\gamma(K).
$$
Equation (18) at every fixed scale gives $D(\theta)\ge d_\theta$ with (14), hence $\log D(\theta)\ge-K\log K-O_\gamma(K)$. Since $\theta K\to1/(1-\gamma)$, the lower limit of $\theta\log D(\theta)/\log(1/\theta)$ is at least $-1/(1-\gamma)$ for every $\gamma$. Let $\gamma\downarrow0$.

For the upper bound take $n=0$. We give the exponential moment calculation used for fixed thresholds in [Foundation-0, §3, “The order of the density for small $\theta$”](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md). Fix $0<\theta<1$ and put $v=\log(1/\theta)/(\theta\log T)$. For large $T$ we have $0<v\le1/4$. The divisor expansion $s_{T^\theta}(I)^v=\sum_{d\mid I} c_d$ has nonnegative multiplicative coefficients given by $c_1=1$, $c_{p^a}=p^{av}-p^{(a-1)v}$ for $a\ge1$ and $p<T^\theta$, and zero at all other prime powers. This is the telescoping sum at each prime. Since $\mathbb P(d\mid I)\le1/d$, summing the geometric series at each prime gives
$$
\mathbb E s_{T^\theta}(I)^v
\le\prod_{p<T^\theta}\frac{1-p^{-1}}{1-p^{v-1}} .
$$
The logarithm on the right is $\sum_{p<T^\theta}(p^v-1)/p+O(1)$, since all higher terms are bounded in total by a constant times $\sum_{m\ge2}m^{-3/2}$. Convexity on $0\le\log p/\log(T^\theta)\le1$ and (15) bound this main term by
$$
(1/\theta-1)\sum_{p<T^\theta}\frac{\log p}{p\theta\log T}
=1/\theta-1+o_T(1).
$$
On $S_{T,\theta}\ge1-\alpha$ the random power is at least $\exp((1-\alpha)\log(1/\theta)/\theta)$. Taking the lower limit in $T$ and then $\alpha\downarrow0$ gives
$\log D(\theta)\le-\log(1/\theta)/\theta+O(1/\theta)$. This proves the upper limit and the theorem. $\square$

## 9. Completion matrix

All proof entries are pen-and-paper results. The background comparisons are independent of the deductions. No Lean formalization or computational evidence is used.

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| 1 | A sequence with vanishing distinct fraction satisfies (1) | PROVEN (paper) | ✅ done | Threshold criterion |
| 2 | Shell counts, Fourier decay and centered second moments | PROVEN (paper) | ✅ done | §2, (3), (6)–(7) |
| 3 | Densities, operator convergence and interval estimates on one subsequence | PROVEN (paper) | ✅ done | Gaussian calculation and Lemma 2.1 |
| 4 | Finite-dimensional kernel and sampled equations | PROVEN (paper) | ✅ done | §3, (8)–(9) |
| 5 | Local additivity forces a single linear function and a finite sufficient prefix | PROVEN (paper) | ✅ done | Lemma 3.1, (10) |
| 6 | Truncation retains full rank | PROVEN (paper) | ✅ done | Lemma 4.1 |
| 7 | Cutoff, positive event, target density and scale comparison | PROVEN (paper) | ✅ done | §5, (12)–(13) |
| 8 | Spanning lists with interval coverage and a uniform mass bound | PROVEN (paper) | ✅ done | Theorem 2, (14) |
| 9 | Prime reciprocal estimates and product measures | PROVEN (paper) | ✅ done | Lemma 6.1 and box approximation |
| 10 | Moment bounds and extension by small additional marks | PROVEN (paper) | ✅ done | Lemmas 6.2–6.3 |
| 11 | Retention, cutoff threshold and weak-limit atom under (1) | PROVEN (paper) | ✅ done | Theorem 1, (18) |
| 12 | Limiting sublist measures, exact list law and total mass | PROVEN (paper) | ✅ done | §7, uniform-variable construction |
| 13 | Conditional gap and iterated convergence under (1) | PROVEN (paper) | ✅ done | Theorem 3, (19)–(21) |
| 14 | Small-cutoff lower and upper exponents | PROVEN (paper) | ✅ done | Theorem 4 |
| 15 | A uniform positive lower bound for $f(n,T)/T$ | CONJECTURED | ⬜ open | Erdős Problem #461 |

## 10. Conclusion and next questions

Theorems 1–4 are **PROVEN (pen and paper)**. Theorem 1 forces a positive atom in each limiting logarithmic distribution under (1). On a positive proportion of positions, Theorem 3 controls the expected remaining deficit relative to the unused exponent $R$. It takes $T\to\infty$ at each fixed $j$. In that limit $R\log T\ge(H_j/2)\log T\to\infty$.

1. **First priority.** Can one obtain a positive proportion of positions with $(1-S_T)\log T$ bounded above by an absolute constant? The threshold criterion would then give the desired bound. The argument gives no uniform control of the box moments or of the rate of removal of exceptional positions as $j$ varies with $T$.
2. **Second priority.** Can the divisibility relations between different positions exclude a sequence with (1) and $s_T(n+I)/T\to0$ in probability? The limiting law here concerns the primes at a single randomly chosen position.

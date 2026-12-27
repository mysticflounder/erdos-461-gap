# Splitting primes among independent starts in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

**PROVEN, pen and paper.** [Independent audit](reviews/skeptic-prime-shares-2026-12-26.md). All logarithms are natural. Write $h=\log 2$ and $c_*=0.692$.

## 1. Averages over a partition of the primes

Let $T$ tend to infinity through integers, $L=\log T$ and $x_p=\log p/L$.
Partition the primes $p<T$ into classes $C_j$, with any number of classes allowed. Put
$$
 a_{j,T}=\sum_{p\in C_j}\frac{x_p}{p}.
$$
The total is $1+o(1)$ by [the prime sum in Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). Suppose that, for each fixed $0\le b<e\le1$,
$$
 \max_j\left|\sum_{\substack{p\in C_j\\ b<x_p\le e}}\frac{x_p}{p}
              -(e-b)a_{j,T}\right|=o(1). \tag{1}
$$
Thus a class of positive limiting weight receives the same proportion of the weight throughout the range of prime sizes. The small classes can vary freely within (1).

For each class fix a real $Z_j\ge T$ and draw an independent uniform integer $B_j$ in $(Z_j,2Z_j]$. After the draws choose an integer $n\ge0$ and an exceptional set $E$ of primes with
$$
 \sum_{p\in E,\ p<T}x_p/p=o(1),\qquad
 n\equiv B_j\pmod p\quad(p\in C_j\setminus E). \tag{2}
$$
The error may be taken uniform in the draws. It also suffices that it tend to zero in probability. The Chinese remainder theorem gives choices with $E$ empty. There is no constraint on the higher powers beyond consistency with (2).

**Theorem 1 (PROVEN, pen and paper).** Suppose $\max_j a_{j,T}\to\alpha$. Then
$$
 \liminf_{T\to\infty}\frac{\mathbb E f(n,T)}T
       \ \ge\ 1-h^\alpha c_*^{\,1-\alpha}. \tag{3}
$$
For $\alpha\le 1/2$ the right side can be replaced by $1-c_*$. Without assuming the maximum converges, the lower limit is at least $1-h$. The average tends to $1-h$ exactly when the maximum tends to $1$ and the maximizing class has $\log Z_j/L\to2$.

The conclusion concerns averages. It places no restriction on the minimum over the draws. The one-class case follows from [the theorem on coherent starts](coherent-starts.md#1-statement). When the largest share tends to one, we can likewise include all other primes in $E$ and apply that theorem with slope one. If the error in (2) is only small in probability, restrict to an event of probability tending to one with a uniform vanishing bound. Elsewhere set $n$ equal to the largest class's start. This changes the average of $f/T$ by $o(1)$. If the choices use auxiliary randomness, the same argument applies to the minimum and maximum permitted $f$ at each value of that start.

An example satisfying the distribution requirement in probability assigns each prime independently to the classes with common probabilities $w_{j,T}$ summing to one. Indeed, for a fixed interval $(b,e]$ the expected sum over $j$ of the squared deviations from $w_{j,T}$ times the total weight in the interval is at most $\sum_{p<T}x_p^2/p^2=O(L^{-2})$. The largest weight differs from $\max_j w_{j,T}$ by $o(1)$ in probability. From any subsequence choose a further one with almost sure convergence of the errors for the countable set of rational endpoints and for the maximum. This is possible by making the failure probabilities for the first $k$ tests at tolerance $1/k$ summable. Squeezing gives (1) for all endpoints. Thus (3) also holds after averaging over these assignments if $\max_j w_{j,T}\to\alpha$, with heights fixed before drawing the starts. In this example assume the error in (2) is uniform or reduce to this case by correcting $n$ on a vanishing event.

## 2. The distribution of the logarithm

Order the classes by decreasing weight, padding with empty classes. Along a subsequence assume
$$
 a_{j,T}\to a_j,\qquad \log Z_j/L\to u_j\in[1,\infty]
$$
for each fixed $j$. Such a subsequence exists by diagonal selection. Assume for now that $a_1=\alpha<1$. Write $I$ for an independent uniform position in $[1,T]$. We study
$$
 S_T=\sum_j\sum_{p\in C_j}x_p\mathbf 1_{p\mid B_j+I}.
$$
The difference between $S_T$ and $\log s_T(n+I)/L$ tends to zero in probability. For any fixed choices in (2), at most $2T/p$ positions lie in a given class modulo $p<T$. Thus the mean cost of the changed primes in the radical is at most $4\sum_{p\in E,p<T}x_p/p$. For each $p$ the first power strictly above $T$ divides at most one entry, so powers above $T$ affect at most $\pi(T)=o(T)$ positions altogether. The mean cost of powers $p^k\le T$, $k\ge2$, is at most $2\sum_p x_p/(p(p-1))=O(1/L)$.

For $s\ge0$, $0\le a\le1$, and $u>0$ or $u=\infty$ define
$$
 F_{a,u}(s)=\sum_{k\ge0}\frac{a^k}{k!}
  \int_{\substack{0<x_1,\ldots,x_k\le1\\ x_1+\cdots+x_k\le u}}
    \prod_{\ell=1}^k \frac{e^{-sx_\ell}-1}{x_\ell}\,dx_1\cdots dx_k . \tag{4}
$$
The term for $k=0$ is one. The series is absolutely bounded by $e^s$. In particular $F_{a,\infty}(s)=\exp\{a\int_0^1(e^{-sx}-1)\,dx/x\}$.

For a fixed $I=i$, the contributions to $S_T$ from separate classes are independent. For each fixed $j$ the Laplace transform of that contribution converges uniformly in $i$ to $F_{a_j,u_j}(s)$. Indeed, expand the product of $1+(e^{-sx_p}-1)\mathbf 1_{p\mid B_j+i}$ over $C_j$. Each subset of $k$ primes has product $m$ and joint probability $1/m+O(1/Z_j)$, zero for $m>3Z_j$, and at most $5/m$ in all cases for large $T$. For fixed $k$ the product measure of $k$ copies of $\sum_{p\in C_j}(x_p/p)\delta_{x_p}$ converges weakly to $a_j^k$ times Lebesgue measure on the cube by (1). Rectangular step functions suffice here. Tuples with a repeated prime have weight $o(1)$ since $\max_p x_p/p=O(1/L)$. The factors $(e^{-sx}-1)/x$ extend continuously to zero. Below $\sum x_\ell\le u_j-\epsilon$ the relative counting error tends to zero, and above $u_j+\epsilon$ there are no terms for large $T$. The intervening strip has limiting weight tending to zero with $\epsilon$. For infinite $u_j$ the whole fixed cube lies below the cutoff eventually. The bound $5(2s)^k/k!$ on the absolute contribution permits summation.

For the tail $j>J$ approximate the combined factor by $F_{a_{0,J},\infty}(s)$ with $a_{0,J}=1-\sum_{j\le J}a_j$. For a single class put $b_j=\sum_{p\in C_j}(1-e^{-sx_p})/p$. Its factor differs from $e^{-b_j}$ by
$$
 O_s\left(a_{j,T}^2+\frac1T\sum_{p\in C_j}x_p\right)
$$
using the preceding bounds for degrees at least two and the counting error at degree one. Summing these errors costs $O_s(1/J+1/L)$ by the ordering, and the factors being compared are in $[0,1]$. The sum of the $b_j$ for $j>J$ tends, for fixed $J$, to $a_{0,J}\int_0^1(1-e^{-sx})\,dx/x$ by subtraction. Thus the limiting transform of $S_T$ is the limit as $J\to\infty$ of
$$
 F_{a_{0,J},\infty}(s)\prod_{j=1}^J F_{a_j,u_j}(s). \tag{5}
$$
Indeed these products are Cauchy by comparison with the same transform of $S_T$, with limiting error $O_s(1/J)$. All statements survive averaging over $i$.

## 3. Densities and constants

For $y>0$ put $g_a(y)=y^{a-1}/\Gamma(a)$ for $a>0$, and $w(y)=\mathbf1_{y\ge1}/y$. Extend by zero to the negative half-line. Write $*$ for convolution, with $w^{*0}$ unit mass at zero. For $0<a<1$ put
$$
 A_a=g_a*\sum_{k\ge0}\frac{(-a)^k}{k!}w^{*k},\qquad
 h_a=g_{1-a}*\sum_{k\ge0}\frac{a^k}{k!}w^{*k}.
$$
Also define $A_1$ by the same formula. These sums are locally finite. The gamma function is $\Gamma(z)=\int_0^\infty t^{z-1}e^{-t}\,dt$ for $z>0$. We use $\Gamma(1+z)=z\Gamma(z)$ and the beta integral $B(b,d)=\Gamma(b)\Gamma(d)/\Gamma(b+d)$, by integration by parts and the substitution $(x,y)=(rt,r(1-t))$ in the product of gamma integrals. The law $\operatorname{Beta}(b,d)$ has density $t^{b-1}(1-t)^{d-1}/B(b,d)$ on $(0,1)$.

**Lemma 2 (PROVEN, pen and paper).** For $0<a<1$, $u$ finite and positive, (4) is the Laplace transform of a probability density
$$
 A_a(y)h_a(u-y),\qquad 0<y<u. \tag{6}
$$
For $0<a\le1$, $u=\infty$ the density is $e^{-\gamma a}A_a(y)$ on $y>0$, where $\gamma=\lim_m(\sum_{j=1}^m1/j-\log m)$. The function $h_a$ is continuous on $(0,\infty)$, with
$$
 h_a(v)=\frac{v^{-a}}{\Gamma(1-a)}\quad(0<v\le1),\qquad
 v h_a'(v)=a(h_a(v-1)-h_a(v))\quad(v>1). \tag{7}
$$

**Proof.** We first give the constants used below. For $|z|<1$,
$$
 \log\Gamma(1+z)=-\gamma z+\sum_{k\ge2}\frac{(-z)^k}{k}\zeta(k),
 \qquad \zeta(k)=\sum_{m\ge1}m^{-k}. \tag{8}
$$
Indeed $m^{1+z}B(1+z,m)\to\Gamma(1+z)$ by $t=y/m$ and dominated convergence, with majorant $y^z e^{-y/2}$ for $m\ge2$. Recursion expresses the left side as $m^z\prod_{j=1}^m(1+z/j)^{-1}$. Taking logarithms and expanding proves (8). The second derivative of $\log\Gamma(1+z)$ at any $z\ge0$ is $\sum_{j\ge1}(j+z)^{-2}$ by local uniform convergence of the differentiated logarithmic products after subtracting the linear terms.

We use the rational estimates
$$
 .577<\gamma<.578,\quad 1.644<\zeta(2)<1.645,\quad
 \zeta(3)<1.204,\quad .6931<h<.6932,\quad
 -.369<\log c_*<\log h<-.366.
$$
For replication, with $m=128$ bound $\zeta(k)$ beyond $m$ by the integrals of $t^{-k}$ starting at $m+1$ and $m$. For $\gamma$, subtract from $\sum_{j=1}^{64}1/j-6h$ a quantity between $1/130$ and $1/128$. These bounds follow by summing $\int_j^{j+1}(1/t-1/(j+1))\,dt$ for $j\ge64$, bounding the integrand between $(j+1-t)/(j+1)^2$ and $(j+1-t)/(j(j+1))$. For all logarithms in these checks and below, with $r=(x-1)/(x+1)$ use $2\sum_{j=0}^{15}r^{2j+1}/(2j+1)$ for $\log x$, with absolute remainder at most $2|r|^{33}/(33(1-r^2))$ by integrating the geometric series.

Write $\widehat w(t)=\int_1^\infty e^{-ty}\,dy/y$ for $t>0$. Integration by parts in $\Gamma'(1)=-\gamma$ gives
$$
 \int_0^1 (1-e^{-sy})\,dy/y=\log s+\gamma+\widehat w(s)
 \quad(s>0).
$$
Indeed, first integrate $e^{-t}\log t$ from $\epsilon$ to infinity, obtaining $e^{-\epsilon}\log\epsilon+\widehat w(\epsilon)$. Splitting the last integral at $s$ after rescaling to $[\epsilon,\infty)$ and letting $\epsilon\downarrow0$ proves the identity.

The transforms of $A_a,h_a$ are $t^{-a}\exp(-a\widehat w(t))$ and $t^{a-1}\exp(a\widehat w(t))$ respectively, by absolutely convergent integration for every $t>0$. Thus $e^{-\gamma a}A_a$ has transform $F_{a,\infty}$. This is a probability law. For each $m\ge2$, take a Poisson number of independent jumps with mean count $a\log m$ and jump density $1/(x\log m)$ on $[1/m,1]$. Summing the Poisson series for the transform of their sum gives the same exponential formula restricted to $[1/m,1]$. These sums have means at most one, so a subsequence has a weak limit on $[0,\infty)$, with the required transform. Uniqueness holds even for the signed density above by weighting by $e^{-y}$ and using polynomial approximation on $[0,1]$ in the variable $e^{-y}$. In particular $A_a\ge0$ almost everywhere.

For finite $u$, take the Laplace transform in $u$ with parameter $t>0$ in (4). Integrating each term gives
$$
 t^{-1}\exp\left(a\int_0^1(e^{-sx}-1)e^{-tx}\,dx/x\right)
 =\widehat A_a(t+s)\widehat h_a(t).
$$
The identity uses $\int_0^\infty(e^{-(t+s)x}-e^{-tx})\,dx/x=\log(t/(t+s))$ by integrating the exponent parameter first. The product on the right is also the transform in $u$ of $\int_0^u e^{-sy}A_a(y)h_a(u-y)\,dy$. Both expressions in $u$ are continuous for $u>0$. For (4) use the null boundary of each simplex. For (6) convolve $e^{-s y}g_a(y)$ first with $g_{1-a}$, giving the bounded continuous function on $u>0$ equal to $\mathbb E e^{-suZ}$ for $Z\sim\operatorname{Beta}(a,1-a)$. The remaining convolutions on bounded intervals use finitely many locally bounded kernels and point masses at zero. Uniqueness now gives equality for every $u>0$, including normalization at $s=0$.

Continuity of $h_a$ on $v>0$ follows from the series, since $g_{1-a}$ is integrable near zero and all terms after the first convolve it with locally bounded functions. The first part of (7) follows from support. Differentiating the transform yields $-t\widehat h_a'(t)=(1-a+a e^{-t})\widehat h_a(t)$. Hence by uniqueness
$$
 v h_a(v)=\int_0^v ((1-a)h_a(t)+a h_a(t-1))\,dt
$$
with zero extension as above. Differentiation for $v>1$ gives (7). This proves Lemma 2.

In the next two sections $u\ge1$ is finite. For $u=\infty$ the factor replacing $h_a(u-y)$ will simply be $e^{-\gamma a}\le c_*^a$.

## 4. The small shares

**Lemma 3 (PROVEN, pen and paper).** For $u\ge1$ let
$$
 M_{a,u}(y)=\sup_{0\le z\le y}h_a(u-z),\qquad 0\le y<1.
$$
Then
$$
 \mathbb E M_{a,u}(Y)\le 0.692^a<h^a
$$
in either of the following cases.

* $0<a\le1/2$ and $Y\sim\operatorname{Beta}(a,2-a)$.
* $0<a\le1/4$ and $Y\sim\operatorname{Beta}(a,1)$.

**Proof.** Write $k_a=1/\Gamma(1-a)$ and $R=k_a^{1/a}$. All terminating decimals in the proof are exact.

### The first maximum

For $0\le x\le1$ integration of $(v^a h_a(v))'=a v^{a-1}h_a(v-1)$ from $1$ to $1+x$ gives
$$
 H(x)=h_a(1+x),\qquad H(x)^{1/a}=R \phi_a(x),\qquad
 \phi_a(x)=\frac{(1+a I_a(x))^{1/a}}{1+x},
$$
where
$$
 I_a(x)=\int_0^x (1+t)^{a-1}t^{-a}\,dt
       =\sum_{k\ge0}\frac{y^{k+1-a}}{k+1-a},\qquad y=\frac{x}{1+x}.
$$
The integral is finite at zero. The substitution $w=t/(1+t)$ gives the integral of $w^{-a}/(1-w)$, yielding the series by nonnegative summation. The product $x\phi_a(x)$ increases strictly from zero since both $y$ and $I_a(x)$ increase. Also $\phi_a(1)>1$, by replacing $t^{-a}$ with $1$ in the integral to obtain the strict lower bound $I_a(1)>(2^a-1)/a$. Let $\xi\in(0,1)$ be the unique solution of $\xi \phi_a(\xi)=1$. On $0<x<1$ the sign of $H'(x)$ is the sign of $1-x\phi_a(x)$ by the delay equation and $h_a(x)=k_a x^{-a}$.

Thus $H$ increases up to $\xi$, where $H(\xi)=h_a(\xi)$. On $[\xi,1]$ the function $h_a$ decreases, so the bound $h_a(v)\le H(\xi)$ holds on the full interval $[\xi,1+\xi]$. On the next interval of length one we have
$$
 \big(v^a(h_a(v)-H(\xi))\big)'=a v^{a-1}(h_a(v-1)-H(\xi))\le0 .
$$
Iteration proves the bound for all $v\ge\xi$.

### The law with second parameter one

Take $Y\sim\operatorname{Beta}(a,1)$. For $0<x<\xi$ put
$$
 r=(k_a/H(x))^{1/a}-x .
$$
Here $0<r<1-x$ since $k_a<H(x)<k_a x^{-a}$. For $t=1-Y$, the largest value over the part of $[t+x,1+x]$ to the right of $1$ is $H(x)$. A larger value occurs precisely for $t<r$, when the maximum is $k_a(t+x)^{-a}$. Hence
$$
 F(x)=\mathbb E M_{a,1+x}(Y)
     =(1-r)^a H(x)+a k_a\int_0^r (1-t)^{a-1}(t+x)^{-a}\,dt .
$$
The two endpoint terms cancel on differentiation since $k_a(r+x)^{-a}=H(x)$. For each interior $x$, the integral and its derivative have continuous integrands locally up to the moving endpoint. Using
$$
 \frac{d}{dt}\left(\frac{1-t}{t+x}\right)^a
 =-a(1+x)(1-t)^{a-1}(t+x)^{-a-1}
$$
and $(1+x)H'(x)=a(k_a x^{-a}-H(x))$, we get
$$
 \begin{aligned}
 (1+x)F'(x)
 &=a(1-r)^a(k_a x^{-a}-H(x))
    -a k_a\left(x^{-a}-\left(\frac{1-r}{r+x}\right)^a\right)\\
 &=a k_a x^{-a}\big((1-r)^a-1\big)\le0 .
 \end{aligned}
$$
Continuity at both endpoints follows by dominated convergence. For fixed $0<t<1$, the maximum of the continuous function over $[t+x,1+x]$ varies continuously with $x$ and is at most $H(\xi)+k_a t^{-a}$, integrable for the density $a(1-t)^{a-1}$. For $x\ge\xi$ each maximum is at most $H(\xi)=F(\xi)$. Therefore, writing $\mathrm B$ for the beta function,
$$
 \mathbb E M_{a,u}(Y)\le F(0)=a k_a\mathrm B(1-a,a)=\Gamma(1+a).
$$

For $0<a\le1/4$ the log-Gamma series of §3 at $1+a$ alternates, with decreasing absolute terms after the linear term. The bounds in §3 give
$$
 \frac{\log\Gamma(1+a)}a\le-\gamma+\tfrac12 a\zeta(2)<-0.37<\log 0.692.
$$
This proves the second case of the lemma.

For the same $a$, the density of $\operatorname{Beta}(a,2-a)$ is obtained from that of $\operatorname{Beta}(a,1)$ by weighting by $(1-Y)^{1-a}$ and normalizing. This weighting can only decrease the mean of $M_{a,u}$ since it is a decreasing weight on an increasing function. Indeed the expectation of the product of the two differences evaluated at independent copies is nonpositive, and equals twice their covariance. This proves the first case for $a\le1/4$.

### The remaining shares

Now let $1/4\le a\le1/2$ and $Y\sim\operatorname{Beta}(a,2-a)$. Put
$$
 c=0.61,\qquad C=0.55,\qquad d=0.15 .
$$
We use two bounds
$$
 h_a(v)\le c^a\quad(v\ge1),\qquad h_a(v)\le C^a\quad(1\le v\le1+d).
$$
For the first we will check $R<c$ and $x \phi_a(x)<1$ at $x=R/c$. Then $\xi>R/c$ and $H(\xi)=(R/\xi)^a<c^a$. For the second, $I_a(d)\le2\sqrt d$ by the integral, hence $d\phi_a(d)\le d\exp(2\sqrt d)<1$ since $2\sqrt d<1$ and $e<3$. Thus $d<\xi$ and it suffices to check $R \phi_a(d)\le C$.

Put $Z=1-Y$ and choose $(w,b)=(C,0)$ for $1\le u\le1+d$, or $(w,b)=(c,d)$ for $u>1+d$.
For $u-z\ge1$ use the bound $w^a$ just discussed. For $u-z<1$ we have $u-z\ge u-Y\ge Z+b$, so the supremum is at most
$$
 \max\big\{w^a,(R/(Z+b))^a\big\}.
$$
Set $r=\max(0,R/w-b)$. We will have $r<1$ in every case. An excess over $w^a$ occurs only when $Z<r$. For $0<t<r$ we have $(R/w)/(t+b)=(r+b)/(t+b)\le r/t$.

The excess in expectation, divided by $a w^a$, is bounded above by
$$
 \frac1{a\mathrm B(a,2-a)}
 \int_0^r t^{1-a}(1-t)^{a-1}\big((r/t)^a-1\big)\,dt
 =
 \frac{r^{2-a}}{\mathrm B(a,2-a)}
 \sum_{k\ge0}\frac{\beta_k r^k}{(k+2-2a)(k+2-a)} .
$$
Here $\beta_0=1$ and $\beta_{k+1}=\beta_k(k+1-a)/(k+1)$ are the coefficients of $(1-t)^{a-1}$, so $\beta_k\le1-a$ for $k\ge1$. Nonnegative summation permits termwise integration. For $r=0$ the bound is zero.

The beta recurrence gives $\mathrm B(a,2-a)=(1-a)\mathrm B(a,1-a)$, with $\mathrm B(a,1-a)\ge1/a$ from the defining integral. Substituting $t/(1+t)$ there and inverting $t$ above $1$ gives
$$
 \mathrm B(a,1-a)=\int_0^1\frac{t^{a-1}+t^{-a}}{1+t}\,dt
 \ge 2\int_0^1\frac{t^{-1/2}}{1+t}\,dt=\pi>25/8 .
$$
For the numerical inequality one can use $\pi/4=\arctan(1/2)+\arctan(1/3)$, keeping the first four terms of each alternating series as a lower bound. Thus $1/\mathrm B(a,2-a)\le\min(a,0.32)/(1-a)$.

It suffices to bound the normalized excess by $0.12$ for $w=c$ and by $0.225$ for $w=C$. Indeed, $\log(0.692/w)\ge 2(0.692-w)/(0.692+w)$ gives strict inequalities in the required direction. Then $1+a\log(0.692/w)\le(0.692/w)^a$ proves the lemma.

### Rational checks

Use the expansion of $\log\Gamma(1-a)$ and the bounds of §3. The lower bound $\zeta(3)>1.20$ follows already by summing $m^{-3}$ up to $10$ and adding $1/(2\cdot11^2)$ from the integral test. For $k\ge4$ use $\zeta(k)\ge1$. Thus for $0\le A\le a$ we have
$$
 S(A)=0.575+0.82A+0.4A^2+\sum_{k=4}^9 A^{k-1}/k
 \le \frac{\log\Gamma(1-a)}a,\qquad
 R\le P(A)=\left(\sum_{k=0}^8 S(A)^k/k!\right)^{-1}.
$$
The truncation bounds the exponential from below. For $A\ge1/4$ we have $P(A)\le P(1/4)<C<c$ by substitution, giving the required bounds on $R$ and $r$.

Take $j=20,\ldots,39$ and $A=j/80$, $B=(j+1)/80$ on the cell $A\le a\le B$. For $0\le t\le1$ let $D_j(t)$ be the least multiple of $10^{-4}$ in $[0,1]$ whose eightieth power is at least $t^{79-j}$. This upper bound for $t^{1-B}$ uses only integer comparisons after denominators are cleared. Put
$$
 J_j(x)=D_j(y)\left(\sum_{k=0}^4\frac{y^k}{k+1-B}
                  +\frac{y^5}{(6-B)(1-y)}\right),\qquad y=\frac{x}{1+x}.
$$
Then $I_a(x)\le J_j(x)$ by the series and the geometric tail. For $I\ge0$, $(1+aI)^{1/a}$ decreases in $a>0$ and has limit $\exp(I)$ at zero. The decrease follows from concavity of $\log(1+aI)$ and its value zero at $a=0$.

Write $P=P(A)$, $x_*=P/c$ and $y_*=x_* /(1+x_*)$. The tests $x\phi_a(x)<1$ at $x=R/c$ and $R \phi_a(d)\le C$ follow respectively from
$$
 G_j=y_*^j(1+A J_j(x_*))^{80}<1,\qquad
 L_j=\left(\frac P{C(1+d)}\right)^j (1+A J_j(d))^{80}<1 .
$$
For the first, use monotonicity of $x\phi_a(x)$ and raise the upper bound at $x_*$ to the power $j$. For the second, raise the upper bound for $R \phi_a(d)/C$ to the power $j$.

For $r\le t<1$ set
$$
 V_k(t)=\frac{t^k}{(k+2-2B)(k+2-B)},\qquad
 E_j(t)=\frac{\min(B,0.32)}{1-B}\,tD_j(t)
 \left(V_0(t)+(1-A)\left(\sum_{k=1}^5 V_k(t)+\frac{V_6(t)}{1-t}\right)\right).
$$
Use $t^0=1$. The normalized excess is at most $E_j(t)$ by the preceding coefficient bounds, since $r^{2-a}\le t^{2-B}$ and the denominators in the sum decrease with $a$. We take $t=P/C$ or $\max(0,P/c-d)$ according to the two choices of $(w,b)$.

The entries below strictly bound the maxima of the indicated quantities multiplied by $10^4$.

| $j$ | $G_j$ | $L_j$ | $E_j(P/C)$ | $E_j(\max(0,P/c-d))$ |
|---|---:|---:|---:|---:|
| $20$–$29$ | 3367 | 4167 | 1819 | 904 |
| $30$–$39$ | 6595 | 5422 | 2216 | 1099 |

For reproducibility, the following pseudocode uses exact rational operations and the formulas above.

```text
D(j,t):
    lo = 0
    hi = 10000
    while lo < hi:
        m = floor((lo+hi)/2)
        if m^80 >= 10000^80 * t^(79-j):
            hi = m
        else:
            lo = m+1
    return hi/10000

for j = 20,...,39:
    A = j/80
    B = (j+1)/80
    P = P(A)
    row = floor(j/10)-2
    check 10000 * G_j < table[row, G]
    check 10000 * L_j < table[row, L]
    check 10000 * E_j(P/C) < table[row, first excess]
    check 10000 * E_j(max(0,P/c-d)) < table[row, second excess]
```

All entries in the first two numerical columns are below $10^4$. The excess columns are below $2250$ and $1200$ respectively, completing the two estimates. $\square$

## 5. The largest share

**Lemma 4 (PROVEN, pen and paper).** Suppose $u\ge1$, $1/2\le a<1$ and $Y\sim\operatorname{Beta}(a,2-a)$. Then
$$
 \mathbb E h_a(u-Y)\le h^a. \tag{9}
$$
If also $a\le3/4$, then $h_a(v)\le h^a$ for all $v\ge1$.

**Proof.** Set $d=1-a$, $D=\Gamma(1+d)$. By (8), retaining terms through degree three in the alternating series,
$$
 \log(D h^{-d})\ge -.212d+.822d^2-(1.204/3)d^3
             \ge -.212d+.62d^2 .
$$
Applying $e^z\ge1+z$ gives
$$
 D h^a\ge G(d)=h(1-.212d+.62d^2). \tag{10}
$$

### Starts with $1\le u\le2$

Define $K(v)=d\,\mathbb E[\mathbf1_{Y<v}(v-Y)^{-a}]$, with zero contribution for $Y\ge v$. For $u=1+s$, $0\le s\le1$, use the first two terms in the defining convolution of $h_a$ to get
$$
 D\,\mathbb E h_a(u-Y)=K(1+s)+a\int_0^s\frac{K(w)}{1+s-w}\,dw. \tag{11}
$$
For $0<w\le1$ substitute $Y=wZ$ in the integral for $K(w)$. This gives
$$
 K(w)=\mathbb E(1-wZ)^d\le 1-adw,\qquad Z\sim\operatorname{Beta}(a,d),
$$
by the tangent bound at zero and $\mathbb E Z=a$. The value at $w=1$ is
$$
 C(d)=\frac{\Gamma(1+2d)}{2\Gamma(1+d)^2}\le .5+.274d.
$$
Indeed $\log C$ is convex since its second derivative
$4\sum_{j\ge1}(j+2d)^{-2}-2\sum_{j\ge1}(j+d)^{-2}$ is nonnegative, by pairing odd and even terms of the first sum. Hence $C$ is convex and we use the chord between $C(0)=1/2$ and $C(1/2)=2/\pi<.637$. Here $\Gamma(1/2)^2=B(1/2,1/2)=\pi$ by the sine substitution, and $\pi>3.14$ follows for example by the alternating arctangent series through the negative term of degree $11$ for $\pi/4=\arctan(1/2)+\arctan(1/3)$.

For $v=1+s$ the bound $v-Y\ge v(1-Y)$ gives $K(v)\le C(d)v^{-a}$. Another bound is $K(v)\le v^d-s^d$ by replacing $Y$ with a uniform variable, since the density of $Y$ decreases and the integrand increases. Together they bound (11) by
$$
 \min\{C(d)v^{-a},v^d-s^d\}+a\{\log v-ad(v\log v-s)\}. \tag{12}
$$

On $0\le s\le1/3$ use the first branch. Its derivative multiplied by $v/a$ is
$1-ad v\log v-C(d)v^{-a}\ge1-(2h)/4-.637>0$.
At $s=1/3$, $(3/4)^a\le .75+.233d$ by a chord, and $\log(4/3)<.288$. The resulting upper bound
$$
 (.5+.274d)(.75+.233d)+.288(1-d)
$$
is below $G(d)$. To check, substitute $.6931$ for $h$ in $G$ and subtract this upper bound. The quadratic has positive leading coefficient and negative discriminant.

Use the second branch on $1/3\le s\le1$. Its derivative multiplied by $v$ is
$$
 d(v^d-vs^{-a})+a(1-ad v\log v).
$$
This is concave in $s$, since $(v s^{-a})''=a s^{-a-2}(1+a-ds)>0$. At $s=1$ the expression is positive, as $d(2-2^d)$ increases to $1-1/\sqrt2<.293$ and $a(1-2adh)\ge(1-h/2)/2>.32$. Thus the derivative can change sign only from negative to positive, and the maximum occurs at an endpoint.

At $s=1/3$ discard the negative correction to bound (12) by $(4/3)^d-3^{-d}+.288(1-d)$. Its derivative in $d$ is at least $\log(4/3)+(\log3)/\sqrt3-.288>.62$, while $G'(d)<.29$. At $d=1/2$ this bound is $1/\sqrt3+.144<G(1/2)$, as required. At $s=1$ use $2^d\le1+hd+.271d^2$, since $(2^d-1-hd)/d^2$ increases by its series and is below $.271$ at $d=1/2$. Subtracting (12) from $G(d)$ and dividing by $d$ gives a lower bound
$$
 h(-.212+.62d)-.271d+(1-d)^2(2h-1).
$$
This quadratic decreases on $[0,1/2]$ and is positive at $1/2$. This proves (9) for $1\le u\le2$.

### Pointwise bounds and averages on intervals ending at two

For $0\le x\le1$ the expression for $I_a(x)$ in §4 holds also for $1/2\le a<1$. It implies
$$
 D h_a(1+x)\le B_d(x)=\frac{d+(1-d)x^d}{(1+x)^{1-d}}, \tag{13}
$$
since $d I_a(x)\le (x/(1+x))^d(1+d\log(1+x))\le x^d$. For fixed $x>0$ this bound is convex in $d$ on $[0,1/2]$. Indeed
$$
 (1+x)B_d(x)=d(1+x)^d+(1-d)[x(1+x)]^d.
$$
Its second derivative is nonnegative. If $\log(x(1+x))>0$, the negative cross term from the second summand is dominated by the positive cross term from the first as $x(1+x)\le1+x$. Otherwise both cross terms are nonnegative. For $x=0$ one may work directly with $B_d(0)=d$ for $d>0$.

At $d=1/2$ the maximum is $1/\sqrt2<.708$ by Cauchy–Schwarz. At $d=1/4$ the maximum is below $.665$. For this and the next check the derivative for $x>0$ has the sign of
$$
 d+(2d-1)x-dx^{1-d}.
$$
This expression decreases, and at $d=1/4$ its zero lies between $.298$ and $.299$. Substitute the larger endpoint in the numerator of (13) and the smaller in the denominator. The resulting upper bound is below $.665$. Thus when $1/4\le d\le1/2$ convexity gives
$$
 B_d(x)\le .665+.172(d-1/4)<G(d).
$$
The last comparison follows by subtracting from $.6931(1-.212d+.62d^2)$ and checking the negative discriminant.

For smaller $d$ we need averages. At $d=1/8$ the maximizing $x$ is in $(.1373,.1374)$. Upper bounds for $B_{1/8}$ on the eight successive eighths of $[0,1]$ are
$$
 .723,\quad .723,\quad .710,\quad .682,\quad .652,\quad .623,\quad .595,\quad .570.
$$
For the first two, substitute the endpoints of the maximizing bracket as before. For the others use the left endpoint of the eighth. These rational checks can be made with integer powers alone. For $d=1/m$, replace each $t^{1/m}$ by consecutive multiples of $10^{-6}$ bracketing it, found by raising to the $m$th power. Use lower bounds in denominators, upper bounds in numerators and both for the derivative signs. The decreasing step function has mean $.65975$, so every interval $[b,1]$, $0\le b<1$, has mean of $B_{1/8}$ at most $.660$. At $d=0$ the limiting function $1/(1+x)$ has such means at most $h$. Convexity in $d$ now gives
$$
 \frac1{1-b}\int_b^1 B_d(x)\,dx\le G(d)
 \quad(0\le b<1).
$$
Indeed the line from $(0,h)$ to $(1/8,.660)$ has slope below $-.212h$. The line from $(1/8,.660)$ to $(1/2,.708)$ is below $.6931(1-.212d+.62d^2)$ by a negative discriminant.

### Starts with $u\ge2$

The same three peak bounds at $d=0,1/8,1/2$ give
$$
 D h_a(v)\le M(d)=\max\{1-2.16d,.73\}\quad(1\le v\le2)
$$
by convexity, and $D h_a(2)\le 2^{-a}$ by (13).
For $2\le v\le3$, integrate (7) with factor $v^a$ to obtain
$$
 \begin{aligned}
 D h_a(v)&\le v^{-a}+(1-(2/v)^a)M(d)\\
          &\le 3^{-a}+(1-(2/3)^a)M(d)\\
          &\le 1/3+.489d+(1/3-.27d)M(d)<G(d).
 \end{aligned}
$$
Here $2^a M(d)\ge1$, and we used a chord for $3^{d-1}$ and a tangent for $1-(2/3)^{1-d}$. For the last comparison subtract the displayed bound from $.6931(1-.212d+.62d^2)$. With $M=1-2.16d$ the resulting quadratic is concave and positive at $0,1/8$. With $M=.73$ it decreases to a positive value at $1/2$. Integrating (7) one interval of length one at a time propagates $D h_a(v)\le G(d)$ for all $v\ge2$. Together with (13) this proves the pointwise assertion of the lemma for $d\ge1/4$.

For every $u\ge2$, the mean of $D h_a$ on any interval $[u-t,u]$, $0<t\le1$, is at most $G(d)$. Split at $2$ if necessary and use the interval bound for $B_d$ on the part to its left. As the density of $Y$ decreases, its level sets are initial intervals. Integrating the interval estimates over these levels gives (9) by (10), proving Lemma 4. $\square$

## 6. Combining the shares

Fix $J\ge1$ in (5) and omit zero weights. The weights in the resulting finite list sum to one. Include $(a_{0,J},\infty)$ if its weight is positive. Write the list as $(b_j,v_j)$ and take independent random variables of the laws in Lemma 2. For $v_j=\infty$ put $H_j(y)=e^{-\gamma b_j}$. Otherwise put $H_j(y)=h_{b_j}(v_j-y)$. On $0<y<1$ the factor $A_{b_j}(y)$ equals $g_{b_j}(y)$. Since $v_j\ge1$, the probability that the sum of the independent variables is below one is therefore
$$
 \mathbb E\prod_j H_j(Y_j), \tag{14}
$$
where $(Y_j)_j$ now has joint density $\prod_j g_{b_j}(y_j)$ on $y_j>0$, $\sum y_j<1$. These new coordinates are dependent.

For clarity, allow an extra factor $(1-\sum y_j)^{b-1}$ in the density with $b>0$ and renormalize. The normalizing integral is $\Gamma(b)/\Gamma(b+\sum b_j)$ by successive beta integrations, equal to one in (14) where $b=1$. Each coordinate has law $\operatorname{Beta}(b_j,b+\sum_{i\ne j} b_i)$. Deleting a coordinate adds its parameter to $b$. Conditioning on a coordinate $Y_j=t$ instead leaves the other coordinates distributed as $1-t$ times the vector with the remaining parameters and the same $b$. All three statements follow by integration or rescaling on the simplex.

For any nonnegative increasing functions $M_j$ of these coordinates,
$$
 \mathbb E\prod_j M_j(Y_j)\le\prod_j\mathbb E M_j(Y_j). \tag{15}
$$
Indeed, conditional on $Y_1=t$, the expectation of the product over other indices decreases in $t$ by rescaling. Its covariance with $M_1(t)$ is nonpositive, as is seen by multiplying the two differences at independent copies of $t$ and taking expectations. Remove the first coordinate and iterate. Truncation and monotone convergence allow unbounded functions.

For each $b_j\le1/2$ at finite height use the increasing majorant $M_{b_j,v_j}$ from Lemma 3. At infinite height keep the constant itself, for any weight. If no weight above $1/2$ occurs at finite height, (15) and the marginal bounds of Lemma 3 bound (14) by $c_*$. Otherwise the one such weight is $a=\alpha$. Write its coordinate as $Y$ and its height as $u$. Majorize only the remaining factors as above. Their conditional product mean $R(y)$ given $Y=y$ is decreasing in $y$.

If $a\ge3/4$, every remaining weight is at most $1/4$. After conditioning, each of the remaining coordinates is $1-y$ times a variable of law $\operatorname{Beta}(b_j,2-a-b_j)$. The latter is stochastically bounded above by $\operatorname{Beta}(b_j,1)$, since the density ratio to that law is decreasing. Using (15) conditionally and the second assertion of Lemma 3 gives $R(y)\le c_*^{1-a}$ for every $y$. Lemma 4 now bounds (14) by $h^a c_*^{1-a}$.

If $1/2<a<3/4$, the function $h_a(u-y)-h^a$ is nonpositive for $u-y\ge1$ by Lemma 4, then increases on $0<u-y<1$ by (7). Thus it has at most one transition from nonpositive to positive, and its mean under $Y$ is nonpositive by (9). Its integral over any initial interval against the law of $Y$ is also nonpositive. Integrating this last assertion over the levels of $R$ gives
$$
 \mathbb E[h_a(u-Y)R(Y)]\le h^a\mathbb E R(Y)
       \le h^a c_*^{1-a},
$$
where the final comparison uses (15) after deleting $Y$, and Lemma 3 with the original marginals. This bounds (14) in all cases.

## 7. Passing to the limit

The laws in (5) and those of $S_T$ have bounded means. Indeed each component of (5) has mean $b_j$ by differentiating (4) at $s=0$ from the right, since $v_j\ge1$. For $S_T$ the degree-one estimate suffices. Thus every subsequence has a weakly convergent further subsequence by tightness. One may extract the distribution functions at nonnegative rationals, use the right-continuous extension of the monotone limit, and use tightness to retain total mass one. The limiting transform from §2 uniquely determines the law by polynomial approximation as in §3, so the two sequences have the same weak limit $S$.

If $a_1>0$, every law in (5) is the convolution of the same first density with an independent remainder. A weak limit of a subsequence of remainders exists by the same argument. The limiting convolution has no atoms by conditioning on this remainder. If $a_1=0$, the law in (5) is always the $a=1$, $u=\infty$ density. In particular, the upper bounds on (14) pass to $\mathbb P(S<1)$ by continuity at one.

Finally, in every interval, positions with label greater than $T$ have distinct labels, since a common label divides the difference of the positions. There are at most $T^{1-\epsilon}$ positive integer labels at most $T^{1-\epsilon}$. Consequently, with $V_T=\log s_T(n+I)/L$,
$$
 \mathbb P(V_T>1)\le\mathbb E f(n,T)/T
 \le T^{-\epsilon}+\mathbb P(V_T>1-\epsilon).
$$
Since $V_T-S_T\to0$ in probability, letting $T\to\infty$ and then $\epsilon\downarrow0$ gives the limit $1-\mathbb P(S<1)$ along the selected subsequence. This proves (3) by taking subsequences. The strict inequality $c_*<h$ forces the maximum to tend to one if the average tends to $1-h$. The one-class argument of §1 gives both the height restriction and its sufficiency. $\square$

## 8. Completion matrix

The paper results above are **PROVEN**. The full lower bound of Erdős Problem #461 remains **CONJECTURED**.

| Obligation | Argument and inputs |
| --- | --- |
| One class with nearly full weight | §1 and [Coherent starts, Theorem 1](coherent-starts.md#1-statement) with slope one |
| Conditional sampling and arbitrary partitions under (1) | §§1–2, the prime estimates from [Gap dispersion](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) and the Chinese remainder theorem |
| Finite and infinite heights, including vanishing class weights | §§2–3, the gamma and beta integrals, elementary weak convergence and polynomial approximation |
| Small individual weights | Lemma 3, delay equation (7) and the rational bounds in §4 |
| One weight above $1/2$ | Lemma 4 and (10)–(13) |
| Dependence of the coordinates in the simplex integral | §6, rescaling and the single change of sign in the proof |
| Convergence of the distinct count and characterization of the minimum average | §7, absence of atoms at the threshold and the one-class theorem |
| Formal verification in Lean | Outstanding |
| A lower bound uniform over all draws or arbitrary residue systems | Open beyond the hypotheses of the available partial results |

# Counting divisors on both sides of the interval length in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461) · [Independent review](reviews/skeptic-gap-escape-transfer-2026-12-26.md)

The linear lower bound remains **CONJECTURED**. We give an arithmetic estimate for the [argument about the logarithmic gap](gap-escape.md). We count squarefree divisors $h$ of the smooth component with two distinguished prime factors. After a restriction on one of those factors, the counts agree with the sums of $1/h$ on a short range extending above $T$. The restriction discards negligible mass below $T$. This extends the batch argument in [Gap scale, §§1–3](gap-scale.md#1-selecting-the-factors).

## 1. The family of divisors

Let $T\to\infty$ through integers and let $n=n(T)\ge0$ be integral with $f(n,T)/T\to0$. Write
$$
 L=\log T,\qquad W=\log L,\qquad A=W^2,\qquad U=L/A,\qquad
 x(b)=\log b/A,\qquad X_i=s_T(n+i).
$$
All logarithms are natural. A mark is a prime $p<T$ with $x(p)\ge1$. At position $1\le i\le T$ a mark is actual if it divides $X_i$. The prime factors of a squarefree product $h$ of marks are its red marks. We count incidences $h\mid X_i$ with mass $1/T$ each, retaining the distinguished primes as part of the data. Set $t(h)=x(h)-U$. We call $t\le0$ an underfill and $t>0$ an overshoot.

Fix $\lambda\ge4$ and use the prime ranges of [Gap scale, §1](gap-scale.md#1-selecting-the-factors). Thus $\delta_*=\tfrac13 e^{-\lambda}$, $\mathcal P=(T^{\delta_*},T^{1/3}]$ on the primes, and $0<a<\min(\delta_*/3,\epsilon_*/3)$, where $\epsilon_*$ is the constant of [Inverse sieve, Corollary 4](inverse-sieve.md#4-arbitrary-representatives) for $\delta_*$. Put $a_0=ae^{-\lambda}$. The set $\mathcal Q$ consists of the primes in all full blocks $(Q,2Q]\subseteq(T^{a_0},T^a]$ with $Q$ a power of two. Each prime set has reciprocal sum $\lambda+o(1)$. The distinguished primes are $p\in\mathcal P$ and $q\in\mathcal Q$.

Fix $0<\tau<1/10$ and put
$$
 \kappa=\tau/10,\quad c=\tau^2/10^5,\quad
 r_1=\lceil(1-\tau/2)W\rceil,\quad r_2=\lceil(1-\tau/4)W\rceil,\quad
 B=\lfloor L^\kappa\rfloor .
$$
Shell $r$ means $e^r\le x<e^{r+1}$ for an integer $r\ge0$. For large $T$, $p,q$ are above shell $r_2-1$. Write
$$
 h=p q d z Z .
 \tag{1}
$$
All prime factors in this expression are distinct. Apart from $p,q$, the red choices are the following.

* The integer $d$ contains the red marks in shells $r\ge r_2$. There is no count restriction on $d$.
* The integer $z$ contains the red marks in shells $r<r_1$, with at most $\lceil W^2\rceil$ per shell. Each prime is specified individually.
* The product $Z$ contains the red marks of shells $r_1\le r<r_2$. Intersect each such shell with the dyadic intervals $(D,2D]$ in prime size. In each intersection, partition the primes in increasing order into batches of $B$ primes, discarding the last incomplete batch. Choose $k$ different intersections, with $\tau W/10\le k\le W$, one full batch $\mathcal C_j$ from each, and one prime from each batch. Index the chosen intersections in increasing prime order. These are the reserved batches.

Write $D_j$ for the dyadic left endpoints and
$$
 Z_0=\prod_jD_j,\qquad w_j=\sum_{\ell\in\mathcal C_j}1/\ell,\qquad
 w=\frac1z\prod_j w_j .
$$
One template specifies $p,d,z$, the chosen batches, and a block $Q$ for $q$. It leaves $q$ and the individual batch primes free. Its rounded coordinate is
$$
 t_0=x(p Q d z Z_0)-U,\qquad
 0\le t(h)-t_0\le(k+1)(\log2)/A=O(1/W).
 \tag{2}
$$
The only further restriction will be $p\in\mathcal P_d^*$ for sets constructed in §3. They depend on the fixed parameters and $n,T,d$ alone. In particular, a change of red marks below shell $r_1$ that preserves the shell caps and squarefreeness never changes this restriction. Neither $q$ nor any actual prime outside $h$ is subject to another test.

## 2. Statements

**Theorem 1 (PROVEN, pen and paper).** There are sets $\mathcal P_d^*\subseteq\{p\in\mathcal P:p\nmid d\}$ with
$$
 \sup_d\sum_{\substack{p\in\mathcal P,\ p\nmid d\\p\notin\mathcal P_d^*}}\frac1p=o(1).
 \tag{3}
$$
Use the family in §1 with $p\in\mathcal P_d^*$. Uniformly on templates with $-W\le t_0\le c$ the total incidence mass is
$$
 (1+o(1))\frac{w}{p d}\sum_{\substack{Q<q\le2Q\\q\nmid d}}\frac1q
   =(1+o(1))\sum_{h\text{ in template}}\frac1h .
 \tag{4}
$$
Consequently this comparison holds for arbitrary nonnegative weights on the templates. If weights distinguish individual $q$ within a block, the same comparison for nonnegative weights holds with an additional absolute error at most $e^{-80cA}$ times their supremum on any fixed compact interval of $t_0$ in $(-\infty,c)$. In both assertions weights are constant over choices inside the reserved batches. The following consequences hold on every such compact interval.

1. The pushforward of the incidence mass by $t(h)$ tends weakly on compactly supported tests to $C\,dt$ throughout $(-\infty,c)$ with the same $0<C<\infty$ on both sides of zero.
2. The mass tested against any nonnegative function of the other red primes, omitting $p,q$ and retaining only the batches in the reserved range, is at most a constant times its expectation for independent inclusion of each mark $\ell$ with probability $1/(\ell+1)$. Here one may extend the function nonnegatively off the permitted patterns. The bound persists if one also keeps $p$ as a separate variable and sums it with weight $1/p$. The constant may depend on the compact interval and the fixed parameters.
3. For $t\le0$ on the compact interval, dropping the shell cap, the conditions on the reserved range and the test $p\in\mathcal P_d^*$ adds only $o(1)$ incidence mass. We keep the requirement of distinguished $p,q$.

For each $h$ on these compact intervals there are only $O_{\lambda,a}(1)$ choices of the distinguished primes, since every such prime exceeds $T^{a_0}$ and $\log h=L+O(A)$. A template may carry additional labels on the individual choices below $r_1$. In particular a bin can contain two different selected primes, counted once as a set or twice as an ordered pair. Formula (4) uses exactly the same multiplicities on the two sides. For the additive error with individual $q$ weights, take the supremum after summing the weights of all additional labels of the same template and $q$.

## 3. A simultaneous restriction on $p$

Fix $d$ and allow all templates in the range of (4), initially without the test on $p$. Put $N=T/(p d Q)$. The definitions give
$$
 N=z Z_0 e^{-A t_0}=T^{o(1)},\qquad
 Nw\ge (B/2)^k e^{-cA}\ge \exp(900cA).
 \tag{5}
$$
Indeed $\log(zZ_0)\ll W^3 A e^{r_2}=o(L)$, $WA=o(L)$, and $k\log(B/2)\ge(\tau^2/100-o(1))A$. In particular $pd\le T$ for large $T$ since $QN\ge T^{a_0}e^{-cA}$. Let $r_p$ be the least positive integer with $pd\mid n+r_p$. Put
$$
 y(v)=n+r_p+p d v,\qquad 0\le v<R,\qquad
 R=\#\{1\le i\le T:p d\mid n+i\}=QN+O(1).
$$
Then $r_p\le T$ and $R\le Q^2$. Define the nonnegative function
$$
 H(v)=\mathbf 1_{\{z\mid y(v)\}}
       \prod_j\sum_{\ell\in\mathcal C_j}\mathbf 1_{\{\ell\mid y(v)\}},
 \qquad \zeta=e^{-10cA}.
$$
It counts exactly the choices of the batch primes satisfying the specified divisibilities in addition to $z\mid y(v)$. We have
$$
 \frac1R\sum_{v<R}H(v)= w+o(\zeta w),\qquad
 \frac1R\sum_{v<R}H(v)^2\le 2w .
 \tag{6}
$$
For fixed choices the modulus for the first moment is $zZ$ and that for the second is the least common multiple of two such products. Both are coprime to $pd$ and at most $T^{o(1)}$. Counts on the progression have relative error at most $T^{o(1)}/R=o(\zeta)$ by the full-period count. For the second moment the singleton product $z$ is imposed only once. The complete-period means therefore sum to at most $z^{-1}\prod_j(w_j+w_j^2)$, which is $(1+o(1))w$ since $\sum_j w_j\le W B e^{-Ae^{r_1}}=o(1)$.

For each prime $Q<q\le2Q$ let $\mathcal B_q$ consist of the residues $u\bmod q$ with
$$
 \left|\sum_{\substack{v<R\\v\equiv u\bmod q}}H(v)-Rw/q\right|>\zeta R w/q .
$$
The argument of [Gap scale, (11)](gap-scale.md#3-passing-to-the-residue-selected-by-q) with (6) gives
$$
 \sum_{Q<q\le2Q}|\mathcal B_q|\ll \frac{Q(R+Q^2)}{Rw\zeta^2}.
 \tag{7}
$$
In detail, for $S(\alpha)=\sum_{v<R}H(v)e^{2\pi\mathrm i v\alpha}$ the total squared discrepancy about $S(0)/q$ is $\sum_q q^{-1}\sum_{j=1}^{q-1}|S(j/q)|^2$ by orthogonality. The points have separation at least $1/(4Q^2)$. On disjoint arcs of this length the central value of $|S|^2$ is at most its arc average plus twice the integral of $|S S'|$. Summing and using Parseval and $\|S'\|_2\le2\pi R\|S\|_2$ bounds the discrepancy by $O((R+Q^2)Rw/Q)$. Each bad residue costs at least $(\zeta R w/(4Q))^2$ by (6).

For $q\nmid d$ use the lists
$$
 \mathcal U_q=\{(s,b)\bmod q:s\ne0,\ (-n-b)(sd)^{-1}\bmod q\in\mathcal B_q\},
$$
and use empty lists for $q\mid d$. Thus $|\mathcal U_q|\le q|\mathcal B_q|$. Membership of $(p,r_p)$ in a list for $q\nmid d$ says exactly that the residue of $v$ selected by $q\mid y(v)$ is bad. For the inverse sieve put
$$
 M_C=Q^{-1}\sum_{Q<q\le2Q}(\log q)|\mathcal U_q|,
 \qquad \theta_C=100(L^2M_C/Q^2)^{1/3}.
$$
By (5), (7) and $R\sim QN\le(1+o(1))Q^2$,
$$
 \theta_C^3\ll \frac{L^3}{Nw\zeta^2},\qquad
 \theta_C\le e^{-200 c A}.
 \tag{8}
$$

For each $p\nmid d$ in $\mathcal P$ select one of its tests, if any, for which
$$
 \frac1Q\sum_{\substack{Q<q\le2Q\\ (p,r_p)\bmod q\in\mathcal U_q}}\log q
 \ge\theta_C>0 .
 \tag{9}
$$
Here a test allows *all* the choices of $Q,z$ and the batches in the specified template range. We explain why only a small number of different lists are needed for the selected tests, even though $z$ can be chosen after $p$.

For fixed $n,T,d$ the data $Q,R,z$, the batches, and the residues of $n+r_p,pd$ at each prime of $z$ and of all chosen batches determine $H$ and the lists. All these primes are at most $H_*=\exp(A e^{r_2})$. There are $O(W^3)$ individual primes of $z$ and at most $WB$ primes in the batches. Specifying the primes, their grouping and the two residues per prime takes at most
$$
 \exp\!\big(O((W^3+WB)(\log H_*+W))\big)=T^{o(1)}
$$
choices because $\kappa<\tau/4$. There are $O(L)$ possible $Q$ and at most $T^{a+o(1)}$ possible $R$. Grouping by the selected data in each dyadic $p$-block thus gives at most $T^{2a}$ groups for all large $T$, including a group with empty lists and $Q=2$ for all other primes. For those primes take the least nonnegative representative of $-n\bmod p$.

Apply the second assertion of [Inverse sieve, Theorem 1, (2)](inverse-sieve.md) with its [Corollary 4](inverse-sieve.md#4-arbitrary-representatives). The chosen representatives lie in $[0,T]$ and satisfy $p\mid n+r_p$, the two size parameters are $a,2a$ with $3a<\epsilon_*$, and $p\le T^{1/3}<\sqrt T$ on $\mathcal P$. The primes with selected nonempty tests have reciprocal sum $o(1)$. This is uniform in $d$, since otherwise one could choose a violating $d$ along a subsequence and apply the same result to that sequence of groups. Delete just those primes from $\{p\in\mathcal P:p\nmid d\}$ to form $\mathcal P_d^*$. This proves (3).

## 4. Transfer and the overshoot error

Fix a retained template. By (8) and the absence of (9), including the case of empty lists, the bad selected primes $q$ in this template satisfy
$$
 \sum_{\substack{Q<q\le2Q,\ q\nmid d\\(p,r_p)\bmod q\in\mathcal U_q}}\frac1q
 \le \frac{e^{-200cA}}{a_0 L}.
 \tag{10}
$$
For any other $q\nmid d$ in the block the sum of $H(v)$ over $q\mid y(v)$ is $(1+O(\zeta))Rw/q$. Dividing by $T$ gives $(1+o(1))w/(pqd)$, uniformly, since $R\sim T/(pd)$.

For a bad selected prime use the bound $T/h+1$ on multiples of $h$ in the original interval. By (2) we have $h/T\le\exp(cA+O(W))$. Even in the overshoot range, the contribution for this $q$ is at most
$$
 \left(1+e^{cA+O(W)}\right)\frac{w}{pqd}.
 \tag{11}
$$
In particular the loss here is absorbed by (10). A full block has reciprocal prime weight $\asymp1/L$ by [the prime estimate (8) in the profile note](gap-escape-profile.md#4-arithmetic-transfer), and excluding $q\mid d$ costs $O_{a_0}(T^{-a_0})$, since $\log d\le L+cA$. Equations (10)–(11) give (4). They also bound the contribution of bad primes, on either side of (4), by $e^{-100cA}$ times the unrestricted harmonic mass of the template. This proves the asserted additive error on any family with bounded total harmonic mass. Such boundedness on compact intervals is proved next.

## 5. Harmonic sums and the independent model

Let $D'$ denote the product of all red marks other than $p,q$, with $D'=1$ allowed. Temporarily drop all tests other than squarefreeness and the prime ranges. Then
$$
 \mathcal Z=\sum_{D'}\frac{1}{D'}=\prod_{\ell\ \mathrm{mark}}(1+1/\ell)=(1+o(1))U .
 \tag{12}
$$
Indeed $\sum_{\ell\ \mathrm{mark}}1/\ell=\log U+o(1)$ and $\sum_{\ell\ \mathrm{mark}}1/\ell^2=o(1)$ by the prime estimate and the lower cutoff $e^A$. Here and below the unrestricted sum over $D'$ allows all marks, with neither distinguished prime dividing $D'$ when those primes are chosen. The law with mass $1/(\mathcal Z D')$ is exactly independent inclusion with probabilities $1/(\ell+1)$.

For fixed $D',p$, a bounded interval $I$ of $t$ allows $x(q)$ to range over an interval of length at most $|I|$. Since $x(q)\ge a_0 U$, the reciprocal weight of allowed $q$ is $O_{a_0}((|I|+1)/U)$. This follows from the same prime estimate, whose error here is $o(1/U)$. The bound also applies to all blocks intersecting the interval after enlarging it by the error in (2). Summing first over $q$, then over $p$, and using (12) gives bounded total harmonic mass. Together with (4) this proves assertion 2, including its version with a separate sum over $p$. For any upper bound with nonnegative weights and $t(h)\in I$ one may use the full templates with $t_0$ in $I$ enlarged by $(W+1)(\log2)/A$ on both sides. Conversely templates in the interval contracted by this amount count only choices in $I$. This also justifies the rounding for variable weights by taking the supremum or infimum on the rounding interval.

Include any compact interval cutoff in the test $b$, so that the oscillation includes the boundary. When a coefficient $\Phi$ of the template is multiplied by a bounded test $b(t(h))$, replacing the test by $b(t_0)$ on a compact interval costs at most the maximum oscillation of $b$ over distances $(W+1)(\log2)/A$ times the mass with weight $|\Phi|$ in the enlarged interval. After rounding, (4) has absolute error $o(1)$ times the harmonic sum with weight $|\Phi b(t_0)|$. These statements follow by the triangle inequality and apply also to signed tests. No relative estimate for a signed sum after cancellation is needed.

For a bin $J$ in the lower range let $\lambda_J=\sum_{x(\ell)\in J}1/\ell$. In the harmonic sum a single free choice there contributes $\lambda_J$. Two ordered distinct primes there contribute $\lambda_J^2-\sum_{x(\ell)\in J}\ell^{-2}$, and unordered ones half as much. More generally one sums over distinct choices in each bin, with any prescribed slot labels, before applying (4). Each labeled choice individually still satisfies its hypotheses. In a full bin of width $2^{-\lceil100r\rceil}$ in shell $r$, the prime estimate gives $\lambda_J=(1+o(1))\int_J dx/x$ uniformly. The error $O((Ae^r)^{-100})$ is smaller than this integral by a factor tending to zero, and $\max_{x(\ell)\in J}\ell^{-1}/\lambda_J=o(1)$. Thus the two ordered choices have weight $(1+o(1))\lambda_J^2$ there. Short final bins may always use the exact weights or the upper bound $\lambda_J^2$.

The independent law in (12) is dominated on its squarefree outcomes by $1+o(1)$ times independent Poisson counts of means $1/\ell$. The ratio of the two masses at each such outcome is $e^{\sum 1/\ell}/\mathcal Z=1+o(1)$. For events of the bin counts one can also compare with a Poisson process of intensity $dx/x$ in the same range. The sum of the absolute errors in all bin means is
$$
 \ll\sum_{r\ge0} (1+e^{r+1}2^{\lceil100r\rceil})(Ae^r)^{-100}=o(1),
$$
including the short last bins. Couple each pair by using its common smaller mean and an independent extra Poisson count of the difference. With probability $1-o(1)$ all bin counts agree. This additive comparison concerns events or bounded tests. The exact discrete bounds above remain available for unbounded weights.

For upper bounds on events involving individual reserved primes one may take the supremum over choices inside each prescribed batch before using assertion 2. On the independent side this requires allowing perturbations of each reserved $x(\ell)$ by at most $(\log 2)/A$, since the batch lies in one dyadic interval. The total displacement is $O(1/W)$ for the retained patterns.

## 6. Discarded configurations

Under (12) every shell has expected count $O(1)$, by the prime estimate. The probability that any of the $O(W)$ lower shells exceeds $\lceil W^2\rceil$ is $o(1)$ by Markov's inequality and a union bound. The expected count in the reserved range is $r_2-r_1+o(1)=(\tau/4+o(1))W$ and its variance is at most its mean. Thus the condition on $k$ fails with probability $o(1)$.

The discarded incomplete batches have total reciprocal prime weight $o(1)$. In fact every dyadic interval meeting the reserved range has $D\ge e^{Ae^{r_1}}/2$ and is split at most once by shell boundaries for large $T$. The weight is therefore $O(\sum_D B/D)=o(1)$ over these powers of two. Each dyadic interval has total reciprocal prime weight $O(1/\log D)$, so the probability of two selected marks in any one such interval is at most $O(\sum_D(\log D)^{-2})=o(1)$. These estimates verify all the requirements on the reserved range outside probability $o(1)$. They also give a count $(\tau/2+o(1))W$ in probability above shell $r_1-1$, since $\log U-r_1=(\tau/2+o(1))W$.

By the harmonic bound in §5, all these deletions cost $o(1)$ in the unrestricted harmonic sum on a compact interval. For the excluded $p$ sum first over $q$ as in §5, then use (3) for each $D'$ with $d$ its part in shells $r\ge r_2$, and finally (12). This also costs $o(1)$. For $h\le T$ the incidence mass of any particular product with its distinguished primes is at most $1/h+1/T\le 2/h$, including on the deleted configurations. This proves assertion 3. We do not charge the excluded $p$ by this argument on overshoots.

## 7. The limiting density

It remains to evaluate the unrestricted harmonic mass for $t(h)$ in a fixed bounded interval $I$ with closure in $(-\infty,c)$. Put $u_p=(\log p)/L$, $v=x(D')/U$ and $s=1-u_p-v$. The range for $u_q$ is $s+I/U$ intersected with the available blocks. Away from $O_I(1/U)$ neighborhoods of $a_0,a$ for $s$, the reciprocal sum of admissible $q$ is
$$
 \frac{|I|}{U}\frac{\mathbf1_{\{a_0<s<a\}}}{s}+o(1/U),
 \tag{13}
$$
where the quotient is set to zero off the indicated interval. This uses the integral of $du/u$ on $s+I/U$ in the prime estimate. The omitted end blocks have logarithmic width $O(1/L)$ in $u_q$. For fixed $D'$ the boundary neighborhoods cost $O_I(1/U)$ in reciprocal $p$-weight since $u_p\ge\delta_*$. In them use the uniform $O_I(1/U)$ bound for the $q$ sum. Excluding either distinguished prime dividing $D'$ costs $o(1)$ overall because only $D'\le T e^{O_I(A)}$ can contribute, and each such $D'$ has $O_{a_0}(1)$ prime factors above $T^{a_0}$, each of reciprocal weight at most $T^{-a_0}$.

After summing over $p$ and $D'$, (12)–(13) give the mass
$$
 |I|\,\mathbb E_{\mathcal Z} J(v)+o(1),\qquad
 J(v)=\int_{\substack{\delta_*<u<1/3\\a_0<1-u-v<a}}
                 \frac{du}{u(1-u-v)} .
 \tag{14}
$$
The expectation uses (12). The replacement of the $p$ sum by the integral is uniform in $v$, since the integration interval has at most two endpoints and the integrand and its first derivative there are bounded in terms of the fixed parameters. The function $J$ is continuous and bounded on $[0,\infty)$ and vanishes for $v\ge1$.

For each integer $b\ge1$ independence gives
$$
 \log\mathbb E_{\mathcal Z} e^{-bv}
 =\sum_{\ell\ \mathrm{mark}}\frac{e^{-b u_\ell}-1}{\ell}+o(1)
 \longrightarrow\int_0^1\frac{e^{-bu}-1}{u}\,du .
$$
The expansion error is $O(\sum_{\ell\ \mathrm{mark}}\ell^{-2})$. The convergence on $u\ge\rho>0$ uses the prime estimate. The part below $\rho$ is $O_b(\rho+1/L)$ by $\sum_{\ell\le t}(\log\ell)/\ell=\log t+O(1)$ from [the elementary prime estimate](giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges). Thus all polynomial expectations in $e^{-v}$ converge. The continuous function $J(-\log s)$ on $0<s\le1$, extended by zero at $s=0$, is uniformly approximable by polynomials on $[0,1]$. For instance, average its values at $j/m$ against the binomial probabilities of parameters $m,s$. The resulting polynomials converge uniformly by uniform continuity and variance at most $1/(4m)$ for $j/m$. Consequently $\mathbb E_{\mathcal Z}J(v)$ converges to a finite constant $C$.

To see positivity, choose $u_0\in(\delta_*,1/3)$ and $s_0\in(a_0,a)$. The point $v_0=1-u_0-s_0$ lies in $(0,1)$ and $J$ is positive in a neighborhood of it. Under (12) the event that exactly one prime above $T^\rho$ is selected and its $u_\ell$ lies in a smaller neighborhood of $v_0$ has probability bounded below for every fixed sufficiently small $\rho>0$. Indeed its probability is the reciprocal sum in the smaller neighborhood times $\prod_{u_\ell>\rho}(1+1/\ell)^{-1}$ over marks, which has a positive limit. The independent contribution to $v$ from below this cutoff has expectation at most $\rho+O(1/L)$. Choose $\rho$ small enough for Markov's inequality to keep $v$ in a closed interval of positivity with probability bounded below.

By §6 the same limit $C|I|$ holds in (14) with all restrictions imposed. Using (2), squeeze the incidence mass on $I$ between the counts on templates for slightly contracted and enlarged intervals and apply (4). One can first use a fixed enlargement or contraction and then let its width tend to zero. This proves the assertion for intervals, including the absence of point masses in the limit. Approximation by step functions on a fixed compact interval, using the bounded mass there, proves assertion 1 for continuous compactly supported tests. The proof uses the same constant on underfills and overshoots.

## Completion matrix

| Obligation | Label | Status | Evidence |
| --- | --- | --- | --- |
| T1. Prime estimates and the macro prime ranges | PROVEN | Done, pen and paper | [Profile, (8)](gap-escape-profile.md#4-arithmetic-transfer), [Gap scale, §1](gap-scale.md#1-selecting-the-factors), [elementary prime sum](giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges) |
| T2. Inverse sieve for arbitrary representatives | PROVEN | Done, pen and paper | [Theorem 1 and Corollary 4](inverse-sieve.md#4-arbitrary-representatives) and [review](reviews/skeptic-inverse-sieve-2026-12-26.md) |
| T3. Singleton products, reserved batches, uniform tests and the restriction on $p$ | PROVEN | Done, pen and paper | §§1–3, (5)–(9) |
| T4. Transfer through the overshoot and the error for weighted tests | PROVEN | Done, pen and paper | §§4–5, (10)–(12) |
| T5. Independent inclusion, Poisson comparison and double bins | PROVEN | Done, pen and paper | §5 |
| T6. Discarded configurations and the cost on underfills | PROVEN | Done, pen and paper | §6 |
| T7. Limit on compact intervals and Theorem 1 | PROVEN | Done, pen and paper | §7, (13)–(14) |

## Scope

The transfer counts divisibility incidences. It permits discarding an additional condition on the position for an upper bound with nonnegative weights. An equality involving a further condition on the actual marks would need a separate argument. In particular, the theorem by itself does not determine how much of the mass lies on $X_i>T$ for negative $t$.

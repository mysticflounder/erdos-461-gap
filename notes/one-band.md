# Agreement from one band of primes in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461) · [Independent audit](reviews/skeptic-one-band-2026-12-26.md)

The uniform lower bound remains **CONJECTURED**. We study two intervals of the same length. The result below gives a necessary condition for two sequences of intervals with $f/T\to0$ that agree on one band of primes below $T^{1/3}$.

Let $T\to\infty$ through integers, take starts $n_1,n_2\ge0$ depending on $T$, and let $I$ be uniform on $\{1,\ldots,T\}$. For primes $p<T$ put $x_p=\log p/\log T$ and let
$$
 S_j=\sum_{p<T,\ p\mid n_j+I} x_p\qquad (j=1,2).
$$
Primes in $\mathcal C=\{p<T:p\mid n_1-n_2\}$ are called common. Their two divisibility conditions select the same positions. Primes in $\mathcal B=\{p<T:p\nmid n_1-n_2\}$ are called private. Their two conditions select disjoint positions.

**Theorem 1 (PROVEN, pen and paper).** Suppose $\mathbb P(S_j>1)\to0$ for $j=1,2$. If for some fixed $0<\alpha<\beta<1/3$,
$$
 \liminf_{T\to\infty}\ \sum_{\substack{p\in\mathcal C\\ \alpha\le x_p\le\beta}}\frac1p>0,
$$
then for every fixed $0<\gamma<1/2$,
$$
 \lim_{T\to\infty}\ \sum_{\substack{p\in\mathcal B\\ \gamma\le x_p\le1/2}}\frac1p=0.
$$
In particular this conclusion holds under the same agreement assumption when $f(n_j,T)/T\to0$ for both starts. Indeed $S_j>1$ implies $s_T(n_j+I)>T$. Any label greater than $T$ occurs only once because positions having that label differ by multiples of it. Thus $\mathbb P(S_j>1)\le f(n_j,T)/T$.

### Reduction to the first common primes

Use the measures
$$
 C_T=\sum_{p\in\mathcal C}\frac{\delta_{x_p}}p,\qquad
 B_T=\sum_{p\in\mathcal B}\frac{\delta_{x_p}}p
$$
with $\delta_x$ denoting unit mass at $x$. By the [prime sum estimates and compactness argument](two-intervals.md#preamble), from any subsequence one can extract a further subsequence on which these measures converge on compact subintervals of $(0,1)$ to $C,B$ with $C+B=dx/x$. In particular neither has atoms. If the conclusion of Theorem 1 fails, take a subsequence with the offending sum bounded below by a positive constant, then extract such limits. The hypothesis gives $C((0,1/3))>0$ and the failure gives $B((0,1/2))>0$. By [Theorem 1, part 2, for two intervals](two-intervals.md#preamble) it therefore suffices to contradict
$$
 C((0,r))=0 \quad\text{for some }r>0,\qquad C((0,1/3))>0. \tag{1}
$$
In particular $B$ restricted to $(0,r)$ is $dx/x$. Below, $\mu$ on lists is the product of $dx/x$ on each strictly decreasing simplex of positive coordinates, summed over lengths. Write $\sigma$ for the sum of a list.

A product of distinct common primes of total exponent above $1/2$ leaves less than $1/2$ of the exponent budget on each side. If both logarithmic sums were near one on its positions, the two lists of private primes would have nearly equal sums. The [two-list sieve estimate](two-intervals.md#1-two-sums-below-one-half) limits how often this can happen. To force both sums near one we prescribe a list of smaller private primes on each side. A moment estimate then allows the remaining prime contributions to be counted even after removing the exceptional positions with $S_j>1$.

## 1. Choice of exponents

Choose a point $b$ in the support of $C$ inside $(0,1/3)$, avoiding all rational points. This is possible since $C\le dx/x$. Let $h$ be the least integer with $c=hb>1/2$ and let $R=1-c$. Then $R>b$. For $b<1/4$ use $c<1/2+b$, and for $b>1/4$ use $h=2$.

Choose a positive $u$ slightly below $R/2$ and set $K=R-u$. Require $2u>b$. If $b<R/2$ require $b<u$ and $0<K-b<u$. If $b>R/2$ require
$$
 0<b-K<u,\qquad 0<2K-b<u.
$$
All these inequalities hold at $u=R/2$, so a small decrease is possible by continuity. Choose small open neighborhoods of $b,u$ and a constant $\tau>0$ so that for every tuple $p=(p_1,\ldots,p_h)$ in the first neighborhood to the $h$th power and every $s,s'$ in the second neighborhood,
$$
 \sum p_i>1/2+\tau,\quad \sum p_i+s+s'<1-4\tau,
 \quad s+s'>\max_i p_i+\tau,
 \quad 1-\sum p_i-s>\tau. \tag{2}
$$
Here $p_i$ denote exponents. Take the first neighborhood inside $(b/2,1/3)$. Fix $0<\theta<\min(r,b/4,\tau)$.

Say a positive vector $z$ has the moment property if finitely many nonnegative integer vectors $m$ with $m\cdot z<1$ have convex hull containing a neighborhood of $\mathbf1$. The property is open. It persists when any coordinate of $z$ decreases.

**List assertion (PROVEN, pen and paper).** There are constants $a,D,d>0$ and arbitrarily small $\varepsilon>0$ with families $G_\varepsilon$ of tuples $(p,A)$ having these properties.

1. $p_i$ are in the chosen neighborhood of $b$, and $\sigma(A)$ is in that of $u$. The decreasing list $A$ has marks in $(\varepsilon,\theta)$, at least one greater than $a$, and length at most $1.05\log(1/\varepsilon)$.
2. The vector
$$
 \left(p,A,1-\sum p_i-\sigma(A)-D\varepsilon\right) \tag{3}
$$
has the moment property.
3. $G_\varepsilon$ is a finite union of boxes on whose closures the strict conditions hold. Its measure for $C^{\otimes h}\otimes\mu$ is at least $d/\varepsilon$.

We prove the list assertion in §§3–5 after its arithmetic application.

## 2. Arithmetic application

Assume the list assertion. In all comparisons take $T\to\infty$ for fixed $\varepsilon$, then decrease $\varepsilon$ along the sequence in the assertion. Write $L=\log(1/\varepsilon)$.

For $j=1,2$ let $W_j$ count choices of an ordered common prime tuple and a decreasing list of private primes, all distinct, with exponent vectors $(p,A)\in G_\varepsilon$, dividing $n_j+I$. Let $W$ count a common tuple and two such lists, the first dividing $n_1+I$, the second dividing $n_2+I$. Their common tuple must be the same. Private primes cannot occur on both sides at a position, since they impose different residues.

For lists with total exponent bounded strictly below one, the probability of the prescribed divisibilities is the reciprocal of the product plus $O(1/T)$ by the Chinese remainder theorem. The relative error is uniformly $o(1)$ at fixed $\varepsilon$. Reciprocal sums over the boxes converge by measure convergence. Equal primes in two slots cost $o(1)$ in reciprocal products, since every prime used is $>T^\varepsilon$ and the total measure for each slot is bounded at this fixed $\varepsilon$. Thus
$$
 \limsup_T \mathbb E W_j\ll \varepsilon^{-1},
 \qquad \liminf_T \mathbb E W\gg\varepsilon^{-2}. \tag{4}
$$
The upper bound follows by summing over all decreasing private lists, giving at most $\exp(\int_\varepsilon^\theta dx/x)$. For the lower bound use (2) and integrate the square of $\mu\{A:(p,A)\in G_\varepsilon\}$ against the finite common measure restricted to the chosen neighborhood. Apply Cauchy–Schwarz and property 3.

We use the moment estimate in [logarithmic atom, Lemma 6.2](logarithmic-atom.md). It applies also to counts mixing the two starts. Group equal primes when expanding an integer monomial. Incompatible residue requirements contribute zero. All compatible ones give a single residue per distinct prime. Common and private restrictions decrease the reciprocal upper bounds. On compact sets having the moment property use a finite box cover with the same property at the upper corners of each box.

In particular $W$ has a moment greater than one bounded for fixed $\varepsilon$. For the vector $(p,A,A')$ each private unit vector can be added to or subtracted from $\mathbf1$ by (2). For each $p_i$ subtract some private coordinates from that increment, using a partial sum within $\theta$ of $p_i$ from the combined private lists. Their total exceeds $p_i$ by (2). Both signs of the resulting increment are allowed. These increments span, which gives the moment property. Hence
$$
 \mathbb E[W;\max_j S_j>1]=o(1). \tag{5}
$$

For each counted tuple in $W_j$ write $k=1-\sum p_i-\sigma(A)$. Count the further primes dividing $n_j+I$ with exponent at most $k-D\varepsilon$, excluding the tuple's primes, weighted by their exponent. Sum over the tuples to get $Z_j$. The Chinese remainder theorem and the prime log sum give
$$
 \mathbb E Z_j=\mathbb E\sum_{W_j}(k-D\varepsilon)+o(1).
$$
Indeed the total exponent is at most $1-D\varepsilon$, and excluding the prescribed primes costs $o(1)$ uniformly. The notation $\sum_{W_j}$ denotes summation over counted tuples. Both $Z_j$ and $W_j$ have bounded moments of some order above one for fixed $\varepsilon$. For $Z_j$ use (3), compactness, and monotonicity in the final coordinate, covering the last coordinate down to zero. For a box meeting zero the extra count is weighted by $x_q$ for a prime $q$. In any monomial every group containing a prime in that slot retains at least one factor $x_q$, since $0<x_q\le1$. The sum $\sum_{q<T}x_q/q$ is bounded, so the integer monomial estimates and Hölder interpolation still apply. For $W_j$ project away the last coordinate. On $S_j\le1$, every tuple contributes at most $S_j-1+k$ to $Z_j$. Removing $S_j>1$ by these moments gives
$$
 \limsup_T \mathbb E[W_j(1-S_j)_+]\le D\varepsilon\limsup_T\mathbb E W_j\ll1. \tag{6}
$$

Let $N_j$ count all private hits with exponent in $(\varepsilon,\theta)$ on side $j$. For a tuple counted by $W$ consider hits beyond its own side's designated list. Under the measure of mass $\mathbb E W$ that counts each tuple on each position, their number has mean $m+o(1)$ and variance $\le m+o(1)$ after normalization, with $m=\log(\theta/\varepsilon)$. Indeed one or two new distinct private primes can be prescribed by (2) and $2\theta<4\tau$. Both designated lists may be omitted from the new primes at reciprocal cost $o(1)$. Opposite-side designated primes cannot hit. Expansion of the first two factorial moments gives the estimates. Thus the discarded weight where either $N_j>2.2 L$ has relative limit superior $O(1/L)$, by property 1 and Chebyshev.

On the retained rows $W\le W_j\,2^{2.2 L}$ for each $j$, by counting all sublists for the other side. By (6) the weight where either $S_j<1-\varepsilon^{1/4}$ is $O(\varepsilon^{-1/4-2.2\log2})$ in limit superior, which is $o(\varepsilon^{-2})$ as $\varepsilon\to0$. Further, the sum of private exponents $\le\varepsilon$ on either side has normalized expectation $\le \varepsilon+o(1)$ under the tuple measure, by adding one marked prime and (2). Remove the weight where this sum exceeds $\sqrt\varepsilon$. By (4)–(5) and Markov, weight $\gg\varepsilon^{-2}$ remains.

On these rows set $d_j$ equal to the product of all private prime hits on side $j$ with exponent $>\varepsilon$. They satisfy
$$
 (d_1,d_2)=1,\qquad d_1d_2\le T^{1-2\tau},\qquad
 |\log(d_1/d_2)|\le (\varepsilon^{1/4}+2\sqrt\varepsilon)\log T.
$$
Indeed common contributions to the two sums agree and are $>1/2+\tau$. At least one prime in $d_1$ has exponent $>a$. Since $S_1\le1$, the common tuple has only $O_b(1)$ choices, so $W\ll_b 2^{\omega(d_1d_2)}$.

Use the proof of [two intervals, Lemma 2](two-intervals.md#1-two-sums-below-one-half) with $\eta=\varepsilon$, $\delta=\tau$ and the displayed two-list width. Put $k=2\lceil25 L\rceil$, $\rho=\tau/(2k)$ and $P_\varepsilon=\prod_{p\in\mathcal B,\ \varepsilon<x_p\le\rho}(1-2/p)$. The sieve bound for each exact pair is $3P_\varepsilon/(d_1d_2)$ apart from summable rounding errors. Their sum still vanishes at fixed $\varepsilon$ after weighting by $2^{\omega(d_1d_2)}\le 2^{1/\varepsilon}$, where $\omega$ counts distinct prime factors. With the remaining lists fixed, the distinguished prime has exponent in an interval of length $O(\varepsilon^{1/4})$ above $a$. Thus its reciprocal sum is $O_a(\varepsilon^{1/4})$ in limit superior, including its factor 2. For the remaining primes use
$$
 \prod_{p\in\mathcal B,\ x_p>\varepsilon}(1+4/p)
 \le \prod_{p\in\mathcal B,\ x_p>\varepsilon}(1+2/p)
       \prod_{x_p>\varepsilon,\ p<T}(1+2/p)
 \ll P_\varepsilon^{-1} L^2\varepsilon^{-2}.
$$
The first product on the right has the cited lemma's estimate and the second uses the prime harmonic sum. The retained weight is therefore $O(\varepsilon^{1/4}L^2\varepsilon^{-2})$ in limit superior, contradicting its lower bound. This proves the implication from the list assertion.

## 3. Simultaneous approximation of two targets

We use the Poisson samples $X$ from [logarithmic atom, §2](logarithmic-atom.md). There are independent counts of mean one and Poisson law in shells $(e^{-l-1},e^{-l}]$, with independent marks of density $dx/x$ there given the counts. Write $X^{(m)}$ for the first $m$ shells and $t_m=e^{-m}$. Write $F$ for the positive part of the positivity set of the conditional density of a random ternary signed sum of $X$, as in §3 of that paper. It has positive measure almost surely.

We need an additional alphabet
$$
 \mathcal D=\{(a,b)\in\mathbb Z^2:a,b\ge-1,\ a+b\le1\}.
$$
There are ten digits. With independent uniform digits $\zeta_i\in\mathcal D$, the sum $\sum_i X_i\zeta_i$ almost surely in $X$ has an $L^2$ density conditional on $X$. Denote its positivity set by $F_2$. On a further deterministic subsequence of the one in logarithmic atom, Lemma 2.1, almost surely in $X$, for almost every $y\in F_2$ and every open box $J\subset\mathbb R^2$ with rational endpoints, some choice of digits satisfies
$$
 \sum_{i\in X^{(m)}} X_i\zeta_i\in y+t_m J \tag{7}
$$
for all sufficiently large $m$ in that subsequence. Here and below a sum indexed by a list means the sum over its coordinate indices. By the cited Lemma 2.1 the one-dimensional assertion holds for ternary digits and almost every $y\in F$.

To prove (7), condition on shell counts with prefix sums $N_s=s+o(s)$, where $N_s$ counts all marks through the first $s$ shells. Put $\phi(v)=\mathbb E\exp(i\zeta\cdot v)$ for one digit. The probability of coincidence of two independent digits is $.1$. For any fixed line through zero the probability that their difference lies on that line is at most $.3$. In a parallel line partition with at most three digits per line, the sum of squares of counts is at most $3\cdot10$. If some parallel line contains four digits, its primitive integer direction has components and component sum of absolute value at most one, since the ranges of the two coordinates and their sum have length three. The line counts in each possible direction are $4,3,2,1$, with squared sum 30.

For frequencies $v$ put $M=|v|$ and $D_0=\min_w |w\cdot v|$ over nonzero differences $w\in\mathcal D-\mathcal D$. Divide into bins indexed by
$$
 s=\lfloor\log\max(1,M)\rfloor,\qquad
 r=\lfloor\log\max(1,D_0)\rfloor,\qquad 0\le r\le s
$$
since unit coordinate differences occur. Each bin has area $O(e^{s+r})$ by the strip bounds for the finitely many differences. For sufficiently small fixed $c_0>0$, differences with $|w\cdot v|<c_0 M$ lie on one line, by finiteness and invertibility of each pair of nonparallel differences. For a mark in shell $l$ the average of $e^{i X_i w\cdot v}$ is $O(e^l/|w\cdot v|)$ when the denominator is nonzero, by integration by parts. Consequently for a sufficiently large fixed integer $J_0$,
$$
 \mathbb E_X |\phi(X_i v)|^2\le q_1=.31\quad(l<s-J_0),\qquad
 \mathbb E_X |\phi(X_i v)|^2\le q_2=.105\quad(l<r-J_0).
$$
The first estimate retains only differences on the possible exceptional line at full weight and the second only zero differences. Multiplication over independent locations gives a bound on the mean square of the transform of the conditional finite law by
$$
 q_1^{N_{(\min(m,s-J_0))_+}}
 (q_2/q_1)^{N_{(\min(m,r-J_0))_+}}
 \ll_N \exp(-(1+\delta)(\min(m,s)+\min(m,r)))
$$
for some $\delta>0$, since $q_1,q_2/q_1<e^{-1}$. This also holds for $m=\infty$. Summation over bins at infinity gives the density claim by Plancherel.

For each rational box $J$ choose a nonnegative smooth function supported inside it with integral one. Form the conditional smoothed density at $y$ by taking the expectation of $t_m^{-2}$ times this function at $(\sum X_i\zeta_i-y)/t_m$ using the finite list. Its transform multiplier tends to one and is bounded by $O_J((1+t_m M)^{-3})$. Up to $s\le m$ the preceding estimates give summable bin majorants for mean-square convergence to the infinite transform, with pointwise convergence from absolute summability of $X$. Above $s>m$ the finite contribution is bounded by a constant times
$$
 \sum_{s>m}\sum_{0\le r\le s}
 e^{s+r-(1+\delta)(m+\min(m,r))-6(s-m)}
 =O(e^{-\delta m}),
$$
by summing separately over $r\le m$ and $r>m$. This proves convergence in mean square over locations and $y$ for fixed counts. Cap the integrated squared error in $y$ at one, average over counts and locations and extract a deterministic further subsequence making these capped expectations summable for every chosen box. Almost surely the uncapped integrated errors are then summable as well, giving convergence almost everywhere in $y$ for all boxes simultaneously. Positivity of the limit gives (7).

## 4. Balancing the common primes and the last coordinate

Use coordinates $(p_1,\ldots,p_h,q)$ apart from the private list, and unit vectors $e_i,e_q$. In the first case $b<R/2$ take the $h+1$ projected increments
$$
 e_i\ (1\le i\le h),\qquad e_q-e_1.
$$
For each seek a ternary private increment so the combined increment has dot product of absolute value $<\varepsilon$ against (3). Both signs will then be used. At the central exponents $(b,\ldots,b,K)$ the desired private signed sums form the vector $y^*=(-b,\ldots,-b,b-K)$ in $(-u,0)^{h+1}$.

In the second case $b>R/2$ take
$$
 v_1=e_1-e_q,\quad v_2=-e_1+2e_q,
 \quad v_3=-e_q,\qquad e_j-e_1\ (2\le j\le h).
$$
Use the first two with joint private increments drawn coordinatewise from $\mathcal D$. For the third use the negative sum of these two private increments. The resulting three full increments sum to zero, and every coordinate is at least $-1$. For the remaining projected increments use ternary private digits and include both signs. The target vector $y^*$ for the independent increments, omitting $v_3$, starts with $(K-b,b-2K)\in(-u,0)^2$ and has $h-1$ further coordinates zero. Errors $<\varepsilon$ in the independent increments give error $<2\varepsilon$ for the third.

In both cases write $V$ for the matrix of the $h+1$ independent projected increments, which span the projected space. Define $\mathcal S$ as $\{-1,0\}^{h+1}$ in the first case and $\{-1,0\}^2\times\{-1,1\}^{h-1}$ in the second. These are permitted digit assignments across all independent increments for a single private mark. The point $y^*/u$ is interior to their convex hull. Thus choose positive real masses $m_s$ for $s\in\mathcal S$ with
$$
 \sum_s m_s=u,\qquad \sum_s s m_s=y^*. \tag{8}
$$
For example, use the probabilities of independent two-point coordinates with those means, multiplied by $u$. The linear map of masses to the two quantities on the left of (8) has full row rank, because the digit assignments affinely span $\mathbb R^{h+1}$.

Suppose these projected increments are lifted as specified with errors $<\varepsilon$ for independent ones. Also suppose the private list admits a spanning set of ternary increments of discrepancy $<\varepsilon$, supported entirely on private coordinates. Then (3) has the moment property for any $D>2$ used to define its last coordinate. Indeed include both signs for the private spanning set. All full increments have coordinates at least $-1$ and their translates by $\mathbf1$ have dot product below one, since (3) has sum $1-D\varepsilon$. Their span is full, and they have a positive linear relation summing to zero by the opposite pairs and the three-term relation, when present. Their convex hull therefore contains a neighborhood of zero by the separating hyperplane theorem.

## 5. Choosing private lists with positive measure

Work on the subsequence in §3. Given $X$, take an independent sequence of initial targets uniform in $F$. By [logarithmic atom, Lemmas 3.1 and 4.1](logarithmic-atom.md), almost surely some finite prefix suffices for the rank conclusion. Use a fixed prefix length $M_0$ that suffices on a positive-probability event. On that event, adjoining any fixed finite number of further targets with joint density conditional on $X$ and the prefix, all in $F$, preserves the rank conclusion almost surely. Indeed the old equations force proportionality to the old list, and the new singleton equations in Lemma 3.1 impose the same proportionality on the new targets. Combinations involving new targets have conditional densities and avoid the exceptional null sets in Lemma 4.1. Thus for any such extension $U$ the list $(U,X^{(m)})$ has ternary increments spanning the entire private space at discrepancy $<t_m$ eventually, by Lemma 4.1 with parameter one.

For each assignment $s\in\mathcal S$ take a separate group of $n_s$ new targets, each conditionally independent and uniform on $F$. The initial targets take private digit zero for all projected increments. The new targets of group $s$ use assignment $s$. Scale every target and every shell sample by a fixed small $\lambda>0$. Let $M_s$ denote the total scaled mass of group $s$. Define
$$
 A_\infty=\lambda(U,X),\qquad A_m=\lambda(U,X^{(m)}),
 \quad q_\infty=1-\sum_i p_i-\sigma(A_\infty),\quad
 Y=\frac{-V(p,q_\infty)-\sum_s s M_s}{\lambda}.
$$
Here $V(p,q_\infty)$ denotes matrix multiplication by the column of common and final coordinates. Sample $p$ independently from the normalized restriction of $C^{\otimes h}$ to the chosen neighborhood. We claim that $\lambda$ and all $n_s$ can be fixed so the following event has positive probability.

* The initial prefix suffices, all scaled marks are below $\theta$, and $\sigma(A_\infty)$ is inside the chosen neighborhood of $u$.
* In the first case $Y\in F^{h+1}$. In the second case $Y\in F_2\times F^{h-1}$.

To see this, fix $X$ and the initial targets on the event where the prefix suffices, away from the null sets of §3. The set $F$ is bounded with finite positive measure, and $F_2$ is bounded with finite positive area. The sum of two independent uniform variables on $F$ has continuous density positive on some interval $(l_0,l_1)\subset(0,\infty)$, by continuity of translations in $L^2$ and the convolution formula. Sums of $2k$ such variables therefore have densities positive throughout $(kl_0,kl_1)$ by repeated convolution. For sufficiently small $\lambda$ choose positive integers $k_s$ with $\lambda k_s$ arbitrarily close to $2m_s/(l_0+l_1)$. With $n_s=2k_s$ the independent group masses have joint density positive throughout a box about $(m_s)$ of fixed positive radii independent of decreasing $\lambda$. For instance each radius may be $m_s(l_1-l_0)/(4(l_1+l_0))$ for all small $\lambda$.

The map in (8) sends this box onto a set containing a fixed open neighborhood of $(u,y^*)$, with a density positive throughout a possibly smaller neighborhood. This follows by using an invertible minor and integrating the remaining variables over a small box. The total input from $X$ and the initial prefix tends to zero with $\lambda$. If $p$ is sufficiently close to $(b,\ldots,b)$ and the total scaled private mass is sufficiently close to $u$, the vector $-V(p,q_\infty)$ is close to $y^*$. Hence the indicated neighborhood contains all pairs of the form
$$
 \left(t-\lambda\left(\sum X_i+\sum_{i\le M_0}U_i\right),\quad
 -V(p,1-\sum p_i-t)-\lambda y\right)
$$
for $t$ in a small interval about $u$ and all $y$ in the desired product of positivity sets, if $\lambda$ is sufficiently small. This affine map in $(t,y)$ is nonsingular. The product set has positive measure. Also $p$ has positive probability of lying in the required neighborhood since $b$ is a support point. All scaled individual marks are below $\theta$ when $\lambda$ is small as $F$ and $X$ are bounded. This proves the conditional assertion for some positive rational $\lambda$ and some tuple of integers $n_s$. Taking the countable union over these choices yields fixed choices working with positive probability. The same nonsingular map shows that $Y$ has a density given $X$, the initial prefix and $p$, so the approximations in §3 apply simultaneously to its components in the respective positivity sets.

Set $D=4$ and $\varepsilon=\lambda t_m$. In the definition of $Y$ replace $q_\infty$ by $q_m=1-\sum p_i-\sigma(A_m)-D\varepsilon$, producing $Y_m$. On the event $\sum(X-X^{(m)})\le H t_m$ we have
$$
 \|Y_m-Y\|_\infty\le 2(H+D)t_m.
$$
Choose $H$ sufficiently large that the complement has probability less than a quarter of our positive event, uniformly in $m$, by the expected tail $t_m$. Cover the fixed box of possible shifts $(Y_m-Y)/t_m$ by finitely many open rational boxes of diameter less than one in the maximum norm. Apply (7) and its one-dimensional version to each projected block of these boxes. On the chosen event, for all sufficiently large subsequence indices obeying the tail bound, there are digits for the shell marks producing the desired correction to $Y_m$ within $t_m$ in every component. After scaling, the errors are $<\varepsilon$. Section 4 and the rank conclusion at the start of this section now imply the moment property. Also $\sigma(A_m)\to\sigma(A_\infty)$ and $|A_m|=m+o(m)$ almost surely.

It remains to compare the sampling law with $C^{\otimes h}\otimes\mu$. By restricting our positive event before choosing $H$ we can assume fixed positive lower bounds on $|F|$ and every scaled target, and a fixed upper bound on the number of scaled $X_i$ above half this target lower bound. This uses countable exhaustion, positivity and summability. Choose $a>0$ equal to half the target lower bound. The conditions of the list assertion apart from its box and measure requirements hold on probability bounded below uniformly for all sufficiently large subsequence indices, by the preceding arguments and the tail bound. Every shell mark is $>\varepsilon$. Ties have probability zero.

Given $X$, the joint density of the fixed number of targets on the restricted event is bounded by a constant for the measure $\prod du_i/u_i$ on the scaled targets, by the lower bound for $|F|$, the fixed scaling and the upper bound $\theta$. In using this upper bound on a restricted integral discard the remaining event constraints except those on $(p,A_m)$ and the bound on marks above $a$. The decreasing scaled shell list has density $t_m$ with respect to $\mu$ on $(\lambda t_m,\lambda]$, since the count factorials cancel on sorting and each shell gives a factor $e^{-1}$. Interleaving the fixed number of ordered targets with this list incurs only bounded multiplicity, since all targets exceed $a$ and the number of shell marks above $a$ is bounded on the restriction (take $a$ equal to half the target lower bound, with the count bound at that level). Thus the probability is bounded by a constant times $t_m$ times the $C^{\otimes h}\otimes\mu$ measure of the lists satisfying the first two requirements. Their measure is $\gg1/\varepsilon$, with $\lambda$ fixed.

For each $m$ use finite unions of interior boxes with closures preserving the strict conditions and fixed moment witnesses, as in logarithmic atom, §5. More explicitly the admissible set in each allowed dimension is open, so countably many boxes suffice and a finite selection captures at least half the lower bound. Boundaries have measure zero. This proves the list assertion and completes the proof of Theorem 1. $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
| --- | --- | --- | --- |
| A. Compactness and reduction to (1) | PROVEN (paper) | ✅ done | Preamble and [two intervals, Theorem 1](two-intervals.md#preamble) |
| B. Prime sums, one-dimensional approximation and private rank | PROVEN (paper) | ✅ done | [Logarithmic atom, Lemmas 2.1, 3.1, 4.1 and §6](logarithmic-atom.md) |
| C. Moments of the two counts and the marked sum | PROVEN (paper) | ✅ done | §2 and [logarithmic atom, Lemma 6.2](logarithmic-atom.md#6-from-exponent-lists-to-windows) |
| D. Opposite-list multiplicity and the weighted two-list bound | PROVEN (paper) | ✅ done | §2 and [two intervals, Lemma 2](two-intervals.md#1-two-sums-below-one-half) |
| E. Simultaneous approximation for the ten digits | PROVEN (paper) | ✅ done | §3 |
| F. Full-dimensional moments and positive measure of the lists | PROVEN (paper) | ✅ done | §§4–5 |
| G. Agreement on every compact band up to $1/2$ from one band below $1/3$ | PROVEN (paper) | ✅ done | Theorem 1 |
| H. A uniform linear lower bound for all intervals | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

## Remaining range

**CONJECTURED.** Does Theorem 1 still hold with $\beta<1/2$ in its hypothesis? The present proof encounters a constraint at $1/3$. If every common exponent lies in $[1/3,1/2)$, a common product of exponent above $1/2$ needs at least two factors. With two such coordinates $p_1,p_2$, every nonnegative integer witness in the moment property has $m_1+m_2\le2$. Their convex hull cannot contain a neighborhood of $\mathbf1$.

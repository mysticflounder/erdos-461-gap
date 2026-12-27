# Shifting active prime factors for Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Problem statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461)

The unrestricted question remains **CONJECTURED**. This note treats one part of the [normalized gap argument](gap-escape.md). It shows how a constant limiting density of certain exceptional incidences above $T$ supplies a lower bound for the same density below $T$.

## 1. The incidence measure and the shift assertion

Use the notation and hypotheses of [the transfer estimate](gap-escape-transfer.md) and [the crowding argument, §1](gap-escape-crowding.md#1-setup-and-statement). In particular
$$
 L=\log T,\quad W=\log L,\quad A=W^2,\quad U=L/A,\quad
 x(a)=\log(a)/A,\quad X_i=s_T(n+i),\quad E=\{i:X_i>T\}.
$$
We work along a sequence with $T\to\infty$, $f(n,T)/T\to0$ and $\log X_i/L\to1$ in probability at a uniform position. The red marks are the prime factors of a squarefree divisor $h$ of $X_i$, all with $x\ge1$. Each incidence in the transfer family, including the distinguished primes $p,q$ and its other required data, has mass $1/T$ at
$$
 t=t(h)=x(h)-U .
$$
The transfer range is $t<c$ for a fixed $c>0$. Shell $r$ means $e^r\le x<e^{r+1}$, cut from the left into bins of width $w_r=2^{-\lceil100r\rceil}$ with a possibly shorter last bin. For a bin $B$ set
$$
 \lambda_B=\sum_{x(\ell)\in B}\frac1\ell,\qquad
 N_B=N_B(i)=\#\{\ell\mid X_i:x(\ell)\in B\},
$$
where $\ell$ ranges over primes. A bin in shell $r$ is active at $i$ when $N_B\ge e^{100r}$.

Let $H$ consist of incidences on $E$ with strong density at the first mesh point $j_0$ and no failed test at any mesh point in the crowding argument. Thus there are at least $(1+\delta)j_0$ distinct actual marks below $e^{j_0}$ in the $x$ coordinate. Tests are imposed already at weak density, with threshold $(1+\delta/2)j$. They ask for activity of individual red bins in shells selected from the red shell counts. In particular **which slots are tested is fixed by the row and the red shell counts**. No other typicality conditions enter $H$. Write $\mu_T$ for its measure in $t$.

**Proposition 1 (PROVEN, pen and paper).** Suppose $\mu_T$ converges against compactly supported continuous functions on $(0,c)$ to $\theta\,dt$. Then for each bounded open interval $J$ with closure in $(-\infty,0)$,
$$
 \liminf_{T\to\infty}\mu_T(J)\ge\theta |J| . \tag{1}
$$
Thus every local weak limit on $(-\infty,c)$ dominates $\theta\,dt$ on $(-\infty,0)$.

The argument first compares two opposite changes to the multiplicities of the red bins. At one of these two endpoints the test slots used for shifts have disappeared. Their bin positions can then be varied in pairs without changing the endpoint divisor. A product estimate for the Hellinger affinity forces most pairs to have nearly constant weight under this change. The assumed density on $(0,c)$ separates the two individual shifts. Moving several distinct slots at once then gives (1).

We use the following inputs.

* On each fixed compact subinterval of $(-\infty,c)$, red events below the reserved batches having probability $o(1)$ in the independent prime model have incidence mass $o(1)$ by transfer. The model uses independent inclusion probabilities $1/(\ell+1)$ for primes $\ell$, or $1/\ell$ with negligible error here.
* For the upper transfer bound we may sum with any nonnegative weights on templates of the lower primes, independent of the choice of $q$ within its dyadic block and of the prime choices within the reserved batches. The sum of incidences is bounded by a constant times the sum with the weight $1/h$ in place of the incidence count. We use only compact windows strictly below $c$ and allow the rounding errors of the transfer estimate. The restrictions on $p$ and the upper factor $d$, and the batch requirements, stay fixed when we change the lower primes. In the shells used below the only extra requirement is the cap $\lceil W^2\rceil$ per shell. Two different primes from one bin are allowed.
* By [propagation of activity](gap-escape-crowding.md) on $H$, outside mass $o(1)$ all red bins in the shells used below are active. These shells have indices between $0.0001 W$ and $0.02 W$, inside the propagation range since $j_0\le\lceil\sqrt W\rceil$. We use the [early sign estimate](gap-escape-signs.md) in the form specified in §2.

## 2. Templates and a choice of signs

Fix a positive dyadic rational $s<c/8$ and put $I_*=(2s,c-2s)$. All source intervals $I$ used below have closure in $I_*$. We use the complete shells in $[Y^{0.005},Y)$, where $Y=L^{0.02}$. Among the complete shells in $[Y^{0.005},Y^{0.01})$ use every shell containing exactly one red mark as a test slot for the shifts. This selection is separate from the activity requirements defining $H$. Denote the index set of test slots by $\mathcal R$ and write $R=|\mathcal R|$.

In §§2–6 a template is indexed by bins in the shells used for the changes. It records the exact red choices outside the shells used, including $q$ itself and the individual primes in the reserved batches. We group those outside choices into the templates of the transfer estimate only when applying its upper bound in §3. Inside these shells it records the occupied bins in increasing order, one slot per bin. Initially restrict the templates to the following conditions.

1. Every red mark inside the shells lies in a full bin, and no two of these marks share a bin. The count in each such shell is at most $\lceil W^2\rceil/2$.
2. There are at least $10^{-5}W$ test slots.
3. There is a sign vector $v=(v_j)$ on the recorded slots of the shells used, with $v_j\in\{-1,0,1\}$, $v_j=-1$ at every test slot and
   $$
    \left|\sum_j v_j y_j\right|\le s/2, \tag{2}
   $$
   where $y_j$ is the left endpoint of the bin $B_j$ of slot $j$.

The excluded red events have mass $o(1)$ on compact windows. Here are details. By [the prime sum with remainder, (8)](gap-escape-profile.md#4-arithmetic-transfer), a full bin $B$ with left endpoint $y$ in shell $r$ has
$$
 \lambda_B=\log(1+w_r/y)+O((Ay)^{-100})
           =(1+o(1))w_r/y . \tag{3}
$$
Indeed $w_r/y\gg e^{-71r}$, and the last partial bin has mass $O(w_r e^{-r})$. Hence $\lambda_{B\pm s}/\lambda_B=1+o(1)$ uniformly when the two bins are full and in the same shell. The shifts are exact bin translations for large $T$ since $s/w_r$ is an integer.

In the independent prime model the chance of a repeated bin in a given shell is at most $\sum_B\lambda_B^2/2\ll w_r e^{-r}$. The expected count per shell is $1+o(1)$, so Markov's inequality and a sum over $O(W)$ shells suffice for the cap. The probability of exactly one mark in a given shell is $e^{-1}+o(1)$, by multiplying the exclusion probabilities and summing the inclusion odds. These events are independent across shells, so the second condition follows outside probability $o(1)$ by Chebyshev's inequality. The third follows from [Theorem 1 for signed sums](gap-escape-signs.md#1-ranges-of-marks) with $j=\log Y$ and tolerance $s/2$. There are at most $0.005j+1$ test slots, selected using only shells below $\lceil0.02j\rceil$. The other nonzero signs lie in complete shells from index $\lceil0.02j\rceil$ through at most $0.99j+0.03\log j$, inside the range used here for large $j$. A discrepancy bound $s/4$ before rounding also suffices since the sum of the bin widths over the slots is $o(1)$.

Choose the lexicographically first vector among **all** vectors satisfying condition 3, using the slot order and $-1<0<1$. The sign construction is needed only for existence. When two test slots move in opposite directions by $s$ within their respective shells, the slot order stays fixed because each of those shells is a singleton. Every candidate has coefficient $-1$ in both slots. Its sum in (2) stays fixed, so the chosen vector stays fixed too.

Let $\widehat t$ be $t$ computed with bin left endpoints in the shells used, with $q$ rounded to its dyadic block's left endpoint and with the reserved batches rounded as in transfer. All other factors are unchanged. On the templates in question
$$
 |\widehat t-t|=o(1) \tag{4}
$$
uniformly over the represented primes. Indeed the total bin error is $O(W^3\max_r w_r)=o(1)$, the error from $q$ is at most $\log(2)/A$, and the batch error is $o(1)$. Write $\Omega$ for the templates satisfying the three conditions and $\widehat t\in I$, including the unchanged transfer restrictions.

Define $G$ by the row conditions $i\in E$, strong density at $j_0$, no failed tests and activity of **every** slot in the shells used. These tests are well defined without choosing individual primes within the bins. We count divisibility separately. At a fixed row and fixed outside data and shell counts, $G$ consists of a fixed indicator and the product of the activity tests on the recorded bins. Indeed the onset depends on the row alone, and which of the untouched red marks must be tested depends on the row and occupied shells alone. Write $\mathcal M$ for the source measure on rows and templates in $\Omega$ with this predicate. Its mass is
$$
 \|\mathcal M\|=\theta |I|+o(1). \tag{5}
$$
This follows from the assumed convergence, (4), the red exclusions above and propagation of activity. The limit has no atoms at the endpoints of $I$, so the uniform rounding error does not change the limit.

We will use the interior part of this source, on which each test bin is at distance greater than $2s$ from both ends of its shell. The discarded mass is $o(1)$, since the independent prime probability of a mark in the boundary strips is $O_s(\sum_r e^{-r})=o(1)$ by the same prime sum. We impose this interior condition only when taking lower bounds from the source.

## 3. Counting the two endpoints

For a template $\omega\in\Omega$ let $h_0$ be the product of all its outside primes. Abbreviate $\lambda_j=\lambda_{B_j}$ and $N_j=N_{B_j}(i)$. For $k=0,1,2$ put $(N)_0=1$, $(N)_1=N$, $(N)_2=N(N-1)$. On the space of rows $i$ and **original** templates $\omega$, define two measures by the point masses
$$
 \nu_\pm(i,\omega)=\frac{\mathbf1_{h_0\mid X_i}}{T}
           \prod_j (N_j)_{1\pm v_j}\lambda_j^{\mp v_j}.
 \tag{6}
$$
The signs refer to replacing a slot by $1\pm v_j$ red marks in its bin. Two marks are ordered and distinct, and a missing slot still has a specified bin in $\omega$. Original source mass at this point is
$$
 \mathcal M(i,\omega)=
     \frac{\mathbf1_{h_0\mid X_i}\mathbf1_G}{T}\prod_j N_j .
$$

We claim
$$
 \|\nu_+\|+\|\nu_-\|\ll_I 1. \tag{7}
$$
Both endpoint multisets of bins respect the shell caps. Each represented endpoint divisor is squarefree. Its rounded $t$ equals $\widehat t\pm\sum_j v_j y_j$, so by (2) and (4) the endpoints are in a fixed compact subinterval of $(0,c)$ for large $T$. The rounding error in (4) still holds with twice as many slots. All distinguished choices and the reserved batches stay unchanged.

Expand the falling factorials in (6) as sums over ordered prime choices in the bins. The resulting weights and template conditions are independent of the particular $q$ in its block and of the representatives in the batches. If several original templates give the same endpoint, add their nonnegative weights before applying transfer. There are no row tests in (6). Thus the transfer upper bound applies, and we may expand the resulting reciprocal sum back over original templates.

The contribution for each original template to that reciprocal sum is at most
$$
 \frac1{h_0}\prod_j \lambda_j^{1\pm v_j}\lambda_j^{\mp v_j}
     =\frac1{h_0}\prod_j\lambda_j . \tag{8}
$$
In particular a duplicated slot costs at most $\lambda_j^2$ before the normalizing factor, since we sum over ordered pairs. This is why choosing **one** vector per original template suffices. On expanding the right side of (8) each original red product with distinguished data has just one template, by distinctness of its bins and their fixed order. There is no sum over alternative sign vectors.

For completeness this last reciprocal sum is bounded. The distinguished data have bounded multiplicity, and $p\ge T^{a_0}$ for some fixed $a_0>0$. Write the original product as $p b$. With $b$ fixed the $t$ restriction, widened by one at both ends, limits $\log p$ to an interval of length $O_I(A)$. Its reciprocal prime sum is $O_I(A/L)$ by [the elementary prime estimates](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). The total reciprocal sum of the $b$ is bounded by
$\prod_{\exp A\le\ell<T}(1+1/\ell)\ll L/A$
over primes $\ell$. This proves (7).

Define a nonnegative function $D$ by setting it to zero off $G$ and otherwise putting
$$
 D(i,\omega)=\prod_j(N_j/\lambda_j)^{-v_j}.
$$
On $G$ every $N_j$ is at least $\exp(100r)$ in shell $r$. The indices $r$ are at least $0.0001 W$, and there are $O(W^3)$ slots. Consequently pointwise
$$
 \begin{aligned}
 D\nu_+&=\mathcal M\prod_{v_j=1}(1-1/N_j)=(1+o(1))\mathcal M,\\
 D^2\nu_+&\le (1+o(1))\nu_- .
 \end{aligned}\tag{9}
$$
The first product is used on $G$ only. For the second bound the ratio on $G$ when $\nu_->0$ is the first product divided by $\prod_{v_j=-1}(1-1/N_j)$. All errors are uniform.

## 4. Pairing the missing slots

On the interior source and for $j\in\mathcal R$ define
$$
 a_j=\mathbf1_{B_j+s\ \mathrm{active}}
       \frac{N_{B_j+s}/\lambda_{B_j+s}}{N_j/\lambda_j},
 \qquad
 b_j=\mathbf1_{B_j-s\ \mathrm{active}}
       \frac{N_{B_j-s}/\lambda_{B_j-s}}{N_j/\lambda_j}.
$$
Sample an ordered pair $(j,k)$ of different test slots uniformly, given the source point. We will show that
$$
 a_j b_k\ \longrightarrow\ 1 \quad\text{in measure}. \tag{10}
$$
This means that for every fixed $\epsilon>0$ the mass of $|a_j b_k-1|>\epsilon$ tends to zero, using interior source mass times the conditional pair probabilities.

Fix the row, the outside data and all shell counts. Use any matching of the $R$ test slots into $\lfloor R/2\rfloor$ pairs with at most one leftover. Fix also the bins of all unpaired slots, including every slot outside $\mathcal R$. For a matched pair, in a fixed order $(j,k)$, index the bins in their shells by integers $z_j,z_k$ starting at zero. Write $d_j=s/w_{r_j}$, $d_k=s/w_{r_k}$, where $r_j,r_k$ are their shell indices. Partition the full integer grid into two-point sets by the following rule. Fix a parity for this pair. If $\lfloor z_j/d_j\rfloor$ has that parity, take the partner
$$
 (z_j+d_j,z_k-d_k).
$$
Otherwise take $(z_j-d_j,z_k+d_k)$. This is an involution. Keep only sets with both configurations in full bins of their assigned shells.

Take products of these two-point sets over the matching. Every such cell meeting $\Omega$ lies entirely in $\Omega$. Changing the orientation of any pair preserves the shell counts, the rounded sum $\widehat t$ and the chosen vector $v$ by §2. No slot can collide with a different one because test shells contain only their single test slot. All interior source points belong to retained cells for every matching and parity choice. We include both orientations throughout the estimate even when one fails the interior condition or the activity tests.

In a cell of positive $\nu_+$ mass, normalize its restriction to a probability. Under this probability the orientations are independent. Indeed (6) at the test slots, all with $v_j=-1$, contributes just $\prod_{j\in\mathcal R}\lambda_j$ with no $N_j$ factor. Everything else in (6) is fixed in the cell. Each orientation probability is in $[1/3,2/3]$ for all large $T$ by (3). Moreover $D$ factors as a fixed nonnegative constant times a product of functions of the individual orientations. At each test slot its varying factor is
$$
 \mathbf1_{B_j\ \mathrm{active}}N_j/\lambda_j .
$$
This uses the product description of $G$, including the activity imposed in addition to the original tests.

Call a matched pair bad in this cell if the product of its two varying factors has values $A_0,A_1$ on the two orientations satisfying
$$
 |A_0-A_1|\ge\gamma\max(A_0,A_1)>0
$$
for a fixed $0<\gamma<1$. For a nonnegative function $Z$ with those values under probabilities $p_0,p_1$ in $[1/3,2/3]$,
$$
 \frac{(\mathbb EZ)^2}{\mathbb E Z^2}
 =1-\frac{p_0p_1(A_0-A_1)^2}{\mathbb E Z^2}
 \le 1-\gamma^2/9 .
$$
For other factors use Cauchy–Schwarz. If a cell has $b$ bad pairs, multiplication therefore gives
$$
 \int_{\mathrm{cell}} D\,d\nu_+
 \le e^{-\gamma^2 b/18}
 \sqrt{\nu_+(\mathrm{cell})\int_{\mathrm{cell}} D^2\,d\nu_+}.
$$
This includes cells where $D$ vanishes identically. For every fixed $\rho>0$ the cells with $b\ge\rho\lfloor R/2\rfloor$ thus have total source mass $o(1)$. Indeed their exponential factor is $O(e^{-c_{\gamma,\rho} W})$, and summing the square roots by Cauchy–Schwarz costs $O(1)$ by (7) and (9). This bound is uniform in the matching and parities, which can be chosen separately for each vector of shell counts.

Now take the matching uniformly at random, leaving one uniformly random slot over when $R$ is odd. Take independent uniform parities. At an interior source point the direction of each matched move is uniform between its two possibilities. When it moves slot $j$ forward and $k$ backward, the ratio of the new to the original two-factor product is $a_j b_k$, including zero if one new bin is inactive. If $|a_j b_k-1|>\epsilon$, the pair is bad with $\gamma=\epsilon/(1+\epsilon)$. The expected fraction of bad pairs is therefore at least the fraction of ordered distinct pairs violating the bound at this point. On integrating, the expected bad fraction has upper bound $\rho\|\mathcal M\|+o(1)$ by the preceding cell estimate. Let $\rho\downarrow0$ to obtain (10).

## 5. Separating the two shifts

Use $d\Pi$ for the interior source mass times the conditional uniform law on ordered distinct test slots $(j,k)$. Put $m_I=\theta |I|$, so $\|\Pi\|=m_I+o(1)$. We claim
$$
 \int a_j\,d\Pi\le m_I+o(1),\qquad
 \int b_k\,d\Pi\le m_I+o(1). \tag{11}
$$

For the first inequality, $j$ alone is uniform among the $R$ slots. On terms with $a_j>0$ replace $B_j$ by $B_j+s$, leaving the row and all other bins and data fixed. Every new red product is again counted by $H$ at this row. In fact the row remains in $E$ with the same strong density and weak density tests. The occupied shells are unchanged and the new bin is active. There is no need for a sign vector at the target. Its rounded position is $\widehat t+s$. Count its mass by the same bin representation as before, imposing just $H$ and omitting the sign and interior conditions. By single occupancy of this shell, replacing its bin changes the mass by the factor
$$
 \frac{N_{B_j+s}}{N_j}=a_j\frac{\lambda_{B_j+s}}{\lambda_j}
                         =(1+o(1))a_j ,
$$
uniformly by (3). This counts all target choices of the prime in that bin.

Given the target template and the moved slot, the original template is recovered by reversing the move. The possible slot labels at the target are the same $R$ labels, so summing with weight $1/R$ charges each target template at most once. Its actual $t$ lies in $I+s$ enlarged by $o(1)$ by (4). The assumed convergence bounds this mass by $m_I+o(1)$ since the closure of $I+s$ is inside $(0,c)$. This proves the first bound in (11). The second uses the move by $-s$ and the interval $I-s$.

By (10) the integral of $\sqrt{a_j b_k}$ has lower limit at least $m_I$, by restricting to the event $a_j b_k\ge1-\epsilon$ and letting $\epsilon\downarrow0$. Thus (11) gives
$$
 \int(\sqrt{a_j}-\sqrt{b_k})^2\,d\Pi=o(1).
$$
Together with (10) this implies $a_j\to1$ and $b_k\to1$ in measure. Indeed the square of the sum of the square roots is the square of their difference plus $4\sqrt{a_j b_k}$. In fact $\int(|a_j-1|+|b_k-1|)\,d\Pi=o(1)$, since the bounded negative parts of the two differences tend to zero in integral and (11) then bounds the positive parts. In particular, the backward ratio converges to one for a single uniformly sampled test slot. This deduction uses no upper bound on the individual ratios.

## 6. Moving several slots at once

Fix an integer $m\ge1$ and choose an ordered list of $m$ distinct test slots uniformly without replacement. For large $T$ we have $R\ge m$. Each marginal is uniform, so by §5 the product of their $m$ backward ratios converges to one in measure under the interior source and this sampling. Its integral has lower limit at least $m_I$.

Whenever this product is positive, move all $m$ bins back by $s$ simultaneously. These are different singleton shells. Each target bin is active at the same row, all required tests still hold, and the rounded position is $\widehat t-ms$. As in §5 the target mass is the source mass times the product of the ratios times $1+o(1)$ for fixed $m$. Given the target and ordered list of slots the source template is determined. The common sampling weight is $1/(R(R-1)\cdots(R-m+1))$, so the total charge is again at most the target mass. This gives
$$
 \liminf_{T\to\infty}\mu_T(J)\ge\theta |I|
 \quad\text{whenever }\overline{I-ms}\subset J .
$$
Here $J$ is open and the inclusion with margin absorbs (4).

The intervals $I_*-ms$, $m\ge1$, cover $(-\infty,0)$ because $|I_*|>s$ and its right endpoint exceeds $s$. Partition a given $J$ in (1) into finitely many disjoint open subintervals up to their endpoints, each with closure in some $I_*-ms$. This is possible by compactness of $\overline J$ and the open cover. For each piece use the preceding lower bound with $I-ms$ exhausting that piece from inside. Summing the finitely many bounds proves (1). The measure assertion follows by applying these bounds to compactly supported nonnegative continuous tests, approximated from below by step functions on disjoint open intervals.

## 7. Completion matrix

[Independent two-pass review](reviews/skeptic-gap-escape-shifts-2026-12-26.md)

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| Weighted transfer and independent red event bounds | PROVEN (paper) | ✅ done | [Transfer estimate, Theorem 1](gap-escape-transfer.md#2-statements) |
| Activity after early onset | PROVEN (paper) | ✅ done | [Crowding argument, §4](gap-escape-crowding.md#4-propagating-activity) |
| Existence of a ternary sign vector | PROVEN (paper) | ✅ done | [Early sign estimate](gap-escape-signs.md#1-ranges-of-marks) |
| Prime reciprocal estimates | PROVEN (paper) | ✅ done | [Elementary prime sum](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) and [prime sum with remainder](gap-escape-profile.md#4-arithmetic-transfer) |
| Template selection and rounding | PROVEN (paper) | ✅ done | §2 |
| Endpoint measures and normalization | PROVEN (paper) | ✅ done | §3 |
| Hellinger bound on the paired changes | PROVEN (paper) | ✅ done | §4 |
| Individual shifts and simultaneous transport | PROVEN (paper) | ✅ done | §§5–6 |
| Proposition 1 | PROVEN (paper) | ✅ done | §§2–6 |
| Local Lean proof including the prime sum with remainder | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |
| Uniform linear bound for arbitrary starts | CONJECTURED | ⬜ open | {{NEEDS_PROOF}} |

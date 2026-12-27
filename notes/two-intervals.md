# Agreement between two intervals in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Corpus statement](https://www.erdosproblems.com/461) · [Erdős Problems](https://www.erdosproblems.com/461) · [Independent audit](reviews/skeptic-two-intervals-2026-12-26.md)

The uniform lower bound remains **CONJECTURED**. We compare the choices of residue classes made by two starts at the same length. The [residue recovery theorem](residue-recovery.md) gives lists of possible choices. Here the aim is to force the two choices to coincide on almost all primes in a range, with primes weighted by their reciprocals.

Write $L=\log T$, $x_p=(\log p)/L$ and
$$
 S_j(i)=\frac1L\sum_{p<T,\ p\mid n_j+i}\log p
 \qquad(j=1,2),
$$
where $n_1,n_2\ge0$ and $T\ge2$ are integers. Take $I$ uniform on the integers from $1$ to $T$. The starts, as well as the following two sets, may depend on $T$.
$$
 \mathcal C=\{p<T:p\mid n_1-n_2\},\qquad
 \mathcal B=\{p<T:p\nmid n_1-n_2\}.
$$
Here and throughout $p$ denotes a prime. Call the primes in $\mathcal C$ common. Each of the two starts gives the same set of positions divisible after translation by a common prime. The two sets of positions for a prime in $\mathcal B$ are disjoint.

Consider any sequence $T\to\infty$ along which the measures
$$
 C_T=\sum_{p\in\mathcal C}\frac{\delta_{x_p}}p,\qquad
 B_T=\sum_{p\in\mathcal B}\frac{\delta_{x_p}}p
$$
converge on compact subintervals of $(0,1)$ to measures $C,B$. Here $\delta_x$ is unit mass at $x$. Such a subsequence always exists, by local boundedness, weak compactness on compact intervals and a diagonal argument. Indeed [the prime sum estimates](logarithmic-atom.md#6-from-exponent-lists-to-windows) give
$$
 \sum_{p\le z}\frac{\log p}p=\log z+O(1),\qquad
 \sum_{u<x_p\le v}\frac1p\longrightarrow\log(v/u)
 \quad(0<u<v\le1).
 \tag{1}
$$
In the second sum $p=T$ can be omitted. Thus $C+B=dx/x$ and neither limit has point masses. All fixed interior intervals are continuity sets.

**Theorem 1 (PROVEN, pen and paper).** The following two assertions hold.

1. Suppose $S_1(I),S_2(I)$ both tend to $1$ in probability. If $C$ is nonzero, then $B((0,1/2))=0$.
2. Suppose only that
   $$
    \mathbb P(S_j(I)>1)\longrightarrow0\qquad(j=1,2).
    \tag{2}
   $$
   If $C((0,r))>0$ for every $0<r<1$, then again $B((0,1/2))=0$.

In particular (2) holds when $f(n_j,T)/T\to0$ for both starts. A position with $S_j>1$ has smooth component greater than $T$, so it has a label that occurs just once. The conclusion gives
$$
 \sum_{\substack{T^a<p\le T^b\\p\nmid n_1-n_2}}\frac1p\longrightarrow0
 \qquad(0<a<b<1/2).
 \tag{3}
$$
The upper endpoint in (3) can be replaced by $1/2$ by (1). For example, if the two starts agree modulo every prime in $[2,T^\gamma]$ for any fixed $\gamma>0$ and both fractions of labels tend to zero, (3) holds along the original sequence. Otherwise one could extract conflicting limits on a subsequence.

### Proof strategy

On a position where both logarithmic sums are close to one, removing the common primes leaves two almost equal sums. If each remaining sum is bounded below one half by a fixed margin, we can count the two lists of primes together by the Chinese remainder theorem. A sieve prevents the many possible lists of small primes from overwhelming the estimate.

For part 2 we first pass to two shorter intervals on the same progression. Part 1 applied there settles the exponents below $1/4$ in the original intervals. We then use many products of common primes just below $\sqrt T$. They occur on enough positions that a coincidence of two primes of nearly the same size would be too frequent for (1) and the Chinese remainder theorem to allow.

## 1. Two sums below one half

Put
$$
 V_j=\sum_{\substack{p\in\mathcal B\\p\mid n_j+I}} x_p .
$$
In particular $V_1-V_2=S_1(I)-S_2(I)$.

**Lemma 2 (PROVEN, pen and paper).** Fix $0<a<1/2$ and $0<\delta<1/2$. Uniformly over both starts, the probability that
$$
 \max(V_1,V_2)\le1/2-\delta,\quad |V_1-V_2|\le w,\quad
 \text{some }p\in\mathcal B\text{ with }x_p\ge a\text{ divides } n_1+I
 \tag{4}
$$
tends to zero as $T\to\infty$ and $w\to0$.

*Proof.* Fix a sufficiently small $\eta>0$, put $R=\log(1/\eta)$, $k=2\lceil 25R\rceil$ and $\theta=\delta/(2k)$. Take $\eta<\theta<a$. The contribution of primes with $x_p\le\eta$ to either sum has expectation at most $\eta+O(1/L)+O(T^{\eta-1})$ by (1) and counting one class modulo $p$. Except for probability $O(\sqrt\eta)+o(1)$ both contributions are at most $\sqrt\eta$. Let $d_j$ be the product of the remaining primes of $\mathcal B$ dividing $n_j+I$. On (4) we then have
$$
 (d_1,d_2)=1,\qquad d_1d_2\le T^{1-2\delta},\qquad
 |\log(d_1/d_2)|\le (w+2\sqrt\eta)L .
 \tag{5}
$$

For fixed squarefree $d_1,d_2$ satisfying the coprimality and size conditions, we bound the probability that they are these exact products. First impose $d_j\mid n_j+I$. For primes $p\in\mathcal B$ with $\eta<x_p\le\theta$ and $p\nmid d_1d_2$, exclude both classes. Truncate inclusion-exclusion after $k$ primes. The even truncation is an upper bound, as follows from the alternating partial sums of binomial coefficients. If $q$ is a product of at most $k$ of those primes, the intersection has $2^{\omega(q)}$ classes modulo $d_1d_2q$, where $\omega$ counts distinct primes. Each class has probability $1/(d_1d_2q)+O(1/T)$. Since $q\le T^{\delta/2}$, the total rounding error for this pair is $O_\eta(T^{-1+\delta/2})$. Summed over all pairs of product at most $T^{1-2\delta}$ this is $o(1)$, using $\sum_{m\le X}\lfloor X/m\rfloor\le X(1+\log X)$.

Write
$$
 P_\eta=\prod_{\substack{p\in\mathcal B\\\eta<x_p\le\theta}}(1-2/p).
$$
The sum of $2/p$ over these primes is at most $3R$ for large $T$. The absolute tail beyond $k$ in the product expansion is at most
$\sum_{\ell>k}(3R)^\ell/\ell!\le 2(3eR/k)^k\le e^{-10R}$
for large $R$. Also $P_\eta\ge e^{-4R}$ by (1) and $\sum_{p>T^\eta}p^{-2}=o(1)$. Omitting the primes in $d_1d_2$ changes this product by a factor $1+o(1)$ uniformly, since there are at most $1/\eta$ such primes. Thus apart from the rounding errors each pair costs at most $3P_\eta/(d_1d_2)$.

Choose a distinguished prime of $d_1$ with $x_p\ge a$. With $d_1/p$ and $d_2$ fixed, (5) restricts $x_p$ to an interval of length at most $2w+4\sqrt\eta$. Its reciprocal sum for $x_p\in[a,1]$ is $O_a(w+\sqrt\eta+1/L)$ by (1), using the log-weighted estimate. Sum over the two remaining disjoint lists of primes, dropping size restrictions. Their reciprocal sum is at most
$$
 \prod_{\substack{p\in\mathcal B\\x_p>\eta}}(1+2/p)
 \ \ll\ P_\eta^{-1}\theta^{-2},
$$
by cancellation of the factors up to $\theta$ and (1) above $\theta$. Taking the limit superior in $T$ with $w\to0$ gives $O_{a,\delta}(\sqrt\eta(1+R^2))$. Letting $\eta$ tend to zero proves the lemma. $\square$

## 2. Intervals with concentrated logarithms

**Lemma 3 (PROVEN, pen and paper).** Suppose $S_1(I)\to1$ in probability. Fix $0<u<v<1$ and $0<a<b<1$ and an integer $h\ge1$ with $hv+b<1$. If $C((u,v))>0$ and $B((a,b))>0$, then with probability bounded away from zero, $n_1+I$ has at least $h$ distinct common prime factors in the first exponent interval and a prime factor of $\mathcal B$ in the second.

*Proof.* Put $k=h+1$. At a position, draw $k$ distinct prime factors of $n_1+I$ below $T$ in order, choosing the next with probability proportional to $x_p$ among those left. If too few are available, declare failure. Compare this to weights on ordered tuples
$$
 w(p_1,\ldots,p_k)
 =\prod_{j=1}^k\frac{x_{p_j}}{p_j(1-s_{j-1})},
 \qquad s_j=\sum_{r=1}^j x_{p_r},\quad s_0=0 .
$$
Use these weights on the region $s_k\le1-\xi$ with fixed $\xi>0$. By (1), their sum over distinct tuples tends to the integral of $\prod_j(1-s_{j-1})^{-1}$ against Lebesgue measure on this region in the positive orthant. Indeed $\sum_{p<T}(x_p/p)\delta_{x_p}$ converges to Lebesgue measure on $[0,1]$, its largest atom tends to zero and the boundary has measure zero. The integral is at most one, by choosing each successive coordinate uniformly between zero and the remaining length. For sufficiently small $\xi$ the weights on the desired tuples, common primes first, have limiting lower bound some $c>0$ independent of $\xi$. This follows by dropping the denominator factors $1/(1-s_{j-1})$ and applying (1) and the two positive mass hypotheses. Repeated primes contribute $o(1)$ on these fixed bands.

On $|S_1-1|\le\xi^2$, for each tuple with $s_k\le1-\xi$ the actual denominators $S_1-s_{j-1}$ are at least $(1-\xi)(1-s_{j-1})$. The probability that all the primes divide the translated position is at most $(1+T^{-\xi})/\prod p_j$. Thus the total probability on this event of drawing an undesired tuple in this region is at most
$$
 (1-\xi)^{-k}(1+T^{-\xi})(1-c+o(1)).
$$
To see that the other losses tend to zero as $\xi\downarrow0$ after $T\to\infty$, count prime factors with $2\xi<x_p<1/4$. Their mean tends to $\log(1/(8\xi))$ and their variance is at most the mean plus $o(1)$ by counting pairs modulo their products, with total rounding error $O(T^{-1/2})$. The probability of at most $k$ such factors therefore tends to zero in these successive limits. Otherwise every draw leaves at least one of these factors and hence $s_k\le 1+\xi^2-2\xi\le1-\xi$ on the indicated event. This proves the positive probability assertion. $\square$

**Proof of Theorem 1, part 1 (PROVEN, pen and paper).** For any $t\in(0,1)$ other than $1/2$ choose an integer $h$ with $1/2<ht<1$. One may take $h=1$ for $t>1/2$ and $\lfloor 1/(2t)\rfloor+1$ for $t<1/2$.

Take a point $t\ne1/2$ in the support of $C$. Choose an interval $(u,v)$ about $t$ so small that $hu>1/2$ and $hv<1$. If $B$ gave positive measure to any compact interval $[a,b]\subset(0,1-hv)$, Lemma 3 would give probability bounded away from zero of a common sum at least $hu$ together with a prime of $\mathcal B$ of exponent at least $a$ on side 1. Since both $S_j$ tend to one in probability, for any $0<\delta<hu-1/2$ this contradicts Lemma 2. Indeed $|S_1-S_2|$ is at most some $w=w(T)\downarrow0$ with probability tending to one. Thus $B$ vanishes on $(0,1-hv)$.

Consequently $C$ has points of support arbitrarily close to zero. For any fixed $b<1/2$, take $t>0$ so small that $ht\le1/2+t<1-b$ with the indicated choice of $h$. The same argument on a sufficiently small interval about $t$ excludes all mass of $B$ on $(0,b]$. $\square$

## 3. Sampling common products

Write $H=\sum_{d\in\mathcal D}\mathbf1_{d\mid n_1+I}$ for a family of squarefree products of common primes. We use the following estimate in two different ranges. All constants in limit errors may depend on the fixed family parameters.

**Lemma 4 (PROVEN, pen and paper).** Fix $0<\varepsilon<1/8$. Suppose
$$
 T^{1/2-2\varepsilon}<d<T^{1/2-\varepsilon}
 \quad(d\in\mathcal D),\qquad
 \sum_{d\in\mathcal D}\frac1d\longrightarrow m>0,\qquad
 \sup_T\mathbb E H^{2+\zeta}<\infty
 \tag{6}
$$
for some fixed $\zeta>0$. Suppose that $x_p\ge c>0$ for every prime in every $d$. Under (2), give each pair $(d,i)$ with $d\mid n_1+i$, $1\le i\le T$, equal probability. Then for both $j=1,2$ the probability of $S_j(i)>1$ is $o(1)$ and
$$
 \mathbb E_{\mathrm{pairs}}(1-S_j(i))_+\le2\varepsilon+o(1).
 \tag{7}
$$

*Proof.* The number of pairs is $(m+o(1))T$ by counting each class. Put
$$
 Z_j(i,d)=\sum_{\substack{p\le\sqrt T,\ p\nmid d\\p\mid n_j+i}}x_p .
$$
The average of $Z_j(i,d)$ for each $d$ over its positions is $1/2+o(1)$ uniformly, by (1) and the count modulo $dp$. The error in averaging the individual classes is $O(d\sqrt T/T)$ and the omitted terms in (1) contribute $o(1)$ after normalization, since $p\ge T^c$ for $p\mid d$ and $\omega(d)\le1/c$. The unrestricted sum $Z_j(i,1)$ has bounded second moment by counting pairs of primes up to $\sqrt T$ modulo their product as in Lemma 3, or just using the bound $2/(pq)$ for distinct primes and $2/p$ on the diagonal. If $E$ is the union of the two events in (2), Hölder's inequality with (6) gives
$$
 \mathbb E\big[\mathbf1_E H(1+Z_j(I,1))\big]=o(1).
$$
Off $E$ each pair satisfies $1\ge S_j(i)\ge(\log d)/L+Z_j(i,d)$. Using the trivial bound one for the positive deficit on $E$ proves (7). $\square$

**Proposition 5 (PROVEN, pen and paper).** Under the assumptions of Theorem 1 part 2, $B((0,1/4))=0$.

*Proof.* We adapt the selection argument in [Rough divisors, §7](rough-divisors.md#7-selection-of-shorter-intervals). Let $\varepsilon\downarrow0$. At each fixed $\varepsilon$, choose a point $t$ of the support of $C$ in $(0,\varepsilon/10)$, then an integer $h$ with $1/2-2\varepsilon<ht<1/2-\varepsilon$ and $(2h+1)t<1$. The spacing $t$ permits this choice. Take $0<u<t<v$ close enough to $t$ that $hu,hv$ obey the same strict bounds and $(2h+1)v<1$. Use all products $d$ of $h$ distinct common primes in this band $(u,v)$. Their reciprocal sum tends to $C((u,v))^h/h!>0$, by expanding the power and discarding repeated primes. If $N$ counts such primes dividing $n_1+I$, then $H^{2+1/h}\le N^{2h+1}$ has bounded expectation. Expand the moment and group equal primes. The probability of each product of distinct primes dividing $n_1+I$ is at most twice its reciprocal because the product is below $T$. This verifies (6).

For each $d$ use $M=\lfloor T/d\rfloor$ and $r_j=\lfloor n_j/d\rfloor$. Since $n_1$ and $n_2$ have the same remainder modulo $d$, the first $M$ hits correspond to the same positions, with
$$
 n_j+i=d(r_j+l),\qquad 1\le l\le M .
$$
At most one pair per $d$ is lost. For $p\le\sqrt T$ with $p\nmid d$, the contribution to $Z_j(i,d)$ comes from a prime of $r_j+l$ below $M$. For $p\mid d$ the proportion of $l$ with $p\mid r_j+l$ is at most $1/p+1/M$, so the probability of any such repetition tends to zero, uniformly in $d$. Away from repetitions and $E$, the sum of log prime factors counted once in $r_j+l$ below $M$, divided by $L$, lies between $Z_j(i,d)$ and $\log(T/d)/L$. The proof of Lemma 4 gives average lower endpoint $1/2+o(1)$ also on this restricted set. Indeed the removed pairs have probability $o(1)$ and $Z_j$ has a bounded moment of order $1+\xi$ under the pair law for some $\xi>0$, by (6), the bounded second moment of $Z_j(I,1)$ and Hölder.

Divide those sums by $\log M$ in place of $L$, and call the result $\widetilde S_j(l)$. We have $\log M/L\in[1/2+\varepsilon-o(1),1/2+2\varepsilon]$, and $\log(T/d)-\log M=O(1/M)$. Consequently the pair average on the first $M$ hits of
$$
 \sum_{j=1}^2 \min(1,|\widetilde S_j(l)-1|)
$$
is $O(\varepsilon)+o(1)$ with an absolute constant in the first term. Choose a $d$ with conditional average no larger than this. Let $\varepsilon$ decrease to zero sufficiently slowly to take these conclusions along one sequence of choices. Explicitly, use each successive fixed $\varepsilon$ only beyond an index at which the summed error is below $\varepsilon$ for all subsequent indices. We obtain shorter windows with $\log M/L\to1/2$ and both $\widetilde S_j\to1$ in probability.

For $p\nmid d$, agreement of $r_1,r_2$ modulo $p$ is precisely agreement of $n_1,n_2$, since $d(r_1-r_2)=n_1-n_2$. At any fixed positive lower bound on $x_p$, the exceptional primes dividing $d$ have total reciprocal weight $o(1)$, since only boundedly many can occur there. The limiting measures in the new exponent variable on $(0,1)$ are therefore the images of $C,B$ restricted to $(0,1/2)$ by $x\mapsto 2x$, by continuity at the endpoints. The common measure is nonzero by hypothesis. Part 1 of Theorem 1 gives the desired conclusion. $\square$

## 4. Many common products just below the square root

We next obtain (6) for a family whose reciprocal sum is bounded below independently of the width, and control how many of its incidences can be on a small set of positions.

Use [Theorem 2 on lists of exponents](logarithmic-atom.md#1-the-geometric-statement) with $\theta=1/3$. Divide each coordinate by two, and put $w=H_j/2$ in its notation. Thus $w\downarrow0$ along a sequence. For each fixed $w$ the resulting lists lie in finitely many boxes with pairwise disjoint coordinate intervals within each box. They have the following properties.

- Every mark belongs to $(w,1/6)$ and the sum belongs to $(1/2-w,1/2-w/2)$.
- On each closed box there is a fixed spanning family of vectors $v$ with entries in $\{-1,0,1\}$ satisfying $|v\cdot x|<w/8$.
- Their measure, with density $\prod_i dx_i/x_i$ in decreasing order, is at least $c_0>0$ independent of $w$. Scaling preserves this measure.

Take the family of squarefree products of common primes with exponent lists in these boxes. For each fixed $w$ its reciprocal sum tends to the stated measure, by (1) and Proposition 5. Also $H$ has a bounded moment of some order strictly above two. To check this, for each box with a list $x$ of length $k$, the integer vectors $2\mathbf1\pm v$ have nonnegative entries and their dot products with $x$ are strictly below $1$. This holds at the upper corner as well. Their convex hull contains a neighborhood of $2\mathbf1$ by spanning and central symmetry, hence contains $(2+\zeta)\mathbf1$ for some $\zeta>0$. Expand the prime-count monomials for these vectors as in Proposition 5, and apply Hölder with the convex combination. This bounds the $(2+\zeta)$-moment of the product of the $k$ counts. Taking a finite sum over boxes proves the stated bound, decreasing $\zeta$ if necessary. This argument also works for any subfamily.

Here is the counting estimate used to restrict multiplicities. For $0<w<1/10$, let $\mathcal R$ consist of squarefree integers with all prime factors in $T^w<p<T$, including $1$. Fix $r>0$. For each integer $0\le j\le 2/w$, write
$$
 A_j(r)=\sum_{\substack{v\in\mathcal R\\jw\le(\log v)/L<(j+1)w}}
 \frac{r^{\omega(v)}}v .
$$
All inequalities in the next two paragraphs hold for each fixed $w$ and all sufficiently large $T$ depending on $w$, with constants independent of $w$.

**Lemma 6 (PROVEN, pen and paper).** We have
$$
 A_j(r)\ll_r (j+1)^{r-1}.
 \tag{8}
$$
For $r=2/3$ and any subfamily $\mathcal D$ of the products from the boxes,
$$
 \sum_{d,e\in\mathcal D}
 \frac{r^{\omega([d,e])}}{[d,e]}\ll 1 ,
 \tag{9}
$$
where $[d,e]$ denotes the least common multiple.

*Proof.* The possible primes up to exponent $(j+1)w$ give Euler product
$\prod(1+r/p)\ll_r(j+1)^r$ by (1). This suffices at $j=0$. For $j\ge1$ multiply each weight by $\sum_{p\mid v}x_p\ge jw$, distinguish one prime $p$, and sum first over it with $v/p$ fixed. Its possible exponent interval has length at most $w$, so $\sum x_p/p\le w+O(1/L)$ there by (1). The remaining factors cost at most the Euler product. Dividing by $jw$ proves (8).

Write $s=(d,e)$ for the greatest common divisor and set $a=d/s$, $b=e/s$. We may remove the pairwise coprimality restrictions among $s,a,b$ after writing the summand as their three weights. Put $N=\lfloor 1/(2w)\rfloor$. If $s$ lies in bin $j$, then $0\le j\le N$ and the indices for $a,b$ each differ from $N-j$ by at most three. By (8) the sum in (9) is at most a constant times
$$
 \sum_{j=0}^N (j+1)^{-1/3}(N-j+1)^{-2/3}\ll1 .
$$
The last bound follows by splitting at $N/2$ and summing the powers on each half. $\square$

**Lemma 7 (PROVEN, pen and paper).** For each sufficiently small $w$ as above one can take a subfamily with
$$
 \omega(d)\le (21/20)\log(1/w),\qquad
 \lim_{T\to\infty}\sum_{d\in\mathcal D}1/d=m_w\ge c_0/2 .
 \tag{10}
$$
For this family (6) holds with $\varepsilon=w/2$. Let $N_0(I)$ count the common prime divisors of $n_1+I$ with $x_p>w$. For $\alpha=(21/10)\log(3/2)<1$ we have
$$
 \mathbb E\big[H^2\mathbf1_{\{N_0(I)\le(21/10)\log(1/w)\}}\big]
 \ll w^{-\alpha}
 \tag{11}
$$
with an absolute implied constant for each fixed $w$ and sufficiently large $T$.

*Proof.* Discard the lists violating the length bound in (10). Taking $r=21/20$ in (8) and summing over the bounded number of bins near $1/2$ gives a discarded reciprocal sum of order at most
$$
 w^{r\log r-(r-1)}=o(1)
$$
as $w\downarrow0$. The limiting sum still exists by the box description. This proves (10), and the moment bound above verifies the remaining assertion of (6). For (11) put $r=2/3$ and $K=(21/10)\log(1/w)$. Every pair of simultaneous hits on the restricted event has $\omega([d,e])\le K$. Its probability is at most $2/[d,e]$ since $[d,e]\le de<T$. Bound the restriction by $r^{-K}r^{\omega([d,e])}$ for the possible pairs, sum and apply (9). $\square$

## 5. The remaining range of exponents

**Proof of Theorem 1, part 2 (PROVEN, pen and paper).** Suppose after Proposition 5 that there are $1/4<a<b<1/2$ with $B((a,b))=\beta>0$. Fix a sufficiently small $w$ and the family in Lemma 7. All limiting estimates with $w$ fixed refer to $T\to\infty$. Let $P(I)$ count primes of $\mathcal B$ in the band $(a,b)$ dividing $n_1+I$.

For each $d\in\mathcal D$ and such a prime $p$, the hit $dp\mid n_1+I$ has probability $(1+o(1))/(dp)$ uniformly since $dp\le T^{1/2+b}$. Given this hit, for $c=(1/2-b)/2$ the expected number of common primes with $w<x_q\le c$, $q\nmid d$, dividing $n_1+I$ is at most $\log(1/w)+O_b(1)+o(1)$. Indeed each conditional probability is $1/q+O(dp/T)$ by counting modulo $dpq$, and $T^c dp/T=o(1)$. Write $D=\log(1/w)$. By Markov's inequality, for sufficiently small $w$ at least a fixed positive fraction of these hits has at most $(1+1/40)D$ such additional primes. This is uniform in $d,p$. The weighted loss from $E=\{S_1>1\}\cup\{S_2>1\}$ is $o(1)$ because
$$
 \mathbb E[H P\mathbf1_E]=o(1)
$$
by (6), the bounded second moment of $P$ from $2b<1$, and Hölder. Off $E$ at most $1/c$ distinct common prime divisors of $n_1+I$ have exponent above $c$. Together with (10) these bounds give
$$
 N_0(I)\le (21/20)D+(1+1/40)D+1/c\le(21/10)D
$$
for sufficiently small $w$. Also $P\le 1/a$ off $E$. We have therefore obtained
$$
 \mathbb E\big[H\mathbf1_{\{P\ge1,\,I\notin E,\,N_0(I)\le(21/10)D\}}\big]
 \ \ge\ c_1 m_w
 \tag{12}
$$
for some $c_1>0$ independent of $w$ and all sufficiently large $T$.

By (7) we may impose $1-S_j(I)\le K_1 w$ for $j=1,2$ in (12), losing at most $c_1m_w/4$ by taking $K_1$ sufficiently large, independently of $w$. Choose $\lambda>0$ so small that $1/4+\lambda<a$ and $2(1/4-\lambda)>b$. For each side the sum of exponents of its primes in $\mathcal B$ below or at $1/4-\lambda$ tends to zero in second moment. Its reciprocal-weighted prime sum tends to zero by Proposition 5 and (1), bounding the part below any fixed small $\eta$ by $\eta+o(1)$. The second moment is at most twice the sum of the squared weights divided by the corresponding primes plus twice the square of the reciprocal-weighted sum, by counting pairs. Both expressions tend to zero. Since $\mathbb E H^2$ is bounded for fixed $w$, we may require that each of these two small-prime contributions is at most $w$ at a further cost $o(1)$ in (12).

On the retained event with $H>0$ the sum of the common marks is at least $1/2-w$. Thus $V_j\le1/2+w$. On side 1 there is a prime $p$ from the band $(a,b)$, so no other prime of $\mathcal B$ above $1/4-\lambda$ in exponent can occur on that side, for $w$ sufficiently small. We have
$$
 x_p\le V_1\le x_p+w,\qquad |V_2-V_1|\le K_1w .
$$
With $w$ small, zero primes of $\mathcal B$ above $1/4-\lambda$ in exponent on side 2 would give $V_2\le w$, while two or more would give $V_2>b+(1+K_1)w$. Consequently there is a prime $q\in\mathcal B$ on side 2 with
$$
 |x_q-x_p|\le(K_1+2)w .
 \tag{13}
$$
The two primes differ since their classes for any one prime in $\mathcal B$ are disjoint.

The probability of any such pair is $O_{a,b,K_1}(w)$ for all sufficiently large $T$. In fact $pq\le T^{2b+(K_1+2)w}<T$ for small $w$. The two congruences have joint probability at most $2/(pq)$, and (1) bounds the reciprocal sum on the interval (13) by $O_{a,K_1}(w+1/L)$. Cauchy–Schwarz and (11) now bound the retained expectation in (12) by
$$
 O_{a,b,K_1}\big(w^{(1-\alpha)/2}\big).
$$
This contradicts its lower bound $c_1m_w/2\ge c_1c_0/4$ as $w\downarrow0$ along the chosen sequence. Thus $B((0,1/2))=0$. $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
| --- | --- | --- | --- |
| A. Sums below one half by a fixed margin cannot match on a positive fraction with a fixed large mark | PROVEN (paper) | ✅ done | Lemma 2 |
| B. Positive probability of chosen prime factors under concentration | PROVEN (paper) | ✅ done | Lemma 3 |
| C. Agreement under concentration of both logarithms | PROVEN (paper) | ✅ done | §2 |
| D. Two shorter intervals and agreement up to exponent $1/4$ | PROVEN (paper) | ✅ done | Lemma 4 and Proposition 5 |
| E. Many products with a bounded moment above order two | PROVEN (paper) | ✅ done | §4 and [Theorem 2](logarithmic-atom.md#1-the-geometric-statement) |
| F. Weighted counts and the restricted second moment | PROVEN (paper) | ✅ done | Lemmas 6 and 7 |
| G. Agreement up to exponent $1/2$ under (2) and the common-prime hypothesis | PROVEN (paper) | ✅ done | §5 |
| H. A uniform linear lower bound for all intervals | CONJECTURED | Open | {{NEEDS_PROOF}} |

**Remaining question.** When (2) holds and the common primes have positive reciprocal mass in a single exponent interval, can one dispense with the assumption about common mass arbitrarily close to zero? The argument in Proposition 5 uses this assumption to reach a product of exponent just below $1/2$.

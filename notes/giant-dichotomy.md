# Large smooth components and their multiplicities in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement and notes](https://www.erdosproblems.com/461) · [Independent review](reviews/skeptic-giant-dichotomy-2026-12-26.md)

The uniform linear bound remains **CONJECTURED**. The corpus notes report the Erdős–Graham bound $f(n,T)\gg T/\log T$. The elementary argument below gives a weaker unconditional lower bound and relates the number of distinct labels to the number of positions with labels above $T$. It does not use the reported bound.

Let $T\ge 2$ and $n\ge 0$ be integers, let $m$ be uniform on $[n+1,n+T]$ and put
$$
 L=\log T,\qquad X=s_T(m),\qquad E=\mathbb P(X>T),\qquad F=f(n,T)/T .
$$
All logarithms are natural. Call a label $X>T$ a giant. If the same label $y$ occurs at two positions, their difference is divisible by $y$. In particular every giant occurs once, so $E\le F$.

**Theorem 1 (PROVEN, pen and paper).** There are absolute constants $C,B_0>0$ such that for every real $B_0\le B\le L/3$ at least one of the following bounds holds.
$$
 F\ge \exp\!\left(-C\big(B+\log(L/B)\big)\right)
 \qquad\text{or}\qquad
 E\ge \exp(-CL/B).
 \tag{1}
$$

**Corollary 2 (PROVEN, pen and paper).** Uniformly in $n$, for all sufficiently large $T$,
$$
 f(n,T)\ge T\exp(-C_1\sqrt{\log T}).
 \tag{2}
$$
There is an absolute $C_2$ such that for all sufficiently large $T$, whenever $A=\log(1/F)\ge C_2\log L$, one has $E>0$ and
$$
 A\log(1/E)\ll L .
 \tag{3}
$$
The constants in the corollary are absolute.

## 1. Divisors built from successive prime ranges

The proof counts divisors $d$ of $m$ made by taking one prime from each of several disjoint ranges. All the products lie close enough to $T$ that a single ordinary label $y\le T$ can contribute few divisors, even after counting every occurrence of $y$. For giants we estimate the contribution by Hölder's inequality. In each moment we duplicate one prime range and omit some later ranges so that all the products still fit below $T$.

We need an elementary prime estimate. For real $z\ge 2$,
$$
 \sum_{p\le z}\frac{\log p}{p}=\log z+O(1).
 \tag{4}
$$
Indeed, the product of primes in $(h,2h]$ divides $\binom{2h}{h}\le 4^h$ for integers $h\ge1$. Summing over powers of two gives $\sum_{p\le z}\log p\ll z$. In the expansion of $\log(N!)$ with $N=\lfloor z\rfloor$, the terms from powers $p^a$ with $a\ge 2$ total at most $N\sum_p\log p/(p(p-1))=O(N)$. Replacing $\lfloor N/p\rfloor$ by $N/p$ in the remaining terms costs $O(N)$. The integral bounds for $\sum_{h\le N}\log h$ give $N\log N+O(N)$, proving (4). Fix an absolute $D\ge1$ large enough that
$$
 \sum_{x-w<\log p\le x}\frac1p\ge\frac{w}{2x}
 \quad\text{when }w\ge D,\quad x-w\ge\log 2 .
 \tag{5}
$$
This uses (4) at the two endpoints and $\log p\le x$.

Take $B_0\ge 100D$. Start a finite tree with residual $r_1=L$. At a node with residual $r>2B$ partition $(0.35r,0.45r]$ from the left into intervals of width
$$
 w(r)=D+\frac{B^2}{100r}.
$$
Discard the last interval if shorter. For each retained interval $(x-w(r),x]$ create one child with residual $r-x$. Label the edge by the set of primes with logarithm in this interval, and give it weight $\mu=\sum 1/p$ over those primes. Stop at residual at most $2B$. Since $w(r)\le 0.01r$, the retained intervals have combined width at least $0.09r$. By (5) the sum of outgoing weights is at least an absolute $c\in(0,1)$.

Write $r_j,x_j,w_j,\mu_j,\mathcal P_j$ for the residual before step $j$, the chosen right endpoint, width, weight and prime set on a path to a leaf. Let $k$ be the path length, and put $R=r_{k+1}$. Then
$$
 \begin{gathered}
 0.55r_j\le r_{j+1}\le 0.65r_j,\qquad
 B<R\le 2B,\qquad \sum_{j=1}^k x_j=L-R,\\
 k\ll 1+\log(L/B),\qquad
 \sum_{j=1}^k w_j\ll k+B,\qquad
 \mu_j\gg B^2/r_j^2 .
 \end{gathered}
 \tag{6}
$$
For the width bound, $\sum_j1/r_j\ll1/B$ by geometric decay. The weight bound comes from (5). At consecutive steps the logarithms of all the new primes are at most $0.45\cdot0.65r_j<0.35r_j$. Thus the sets along each path are disjoint and decrease in size of prime.

For this path take $d=\prod_{j=1}^k p_j$ with $p_j\in\mathcal P_j$. Then
$$
 T\exp\!\left(-C_3(B+\log(L/B))\right)\le d\le T e^{-R}
 \tag{7}
$$
by (6) with some absolute $C_3$. No two choices anywhere in the tree give the same $d$. Its prime factors in decreasing order recover the path one step at a time because the outgoing intervals at each node are disjoint. If $\mathcal D$ denotes all these products, then
$$
 \sum_{d\in\mathcal D}\frac1d
 =\sum_{\text{paths}}\prod_{j=1}^k \mu_j
 \ge \exp(-C_4(1+\log(L/B))).
 \tag{8}
$$
Indeed, if the maximum depth is $h$, induction up the tree bounds the sum of path weights below each node at depth $j$ by at least $c^{h-j}$, using the outgoing weight bound and the empty product at a leaf.

## 2. Choosing the moments

Fix a path. For every $j$ we construct a set $S_j\subseteq\{j+1,\ldots,k\}$ such that
$$
 0.04R\le a_j=x_j-\sum_{\ell\in S_j}x_\ell\le 0.96R .
 \tag{9}
$$
For each index $i$,
$$
 x_i-\sum_{\ell>i}x_\ell=R+2x_i-r_i\le R-0.1r_i\le 0.9R.
 \tag{10}
$$
The subset sums of any suffix, from zero to its full sum, have successive gaps at most $0.9R$. To see this, start with the empty suffix and adjoin the terms in reverse order. The old subset sums and their translate by $x_i$ each retain the gap bound, and (10) bounds any intervening gap if their spans are disjoint. For (9) take the largest subset sum of the later terms at most $x_j-0.04R$, which is positive as a cutoff since $x_j\ge 0.35r_j>0.35R$. If the chosen sum is the full sum, use (10). Otherwise the gap bound gives $a_j\le0.94R$.

Use the $k$ vectors of nonnegative integers
$$
 b_j=\mathbf 1+e_j-\sum_{\ell\in S_j}e_\ell,\qquad
 b_j\cdot x=L-R+a_j\le L-0.04R,
 \tag{11}
$$
where $\mathbf 1$ has every coordinate one, $e_j$ is the $j$-th coordinate vector and $x=(x_1,\ldots,x_k)$. Define positive weights by the recursion
$$
 \lambda_j=\delta+\sum_{i<j,\ j\in S_i}\lambda_i,\qquad
 \delta+\sum_{j=1}^k\lambda_j=1 .
 \tag{12}
$$
One can first take $\delta=1$ in the recursion and then divide every weight, including $\delta$, by their sum. In coordinate $j$ the sum $\sum_i\lambda_i b_i$ is $1-\delta+\lambda_j-\sum_{i<j,\ j\in S_i}\lambda_i=1$. Dotting with $x$ gives
$$
 \delta(L-R)=\sum_j\lambda_j a_j,\qquad
 \delta\asymp B/L .
 \tag{13}
$$
For the comparison use (9), $\sum\lambda_j=1-\delta$, $B<R\le2B$ and $L\ge3B$. There is also a separate bound for each weight. Multiply the recursion by $x_i$ at index $i$ and sum up to $j$ to get
$$
 \delta\sum_{i\le j}x_i
 =\lambda_j x_j+
 \sum_{i<j}\lambda_i\left(x_i-\sum_{\ell\in S_i,\ \ell\le j}x_\ell\right).
$$
All parentheses are positive by (9), whence $\lambda_j\le\delta L/x_j\ll B/r_j$. In particular
$$
 \sum_{j=1}^k \lambda_j\log(1+1/\mu_j)
 \ll \sum_{j=1}^k\frac B{r_j}\big(1+\log(r_j/B)\big)\ll1 .
 \tag{14}
$$
The first inequality uses (6). For the second, $r_j/B$ lies between $0.65^{-(k+1-j)}$ and $2\cdot 0.55^{-(k+1-j)}$.

## 3. Counting hits on the giant positions

On the same path let $H_i=H_i(m)$ count the members of $\mathcal P_i$ dividing $m$. For every integer $1\le d\le T$ the number of multiples in the interval is between $\lfloor T/d\rfloor$ and $\lceil T/d\rceil$. In particular
$$
 \frac1{2d}\le\mathbb P(d\mid m)\le\frac2d .
 \tag{15}
$$
Expanding the product of the $H_i$ and using (7) gives
$$
 \mathbb E\prod_i H_i\ge \tfrac12\prod_i\mu_i .
 \tag{16}
$$
In the moment $Z_j=\prod_{i:\ b_{j,i}>0} H_i^{b_{j,i}}$, the $j$-th prime set appears twice, those in $S_j$ are absent, and each other set appears once. Every term in the expansion asks for divisibility by the product of the distinct primes chosen. The logarithm of that product is at most $b_j\cdot x\le L$ by (11). The two choices from $\mathcal P_j$ contribute at most $\mu_j^2$ in reciprocal weight when distinct and exactly $\mu_j$ when equal. All other sets are disjoint from these and from one another. Thus (15) gives
$$
 \mathbb E Z_j\le 2(1+1/\mu_j)\prod_i\mu_i^{b_{j,i}} .
 \tag{17}
$$
The equal-prime term requires the extra factor in (17).

Since $\sum_j\lambda_j b_j=\mathbf 1$, the identity $\prod_iH_i=\prod_j Z_j^{\lambda_j}$ holds also when some $H_i=0$. Apply Hölder's inequality with weights $\delta,\lambda_1,\ldots,\lambda_k$ to the giant indicator and these moments. Explicitly, divide each nonnegative factor by its expectation and apply the weighted arithmetic–geometric mean inequality pointwise before averaging. A zero expectation gives a zero product almost surely. By (13), (14) and (17), for absolute $C_5,c_5>0$,
$$
 \mathbb E\left[\mathbf 1_{\{X>T\}}\prod_i H_i\right]
 \le E^\delta\prod_j (\mathbb E Z_j)^{\lambda_j}
 \le C_5 E^{c_5 B/L}\prod_i\mu_i .
 \tag{18}
$$
Choose an absolute $C_6$ so large that $C_5 e^{-c_5 C_6}\le 1/4$. If $E<e^{-C_6L/B}$, subtract (18) from (16) and sum over the paths. By uniqueness of the products and (8),
$$
 \mathbb E\left[\mathbf 1_{\{X\le T\}}\#\{d\in\mathcal D:d\mid m\}\right]
 \ge \tfrac14\sum_{d\in\mathcal D}\frac1d
 \ge \tfrac14\exp(-C_4(1+\log(L/B))).
 \tag{19}
$$

## 4. Counting ordinary labels and drawing the conclusions

Every $d\in\mathcal D$ has all prime factors below $T$. Thus on $X=y\le T$, a hit $d\mid m$ gives an integer $y/d$ between $1$ and $y\exp(C_3(B+\log(L/B)))/T$ by (7). Distinct $d$ give different quotients. The number of positions with this label is at most $\lceil T/y\rceil\le 2T/y$. Multiplying the two bounds, summing over distinct ordinary labels and dividing by $T$ bounds the left side of (19) from above by
$$
 2F\exp(C_3(B+\log(L/B))).
$$
Together with (19) this gives the first alternative of (1) after increasing the absolute constant. The excluded case $E\ge e^{-C_6 L/B}$ gives the second alternative. This finishes the argument for Theorem 1.

For (2) choose $B=\sqrt L$ and use $E\le F$. For (3) take $C\ge1$ in (1), $C_2=4C$ and $B=A/(4C)$. For sufficiently large $T$ this is at least $B_0$, and $F\ge1/T$ gives $B\le L/4$. Since $C(B+\log(L/B))\le A/4+C\log L\le A/2$, the first alternative fails. The second gives $E>0$ and $A\log(1/E)\le 4C^2L$.

## Completion matrix

| Obligation | Label | Status | Evidence |
| --- | --- | --- | --- |
| G1. Reciprocal prime weights and size of the finite tree | PROVEN | Done, pen and paper | §1, (4)–(6) |
| G2. Size, uniqueness and total reciprocal weight of products | PROVEN | Done, pen and paper | §1, (7)–(8) |
| G3. Selection of moments below the interval length | PROVEN | Done, pen and paper | §2, (9)–(11) |
| G4. Normalized weights and bounded cumulative cost of equal primes | PROVEN | Done, pen and paper | §2, (12)–(14) |
| G5. Interval counts, moment expansion and Hölder estimate on giant positions | PROVEN | Done, pen and paper | §3, (15)–(18) |
| G6. Ordinary hits and multiplicities, Theorem 1 | PROVEN | Done, pen and paper | (19) and §4 |
| G7. The unconditional bound and the product inequality, Corollary 2 | PROVEN | Done, pen and paper | §4 |

## Scope

The argument is elementary and uses no earlier result about translated intervals. The main remaining question for this approach is how to bound repeated hits on the giant positions more sharply than (18). Even with $E\le F$, the exponent $c_5 B/L$ in that estimate leaves the loss in (2). The reported $T/\log T$ bound and the requested linear bound are both outside the conclusions of this note.

If the reported bound $F\gg1/L$ holds, then $A\le\log L+O(1)$, so the hypothesis in (3) with $C_2=4C\ge4$ has no sufficiently large instances. In that case the first alternative of (1) already holds for large $T$ after enlarging $C$, since $B+\log(L/B)\ge\log L$.

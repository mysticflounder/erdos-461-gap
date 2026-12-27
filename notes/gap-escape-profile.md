# Sums over subsets of prime factors in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. This note supplies an estimate for the [normalized logarithmic gap](gap-escape.md). We study sums over subsets of the prime factors of a single integer. The center of the sum may depend on the entire set of factors. This freedom will allow other, larger prime factors in the gap argument to determine the center.

Write $L=\log T$, $W=\log L$, $A=W^2$, and $x(p)=(\log p)/A$ for primes $p$. Use natural logarithms. Fix a constant $\xi>0$. Take integers $j$ tending to infinity with $j\le W$ and set $D=e^j$. For a finite indexed collection $X$ of points of $[1,D]$ write
$$
 G_X(t)=\sum_{\substack{R\subseteq X\\(1-\epsilon)j\le |R|\le 2j}}
     \psi\left(t-\sum_{x\in R}x\right).
$$
Subsets refer to indices and each occurs once. We use a real function $\psi\in C^\infty_c(\mathbb R)$ with
$$
 \int_{\mathbb R} t^a\psi(t)\,dt=0\qquad(a=0,\ldots,m-1). \tag{1}
$$

**Proposition 1 (PROVEN, pen and paper).** For every $0<\delta<1$ there exist $\epsilon,c>0$ and an integer $m\ge1$ such that for every $\psi$ as in (1),
$$
 \mathbb E\left[\mathbf1_{\{|X|\ge(1+\delta)j\}}\sup_{t\in\mathbb R}|G_X(t)|\right]
 \ll_{\delta,\xi,\psi} D^{-c}. \tag{2}
$$
Here one may take either of the following laws.

* $X$ is a Poisson point process of intensity $dx/x$ on $[1,D]$.
* $X$ consists of the $x(p)\in[1,D]$ for the distinct primes $p$ dividing $a+bu$. Here $a$ is any integer, $b$ is an integer coprime to the primes in the range, and $u$ is uniform on an interval of $N$ consecutive integers with $\log N\ge A D^{1+\xi}$. Divisibility of zero has its usual meaning.

Either endpoint of the range can be open. The constants $\epsilon,c,m$ are independent of $\xi$, and any smaller positive $\epsilon$ is allowed. Uniformly in the choice, we may also restrict $|R|$ to any fixed collection of integers in the indicated range, including a single cardinality. The collection may depend on $j$. The moment argument uses only the bounds on $|R|$, and the couplings preserve the indices of subsets when they succeed.

The argument uses high even moments of a signed sum. In a term of such a moment, the prime factors carry binary vectors recording which of the subsets contain them. A small span of vectors reduces the number of possible terms. A large span permits the use of the cancellations in (1).

## 1. Smooth logarithmic intervals

First consider the Poisson law. Fix a small constant $\gamma>0$ to be chosen in §3 and put $s=\lceil\gamma j\rceil$. We may replace the points on $[1,e^s)$ by an independent random collection $X_0$ on that interval satisfying
$$
 \mathbb E\,B^{|X_0|}\ll_B \exp((B-1)s)\qquad(B>1). \tag{3}
$$
This includes the original process by the generating function of a Poisson variable. In this version the constant in (2) may also depend on the bounds in (3).

Choose a nonnegative smooth function $\chi$ supported in $[-1,1]$ with $\sum_{\ell\in\mathbb Z}\chi(u-\ell)=1$. One can divide a smooth bump positive on $(-1,1)$ by the sum of its translates. In particular $\int\chi=1$. For $\ell=s+1,\ldots,j-1$ use independent Poisson processes of intensities
$$
 \chi(\log x-\ell)\,\frac{dx}{x}.
$$
Each has mean count one. Use also an independent residual process on $[e^s,D]$ with intensity the difference from $dx/x$. This difference is nonnegative and has total mass at most two. These processes together realize the required law, as can be seen by multiplying the generating functions of counts on disjoint sets. Add the residual points to $X_0$, calling the resulting collection $Z$. It still satisfies (3) with changed constants. Condition on $Z$ and on the counts $n_\ell$ of the other processes. Their points are independent, with individual densities
$$
 \rho_\ell(x)=e^{-\ell}\rho(e^{-\ell}x),\qquad
 \rho(u)=\chi(\log u)/u
$$
on $u>0$, extended smoothly by zero. The $d$th derivatives are bounded by $C_d e^{-(1+d)\ell}$.

## 2. Integrating a term of the moment

Let $k$ be a fixed even integer. For a compactly supported smooth $G$,
$$
 \sup |G|^k\le k\int |G|^{k-1}|G'|
 \le (k-1)\int |G|^k+\int |G'|^k .
$$
Use this for $G_X$ and expand each integral on the right. The two expansions have the same form, with test function $\phi=\psi$ or $\psi'$. Both satisfy (1) by integration by parts. In a term there are $k$ subsets. Each point $x$ determines a column $b_x\in\{0,1\}^k$ recording membership in these subsets. The vector of the $k$ arguments of $\phi$ is
$$
 t\mathbf 1-\sum_x b_x x,\qquad \mathbf 1=(1,\ldots,1).
$$

For $\ell=j-1,\ldots,s+1$ let $V_\ell$ be the real span of $\mathbf1$ and the columns from intervals with index at least $\ell$, excluding $Z$. Set
$$
 r_\ell=\dim V_\ell-1,\qquad
 d_\ell=\mathbf1_{\{e_i\in V_\ell\text{ for some }1\le i\le k\}},
$$
where $e_i$ denotes a coordinate vector. We claim that the absolute value of the conditional expectation of this integrated term is at most
$$
 C_{k,\psi,m}\exp\left(-\sum_{\ell=s+1}^{j-1}(r_\ell+m d_\ell)\right). \tag{4}
$$

Start with $\mathbf1$ and adjoin independent columns greedily in descending interval order. Condition on all remaining points. The selected points, together with $t$, parameterize an affine subspace of the argument space with a matrix of full column rank. Where the product of the $k$ test functions is supported, the parameter set has bounded diameter depending only on $k$ and the support. Indeed, the finitely many possible matrices all have bounded left inverses. The density bounds for selected points give a factor $e^{-\ell}$ for each selected column of index $\ell$. The sum of their indices is at least $\sum_\ell r_\ell$.

If some $d_\ell=1$, choose the largest such index $\ell_0$ and a corresponding $e_i$. In the parameters just selected there is a direction changing the argument vector at speed $e_i$ and using only $t$ and selected points with indices at least $\ell_0$. Take that as the first direction in a linear change of parameters, with the first coordinate equal to the $i$th argument. This uses bounded coefficients and bounded Jacobians by finiteness of the possible matrices. With the other coordinates fixed, all test factors except the $i$th are constant. Expand the product of densities in this coordinate at zero through degree $m-1$. The polynomial integrates to zero against $\phi$ by (1). The remainder on the support of $\phi$ costs at most
$$
 C_{k,\psi,m}\,e^{-m\ell_0}\prod_{\text{selected points}} e^{-\ell}.
$$
The projection of the domain where the test factors are supported also has bounded volume. Since $\sum_\ell d_\ell\le\ell_0$, this proves (4), including the case of no such direction by the preceding diameter estimate.

## 3. Counting columns and choosing the parameters

For $z=\exp(a/k)$ with $a>0$, define
$$
 B(V)=\sum_{b\in V\cap\{0,1\}^k} z^{|b|},\qquad |b|=\sum_i b_i .
$$
For a span $V$ as above, with $r=\dim V-1$, projection on a suitable set of $r+1$ coordinates is injective on $V$. Pairing a column with its complement, which also belongs to $V$, gives
$$
 B(V)\le 2^r(1+e^a). \tag{5}
$$
Indeed, $z^u+z^{k-u}\le1+z^k$ for $0\le u\le k$.

If $V$ contains no $e_i$, then $V^\perp$ has an element with all coordinates nonzero. Each vanishing coordinate would impose a proper subspace and a finite union of such subspaces has zero volume in $V^\perp$. Complement individual bits for the negative coordinates of this element. The resulting binary vectors satisfy one linear equation with strictly positive coefficients. None of the corresponding subsets properly contains another. A uniform random ordering of the $k$ coordinates has any particular subset of size $v$ as an initial segment with probability $1/\binom{k}{v}$ and can have at most one initial segment in this family. Thus in this case
$$
 B(V)\le e^a\binom{k}{\lfloor k/2\rfloor}\ll e^a2^k/\sqrt{k}. \tag{6}
$$
For the last bound one can compare the central coefficient with the $\gg\sqrt k$ coefficients within $\sqrt k/4$ of the center. Their ratios to it are bounded below by an absolute constant by the consecutive-coefficient formula.

There are $O_k((j+1)^k)$ possible chains $(V_\ell)$, by nesting and the finiteness of the possible spans. Weight all columns by $z^{|b|}$. Every term in the expansion has weight at least $z^{k(1-\epsilon)j}$. For a fixed chain, summing (4) over terms costs at most
$$
 C_{k,\psi,m}\,z^{-k(1-\epsilon)j}
 (1+z)^{k|Z|}
 \prod_{\ell=s+1}^{j-1}
 B(V_\ell)^{n_\ell} \exp(-r_\ell-m d_\ell).
$$
Here we have relaxed the column requirements to membership in the indicated spans. Take the $k$th root to bound the conditional first moment of the supremum, using $(\sum u_i)^{1/k}\le\sum u_i^{1/k}$ for nonnegative terms. The event in (2) is determined by the counts. Majorize its indicator by
$\exp((|Z|+\sum n_\ell-(1+\delta)j)/k)$.
Average using (3) and the generating functions of the independent counts. Apart from a factor $\exp(O_{k,a}(s+1))$ and a polynomial in $j$, we obtain a product of exponentials with one exponent per interval, bounded by
$$
 \Phi(V)=e^{1/k} B(V)^{1/k}-1
 -\frac{r+a(1-\epsilon)+(1+\delta)+m d}{k}, \tag{7}
$$
where $d$ records the presence of a coordinate vector in $V$.

Choose $a$ large enough that $b=\log(1+e^{-a})<\delta/8$, then $0<\epsilon<\delta/(8a)$. We show $\Phi(V)\le-\delta/(4k)$ for every $V$ if $m$ and the even integer $k$ are sufficiently large in this order. By (5), with $u=r/k$,
$$
 \Phi(V)\le
 2^u e^{(1+a+b)/k}-1-u
 -\frac{a(1-\epsilon)+1+\delta+m d}{k}.
$$
This is convex in $u$. At $u=0$, even omitting the $m$ term, the coefficient of $1/k$ in its expansion is $b+a\epsilon-\delta$. At $u=1$ the coefficient is $1+a+2b+a\epsilon-\delta-md$. Thus the desired bound holds when $d=1$ by taking $m>10(1+a)$. When $d=0$, choose a fixed integer $H>10(1+a)$. At $u=1-H/k$ the coefficient decreases from its value at $u=1$ by $H(2\log 2-1)$. This settles $r\le k-H$ by convexity. For $r>k-H$ and $d=0$, (6) bounds (7) by
$$
 2\exp((1+a+O(1)-\tfrac12\log k)/k)-2+H/k ,
$$
which also suffices. Fix $k$ accordingly. Choosing $\gamma$ sufficiently small absorbs the factor $\exp(O_{k,a}(s+1))$. This proves (2) with some $c>0$, including the replacement allowed in (3).

## 4. Arithmetic transfer

For primes in the interval let $I_p=\mathbf1_{\{p\mid a+bu\}}$, and compare their joint law with that of independent indicators with probabilities $1/p$. The prime estimate used here and in the other parts of the argument is
$$
 \sum_{v<p\le w}1/p=\int_v^w\frac{dt}{t\log t}
       +O_B((\log v)^{-B})\qquad(3\le v\le w,\ B>0). \tag{8}
$$
It follows by partial summation from the prime number theorem with remainder [NIST Digital Library of Mathematical Functions, (27.12.5)](https://dlmf.nist.gov/27.12.E5). Indeed the error integral is bounded by a constant times $\int_{\log v}^\infty \exp(-c_0\sqrt t)\,dt$ for a fixed $c_0>0$, and the boundary errors satisfy the same claimed bound. Either endpoint convention works by changing the sum by $O(1/v)$. In particular the mean count in the independent model is $j+O(1)$.

Put $M=j^2$, and let $n$ be the number of marked primes. For every set $S$ of at most $M$ primes in the range, the probability all are marked differs between these models by at most $1/N$ by the Chinese remainder theorem. There are at most $(M+1)e^{MAD}$ such sets. Hence in both models
$$
 \mathbb E\binom nM\le \frac{(j+O(1))^M}{M!}+\frac{e^{MAD}}N
 \le \exp(-\tfrac12 M\log j)
$$
for large $j$, since $M=o(D^\xi)$. On $n\ge M$ the supremum in (2) is bounded by
$\|\psi\|_\infty 2^M\binom nM$, as every subset used extends to at least one subset of size $M$. This controls the contribution from these outcomes.

For a set $R$ with $|R|<M$, inclusion-exclusion for the event that the set of marks is exactly $R$ may be stopped at supersets of size $M-1$, at error at most the sum of the marking probabilities of supersets of size $M$. Indeed, for a realization containing $R$, the alternating sum is a partial binomial expansion in the number of further marks, with error bounded by its next term. Summing these errors over $R$ costs at most $2^M\mathbb E\binom nM$ in each model. The discrepancy of the retained terms sums to at most $2^M(M+1)e^{MAD}/N$. Multiplying by the supremum bound $2^M\|\psi\|_\infty$ for $n<M$ shows that the two expectations in (2) differ by $O_\psi(\exp(-\tfrac14 M\log j))$.

It remains to pass from the independent model to §1. Retain its points below $e^s$ as $X_0$, which satisfies (3) by independence and (8). For $x(p)\ge e^s$, replace the individual counts by independent Poisson variables of means $1/p$. One can couple each Bernoulli variable with the corresponding Poisson variable with failure probability $O(1/p^2)$, by matching their common masses at zero and one. The sum of these bounds is $O(\exp(-Ae^s))$.

Partition $[e^s,D]$ into at most $2e^{11j}$ intervals of length at most $e^{-10j}$. On each, the Poisson mean just obtained and the integral of $dx/x$ differ by $O_B(e^{-Bs})$ by (8). Couple the counts by using their common minimum mean and an additional independent Poisson variable for the difference, then sample positions according to the respective laws conditional on these counts. For $B$ sufficiently large depending on $\gamma$, the probability of any failure in the two couplings is $O(e^{-30j})$. Its cost is $O_\psi(e^{-12j})$ by Cauchy–Schwarz and $\mathbb E4^n\ll e^{3j}$ in both final laws. On success the count is the same and each point moves by at most $e^{-10j}$. The supremum changes by at most $2^n\|\psi'\|_\infty 2j e^{-10j}$, whose expectation is $O_\psi(e^{-8j})$. This finishes the transfer and Proposition 1.

## Completion matrix

| Claim | Location | Status |
|---|---|---|
| P1. Integrated moment estimate | §2 | PROVEN, pen and paper |
| P2. Conditional count and Poisson bound | §§1–3 | PROVEN, pen and paper |
| P3. Progression version | §4 | PROVEN, pen and paper |
| Prime number theorem with remainder | [DLMF (27.12.5)](https://dlmf.nist.gov/27.12.E5) | PROVEN, external |
| Lean formalization of the prime number theorem input | §4 | Open |

See the [independent review](reviews/skeptic-gap-escape-profile-2026-12-26.md). The first use of this estimate in the gap argument is to bound a sum over the primes above $D$ while allowing those primes to determine the shift in (2).

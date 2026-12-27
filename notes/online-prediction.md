# Online prediction of prime residues in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461, statement and additional notes](https://www.erdosproblems.com/461)

The uniform lower bound remains open. The result here concerns a necessary property of any sequence of intervals with $f(n,T)/T\to0$. Given the primes in any order, a predictor uses the previously revealed residues of $-n$ to rank the candidates for the next residue. The cost of describing each true residue is the logarithm of its rank, weighted by the reciprocal of its prime.

Fix $0<a<1/2$, an integer $T\ge2$, and any set $\mathcal P$ of primes in $(T^a,\sqrt T]$. For each $p\in\mathcal P$ let $r_p$ be a residue modulo $p$. Write $\mathbb P_i,\mathbb E_i$ for probability and expectation over a uniform integer $i$ in $[1,T]$. Put
$$
k=\lceil 1/a\rceil,\qquad
H_D(i)=\sum_{p\in D}\mathbf1_{i\equiv r_p\bmod p},\qquad
\lambda(D)=\sum_{p\in D}\frac1p,\qquad
\beta=\mathbb P_i(H_{\mathcal P}\ge k)
$$
for $D\subseteq\mathcal P$. All logarithms are natural unless a base is specified. The implicit constants in $\ll_a$ depend only on $a$.

**Theorem 1 (PROVEN, pen and paper).** There is an explicit rule that ranks the residues modulo the current prime $p$ using only $a,T,p$ and the earlier primes and their revealed residues. For every order of the primes and every choice of residues the resulting ranks $R_p(r_p)$, starting at $1$, satisfy
$$
\sum_{p\in\mathcal P}\frac{\log R_p(r_p)}p
   \ll_a 1+\beta^{1/k}\log T. \tag{1}
$$

**Application to intervals (PROVEN, pen and paper).** For any nonnegative integer $n$ choose $r_p=-n\bmod p$. Then $\beta\le f(n,T)/T$. Indeed each position counted by $\beta$ has $k$ distinct prime divisors above $T^a$ in its smooth component. Their product strictly exceeds $T^{ak}\ge T$. A smooth component occurring at two different positions divides their nonzero difference and is less than $T$. Therefore each position counted by $\beta$ contributes a distinct value.

In particular if $f(n,T)/T\to0$, for any fixed $\eta>0$ the primes with $R_p(r_p)>\lfloor p^\eta\rfloor$ have reciprocal sum $o(1)$. Each such prime contributes at least $\eta a(\log T)/p$ to (1). One may restrict the input to any single band $T^a<p\le T^b$ with $a<b\le1/2$. The rule requires no residues from outside the input.

**Theorem 2 (PROVEN, pen and paper).** Suppose the residues are chosen randomly in a fixed order, with an arbitrary conditional distribution $\pi_p$ at each prime given all earlier residues. Write $\mathbb P,\mathbb E$ for the law and expectation of this process. Define the random variable
$$
I=\sum_{p\in\mathcal P}\frac{-\log\pi_p(r_p)}p
$$
on histories of positive probability. There is $C_a$ depending only on $a$ such that for every $u\ge0$,
$$
\mathbb P\{I>C_a(1+\beta^{1/k}\log T)+u\}\le \exp(-T^a u). \tag{2}
$$
In particular, writing $H(r_p\mid\text{past})=\mathbb E[-\log\pi_p(r_p)]$ for the conditional entropy,
$$
\sum_{p\in\mathcal P}\frac{H(r_p\mid\text{past})}{p}
   \ll_a 1+(\mathbb E\beta)^{1/k}\log T. \tag{3}
$$

For example, fix $\alpha,\eta>0$. Suppose that on every history of positive probability the primes with $\max_r\pi_p(r)\le p^{-\eta}$ have reciprocal sum at least $\alpha$. Then for all sufficiently large $T$ and some $c>0$ depending only on $a,\alpha,\eta$,
$$
\mathbb P\{\beta\le c\}\le \exp(-c T^a\log T). \tag{4}
$$
Every array can be realized as $r_p=-n\bmod p$ by the Chinese remainder theorem. On the event $\beta>c$ every such nonnegative $n$ has $f(n,T)>cT$, regardless of the choices at the other primes.

### Relation to the question

The [additional notes](https://www.erdosproblems.com/461#additional-notes) report the uniform bound $f(n,T)\gg T/\log T$ of Erdős and Graham. The [divisor-marginal obstruction](divisor-marginals.md) concerns the entropy of a label at a randomly sampled position. In (3) the random objects are the chosen residues that specify the progressions of hits. Theorem 1 uses the locations of the hits. The only estimates needed below are proved here.

## 1. A predictor with a fixed list size

**Proposition 3 (PROVEN, pen and paper).** For every integer $L\ge1$ a rule with the same input as in Theorem 1 can list at most $L$ residues modulo each $p$. If $M$ is the set of primes for which the list misses $r_p$, then
$$
\lambda(M)^k\ll_a \beta+\frac{\log^2(2L)}{L}. \tag{5}
$$

First observe that $\lambda(\mathcal P)\le\Lambda=1/a$. For $x=\sqrt T$ the prime factors of $\lfloor x\rfloor!$ give
$$
\sum_{p\le x}\lfloor x/p\rfloor \log p\le \log(\lfloor x\rfloor!)\le x\log x.
$$
Use $\lfloor x/p\rfloor\ge x/(2p)$ and $\log p>a\log T$ on $\mathcal P$. Thus if $L<4k$ the empty lists already satisfy (5) with a constant depending only on $a$.

For $L\ge4k$, let $D$ be the earlier primes on which the predictor missed. Before seeing $r_p$, compute for $0\le j<k$
$$
F_j=\mathbb P_i(H_D=j),\qquad
F_{p,r,j}=p\,\mathbb P_i(i\equiv r\bmod p,\ H_D=j).
$$
At each level $j$ take the $\min(p,\lfloor L/k\rfloor)$ residues with largest scores $|F_{p,r,j}-F_j|$. Resolve ties by the least nonnegative representatives in increasing order. The list is the union of these $k$ selections. After seeing $r_p$, add $p$ and its residue to the record of misses exactly when $r_p$ was absent from the list.

The aim is to compare the distribution of $H_M$ to the sum of independent Bernoulli variables with parameters $1/p$ for $p\in M$. A missed residue with a large score forces many other large scores at the same level. A maximal estimate controls the total error from these scores even as the record of misses changes.

## 2. A maximal estimate for selected residue classes

**Lemma 4 (PROVEN, pen and paper).** Let $B$ be an ordered subset of $\mathcal P$. Fix an integer $s\ge1$ and for each $p\in B$ a set $S_p$ of exactly $s$ residues modulo $p$. Put
$$
w_p(i)=\frac{\mathbf1_{i\bmod p\in S_p}}s-\frac1p,\qquad b=\lambda(B).
$$
Then
$$
\mathbb E_i\max_{C\text{ prefix of }B}
       \left|\sum_{p\in C}w_p(i)\right|^2
\ll_a \frac{b\log^2(2s)}s. \tag{6}
$$

*Proof.* Let $e(x)=\exp(2\pi\mathrm i x)$, where $\mathrm i^2=-1$. The nonzero fractions $v/p\bmod1$ with $p\in B$ and $1\le v<p$ are pairwise separated on the circle by at least $1/T$. For distinct denominators the distance is at least $1/(pq)$ since the numerators are coprime to their prime denominators. For a common denominator the distance is at least $1/p$.

Write $\mathcal X$ for these fractions. For a complex function $h$ on $[1,T]\cap\mathbb Z$, let $S(x)=\sum_{i=1}^T h(i)e(ix)$. Use disjoint intervals $J$ of length $1/T$ on the circle centered at the points $x_0\in\mathcal X$, ignoring common endpoints. Integrating the bound from the fundamental theorem of calculus for $|S|^2$ from points of $J$ to $x_0$ gives
$$
|S(x_0)|^2\le T\int_J |S(x)|^2\,dx+2\int_J |S(x)S'(x)|\,dx.
$$
Orthogonality of the exponentials gives $\|S\|_2^2=\sum_i |h(i)|^2$ and $\|S'\|_2\le2\pi T\|S\|_2$ on the circle with Lebesgue measure. Summing over $J$ and using Cauchy–Schwarz proves
$$
\sum_{x_0\in\mathcal X} |S(x_0)/T|^2\le (1+4\pi)\mathbb E_i|h(i)|^2. \tag{7}
$$

Modulo $p$ the function $w_p$ has mean zero. Its coefficients in the orthonormal basis $e(vi/p)$ for uniform measure modulo $p$ have sum of squares of absolute values $1/(ps)-1/p^2$, by averaging $|w_p|^2$ over a period. Pair $\sum_{p\in B} c_p w_p$ with any function $h$ of normalized second moment one on $[1,T]$. Expanding in these bases, Cauchy–Schwarz over the frequencies and (7) applied to $\overline h$ bound the squared absolute value of this pairing by $(1+4\pi)\sum_{p\in B}|c_p|^2/(ps)$. Taking the supremum over $h$ gives
$$
\mathbb E_i\left|\sum_{p\in B}c_p w_p(i)\right|^2
\le(1+4\pi)\sum_{p\in B}\frac{|c_p|^2}{ps}. \tag{8}
$$

For $b=0$ the lemma holds with both sides zero. Otherwise interpolate the successive prefix sums linearly at times given by their cumulative reciprocal mass, starting at zero and ending at $b$. Denote the interpolant by $U(t,i)$. For $0\le u\le t\le b$ its increment is a sum of the $w_p$ with coefficients in $[0,1]$ whose sum with weights $1/p$ is $t-u$. By (8),
$$
\mathbb E_i|U(t,i)-U(u,i)|^2\le(1+4\pi)(t-u)/s.
$$
At level $\ell\ge0$ partition $[0,b]$ into $2^\ell$ equal subintervals. The $L^2$ norm in $i$ of the largest absolute increment over the subintervals at that level is at most $\sqrt{(1+4\pi)b/s}$, by summing the second moments. A prefix ending at a level-$m$ grid point is a union of at most one such subinterval from each level $0$ through $m$, by the binary expansion of its length divided by $b$. The triangle inequality therefore bounds the $L^2$ norm of the largest absolute value on that grid by $(m+1)\sqrt{(1+4\pi)b/s}$.

For each $i$ the function $U(t,i)+t$ is nondecreasing because $w_p(i)+1/p\ge0$ on each interpolation step. Between neighboring grid points $|U|$ is bounded by the larger endpoint magnitude plus $b/2^m$. Take $m=\lceil\log_2(2s)\rceil$. Since $b\le\Lambda$, this extra term is $O_a(\sqrt{b/s})$. The prefix sums are values of $U$, proving (6).

## 3. Error on the missed primes

**Lemma 5 (PROVEN, pen and paper).** Use the lists of §1 for $L\ge4k$. Write
$$
\lambda=\lambda(M),\qquad A_j=\mathbb P_i(H_M\ge j),\qquad
d=\frac{\log(2L)}{\sqrt L}.
$$
With $F_j,F_{p,r,j}$ evaluated just before the current prime, for $0\le j<k$ we have
$$
e_j:=\sum_{p\in M}\frac{|F_{p,r_p,j}-F_j|}{p}
   \ll_a d\sqrt{\lambda A_j}. \tag{9}
$$

*Proof.* Fix the entire sequence of residues and a level $j$. At each miss $p$, at least $\lfloor L/k\rfloor$ residues at this level have score at least that of $r_p$. At least $s=\lfloor L/(2k)\rfloor$ of them have a common sign for $F_{p,r,j}-F_j$, assigning zero differences to either sign. Choose any such $s$ residues for $S_p$ and split $M$ into two subsequences $B$ according to the chosen sign. These choices are used only to estimate the errors.

For a subsequence of sign $\sigma\in\{1,-1\}$, write $D_p$ for the misses strictly before $p$. Averaging the signed discrepancies over $S_p$ and dividing by $p$ gives
$$
\sum_{p\in B}\frac{|F_{p,r_p,j}-F_j|}{p}
\le \sigma\,\mathbb E_i\sum_{p\in B}w_p(i)\mathbf1_{H_{D_p}(i)=j}.
$$
For each fixed $i$, $H_{D_p}(i)$ is nondecreasing along $B$. The indicated primes form an interval in this order, empty unless $H_M(i)\ge j$. Bound its sum in absolute value by twice the largest absolute prefix sum. Apply Cauchy–Schwarz with the indicator of $H_M(i)\ge j$ and use (6). As $\lambda(B)\le\lambda$ and $s\ge L/(4k)$, adding the two bounds gives (9).

## 4. Comparison with Bernoulli trials

*Proof of Proposition 3.* Suppose $\lambda>0$ and $d^2\le\lambda^k$, since (5) already holds in the other cases. On appending a miss, the increment of $\mathbb P_i(H_D\ge j+1)$ is exactly $F_{p,r_p,j}/p$. The earlier value $F_j$ is at most the final $A_j$. Thus
$$
A_{j+1}\le\lambda A_j+e_j,\qquad A_0=1.
$$
We obtain $A_j\ll_a\lambda^j$ for $0\le j\le k$. For $\lambda\le1$ the induction step uses (9) and
$$
d\lambda^{(j+1)/2}\le\lambda^{(k+j+1)/2}\le\lambda^{j+1}
\qquad(j+1\le k).
$$
For $\lambda\ge1$ use $A_j\le1$. Consequently $e_j\ll_a d\lambda^{(j+1)/2}$.

With the sequence of misses fixed, at each step compare the current tails with those of a sum of independent Bernoulli variables, one with parameter $1/p$ for each miss so far. Denote the final comparison tails by $B_j$ and the maximum absolute difference of the two $j$-th tails over the steps by $V_j$. At a miss the Bernoulli update for the $(j+1)$-st tail is the old $(j+1)$-st tail times $1-1/p$ plus the old $j$-th tail times $1/p$. For the actual tails this update has the extra term $(F_{p,r_p,j}-F_j)/p$ because $F_j$ is the difference between the old $j$-th and $(j+1)$-st tails. At primes with a correct prediction neither process changes. Starting with identical tails, summing the bounds on the absolute differences gives
$$
V_0=0,\qquad V_{j+1}\le\lambda V_j+e_j,\qquad
V_k\le\sum_{j=0}^{k-1}\lambda^{k-1-j}e_j\ll_a d\lambda^{k/2}.
$$
In the final estimate, each power $k-(j+1)/2$ is at least $k/2$, and $\lambda\le\Lambda$.

Every missed prime has $p>\lfloor L/k\rfloor$, since otherwise each list at that prime contains every residue. Thus $1/p<k/L$. If $\lambda<2k^2/L$ then $\lambda^k\ll_a L^{-k}\ll_a d^2$, giving (5). Otherwise every Bernoulli parameter is at most $\lambda/(2k)$. Their complementary probabilities have product at least $\exp(-2\Lambda)$ by $\log(1-x)\ge-2x$ for $0\le x\le1/2$. In the sum of products over ordered distinct $k$-tuples of parameters each successive choice has total available weight at least $\lambda/2$. The probability of exactly $k$ successes is at least the product of all complementary probabilities times this sum divided by $k!$. We have
$$
e^{-2\Lambda}(\lambda/2)^k/k!
\le B_k\le A_k+V_k\le\beta+O_a(d\lambda^{k/2}).
$$
Here $H_M\le H_{\mathcal P}$ pointwise. Absorbing half of the left side by the inequality $2xy\le x^2+y^2$ yields $\lambda^k\ll_a\beta+d^2$, completing the argument for (5).

## 5. A single ranking

*Proof of Theorem 1.* Run the predictors for $L=1,2,4,\ldots$ up to the first dyadic $L\ge\max(4k,2k\sqrt T)$. Each predictor keeps its own record of misses. At a prime $p$ concatenate the lists in increasing $L$, using increasing representatives within each list and omitting repeated residues. The final list includes all residues. Inclusion for a given $L$ implies rank at most $2L$ since the lengths of the preceding lists sum to less than $L$.

If the first inclusion is at $L=2^v$, the true residue was missed at all $v$ preceding sizes. Thus, writing $M_L$ for the misses of the predictor of size $L$,
$$
\sum_{p\in\mathcal P}\frac{\log R_p(r_p)}p
 \le(\log2)\left(\lambda(\mathcal P)+\sum_{L\text{ used}}\lambda(M_L)\right).
$$
Apply (5) and take $k$-th roots. There are $O_a(\log T)$ values of $L$. The dyadic sum of $(\log^2(2L)/L)^{1/k}$ converges by exponential decay in $v$. These estimates give (1).

## 6. Adaptive random choices

*Proof of Theorem 2.* Conditional on the history before prime $p$, the ranking is fixed. Put $X_p=-\log\pi_p(r_p)$ and $Y_p=\log R_p(r_p)$. Summing over the support of $\pi_p$ gives
$$
\mathbb E[\exp(X_p-2Y_p)\mid\text{past}]
 =\sum_{r:\,\pi_p(r)>0}R_p(r)^{-2}
 \le\sum_{m\ge1}m^{-2}\le2.
$$
For $0<t_p=T^a/p\le1$ the function $x\mapsto x^{t_p}$ is concave on the positive reals. Conditional Jensen gives
$$
\mathbb E[\exp(t_p(X_p-2Y_p-\log2))\mid\text{past}]\le1.
$$
Iterating conditional expectation over the finite sequence bounds the expectation of the product of these exponentials by $1$. Markov's inequality therefore gives
$$
\mathbb P\left\{ I>2\sum_p Y_p/p+(\log2)\lambda(\mathcal P)+u\right\}
\le\exp(-T^a u),
$$
where the sum runs over $\mathcal P$. Use (1) on each realized history and $\lambda(\mathcal P)\le\Lambda$ to obtain (2). Integrate this tail bound for the positive part of $I-C_a(1+\beta^{1/k}\log T)$ and use $\mathbb E[\beta^{1/k}]\le(\mathbb E\beta)^{1/k}$. The resulting bound on $\mathbb E I$ proves (3).

Under the hypothesis of (4), every realized history has $I\ge\eta\alpha a\log T$. Write $b=\eta\alpha a$ and choose $c>0$ with $C_a c^{1/k}\le b/4$ and $c\le b/4$. For $T$ large enough that $C_a\le(b/4)\log T$, the event $\beta\le c$ implies $I>C_a(1+\beta^{1/k}\log T)+(b/4)\log T$. Formula (2) proves (4).

## 7. Completion matrix

| Obligation | Statement | Label | Status | Evidence |
|---|---|---|---|---|
| O1 | Relate $\beta$ to distinct smooth components | PROVEN (pen and paper) | ✅ done | Preamble |
| O2 | Bound the reciprocal mass and construct each list | PROVEN (pen and paper) | ✅ done | §1 |
| O3 | Bound the separated Fourier sums and their dual | PROVEN (pen and paper) | ✅ done | §2, (7)–(8) |
| O4 | Control the maximal prefix sum | PROVEN (pen and paper) | ✅ done | §2, Lemma 4 |
| O5 | Bound the total missed discrepancy at each level | PROVEN (pen and paper) | ✅ done | §3, Lemma 5 |
| O6 | Compare with independent trials and prove (5) | PROVEN (pen and paper) | ✅ done | §4 |
| O7 | Combine lists into the ranking in (1) and obtain predictions from a subset | PROVEN (pen and paper) | ✅ done | §§5, 8 |
| O8 | Derive the information, entropy and probability bounds | PROVEN (pen and paper) | ✅ done | §6 |
| O9 | Obtain the unrestricted lower bound in Erdős #461 | CONJECTURED | ⬜ open | Outside Theorems 1 and 2 |

## 8. Scope and next question

**PROVEN (pen and paper).** In a hypothetical sequence with $f(n,T)/T\to0$, (1) would hold for every order with left side $o(\log T)$. For a random construction with $\mathbb E[f(n,T)]/T\to0$, the conditional entropy sum in (3) would also be $o(\log T)$. Neither implication excludes a deterministic sequence concentrated on highly ranked choices.

**Threshold in the prediction estimates (PROVEN, pen and paper).** For the residue array alone, (1)–(5) hold for any fixed integer $k\ge1$ supplied to the predictor, using $\beta=\mathbb P_i(H_{\mathcal P}\ge k)$ and allowing the constants to depend on both $a$ and $k$. Sections 1–6 use only that the number $k$ of levels is a fixed positive integer. The comparison $\beta\le f(n,T)/T$ in the preamble uses $ak\ge1$.

**Corollary 6 (prediction from a subset, PROVEN, pen and paper).** For the original $k=\lceil1/a\rceil$ and every $L\ge1$, there is a subset $D\subseteq\mathcal P$ with
$$
\lambda(D)^k\ll_a \beta+\frac{\log^2(2L)}{L}
$$
such that for every $p\in\mathcal P\setminus D$ a list of at most $L$ residues computed from $a,T,L,p$ and the primes and residues in $D$ contains $r_p$.

*Proof.* The choice of $D$ can use the full array. Starting from the empty record, whenever a remaining prime would give a miss for the rule of §1, take that prime next and add it and its residue to the record. Stop when no such prime remains and call the resulting set $D$. Append the remaining primes in any order. They all give correct predictions because the lists use only the record of misses, which stays fixed. Thus $M=D$ in (5) for this full order.

The remaining question for this approach is whether low ranks in different orders force a common description of the residues that yields a linear bound. {{NEEDS_RESEARCH}}

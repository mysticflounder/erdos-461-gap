# Exact large prime factors and shorter intervals in Erdős Problem #461

## Preamble

> Let $s_t(n)$ be the $t$ -smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$ . Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in [n+1,n+t]$ . Is it true that
>
> $$ f(n,t)\gg t $$
>
> (uniformly, for all $t$ and $n$ )?

[Erdős Problem #461](https://www.erdosproblems.com/461) · [Corpus statement](https://www.erdosproblems.com/461)

The uniform lower bound remains **CONJECTURED**. We study a necessary property of suitably selected intervals if the bound fails. We also give quantitative comparisons valid for every interval.

Let $T\ge 2$ and $n\ge0$ be integers. Take $I,U,V$ independent and uniform on $\{1,\ldots,T\}$. Put
$$
 X=s_T(n+I),\qquad g=\log(T/X),\qquad \rho=\mathbb P(X>T).
$$
The gap $g$ is signed. For a real $A\ge1$ and a positive integer $v$ write
$$
 D_A(v)=\prod_{p>e^A}p^{v_p(v)},\qquad
 \Delta_A=d_{\mathrm{TV}}\big(\mathcal L(D_A(X)),\mathcal L(D_A(U))\big),
$$
with $p$ running over primes, $\mathcal L$ denoting the probability law and $d_{\mathrm{TV}}$ the supremum of absolute differences in probability over events. These laws distinguish different primes of the same approximate size and retain their multiplicities. All logarithms are natural. Constants in $\ll$ and $O$ are absolute.

**Theorem 1 (PROVEN, pen and paper).** For $1\le A<\log T$ and $b\ge0$,
$$
 \Delta_A\ll \rho+\mathbb P(g>b)+\frac{b+1}{A}.
 \tag{1}
$$
The estimate also permits two extra observations. For each possible product $d$, choose an integer $1\le h_d\le H$ and a partition of $\{1,\ldots,T\}$ into at most $K$ intervals of consecutive integers. Denote the part containing $i$ by its index $B_d(i)$. Assume $H,K\ge1$. Compare the laws of
$$
 (d,(n+I)\bmod h_d,B_d(I)),\quad d=D_A(X),
 \qquad
 (d,U\bmod h_d,B_d(V)),\quad d=D_A(U).
$$
Their distance satisfies (1) with the extra term $\log(HK)/A$ on the right. The use of the independent position $V$ in the second law is intentional.

Conversely, if $A\le(\log T)/2$ then
$$
 \mathbb E\min\big(1,\max(g,0)/A\big)
   \ll \sqrt{\rho+\Delta_A}+1/A .
 \tag{2}
$$
Consequently if $A\to\infty$ in this range and $\rho\to0$, convergence of $g/A$ to zero in probability implies $\Delta_A\to0$, and $\Delta_A\to0$ implies that same convergence of the gap.

**Corollary 2 (PROVEN, pen and paper).** If the uniform bound in the question fails, there exist intervals of increasing length $T$ on which $f(n,T)/T\to0$, $g\to+\infty$ in probability, and a choice $A=A(T)\to\infty$ with $A=o(\log T)$ such that $\Delta_A\to0$. On every sequence with $f(n,T)/T\to0$ the distance tends to **one** whenever $1\le A=o(\log(T/f(n,T)))$, including at every fixed cutoff. More quantitatively, for $1\le A<\log T$ and $u\ge0$,
$$
 \Delta_A\ge 1-e^u f(n,T)/T-Ce^{-u/(4A)}
 \tag{2a}
$$
with an absolute constant $C$.

For context, [Bharadwaj and Rodgers, *Large prime factors of well-distributed sequences*, Theorem 7](https://doi.org/10.4153/S0008439526101982), [preprint Theorem 7](https://arxiv.org/abs/2402.11884v4), treats convergence in distribution of normalized logarithms of the leading factors under hypotheses on an arithmetic sequence. Here the comparison is between two integer-valued random variables at the same $T$. We will use counting in residue classes, elementary estimates on prime sums and, for Corollary 2, [the selection theorem](rough-divisors.md#7-selection-of-shorter-intervals).

## The distribution on shorter intervals

Start with $d=1$ and $R=\log T$. While $R>A$, append a prime power $q=p^j$ with $j\ge1$ and $\log q\le R$, replace $d$ by $dq$ and $R$ by $R-\log q$. Write $\Lambda(q)=\log p$. Give the step weight
$$
                       \frac{\Lambda(q)}{qR}
 \tag{3}
$$
using the value of $R$ before the step. A path is the ordered list of its steps. Different paths may have the same product. Give a path $\pi$ weight $\mu(\pi)$ equal to the product of its step weights, with initial weight one. A terminal path ends the first time $R\le A$. Normalize the weights of the terminal paths to sum to one, obtaining a probability law $\nu$. The tree is finite because each step costs at least $\log 2$. Every nonterminal vertex admits $q=2$, so the normalization is positive.

For a terminal path with product $d$, set $M=\lfloor T/d\rfloor$ and $r=\lfloor n/d\rfloor$. Sample $v$ uniformly in $\{r+1,\ldots,r+M\}$ and write $g'=\log(M/s_M(v))$.

**Theorem 3 (PROVEN, pen and paper).** With $\epsilon=\rho+\mathbb P(g>b)+(b+1)/A$ and parameters as in (1), we have
$$
 \left|\frac{f(n,T)}T-\mathbb E_{\nu}\frac{f(r,M)}M\right|\ll\epsilon .
 \tag{4}
$$
There is a joint law of $(I,\pi,v)$ with the two indicated marginals, that of $I$ and that of $(\pi,v)$, for which
$$
 \mathbb P\big(n+I=dv,\quad X=d\,s_M(v)\big)\ge 1-O(\epsilon).
 \tag{5}
$$
On that event $0\le g-g'=\log(T/(dM))\le1/M$. Uniformly for $0\le t\le1$,
$$
 \nu\{\log M\le tA\}=t+O(1/A).
 \tag{6}
$$
Thus one can pass directly to shorter lengths in a prescribed logarithmic range. The distribution $\nu$ uses only $T,A$. The starting point $n$ determines the quotient starts $r$.

## 1. A bound on visits to each scale

**Lemma 4 (PROVEN, pen and paper).** Let $\mathcal I,\mathcal F$ denote the nonterminal and terminal paths, including the empty path in $\mathcal I$. Write $R_\pi=\log(T/d)$ for the residual logarithm at a path with product $d$. For all sufficiently large $A$ we have
$$
 \sum_{\pi\in\mathcal I}\frac{\mu(\pi)}{R_\pi}\ll\frac1A,\qquad
 Z=\sum_{\pi\in\mathcal F}\mu(\pi)=1+O(1/A).
 \tag{7}
$$
For every interval $J$ in $[0,A]$, with any convention on inclusion of endpoints,
$$
 \nu\{R_\pi\in J\}=\frac{|J|}{A}+O(1/A),
 \tag{8}
$$
where $|J|$ is its real length. In particular for $B\ge1$,
$$
 \sum_{\pi\in\mathcal F}\mu(\pi)\min(1,B e^{-R_\pi})
 \ll \frac{1+\log B}{A}.
 \tag{9}
$$

*Proof.* Throughout, sums over $q$ use all positive powers of primes, starting at the first power. We use
$$
 \sum_{q\le e^s}\frac{\Lambda(q)}q=s+O(1)\qquad(s\ge0).
 \tag{10}
$$
The first powers give this by [Lemma 2, (3) in the gap dispersion note](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). Higher powers have total contribution at most $\sum_{m\ge2}\log m/(m(m-1))<\infty$. Any endpoint term is bounded by one.

By (10) the outgoing weights at a vertex of residual logarithm $R>A$ sum to $1+O(1/R)$. In a band $D<R\le2D$ with $D=2^jA$, $j\ge0$, the total of steps staying in the band is at most $(R-D+O(1))/R\le3/4$ for large $A$. If the total weight entering the band is $m$, the total weight of all vertices in it is at most $4m$, by the geometric series. The total weight exiting it, including any direct steps to terminal vertices, is at most $m(1+C/D)$ for an absolute $C$. Indeed, subtract the weight of edges staying inside from the sum over all outgoing edges and use the $O(1/R)$ bound.

Process bands in decreasing order from the one containing $\log T$, keeping all mass that has skipped a band or already stopped. At each band the total unprocessed and stopped mass is multiplied by at most $1+C/D$. The product is at most $\exp(2C/A)$, so every entry mass is bounded. Summing the visit bounds divided by $D$ gives the first part of (7). Adding all outgoing weight errors over the tree proves its second part.

From a vertex with $R>A$ the total weight of steps ending in $J$ is $(|J|+O(1))/R$ by (10). Subtract $|J|/A$ times the total weight of steps ending anywhere in $[0,A]$. The error is $O(1/R)$, irrespective of the endpoints. Multiplication by the vertex weights and summation prove (8) using (7). To get (9), take the range up to $\log B$ first and split the rest into intervals of unit length, truncating at $A$. Each of the latter has probability $O(1/A)$ and the weights decay geometrically. Finally $0\le R_\pi-\log M\le\log2$, so (8) gives (6). $\square$

## 2. From a position to a path

Write $w(\pi)=d\mu(\pi)$ for the product of the factors $\Lambda(q)/R$ along a path. Put $x_i=s_T(n+i)$ for $1\le i\le T$. For $x_i\le T$ start a random walk on the tree. At a path with product $d$ dividing $x_i$ and $R>A$, take the step $q$ with probability $\Lambda(q)/R$ for every prime power $q$ dividing $x_i/d$. End the walk in failure with the remaining probability. This is a probability rule since
$$
 \sum_{q\mid x_i/d}\Lambda(q)=\log(x_i/d)=R-\log(T/x_i).
 \tag{11}
$$
Here each prime of exponent $l$ contributes $l$ terms of weight $\log p$. A terminal vertex counts as success. Declare failure immediately when $x_i>T$.

**Lemma 5 (PROVEN, pen and paper).** For sufficiently large $A$, with a uniform initial position the mass of successful pairs $(\pi,i)$ equals $1-O(\epsilon)$. Each such pair has mass exactly $w(\pi)/T$ and satisfies
$$
 d\mid x_i,\qquad D_A(x_i)=D_A(d).
 \tag{12}
$$
For the reference array $x_i=i$ the same construction succeeds with probability $1-O(1/A)$.

*Proof.* For any path, the probability of reaching it starting at $i$ is $w(\pi)$ if $x_i\le T$ and $d\mid x_i$, and zero otherwise, counting the initial rejection before the empty path. Indeed every earlier product divides $d$ and every choice along the path then has its prescribed probability. At success $x_i/d\le T/d\le e^A$, giving (12).

On rows with $0\le\log(T/x_i)\le b$ the failure probability at a nonterminal path is at most $b/R_\pi$ by (11). There are at most $T/d+1\le 2T/d$ positions with $d\mid x_i$ because such positions satisfy $d\mid n+i$. Thus the total failure mass on these rows is at most $2b\sum_{\mathcal I}\mu(\pi)/R_\pi=O(b/A)$. The remaining rows have total probability $\rho+\mathbb P(g>b)$.

For the reference array, the sum of the gaps over multiples of $d$ is
$$
 \sum_{1\le k\le T/d}\log\frac{T/d}{k}\le\int_0^{T/d}\log\frac{T/d}{t}\,dt=T/d
$$
by monotonicity. The contribution of each nonterminal vertex to failure is therefore at most $\mu(\pi)/R_\pi$, proving the reference bound. $\square$

## 3. Exact products, residues and positions

*Proof of (1).* It suffices to consider $A$ sufficiently large since the bounds for smaller $A$ follow by increasing the constant. On all pairs $(\pi,i)$ with $\pi$ terminal and $d\mid n+i$, give weight $w(\pi)/T$. This positive measure dominates the measure of successful pairs. Its total differs from $Z$ by at most $\sum_{\mathcal F}w(\pi)/T=O(1/A)$ by (9) with $B=1$. Thus the mass added to successful pairs is $O(\epsilon)$. This step permits all $d\mid n+i$, even at the strict cutoff, where a prime equal to $T$ would be absent from $x_i$.

For a terminal path use the product $d_*=D_A(d)$ in the observations, and record $(n+i)\bmod h_{d_*}$ and $B_{d_*}(i)$. On successful pairs these are the desired observations by (12). By the mass bounds just proved, the resulting measure differs from the law in Theorem 1 by $O(\epsilon)$ on every event.

Compare the observations to a common measure. For the same path give weight $\mu(\pi)$, retain $d_*$, and choose independently a uniform residue compatible with divisibility by $d$ and the bin of a uniform position. In detail, for $h=h_{d_*}$ the compatible residues modulo $h$ are the multiples of $\gcd(h,d)$. There are $l=h/\gcd(h,d)$ of them. In a bin of length $m$, the count for any one such residue and the condition $d\mid n+i$ is $m/(dl)+O(1)$ since the joint conditions specify one residue modulo $dl$. Its contribution in the common measure is $\mu(\pi)m/(Tl)$. Summing absolute discrepancies for this path costs at most $HK\,w(\pi)/T$. It also costs at most $3\mu(\pi)$ by the total mass bound for this single path. The sum of the smaller bounds is $O((1+\log(HK))/A)$ by (9).

For the reference array, extend its successful pairs to all $d\mid i$ and use an independent uniform position for the bin throughout. Lemma 5 and (9) give extension and failure costs $O(1/A)$. The count of $i$ in a compatible residue is $T/(dl)+O(1)$. Summing the discrepancies over residues and averaging the independent bin thus gives error at most $\min(Hw(\pi)/T,3\mu(\pi))$ for that path. The common measure is the same. The triangle inequality proves the marked version, hence also (1) by omitting both observations. $\square$

## 4. The converse and the choice of cutoff

*Proof of (2).* Define $S=\sum_{p\le e^A,\ p\mid n+I}\log p$, counting each prime once. Since $e^{2A}\le T$, (10) and the residue counts give
$$
 \mathbb E S=A+O(1),\qquad \mathbb E S^2\ll A^2.
$$
For the first estimate the rounding error is at most $T^{-1}\sum_{p\le e^A}\log p=O(1)$ by [the elementary prime estimate in the proof of Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap). For the second, use $2/(pq)$ as the upper bound on the hit probability for distinct primes $p,q\le e^A$, and $2/p$ for a diagonal hit, where $\log p\le A$.

For real $K\ge2$ set $Z_K(d)=\min(KA,\max(0,\log(T/d)))$. Under the reference law,
$$
 \mathbb E Z_K(D_A(U))\le
 \mathbb E\log(T/U)+\sum_{p\le e^A}\log p\sum_{j\ge1}p^{-j}
 \le A+O(1)
$$
by the integral bound in Lemma 5 and the convergent sum over higher powers. Therefore $\mathbb E Z_K(D_A(X))\le A+O(1)+KA\Delta_A$, by integrating probabilities of exceeding levels between zero and $KA$.

On $X\le T$ we have $\log(T/D_A(X))\ge S+g$. Here $e^A<T$ and all powers of the primes in $S$ are included in $X$. Thus on these positions
$$
 Z_K(D_A(X))\ge\min(S,(K-1)A)+\min(g,A).
$$
The expectation of the first term lost through truncation is at most $\mathbb E S^2/((K-1)A)\ll A/K$, and omitting $X>T$ costs at most $(\rho\,\mathbb E S^2)^{1/2}$. Subtracting gives
$$
 \mathbb E\min(1,\max(g,0)/A)\ll 1/A+K\Delta_A+1/K+\sqrt\rho .
$$
Take $K=\max(2,\Delta_A^{-1/2})$ for positive $\Delta_A$, or let $K\to\infty$ when it is zero. This proves (2). If $\rho\to0$ and $A\to\infty$, the right side of (2) tends to zero with $\Delta_A$, and the negative gaps have probability at most $\rho$. In the other direction apply (1) with $b=\eta A$ for fixed $\eta>0$ and then let $\eta$ decrease to zero. $\square$

*Proof of Corollary 2.* Use [Theorem 4 of the rough divisor note](rough-divisors.md#7-selection-of-shorter-intervals) to choose intervals with $f/T\to0$ and $g/\log T\to0$ in probability. The first limit implies $g\to+\infty$ in probability since any label at least $cT$ occurs at most $1+1/c$ times. In particular $\rho\to0$. We may take $A=o(\log T)$ tending to infinity with $g/A\to0$ in probability. For example, for integers $k\ge2$ take successive index thresholds beyond which $\log T\ge k^2$ and $\mathbb P(|g|>\log T/k^2)<1/k$, and use $A=(\log T)/k$ between consecutive thresholds. Now apply (1).

For (2a), the support of $D_A(X)$ contains at most $f(n,T)$ integers. Each of these integers $d\ge T e^{-u}$ occurs as $D_A(U)$ on at most $T/d\le e^u$ reference positions. The remaining integers of the support require $\log(T/D_A(U))>u$ in the reference law. Put $S_0=U/D_A(U)$ and $\sigma=1/(2A)$. Then
$$
 \mathbb E S_0^\sigma\le
 \prod_{p\le e^A}\frac{1-1/p}{1-p^{-1+\sigma}}\ll1.
$$
Indeed expand each factor $p^{\sigma v_p(U)}$ as $1+\sum_{j\ge1}(p^{j\sigma}-p^{(j-1)\sigma})\mathbf1_{p^j\mid U}$. Every resulting divisor probability is at most the reciprocal of its divisor. The logarithm of the product is at most a constant times $\sum_{p\le e^A}(p^\sigma-1)/p$, since $p^{-1+\sigma}\le1/\sqrt2$. This sum is bounded by (10) and $p^\sigma-1\ll(\log p)/A$ in the indicated range. The reference tail requires $U<Te^{-u/2}$ or $S_0>e^{u/2}$, giving the claimed bound by testing membership in the support. For $f/T\to0$ take $u=\tfrac12\log(T/f)$ to get the asserted convergence to one. $\square$

## 5. The shorter intervals

*Proof of Theorem 3.* We already proved (6) in Lemma 4 for large $A$, which again suffices. For each terminal path consider the $M$ positions $i=dv-n$ for $r<v\le r+M$. These are in $[1,T]$ and omit at most one further multiple of $d$ in the translated interval. Give every such pair $(\pi,i)$ mass $w(\pi)/T$.

Keep only successful pairs and discard in addition the case $x_i/d=M$. The omitted multiple and this extra exclusion lose at most $3w(\pi)/T$ per path from successful mass. Indeed $x_i/d=M$ implies $dM\mid n+i$, with $dM>T/2$ unless $dM=T$, in either case giving at most two positions. The total loss is $O(1/A)$ by (9). For each remaining pair,
$$
 x_i/d=s_T(v)<M,\qquad s_T(v)=s_M(v).
$$
Here all primes of $d$ are below $T$ because $d\mid x_i$, and every prime of $s_T(v)$ is strictly below $M$. Thus the retained measure has mass $1-O(\epsilon)$ and gives the identities in (5).

Its mass at any position is at most $1/T$. At a pair $(\pi,v)$ the original assigned mass is $w(\pi)/T=\mu(\pi)d/T\le\mu(\pi)/M$. Divide the retained measure by $\max(1,Z)$ to bound both marginals by the desired ones. The extra loss is $O(1/A)$ by (7). Couple the two leftover marginals independently after normalization if they have positive mass. This proves (5). The gap estimate uses $M\le T/d<M+1$ and $\log(1+1/M)\le1/M$.

To prove (4) we count labels explicitly, since the number of distinct labels depends on more than the law of a single matched pair. For each terminal path let $N_\pi$ be the number of distinct values of $x_i$ on its retained positions. On these positions dividing by $d$ preserves distinctness and gives the shorter labels exactly. Thus
$$
 0\le f(r,M)-N_\pi\le M-\#\{\text{retained positions on }\pi\}.
$$
Multiplying by $w(\pi)/T$ and summing bounds the total discrepancy by $O(\epsilon)$ since the retained mass is $1-O(\epsilon)$ and $\sum_{\mathcal F} w(\pi)M/T\le Z$. Replacing $w(\pi)/T$ by $\nu(\pi)/M$ in the sum of the $f(r,M)$ terms costs $O(1/A)$ by (7), (9) and $0\le1-dM/T\le d/T$.

For each distinct original label $x\le T$, fix one position with that label. The sum of $w(\pi)$ over paths retaining this position is at most one, and the sum of its shortfalls from one over the chosen representatives is bounded by $T$ times the mass missing from all positions. Also the sum of $w(\pi)$ over paths retaining *any* occurrence of $x$ is at most one. Every such path has $d\mid x$, and all terminal paths with $d\mid x$ are successes for a walk starting at the representative before the two exclusions. Labels above $T$ contribute nothing to $N_\pi$ and number at most $\rho T$. Consequently
$$
 0\le f(n,T)/T-\sum_{\mathcal F} w(\pi)N_\pi/T\ll\epsilon .
$$
Combining these bounds gives (4). $\square$

## Completion matrix

| Obligation | Label | Status | Evidence |
|---|---|---|---|
| P1. Visits, endpoint law and rounding | PROVEN (paper) | ✅ done | Lemma 4, elementary prime sums from [Lemma 2](gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) |
| P2. Sampling and preservation of prime multiplicities | PROVEN (paper) | ✅ done | Lemma 5 |
| P3. Exact products with both observations | PROVEN (paper) | ✅ done | §3 |
| P4. Converse and two cutoff regimes | PROVEN (paper) | ✅ done | §4 and [the selection theorem](rough-divisors.md#7-selection-of-shorter-intervals) |
| P5. Coupling of shorter intervals and distinct counts | PROVEN (paper) | ✅ done | §5 |
| L1. Formal proofs of P1–P5 | CONJECTURED | ⬜ open | No formalization claimed |

**Remaining question.** The estimate (1) gives useful control when $A$ is large compared with the typical gap. A counterexample would have a gap tending to infinity. The argument leaves open what can force agreement at a bounded cutoff.

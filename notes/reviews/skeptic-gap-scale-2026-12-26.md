# Math Skeptic audit of the logarithmic gap scale for Erdős #461

**Target** [A lower scale for the logarithmic gap](../gap-scale.md), 301 lines, SHA-256 prefix `bd5cb496e7a05525`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 19 groups, all confirmed in the final text.

## Summary

Theorem 1 and Corollary 2 are **PROVEN** by pen and paper as implications under $f(n,T)/T\to0$. The interval in (1) has width $v(W^2+h)$ for any nonnegative shift $h=h(T)$ and fixed $0<v\le1$. For $h\ge W^2$ the estimate holds for every sequence of starts. The uniform lower bound in Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 301 | Uniform linear lower bound | CONJECTURED | OK |
| 2 | 19–26, 42–48, 283 | Two ranges give (1) on any sequence of shifts | PROVEN | OK |
| 3 | 23–34 | Negative gaps, lower scale and multiplicities | PROVEN | OK |
| 4 | 52–64 | Reciprocal prime sums and number of choices in each range | PROVEN | OK |
| 5 | 66–75 | Entire part on small primes and exclusion of repeated large primes | PROVEN | OK |
| 6 | 77–90 | Batch losses, distinct intervals and exhaustive factorization | PROVEN | OK |
| 7 | 91–102 | Feasibility, size of $N$ and lower bound on $Nw$ | PROVEN | OK |
| 8 | 106–119 | Progression range and exclusion of additional primes | PROVEN | OK |
| 9 | 121–136 | Majorant and uniform lower bound on $G$ | PROVEN | OK |
| 10 | 138–151 | Both period estimates in (10) | PROVEN | OK |
| 11 | 155–172 | Mean square estimate and bad residue count | PROVEN | OK |
| 12 | 174–193 | Actual residue, list size and explicit threshold | PROVEN | OK |
| 13 | 195–211 | Simultaneous grouping and exceptional prime weight | PROVEN | OK |
| 14 | 213–218 | Union of bad residues over pairs | PROVEN | OK |
| 15 | 222–241 | Good incidence estimate and unconditional fallback | PROVEN | OK |
| 16 | 243–254 | Exceptional blocks and reciprocal sums | PROVEN | OK |
| 17 | 256–269 | Uniform sieve on $d$, absolute constants and (1a) | PROVEN | OK |
| 18 | 273–281 | Uniform multiplicity estimate (22) | PROVEN | OK |
| 19 | 283 | Harmonic sum and large-gap bound without a density hypothesis | PROVEN | OK |

## Adversarial-negative pass

### Selection and the exact label

[Lemma 2 on gap dispersion](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) gives the prime logarithm sum, the reciprocal sum by partial summation, the product estimate and the uniform sieve used in (20). For the sieve its block expansion costs $O((1+\log\log H)H^{2K+6}/X)$ at each fixed even $K$. This is $o(1/\log H)$ for $X\ge T^{1/2}$ since $\log H=L^{1/10}$. The independent block errors there have a factorial tail tending to zero as $K$ increases.

The two endpoint ratios of logarithms are $e^\lambda$. Each partial dyadic block lost at an endpoint of the smaller prime range costs $O(1/(a_0L))$. In both counts distinct primes have product at most $T^{2/3}$. The error from summing over pairs is $O(T^{-1/3})$, and the diagonal contributes at most $\lambda+o(1)$. Chebyshev therefore costs at most $4/\lambda+o(1)$ per range. For fixed parameters and large $T$ we have $H<T^{a_0}$ and $T^a<T^\delta$.

The event in (1a) forces $X_i\le T$. This justifies truncating every prime power at $T$, even for unbounded starts. Each prime contributes at most $L/T$ in counting errors to the expectation of $\log s$. The main terms from exponents above one are bounded by $\sum_{\ell}\log\ell/(\ell(\ell-1))$. Markov costs at most $\eta/v+o(1)$. For primes above $Y$, a square dividing the retained label has size at most $T$, so its hit probability is at most $2/\ell^2$.

The first dyadic left endpoint is at least $Y/2$, giving total discarded weight $O(B/Y)$ by geometric summation. Each discarded prime has hit probability at most twice its reciprocal. The mean number of distinct intermediate primes is $W/10-\log(\eta W^2)+o(1)$. The diagonal is $O(W)$ and the pair error is $O(H^2/T)$. A block with left endpoint $2^j$ has reciprocal weight $O(1/j)$, so same-block collisions have probability $o(1)$. This proves the asserted bounds on $k$ and the full accounting in (5). Once the position and $p,q$ are fixed, the ordered batches, $Z$, $s$ and $d$ are uniquely determined. In particular, a prime of $M$ dividing $y(t)$ would divide the smooth label and contradict this accounting.

From $N=(q/Q)Zs e^{g_i}$ one obtains both sides of (6), including the two contributions of size $vW^2$ from the gap width and $\log s$. Hence $\log N=O(WL^{1/10}+W^2)=o(L)$. The lower bound $\log(Nw)\ge k\log(B/2)\ge0.04W^2-O(W)$ allows the floor in $B$. As $Q\ge T^{a_0}$, we have $pd\le T$, $R\sim QN$ and $R\le Q^2$ eventually. If $pd\mid n$, the first positive representative is $pd$.

### Majorant and period estimates

Every $m\mid M$ is squarefree. Expanding the coprimality condition in the exponential sum gives $\mu(m)$ on $(y,M)=1$, including $m=1$. Consequently the normalized square equals one there and is nonnegative everywhere. For the entire range $0<v\le2$ in (1a), $\eta\le4\cdot10^{-5}$ and $Y<U<H$ eventually. Removing the chosen batches changes the full Euler product by a factor $1+o(1)$ since $kB/Y=o(1)$. The remaining total is comparable to $10^{-4}/\eta$ with absolute constants. Under the normalized divisor weights the inclusion probability is $1/\ell$ for each $\ell\mid M$. Thus the mass lost above $U^5$ is at most $1/5+o(1)$. This verifies the absolute constant in (9).

The common period for a single choice is $Z[m,m']$ because $pd$ is coprime to it and the batch primes avoid $M$. In the product of exponential sums only complementary reduced fractions survive averaging. This forces equal denominators and gives $\varphi(m)$ terms, including the singleton at denominator one. The full-period mean for this choice is $\beta_{m,m'}/Z$. The incomplete part and its displaced mean together cost at most twice the period divided by $RZ$. The relative error against $1/Z$ is $T^{-a_0+o(1)}=o(\zeta)$ uniformly, so summing costs $o(\zeta w)$. For the second moment each pair of choices has period at most $(2^k Z_0)^2$. Coincident choices within a batch contribute $w_j$, and distinct ordered choices contribute at most $w_j^2$. The product of the resulting factors is at most $w\exp(\sum_jw_j)=(1+o(1))w$.

### Residues and grouping

The Fourier identity subtracts exactly the zero frequency. The fractions $u/q$ are distinct and separated modulo one by at least $1/(4Q^2)$. Integrating the derivative of $|S|^2$ on each arc and applying Parseval bounds the sum of squared central values by $(4Q^2+4\pi R)\sum_t|A(t)|^2$. The extra factor $1/q$ costs at most $1/Q$. By (10) the change in the center of the bad-residue test costs at most $\zeta Rw/(2q)$ for large $T$, leaving at least $\zeta Rw/(4Q)$ in absolute deviation. Squaring and dividing gives (11).

For $q\nmid d$ we have $p>q$ and the first coordinate is invertible. Each nonzero first coordinate gives exactly one ordinate for each bad residue. For $q\mid d$ the list is empty and there is no actual incidence by (5). Hence $M_C\le2L\sum_q|\mathcal B_q|$. Inserting (11) gives $\tau_C^3\ll L^3/(Nw\zeta^2)$ since $R\le Q^2$ and $R\sim QN$. The coefficient in the exponent is at most $-0.04+0.004+o(1)$, allowing the threshold $e^{-0.011W^2}$ after taking a cube root.

The lists may depend on a chosen test for a prime. The essential restriction in [Corollary 4 of the inverse sieve](../inverse-sieve.md#4-arbitrary-representatives) is one fixed partition across all moduli in that test. With $n,T,d$ and the tuple fixed, the two residue vectors determine every summand of $A$ on the specified interval. This also determines the lists and the threshold. There are at most $O(L)T^{a+o(1)}D_*^2(H^{kB}D_*^2)^2=T^{a+o(1)}$ data choices, since $WL^{9/10}=o(L)$. Even with the empty group this is below $T^{2a}$ eventually.

Choose one witnessing test per exceptional prime **before** partitioning by those data. The hypothesis $f(n,T)/T\to0$ holds, $\delta\in(0,1/2)$, $a+2a\le\epsilon$ for the constants of Corollary 4, and each block parameter lies in $[2,T^a]$. The selected representatives lie in $[0,T]$ and satisfy $p\mid n+r_p$. Empty groups extend the partition to the entire prescribed prime range with valid representatives. Every selected prime is at most $T^{1/3}\le\sqrt T$. Thus the second sum in (2) of the inverse sieve bounds all witnesses without any logarithmic convergence assumption. A failure of uniformity in $d$ and the tuple would select violating data along a subsequence to which the same theorem applies. See also the [inverse sieve audit](skeptic-inverse-sieve-2026-12-26.md).

For a prime with no witness, each original test has weight below the positive threshold or has all lists empty. For each pair the reciprocal sum is at most its test weight divided by $a_0L$, using $q>Q$. The union costs at most $D_*^2=\exp(0.001W^2)$, giving (15). The qualitative exceptional prime bound incurs no such multiplier.

### Incidences and limits

At a good residue, (8) applies termwise because $F\ge0$. The main terms sum to $G$ and the total normalized tolerance before division by $G^2$ is at most $D_*^2\zeta=o(1)$. Together with $R\sim T/(pd)$ and (9) this gives (16) with an absolute constant. In a bad residue an actual incidence has $pqdZ\le T$. The number of multiples in the window is at most $T/(pqdZ)+1\le2T/(pqdZ)$. Summing over choices yields (17), which only bounds retained incidences.

The feasible blocks span a ratio at most $2^{k+1}e^{2vW^2}$, so their number is $O(1+k+vW^2)=O(vW^2)$ with an absolute constant eventually for each fixed $v>0$. At fixed $\lambda,v,a$, both $O_{a_0}(1)$ times the exceptional prime weight and $(\lambda+o(1))e^{-0.010W^2}/a_0$ tend to zero. This gives (18). The Euler product for $d$ uses only primes in $(H,T]$. The sum over tuples allows at most one batch per dyadic interval and uses increasing order. Multiplying one plus the total batch weight for each interval bounds it without a factorial. The resulting loss is $O(L/\log Y)$ in (19), leaving $o(1)vW^2/\log Y=o(1)$ at fixed $v$.

For good incidences (20) uses both the width of the gap interval and the bound on $s$. The lower endpoint is at least $T^{2/3-a-o(1)}$ with $a<1/9$, so even a full dyadic block at this endpoint has length at least $T^{1/2}$ eventually. Lemma 2 gives reciprocal weight $O(1/\log H)$ per block by dividing its count by the left endpoint. There are $O(vW^2)$ blocks with the same absolute constant convention as above. After summing the tuples the factor $\eta W^2/\log Y$ is exactly one. The prime sums give $(\lambda+o(1))^2$, canceled up to an absolute factor by the $\lambda^2/4$ choices per retained position. The surviving selection costs are $O(v)$ and $O(1/\lambda)$. All dependence on $a_0$ has disappeared after the limit in $T$. Now $\lambda$ can increase without requiring uniform convergence of the inverse sieve in its parameters.

### Large gaps and multiplicities

When $X_i=x$, all powers of primes below $T$ in $n+i$ have already been removed in dividing by $x$. The quotient may equal one. The full set of quotients of multiples of $x$ forms a consecutive interval of length $J+O(1)$. Every label hit avoids all primes at most $J^{1/8}<T$. All squarefree $m\le J^{1/8}$ occur in the majorant. The squarefree counting lower bound has positive coefficient since $\sum_{k\ge2}1/k^2<1$ by integral comparison. Partial summation yields $G\gg\log J$. For the pair averages the period is at most $D_*^2$ and the summands have absolute value at most one. The total error is $O(D_*^4/J)=O(J^{-1/2})$. Division by $G^2$ and multiplication by the interval length prove (22) uniformly in the start.

For $h\ge W^2$, all labels in the event have $J\ge e^h$. If the interval of possible labels is nonempty, let $u$ be its first positive integer and $z$ its last. Its reciprocal sum is at most $1/u+\log(z/u)\le1+v(W^2+h)$, including $u=1$. An upper endpoint below one gives zero. Dividing (22) by $T$ and summing gives an absolute constant times $1/h+2v$. For $h\le W^2$ the width is at most $2vW^2$ and (1a) allows $2v\le2$. These estimates apply to the two subsequences of any oscillating shift.

Labels above $T$ are unique because any repeated label divides the distance between its positions. Their probability is at most $f(n,T)/T$. Using (1) at zero and then sending $v$ to zero proves (2). For every fixed positive $v$, eventually $b<vW^2$. Among positions with $g_i>vW^2$, the fraction of all positions carrying labels of multiplicity at most $e^b$ is at most $e^{b-vW^2}=o(1)$. All other such positions satisfy both strict inequalities in (3). Taking limits in the stated order proves Corollary 2.

## Adversarial-positive pass

I checked the same inventory for stronger conclusions, unused premises and additional project proofs. The original provisional labels understated the evidence. The final text incorporates the following results.

* **Lines 19–26 and 42–48.** The initial review covered width $vW^2$ for $h=o(L)$. The new direct quotient estimate in lines 273–283 supplies a wider interval for large shifts. The proof now covers every nonnegative $h$ at width $v(W^2+h)$ and keeps the unrestricted large-gap estimate explicit. This also implies the initial bound by inclusion.
* **Lines 206–218.** The applicable inverse sieve conclusion uses only the vanishing fraction of labels. The stronger hypothesis of logarithmic convergence in its other conclusion is unnecessary here. The explicit bound on nonexceptional tests is retained before taking the union.
* **Lines 28–34.** The argument covers every nonnegative $b=o(W^2)$, including the indicated fixed multiples of $\log\log T$. The order of limits gives no estimate uniform in a shrinking $v$ at the finite-$T$ level.

The [dispersion theorem](../gap-dispersion.md) bounds the probability in a band of fixed endpoint ratio away from one for sufficiently large lower endpoints. It works with a general divisor law. The present proof uses the window of consecutive integers to produce the representatives and simultaneous tests. I found no project proof of the unrestricted linear lower bound.

The review covers all entries of the completion matrix at lines 289–299. The final label changes, matrix and review link leave the reviewed mathematical argument unchanged. There are no outstanding label corrections or unsupported hedges. The target claims no Lean formalization or finite computational certification.

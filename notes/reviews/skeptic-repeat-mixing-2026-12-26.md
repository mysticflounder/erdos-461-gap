# Math Skeptic audit of shifts by differences between repeats in Erdős #461

**Target** [Shifting progressions by differences between repeats](../repeat-mixing.md), 270 lines, SHA-256 prefix `6f6be40e20828c3a`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 18 groups, all confirmed in the final text.

## Summary

Theorem 1, Lemma 2 and Propositions 3 and 4 are **PROVEN** by pen and paper. Theorem 1 assumes $f(n,T)/T\to0$ and treats one random initial progression. Its simultaneous estimate allows $0<c<1/4$ and $0<\eta<1/4-c$. The uniform lower bound in Problem #461 remains **CONJECTURED**.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 260 | Uniform lower bound | CONJECTURED | OK |
| 2 | 20–28, 60–85 | Sampling weights and total mass | PROVEN | OK |
| 3 | 87–103 | Rational approximation and denominator one | PROVEN | OK |
| 4 | 104–115 | Spacing, closest frequencies and averaged bound | PROVEN | OK |
| 5 | 66–74, 116–121 | Two weighted estimates (4) | PROVEN | OK |
| 6 | 125–138 | Diagonal probability and off-diagonal mass | PROVEN | OK |
| 7 | 125–145 | Divisor second moment, (5) and total variation | PROVEN | OK |
| 8 | 149–162 | Size and multiplicity of the sampled label | PROVEN | OK |
| 9 | 164–168 | Divisor moments of all fixed integer orders | PROVEN | OK |
| 10 | 30–38, 164–178 | Distinct samples and simultaneous test bound | PROVEN | OK |
| 11 | 39–45, 182–184 | Block selection, endpoints and both label cutoffs | PROVEN | OK |
| 12 | 186–194 | Coprimality and separation within a column | PROVEN | OK |
| 13 | 196–206 | Removal of rows with a large common factor | PROVEN | OK |
| 14 | 208–217 | Separation between columns before selection | PROVEN | OK |
| 15 | 221–235, 243 | Fixed label, quotient shifts and congruence restrictions | PROVEN | OK |
| 16 | 233–241 | Large subsets of a typical sampled fibre | PROVEN | OK |
| 17 | 264 | Array size and scope of the exposure argument | PROVEN | OK |
| 18 | 266–270 | Distribution after sampling a multiple | PROVEN | OK |

## Adversarial-negative pass

### Weighted progressions and Fourier coefficients

Weighting $d$ by $|H_d|$ cancels the denominator of its normalized Fourier sum when taking the expectation of its absolute value. Since $A=o(\log N)$, the entire range for $d$ lies above $N^{1/2}$ eventually. [Lemma 2 on gap dispersion](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) applies to all initial intervals used in partial summation at cutoff $e^A$. The integral contributes $(1+o(1))(A/2)P(e^A)$ and the endpoints cost $O(P(e^A))$. The reciprocal mass tends to $c_0/2>0$. Rounding the lengths costs at most $Ne^{-A/2}$ in total uniformly over starts. Each length is at least $e^{A/2}-1$.

In a dyadic piece, subtracting two fractional parts gives a positive denominator at most $\lceil4B\rceil$. Reducing the fraction can only enlarge the permitted error $1/(4Bq)$. The denominator-one case uses the frequency grid $k/N$. Then $0<|\theta|d\le1/2$, $N\theta$ is integral and $|d\ell-N|\le d$. The numerator of the sine ratio is at most $\pi|\theta|d$ and its denominator at least $2|\theta|d$. This justifies the bound even for a frequency one step from zero.

For $q\ge2$ the difference between any two indices of one block has absolute value less than $q$ and at most $B$. The approximation thus gives circular separation at least $1/q-1/(4q)$. If $q\le e^A$, every prime of $q$ is forbidden in $d$, giving $\|\alpha d\|\ge1/(2q)$. For $q>e^A$ the closest point may even be zero and is charged at the full progression length. After removing that point, at most $4qr$ further points have distance at most $r$ from zero. Splitting the resulting sum at $q/R$ gives $O(q\log(2R))$ even for $q<R$. Empty blocks cost zero.

There are $O(1+B/q)$ blocks and $q=O(B)$. Dividing their regular cost by $N=BR$ gives $O(\log(2R)/R)$. The extra cost for $q>e^A$ is $O(1/B+1/q)=O(1/q)$. Multiplying the per-piece bound by $O(A)$ gives the stated $\beta$, including partial endpoint pieces. The estimate holds separately for every nonzero frequency averaged over $d$.

In (4) the zero frequency cancels exactly. The uniform-$h$ mean square averaged over $d$ is bounded by $\beta\sum_k|\widehat F(k)|^2\le\beta$ because a probability measure has Fourier coefficients of magnitude at most one. Averaging the coefficients first gives the bound $\beta^2$ on the mean square. Cauchy–Schwarz against $N\mu$ in uniform probability on the residues gives precisely the two factors in (4). No normalization of $\mu$ is required.

### Repeated positions

Sampling $Y$ from a uniform position assigns mass $m_y/T$ to each active label. Conditional equality of two independent draws has probability $1/m_y$. Summing gives the exact diagonal mass $f(n,T)/T$. For an off-diagonal residue $0<h<T$ the only possible differences are $h$ and $h-T$. A contributing label divides at least one of these integers, and for a fixed second position the first is uniquely prescribed modulo $T$. Each label therefore contributes at most $1/T$ to $\mu(h)$. The off-diagonal mass at zero vanishes.

In the divisor second moment, two divisors with gcd $r$ have the form $ru,rv'$ and least common multiple $ruv'$. Dropping the coprimality restriction after bounding the count of multiples gives three harmonic sums. Hence $T\sum_h\mu(h)^2\ll L^3$. Independence of $d$ and the draws gives (5) by the first part of (4). For total variation the test is an indicator, the diagonal costs at most its probability and the remaining contribution uses the second part of (4). The additional uniform draw on $H_d$ gives the stated law after integrating over $d$. The estimate makes no assertion conditional on a fixed $d$.

### Multiplicity and simultaneous tests

The hypotheses $W=o(A)$ and $A=o(W^2)$ give $A\to\infty$ and $A=o(L)$. For each fixed $C_1>0$, [Corollary 2 on the gap scale](../gap-scale.md#preamble) applies to $b=C_1A$ under the assumed vanishing fraction of labels. In (8) restrict to $Y\le T$ and sum the probability $m_y/T$ using the threshold in the event. Each unit band of $\log(T/y)$ has reciprocal mass at most two by integral comparison, including the band containing $y=1$. The series over bands converges. At $s=W$, the logarithm of the factor dividing $T/Y$ is at most $W+\log(1+L)+2\log\log(2+L)=O(W)$. This proves (9) with a fixed constant. The conditional probability of a repeated sample position on that event is at most $K^2/(2m_Y)$.

The factorization in line 168 is injective because the exponent in each divisor is recovered by summing the exponents in slots containing its index. Copies above every chosen exponent belong to the empty slot, so the product of all slots is $v$. The last factor contributes at most $T$ divided by the product of the others, and each remaining harmonic sum is at most $1+L$. Consequently (6) gives
$$
 \mathbb E[(T\mu(U))^r]\le2^r(1+L)^{2^r-1}.
$$
The density $T\mu(U)$ in the joint law with $d$ has exactly the required off-diagonal mass because the samples are independent of $d$. The uniform failure probability is bounded by $\beta e^{2\eta A}$ by the mean square estimate. Hölder and the union over tests and ordered pairs therefore give a logarithmic upper bound
$$
 \bigl(2c-(1-1/r)(1/2-2\eta)+o(1)\bigr)A .
$$
Choose $r$ fixed and sufficiently large before taking the limit. The coefficient is then negative since $\eta<1/4-c$. The constants in the moment bound are harmless for this fixed $r$ since $W=o(A)$. The argument uses unconditional off-diagonal masses. Only the separate bound on repeated positions conditions on the typical multiplicity event.

### Choice of columns and label cutoffs

Each $d<T$ in the original range divides $X_m$ for $m\in H_d$ since every prime factor of $d$ is below $T$. The high-label indicator has mean $o(1)$ by (7). The low-label indicator has mean $O(A/\sqrt L)$ because quotient intervals for $x\le e^{10A}$ have length at least $T^{1/2}$ eventually and the sieve with cutoff $e^{\sqrt L}$ applies uniformly. The reciprocal sum over $x$ costs $O(A)$ and $A=o(W^2)$ suffices. Appending both indicators to the prescribed tests preserves the family size condition.

The largest block contains at least $K/\lceil A\rceil$ samples, a quantity tending to infinity. Differences within it have absolute value at most $T/A+1$. Spacing by $d$ bounds the deleted endpoint rows by $O(T/(Ad)+1)$, a vanishing proportion uniformly over $d$. On all other rows the cyclic translates coincide with the ordinary positions. Simultaneous bounds over all original columns survive the sample-dependent choice of block.

### Separation within and across columns

In (10), for each prime $p>e^A$ the dyadic reciprocal weight of its multiples is at most $2/p$. Multiply by $2T$ using $d|H_d|\le2T$ and normalize by the total weight of order $T$. Summing over $O(A)$ blocks and at most $L/\log2$ prime factors gives the estimate. Apply it only to $Y\le T$ and nonzero differences, using independence of $d$. Its union cost is $\exp((2c-1+o(1))A)=o(1)$ as an upper bound. Within a column the label is coprime to $d$ since its entry after adding $n$ reduces to the displacement modulo $d$. Two equal labels would divide the nonzero difference of the progression indices. Its absolute value is at most $T/d<e^A$, which the lower cutoff excludes.

For (11), coprimality makes $d$ invertible modulo every prime power dividing $Y$. Counting each residue class costs one rounding error. With weights $\log p$ these errors sum to $\log Y/|H_d|=o(1)$ since $W=o(A)$. The main sum through $L$ is $O(W)$ by the prime logarithm estimate and the convergent higher-power correction. Above $L$ it is at most $2\log Y/L$. Markov at threshold $A$ costs $O(W/A)$ in rows. As $Y$ divides every sampled difference, every common divisor of $Y$ and a translated label divides $n+m$. The same deletion works in every column.

For two different pairs $j<k$ and $j'<k'$ the second pair has an index absent from the first. Condition on $d,Y$ with $Y$ satisfying (9) and expose all samples except this one. There has been no conditioning on distinctness of the samples, the selected block or the deletion events. When the first position is in range its label $x$ is fixed. The unexposed draw must satisfy one class modulo $x$ as its coefficient is $\pm1$. The intersection with its class modulo $Y$ is empty or a class of spacing $xY/\gcd(x,Y)$. Counting in the original window and dividing by $m_Y$ bounds the conditional probability by $e^{-10A}+e^{-9A+O(W)}$. This covers coincident positions in different columns and permits $m=m'$. Multiplication by $O(e^{(2+4c)A})$ still gives $o(1)$ for $c<1/4$. Only after the union bound does the proof restrict the columns and rows. All deleted fractions admit deterministic bounds from the two population means, the test tolerance, the endpoint estimate and $O(W/A)$.

### A fixed label and the residual question

The integers $a+1,\ldots,a+N$ index exactly the multiples of $y$ in the window, with $|B_y|=m_y$. The condition $A=o(\log N)$ with $A\to\infty$ ensures large $N$ in Proposition 4. Distinct $b$ in $B$ give distinct residues of $b-b_0$. The weight in (4) has squared sum $1/|B|$. Every prime of $y$ is below $T$, and $d<N\le T$, so $yd$ divides the original label at each progression position, including shared prime powers. The floor formulas give $yN\ge T-y$. Wrapping in the quotient window adds a multiple of $N$ to the quotient and hence a multiple of $yN$ to the original position. Reduction modulo a divisor of $N$ preserves the prescribed displacement.

For a random label, (7) gives $\log N/A\to\infty$ in probability by $N\ge T/Y-1$. Choosing successive fixed integer thresholds with failure probability at most the reciprocal threshold supplies a deterministic divergent lower bound with probability tending to one. Lemma 2 applies uniformly on that event by subsequence selection. Since $N\le T/Y+1$, (9) gives $m_Y\ge Ne^{-O(W)}$ there except on a set of probability $o(1)$. The restriction on $B$ costs $e^{A/8}$ after taking the square root, yielding the stated exponent in (12).

Finally $|H_d|K^2\le(e^A+1)e^{2cA}=T^{o(1)}$. Reusing a column for two progressions leaves no index exclusive to the second entry, so the exposure argument needs another idea in that case. For the alternative sampling law an active $y$ divides $n+i$ precisely when it divides $X_i$ because all its primes are below $T$. Summing $m_y/(T|H_y|)$ over those labels gives the displayed probability, including singleton labels.

## Adversarial-positive pass

I checked the same inventory against the project proofs and examined which hypotheses and exponents each step uses. The original provisional labels understated the evidence. The following conclusions account for the revised ranges and final labels.

* **Lines 30–38 and 164–178.** The initial argument used an absolute first moment and gave $c<1/8$ with $\eta<1/4-2c$. Applying Hölder to the failure event after the divisor moment estimate gives the larger range stated in the final text. Lines 194 and 217 retain negative error exponents throughout this range. The explicit conditional independence in line 30 also fixes the joint law needed for (5) and (10).
* **Lines 60–74, 125–132 and 221–233.** Lemma 2 and Proposition 3 need no hypothesis on $f$. For Proposition 4 that hypothesis enters only in the conclusion for a random label. The final text keeps these separate.
* **Lines 87–115.** A possible refinement to (3) saves one factor of $A$ in the upper bound on $\beta$. With one piece per dyadic interval the values of $R$ double in increasing order. Thus summing $\log(2R)/R$ costs $O(Ae^{-A/2})$ and the remaining terms cost $O(Ae^{-A})$. The coarser displayed bound suffices for all stated exponents.

The [Jordan sampling theorem](../jordan-sampling.md) uses a different distribution on divisors. The [residue recovery theorem](../residue-recovery.md) uses lists for smaller squarefree moduli. Neither supplies the missing control on label reuse between different initial progressions. I found no project proof of the unrestricted linear lower bound.

The final review covers P1–P7 and both paper inputs E1 and E2. The [gap-scale audit](skeptic-gap-scale-2026-12-26.md) and [gap-dispersion audit](skeptic-gap-dispersion-2026-12-26.md) record those inputs. The four named statements and seven local matrix entries were promoted after the revised proof passed review. No outstanding corrections to labels remain. The target claims no Lean formalization or computational certification. L1, L2 and Q1 remain open.

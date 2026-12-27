# Math Skeptic audit of the exact divisor marginal construction

**Target** [Grouping labels while preserving exact divisor probabilities in Erdős Problem #461](../exact-marginals.md)

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 23 groups in the final text, all confirmed. No pending downgrades, upgrades, restatements, clarifications or strengthening candidates.

## Summary

**PROVEN (pen and paper).** The real-weight law in Theorem 1 has the prescribed support and all $M$ divisor probabilities, with score $o((\log\log M)/\log M)$. The nonnegativity proof needs two different estimates. A sieve and the separation of the bands control the subtractions uniformly when $\log(M/m)\le\sqrt{\log M}$. For larger arguments the proof keeps the signs, with the bands fixed, and uses a quantitative Möbius estimate.

**CONJECTURED.** The uniform linear bound for actual intervals remains open. Proposition 2 gives one direction from a score bound to a bound for the number of distinct labels. Theorem 1 concerns arbitrary real weights. Proposition 4 bounds the score from below for the displayed construction before minimization. The note leaves the $O(1/\log M)$ question for arbitrary feasible laws open.

## Claim ledger

Line numbers refer to the target. Each PROVEN entry is a pen-and-paper result with the indicated proof or declared analytic input. The two passes used the same inventory.

| ID | Lines | Claim | Stated label | Supported label | Verdict |
|---|---|---|---|---|---|
| T1 | 22–28, 276–291 | Exact tests, support, score, tails and projection when $M$ is prime | PROVEN | PROVEN | OK |
| P1a | 32–37 | Multiplicity bound and Proposition 2 | PROVEN | PROVEN | OK |
| P1b | 39–41, 329 | Interval tests, their residue classes and scope of the previous constructions | PROVEN | PROVEN | OK |
| P2a | 45–59 | Bounds, jumps and derivative of $B$ | PROVEN | PROVEN | OK |
| P2b | 61–69 | Starting probabilities, order of the score and diagonal choice for fixed $R$ | PROVEN | PROVEN | OK |
| P3a | 73–85 | Geometric model, small-prime part and exponential tails | PROVEN | PROVEN | OK |
| P3b | 87–98 | Weighted divisor estimate, conditioning and Lemma 3 with rate | PROVEN | PROVEN | OK |
| P4a | 100–136, 225–229 | Choice of bands, distinct members and admissible new labels | PROVEN | PROVEN | OK |
| P4b | 136–148 | Block weights and exact preservation by inversion | PROVEN | PROVEN | OK |
| P5a | 150–164 | Classification and cancellation at labels above $M/R$ | PROVEN | PROVEN | OK |
| P5b | 166 | Upper bound on member charges and total mass added | PROVEN | PROVEN | OK |
| P6a | 168–198 | Extension sum, range of $u$ and prime weights | PROVEN | PROVEN | OK |
| P6b | 200–202 | The $u=1$ bound | PROVEN | PROVEN | OK |
| P6c | 204–223 | Cutoff, pairing and complementary sieve for $u>1$ | PROVEN | PROVEN | OK |
| P6d | 225–229 | Absorption of the earlier double bands and choice of $D$ | PROVEN | PROVEN | OK |
| P6e | 231–246 | Signed estimate, uniformity in $m$ and pointwise nonnegativity | PROVEN | PROVEN | OK |
| P7a | 248–262 | Reciprocal weights and exceptional sets | PROVEN | PROVEN | OK |
| P7b | 264–274 | Lower bound on member charges and cost of condition 3 | PROVEN | PROVEN | OK |
| P8 | 276–291 | Integration, support reduction and nested limits | PROVEN | PROVEN | OK |
| P9 | 293–305, 329 | Lower bounds before minimization, including every fixed $\delta>0$ | PROVEN | PROVEN | OK |
| E1 | 112, 320, 333 | Prime number theorem used for fixed bins | PROVEN | PROVEN | OK |
| E2 | 244, 321, 335 | Quantitative Mertens estimate | PROVEN | PROVEN | OK |
| Q1 | 5–13, 325 | Uniform linear lower bound for the original problem | CONJECTURED | CONJECTURED | OK |

## Findings from the adversarial-negative pass

### F1. Interval and starting law

**Location** Lines 37–69. **Quote** “This starting law has score of order $a$.”

**Evidence and verdict** OK for P1a–P2b. In the [upper sieve](../rough-divisors.md#an-upper-sieve) the second moment over $U$ positions is $G+O(Q^4/U)$ with $G\gg\log Q$. The choice $Q=U^{1/8}$ is below $M$ and suffices for unbounded $U$. The multiplicity bound cancels the factor $1+\log(M/y)$ in the score. For $d<M$, divisibility of an interval member by $d$ is detected by its smooth component, so the count is a floor or ceiling.

The [power-sum estimate](../divisor-marginals.md#power-sum-estimates) and [bounds (3) for $B$](../floor-constraints.md#1-a-law-with-one-sided-divisor-errors) apply before the later change to $H$ in that proof. The bound on the logarithmic derivative follows from $C(x/j)^{-a}\le1$ for $j\le x$. The two contributions to a test add to $[C(m/M)^a+1-C(m/M)^a]/m$, including at $m=1$. The top half of the second component gives the lower bound. Integrating the decreasing logarithmic weight gives the upper bound. For fixed $R$, successive thresholds as in line 69 preserve the absolute pointwise constant from §6.

### F2. Divisors near a specified size

**Location** Lines 73–98. **Quote** “The conditional limiting prime exponent law for $R/u$ is the same as the original one.”

**Evidence and verdict** OK for P3a–P3b. The model concerns finitely many primes at fixed $P$. Counting multiples of $u$ and scaling the interval by $u$ gives the same limiting law for the quotient. No convergence of unbounded moments under the initial interval law is required. The [prime sums](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) give $(t-1)J+O_t(1)$ for the logarithm of the generating function. The slopes of the two exponential tail bounds at $t=1$ have opposite signs. In (4) fixing the factor $v$ leaves a prime interval of logarithmic length at most $(J+2)\eta\log P$. Higher powers have a bounded total. The low-factor error is $O(J\exp(-(1/2-(\log 2)/4)J))$ and the other tail costs $O(Je^{-cJ})$. The small-prime Markov error is $O(1/J)$. This proves the stated rate in the displayed order of limits.

### F3. Exact tests and the large labels

**Location** Lines 112–166. **Quote** “The total subtraction at a large label $d$ is precisely $u_d$, the sum of the weights (6) of all blocks having $d$ as a member.”

**Evidence and verdict** OK for P4a–P5b and E1. The prime number theorem for fixed $\gamma$ gives the bin bounds, and divergence of the reciprocal sum lets each band meet (5) after meeting (11). The extra primes are distinct and absent from $r$, giving $v\mid D_M$. Summing (7) over the test at $d$ leaves just $b=d$ when $d\mid v$. The $d=1$ test preserves total mass.

For the last nonsingle band $j$ the error from earlier bands, endpoint changes and $\log R$ together is bounded by $(\eta/10)\log P_j$ by (5). If $M/R<m\le M$, the last band cannot be empty. A double would place $\log(r/e)$ inside the forbidden interval about $\log P_j$. Every admissible multiple of $m$ up to $M$ therefore keeps the same single choices. The extension sum is exactly $\sum_{k\mid r/e}\mu(k)$, including when several values of $r/e$ occur in different blocks. Each partner sum over the two orders costs at most $2w(P_j)$, and the number of primes of $d$ available in each band is at most $H_j^+$. This gives $u_d\le w_d$. Counting the $2^h$ distinct members of each ordered block accounts for its weight once at the new label.

### F4. Counting small-label extensions

**Location** Lines 168–202. **Quote** “At a double band of $m$, the selected pair is determined by $m$ up to order, since this is the only bin with two prime factors in that band in $v$.”

**Evidence and verdict** OK for P6a–P6b. The prime factors of $r$ are disjoint from all selected primes, so $k=k_0Q_t/Q_z$ gives the indicated sign and $k_0\mid u$. The factors of $Q_z$ cancel against $1/e$ to give $1/m$. At a double band the only possible pair in $m$ is recognized by its bin, leaving $O_\gamma(\log P_i/H_i)$. At a single band even the upper bound $H_i^++1$ on choices is absorbed by the normalization and the harmonic partner sum. At an empty band the two reciprocal sums in each bin give at most $w(P_i)^2$ before normalization. These bounds cover repeated appearances of the same $m$ in different blocks.

For $u=1$ the pattern is neither all single nor last double by §5. At the last empty band $j$ the prime $p_j$ varies over an interval of ratio $R$ when the other choices are fixed, since $e=m/Q_z$ is then independent of that pair. Its reciprocal sum is $O_R(1)$ even if the lower endpoint is below one. This gives $1/H_j$ and all double bands are earlier. The product in (5) absorbs their logarithms.

### F5. The cutoff and the sieve

**Location** Lines 204–229. **Quote** “Since $b\mid r$, condition 3 shows that the cutoff in (8) is precisely $b>P_j$.”

**Evidence and verdict** OK for P6c–P6d. For $u>1$ the unrestricted sum over $k_0\mid u$ vanishes. It is unrestricted whenever $rQ_t\le M$. In the last-double case the bound on $\log(rQ_t/M)-\log P_j$ from (5) is less than $(\eta/2)\log P_j$. Even equality at the original cutoff would place a divisor of $r$ inside the forbidden closed interval. If $p\le P_j^\eta$ divides $u$, pairing $k_0$ and $pk_0$ among squarefree divisors is valid also for $p^2\mid u$. Their complementary divisors have ratio $p$, too small to straddle an excluded interval of ratio $P_j^{2\eta}$.

The nonvanishing cases thus have $u>P_j^{1+\eta}$ and $P^-(u)>P_j^\eta$. On the complementary side $b<P_j^{1-\eta}$, giving $k_0>P_j^{2\eta}$. In the interval $(V/R,V]$ each reciprocal costs at most $R/V$ and the sieve error obeys $Q_{\mathrm{sieve}}^4/V\le1$. The sum over $b$ costs $O_\eta(1)$ by the prime reciprocal sum, including $b=1$. This supplies $1/\log P_j$. If $z_j=2$ it cancels that logarithm in (10) before using $H_j$. Otherwise (11) absorbs all earlier double-band factors. The constants used to choose $D$ are independent of the band endpoints.

### F6. Uniform signed estimate

**Location** Lines 231–246. **Quote** “There is no need to impose a roughness condition on $u$ for the signed complementary sum.”

**Evidence and verdict** OK for P6e and E2. The signed complement is an identity for every $u>1$ in the last-double case. It can include terms that vanished in pairs in F5. There are finitely many choices of selected primes and $b<P_j$ after fixing the bands. For every fixed divisor test $s\mid e b k_0$ the resulting modulus is $s/\gcd(s,e b)$, a divisor of $s$ even as $e$ varies. Products of such indicators reduce to their least common multiple. All coefficients and moduli are thus uniformly bounded in $m$ and $M$ for these fixed bands. The interval restrictions keep $k_0\asymp x$. The bounded variation of the minimum follows by bounding its change on each subinterval by the sum of the changes of its constituents in absolute value.

For squarefree $g$, extracting $g$ from a multiple contributes $\mu(g)$ and restricts the remaining factor to be coprime to $g$. The convolution in line 244 cancels at every prime dividing $g$. In [Lee and Leong, Theorem 1.1, (10)](https://arxiv.org/html/2208.06141v5#S1.E10) the factor $\log z$ can be absorbed by decreasing the positive constant in the exponential. Put $Y=y/g$. In the convolution tail the bound on the inner sum is $Y/b$ and the sum over supported $b>\sqrt Y$ is $O_g(Y^{3/4})$ after weighting by this bound. On the other range the exponential estimate gives every required logarithmic power. Partial summation against $\lambda/k_0$, of size and variation $O(1/x)$, yields $O((\log x)^{-24})$. Since $\log x>\sqrt\ell$, the resulting $O(\ell^{-12})$ beats the lower bound $\tfrac12\ell^{-10}$ for $B(x)$. Together with F5 this gives the absolute subtraction bound $w_m/2$ and upper mass bound $3a/m$.

### F7. Coverage, score and support

**Location** Lines 248–291. **Quote** “A minimizer of least support has at most $M$ atoms.”

**Evidence and verdict** OK for P7a–P8 and T1. Normalized reciprocal weights on $(M/R,M]$ give the stated limiting law for any fixed set of primes by summing over multiples. The logarithmic endpoint losses are $O_R(\epsilon)$, the variance losses are bounded by $\sum_j1/(\epsilon^2H_j)$, and the bin collision losses by the convergent tail $\sum_P w(P)^2$. For the other labels the distance from each jump of $B$ exceeds the partner perturbation $h\gamma$. Both orders of a pair restore its normalization. Excluding the prime itself loses at most an $\epsilon$ fraction of its partner sum. For condition 3, summing first over the chosen primes costs at most $\prod_j H_j/H_j^+\le1$. The dyadic cover applies to $r$ at fixed choices of those primes. This preserves the order of limits in Lemma 3 and gives an error $O_{R,h}(\epsilon a)$ independent of the number of bins.

The integral of $1+\log(M/t)$ from $0$ to $M/R$ is $(M/R)(2+\log R)$. A linear dependence between positive columns of a minimizer preserves the tests in both directions locally. The first row is constant, so a nonzero dependence has both signs. Linearity and minimality force zero slope and allow continuation to the first vanishing weight. The minimum is over a fixed feasible set for each $M$, independent of the auxiliary parameters. Its upper bound therefore permits the successive limits in $\epsilon,h,R$. The tail estimate uses $\Psi_M\ge1/R$ there. Removing a prime $M$ preserves all tests below $M$ and cannot increase the nondecreasing score.

## Adversarial-positive pass

### F8. Bounds already furnished by the estimates

**Location** Lines 67, 98 and 295–305. **Quote** “The same argument gives the stronger lower bound $\gg_\delta(\log\log M)^{1-\delta}/\log M$ for every fixed $\delta>0$.”

**Evidence and verdict** OK for P2b, P3b and P9. The revised note records the two-sided estimate for the starting score and the $O(1/\log(1/\eta))$ divisor estimate. On $(M/2,M]$ the charges retained contribute at least half their mass and the reassigned charges at least $2^{-h}$ of theirs. Since $h\ge1$, the combined contribution is at least $2^{-h}$ times the original mass there. Writing $L_j=\log\log C_j$, (5) and the harmonic prime bound imply $L_j\ge\exp(L_{j-1})-O(1)$. With the stated initial threshold this gives growth by four and then by every fixed $A>1$ after $O_A(1)$ bands. In particular $A=2^{1/\delta}$ and $C_h\le M$ give the quoted result. The proof relies on the charges of the displayed blocks, which need not occur in another feasible law.

### Scope, underclaims and label drift

The [earlier marginal construction](../divisor-marginals.md) gives vanishing fixed-fraction tails. The [floor](../floor-constraints.md) and [window](../weighted-windows.md) results permit errors in some tests and use a different score. The [joint tests](../joint-tests.md) concern a prescribed set of shifts. None supplies the missing interval realization or a stronger result for the same exact tests and score. The result at line 39 about improving the reported bound is conditional on a score lower bound for actual intervals. Q1 stays CONJECTURED.

The review of the pending draft supported upgrading P1–P9. The final statement, proofs and completion matrix now agree. No unresolved hedge, missing scope restriction or unsupported strengthening remains. The elementary bound referred to in line 244 is spelled out in F6. Lines 322–324 track open Lean work. No result claims Lean verification, so no Lean dependency audit applies.

**Required before certification** None.

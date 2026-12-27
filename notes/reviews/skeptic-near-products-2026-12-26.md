# Math Skeptic audit of products near the interval length

**Target** [Products of primes near the interval length in Erdős Problem #461](../near-products.md), 172 lines, SHA-256 `c3b89d326ae83505d5fbd9b7a6da6bf08e9c7be967cebac5c9c3ed1faa733f36`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 16 groups, all confirmed in the reviewed version. The positive pass also gives a stronger alternative for the two types of labels.

## Summary

**PROVEN (pen and paper).** Theorem 1 gives $f(n,T)\gg T/(\log T)^{12}$ for all integers $n\ge0$ and $T\ge2$, with an absolute constant. The [problem notes](https://www.erdosproblems.com/461#additional-notes) report a stronger lower bound of order $T/\log T$. The proof uses only the elementary prime estimate from the [giant dichotomy](../giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges) and the calculations in the target. The uniform linear lower bound remains **CONJECTURED**.

## Claim ledger

Lines refer to the target. P means PROVEN by pen and paper and C means CONJECTURED.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13 | Status of the linear lower bound | C | C | OK |
| 2 | 13, 29, 172 | Scope of the reported bound and comparisons with earlier results | P | P | OK |
| 3 | 15–27 | Uniform quantitative bound and uniqueness of giants | P | P | OK |
| 4 | 33–51 | Uniform prime weights and bounded overlap | P | P | OK |
| 5 | 53–75 | Endpoint sums, slot counts and product sizes | P | P | OK |
| 6 | 78 | Unrestricted distinct terms, including intersecting ranges | P | P | OK |
| 7 | 80 | Removal of ordinary labels with all their multiplicities | P | P | OK |
| 8 | 84–98 | Third moments for all ranges and sixth moment at zero | P | P | OK |
| 9 | 100–104 | Counting repetitions within and across the two sets | P | P | OK |
| 10 | 104–116 | Mixed moment bound by Hölder and solution of the inequality | P | P | OK |
| 11 | 120–125 | Comparison with the cubic product | P | P | OK |
| 12 | 126–135 | Number of exceptional pairs and signed second moment | P | P | OK |
| 13 | 139–147 | Change of measure and simultaneous bounds at one position | P | P | OK |
| 14 | 149–156 | Positivity and telescoping of the logarithms | P | P | OK |
| 15 | 157 | Contradiction uniform in the start and extension to bounded lengths | P | P | OK |
| 16 | 159–172 | Completion matrix, dependence of the error on the sixth moment | P | P | OK |

## Adversarial pass

**Groups 1–4.** If a label occurs twice, it divides a positive difference below $T$. This proves $\mathbb P(G)\le F$ even when $T$ is prime. For [estimate (4) of the giant dichotomy](../giant-dichotomy.md#1-divisors-built-from-successive-prime-ranges), the binomial coefficient gives $\sum_{p\le z}\log p=O(z)$ by summing over dyadic intervals. Thus the floor errors and the powers of exponent at least two each cost $O(z)$ in the factorial identity. Division by $\lfloor z\rfloor$ gives the required absolute error in the prime sum. Taking $D$ larger than twice the absolute error bound gives positive mass uniformly in $j$. All logarithms in these ranges lie between $S-D$ and $2S$, hence are comparable to $L$ for large $T$. The earlier [divisor count](../giant-dichotomy.md#3-counting-hits-on-the-giant-positions) indeed uses constant factors. The [comparison with residue counts](../all-residues.md) concerns the specific score in its Theorem 1. It gives no counterexample to the interval claim.

**Groups 5–7.** Since $Nh=S$, the three endpoint sums are $3S,3S,3S+h$. Pairing two products uses four to six slots, giving the bounds (5) even with intersecting prime sets. For distinct choices the interval count has relative error at most $d/T\le e^4/L^2$. With reciprocal sampling, two slots agree with probability at most the largest atom in one of them, so the total lost mass is $O(Le^{-S+D})=o(L^{-2})$. For a fixed ordinary label $y$, the integer $y/d$ determines $d$. There are at most $e^{6D}L^2y/T$ possibilities and at most $k!$ orderings per product. Multiplication by the occurrence bound $2T/y$ cancels the dependence on $y$. Including the normalizations costs $O(L^{k+2})$ per distinct ordinary label, before division by $T$.

**Groups 8–10.** The moment argument needs $3x_i\le6S$ for every $i$ and $6x_0=6S$. For the upper bound on distinct terms only the upper product limit matters. Specifying one repeated pair leaves $r-1$ slots, so the union bound in (7) applies to any multiplicity. Hölder uses the unnormalized mass $\mathbb P(G)$, and $\mu_i^{-1}F^{1/r}\ll a^{1/6}/L$ for both $r$. The division step is used only for $M\ge1$. A cross pair in the mixed moment gives at most $\min(H_i,H_j)H_iH_j$ choices. This works also for identical sets. In (8) the three factors before integration are $(H_i^2H_j^2)^{1/2}$, $(H_i^3)^{1/3}$ and $1$. After normalization their estimate costs $O(M^{1/2}F^{1/6}/\mu_j)$, with the other index supplying the symmetric bound. This verifies (6) uniformly.

**Groups 11–12.** The lower bound in (9) comes from distinct terms, while Cauchy–Schwarz supplies the upper bound. The constant terms of the signed expansion sum to zero. A product with intersecting sets has $|2j-N|\le D+1$, leaving $O(1)$ possible indices for that product. If sets in two different products intersect, the second index has $O(1)$ choices given the first product. Counting ordered pairs and allowing duplicated summands still gives $O(N)$ exceptions. The total error is $O(N\eta+N^2/L^2)=O(1)$.

**Groups 13–16.** The tilted measure is defined because (4) bounds its normalizer away from zero. At positions where $Z_*=0$ neither ratio needs a definition. Omitting those positions only reduces the nonnegative integrals that bound the new expectations. The constants in these estimates are independent of $a$ and $n$. Choosing $a$ first gives a common position by Markov's inequality. Every $Y_j$ is then positive, and $Z'_j/Z_j=Y_{j+1}/Y_j$. The error in replacing each logarithm by its linear term sums to at most $2R$. The resulting bounded logarithm contradicts $Y_N/Y_0\ge Y_0/2\gg L$. The finitely many remaining lengths admit a uniform positive constant by $f(n,T)\ge1$.

## Positive pass and scope

**PROVEN (pen and paper), additional consequence.** Let $F_{\mathrm{ord}}$ be the number of distinct labels at most $T$ divided by $T$, and put $g=\mathbb P(G)$. There is an absolute $c>0$ such that for every sufficiently large $T$ and every start, at least one of
$$
 F_{\mathrm{ord}}\ge cL^{-8},\qquad g\ge cL^{-12}
$$
holds. Since giants occur once, $gT$ counts both their positions and their distinct labels.

To check this, assume $F_{\mathrm{ord}}\le aL^{-8}$ and $g\le aL^{-12}$ for a small absolute $a>0$. Retaining the number $k$ of slots in group 7 gives
$$
 \left\langle (UV)_{\mathrm{dist}}\right\rangle
 =1+O(L^{-2}+aL^{k-6}).
$$
For $k=4$ this gives (4) with its original error. For $k=5$ the error is $O(\eta)$ since $a\le a^{1/6}$. For $k=6$ only $Z_*^2$ occurs, and its distinct terms alone give a lower bound of $1/2$ after decreasing $a$ and increasing $T$.

In (7) and (8) replace $F$ by $g$, since that factor comes solely from the mass of $G$. The sixth moment upper bound in (7) uses the unrestricted distinct terms. The other upper bounds use only $k=4$ or the separate third moments. Thus (6) holds unchanged for all products. For $U$ in (3), the mixed lower bound $\langle UZ_*\rangle\ge1-O(\eta)$ and the two upper bounds from (6) still imply $\langle(U-Z_*)^2\rangle\ll\eta$. All pairs in $Q^2$ have four slots, so (10) also holds. The lower bound $1/2$ suffices for the new measure. The contradiction in §5 now applies verbatim with these estimates. This proves the alternative.

The reviewed version promotes the theorem and P2–P6. Reversing those label changes and restoring one final blank line recovers the audited draft's SHA-256 digest. No mathematical discrepancy remains. The alternative above separates the two counts while retaining the exponent $12$ in the unconditional bound.

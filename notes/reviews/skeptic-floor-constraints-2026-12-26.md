# Math Skeptic Audit of floor constraints and residue classes

**Target** [docs/461/floor-constraints.md](../floor-constraints.md), 443 lines, SHA-256 `5260f4763fc5a9a5559f6dc9c6e3fda5781b0bcf5b7fcea45ede8445a82234ce`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 20 groups, all confirmed. No label changes or mathematical repairs required.

## Summary

**PROVEN (pen and paper).** Theorem 1 achieves the two orders of magnitude, the one-sided count bounds, the exact rows and the individual capacities in one law, uniformly throughout the stated range of real \(R\). Theorem 2 and Corollary 5 give the spatial conclusions for integer arrays, including the signed aggregate estimate. The proof of (11) covers both sides of the occupancy threshold. The unrestricted assertion in Erdős 461 remains **CONJECTURED**.

## Claim ledger

All locations refer to the target. P denotes PROVEN by pen and paper. C denotes CONJECTURED.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 431, 439 | Unrestricted linear lower bound | C | C | OK |
| 2 | 22–44, 428, 437 | Joint law, uniformity and endpoint consequences | P | P | OK |
| 3 | 46–67, 429 | Spatial repair, pair estimate and distinct labels | P | P | OK |
| 4 | 69–75, 419 | Interval constraints, score and scope of the obstruction | P | P | OK |
| 5 | 79–105, 425 | Lemma 3 with its decomposition and separate support option | P | P | OK |
| 6 | 107–139, 420–422 | Quantitative Möbius input, power sums and (3)–(4) | P | P | OK |
| 7 | 141–146 | Integrated estimate (5) | P | P | OK |
| 8 | 148–199, 423 | Cutoff, taper and (8) | P | P | OK |
| 9 | 201–221 | Divisor bounds (9) and unique nearby integer | P | P | OK |
| 10 | 223–242 | Sign and lower estimates for Q | P | P | OK |
| 11 | 244–275, 424 | Several integers, far range and (7) | P | P | OK |
| 12 | 277–286 | Inversion, normalization and (1) | P | P | OK |
| 13 | 288–300 | Support of first measure, both score bounds and rank argument | P | P | OK |
| 14 | 302–335, 426 | Lemma 4 with cap and exact rows | P | P | OK |
| 15 | 337–363, 427 | Cap feasibility, sparsification costs and both lower bounds | P | P | OK |
| 16 | 365–375 | Marginal slack and sharp individual maximum | P | P | OK |
| 17 | 377–391 | Compatible lifts, higher powers and CRT | P | P | OK |
| 18 | 393–401 | Nonnegative expression and inequality (11) | P | P | OK |
| 19 | 403–407 | Signed sum and number of prime powers | P | P | OK |
| 20 | 409–413, 430 | Both transfers and the pairwise gcd criterion | P | P | OK |

## Negative pass

### Inputs and uniformity, claims 5–8

The first bound in [Lee and Leong, Theorem 1.1, (10)](https://arxiv.org/html/2208.06141v5#S1.E10) is \(33.56z\log z\exp(-\sqrt{\log z/5.56})\). Decreasing the exponential constant absorbs \(\log z\). At lines 121–130 the majorant for \(1\le\sigma\le2\) is a constant times \(z^{-1}\exp(-c\sqrt{\log z})\), integrable at infinity. The reciprocal zeta limit is zero, and partial summation of the tail loses at most a factor \(O(1+\sqrt v)\).

In [divisor-marginals.md](../divisor-marginals.md) lines 33–55 the chord bound telescopes. At \(m=1\) strict convexity on the compact parameter interval supplies the gap at the negative endpoint. The first integral of the remaining tail supplies the positive endpoint gap for bounded m. Unit jumps and derivative bounded by 2 give variation at most \(3Z_0\). The grouping at lines 81–92 there works at every real \(x\ge1\) for \(0<a\le1/2\), independently of the fixed parameter in Proposition 3. The two costs in line 139 of the target are \(O((\log x)^{-24})\) and \(O((\log x)^{-26})\), including both endpoints. Above the split these are \(O(\ell^{-12})\), below it \(a\log x\le10K/\sqrt\ell=o(1)\). This proves (3) with an absolute constant.

For (5) a single subsequence of the scalar \((1-C)/a\) works for each fixed v. A term at \(m=e^v\) contributes zero to the integral and its full weight to W. Thus \(I+hI'\ge c\) almost everywhere, giving the asserted estimate since \(0<h\le1\).

The upper bound on R gives \(X\le\ell e^{-12U^{13}}<1/(3\delta)\) eventually. On \([R,Y]\), \(a\log Y=o(1)\) uniformly. Monotonicity on the cutoff tail bounds the cost by a constant times \(K e^{-12U}=K^{-11}\) using (4). Integrating the derivative of \(b(e^z)\) gives the two signs in lines 188–189, with no boundary term. Only 1 and possibly 2 enter W up to \(v=1\). On \([1,D]\), \((a+\lambda)\sqrt D=o(1)\) gives the required integrable majorant for the difference from I. Above D, splitting at \(v/2\) gives the two savings \(K^{-6}\) and \(O((1+\sqrt D)e^{-c'\sqrt D})\). Multiplication by \(J(Y)=O(K)\) leaves an \(o(1)\) loss including the \(O(a)\) term.

### Suppression and nonnegativity, claims 9–11

For (9), at most \(O(K)\) prime factors exceed \(K^2\), and \(K^{2\theta}=e^{1/5}\). The small primes give a power \(e^{6/5}<4\) of \(1+2U\). The reciprocal totient bound costs a factor at most \(\zeta(2)\). The logarithmic weight costs \(O(U)\) because \(\theta-a-\lambda\ge\theta/2\) eventually.

Below \(1/(3\delta)\) the interval for \(mj\) has length below \(2/3\). Dividing by each divisor m of its unique candidate N restores precisely the distance test, subject to the original range of m. Adding the tail back costs at most \(O(K^{-11}U^4)\) and costs zero for \(x<X\). Below R all factors in the product in line 226 are positive and at most \(1-1/p\). If \(N>x\), all proper divisors are at most x, and \((1-a/2)(1+a\delta)\le1\) ensures the extension at \(x/N\) is nonnegative. The loss \(H(x)/N\) is covered even for \(\varphi(N)=1\). This exact sign matters because the baseline is zero.

On \([R,Y]\) each jump costs \(O(\log m)\) when \(m\ge2\). The main term dominates since \(U^{-4}\log R\ge U^7\). Above Y the first relative error is \(O((a+\lambda)U^9)=o(1)\). The other divisors cost \(O(KU^4 e^{-U^2/10})=o(1)\), including the replacement terms.

In lines 251–269, \(3\delta X Z=o(1)\) guarantees \(m\ge H_* Z\). Increasing prime order ensures all remaining primes exceed \(b=H_*/r\). At most \(2b+1\) candidate integers are divisible by r. When \(b>K^2\), \(b^w=K\) and the product is bounded by \(\exp(O(K)/K)\), cancelling the count through the factor \(1/b\) in line 263. For smaller b the saving \(Z^{-\theta}=e^{-U^{12}}\) dominates all displayed powers of K and U. For \(x\ge\ell^3\), both \(K\delta X\) and \(KX^2/x\) tend uniformly to zero. The last range has total variation \(O(KX)\), and partial summation starts at log argument at least \(\sqrt\ell/2\). Thus (7) and the stronger tail estimate at line 275 hold through \(x=T\).

### The two measures and the score, claims 5, 12–13

All powers in \(d<T\) are present in the independent model. Its normalized row contribution is \(Cx^{-a}\), and grouping products in the other measure leaves exactly \(a(H-G)\). Normalization follows at \(d=1\). For prime T the moved atom has no tested divisor except 1. All resulting labels divide the lcm. When G is positive, \(axG(x)<\delta x\) is strictly below the fractional part.

For each exceptional N the interval in k has length \(2\delta T/N\). Outside these exceptions and up to Y the transform is at most 2, zero below R. The three error terms in line 295 relative to \(a/R\) are at most \(K^6 e^{-25U^{13}}, K^2\ell^2/T, K^2 e^{-U^3}\). The geometric cost is at most \(\ell^{-2}\). For the lower bound the integers in \([T/(2R),T/R]\) number \(T/(2R)+O(1)\) uniformly. They lie below T, have \(T/k\le2R\le Y\), and have nonnegative restoration Q. Each contributes at least \(ca/T\). Reassigning the possible prime atom does not touch them. The separate linear minimization guarantees the upper score by compactness and the two-sided perturbation on positive entries. The lower bound is never transferred through that minimization.

### Sparse support and simultaneous constraints, claims 2, 14–16

The first minimization in Lemma 4 leaves at most N interior atoms and at most \(1/b\) saturated atoms. In the second, entropy is continuous at zero, and \(N(\log(2N)+2)<(2N)^4\) for \(N\ge2\), so both signs of every residual satisfy their tolerance. On the free entries the diagonal scaling changes the entropy Hessian to \(-I\). The selected constant row preserves normalization, and the remaining row projections have squared lengths at most \(p_i+\eta_i\) since the entries are indicators. Summing the second derivatives along an orthonormal basis gives the stated logarithmic cube. If all rows are exact, the first minimization already suffices.

The dyadic binomial bound, factorial expansion and partial summation in [gap-dispersion.md](../gap-dispersion.md) lines 57–62 yield the reciprocal sum \(\log2+o(1)\) on \((\sqrt T,T)\), with endpoint deletion costing at most \(1/T\). Unique factorization and the Bernoulli caps there give an atom bound \(e^{-c\ell^5}<R/T\). For the exact rows the count costs \(O(T/X+\delta TK+X)=O(T/R)\). The residual term in (10), divided by \(T/R\), costs \(O(\ell^{-5}R K^{24})=o(1)\). These estimates use the entire range of R. Only the geometric component changes, so the first measure's distinct atoms and their score survive, including at any overlap.

On a remaining row, \(aG\ge5/(\ell K^{11})\), larger than the permitted change \(1/(\ell K^{12})\). The resulting deficit is below \(\delta\), preserving the floor. Each geometric atom contributes at most \(\varepsilon R/T\). For \(t\le\sqrt\ell\) the normalized low-label mass is \(O(K^3/\sqrt\ell)\). For larger t the uniform error in line 275 stays negligible after multiplication by \(O(K)\), and \((a+at)e^{-at}\le a+1/e\). Rounding \(Te^{-1/a}\) down changes its log by \(o(1)\) because the argument diverges. This gives the matching lower limit. The relocation to 1 costs \(O((1+\ell)aK^2/T)\). Finally \(U^{13}=o(K)\) gives both endpoint estimates.

### Spatial assertions, claims 3, 17–20

At the first failure the old classes are disjoint. Each point of the old upper class, and each point of the upper hit set, belongs to the union of the two old error sets by nesting. The new class has size at most twice the old upper class. Every later mismatch belongs to this new class or the upper hit set. Charging at most once per prime gives the factor 3. A class with fewer than p positions admits an empty lift. Otherwise \(T>(p-1)p^b\) and \(T<p^{b+1}\), so \(p-1<T^{1/(b+1)}<p\). There is at most one such p per b, and each extra lift meets at most one position. CRT fixes all chosen residues, and only the counted exceptions can add distinct labels.

For (11), expanding the right side gives \(M-s+(s^2-\sum n_r^2)/M\), with every summand of the unexpanded form nonnegative since \(n_r\le M\). Ordered pairs give \(C_q\ge sb\), and a largest intersection gives \(e_q\le M-s+2b\). Below M the desired comparison reduces to \((2-3s/M)b\le2(M-s)\), immediate for nonpositive coefficient and otherwise a consequence of \(b\le s\) and \(3u^2-4u+2>0\). Above M, \(C_q/M\ge b\). For \(s\ge2M\), \(C_q\ge s(s-M)\). For \(M\le s\le2M\) concentrating the occupancies to the endpoints leaves squared sum at most \(M^2+(s-M)^2\). Both ranges give \(C_q/M\ge2(s-M)\). Adding this to twice the first estimate gives exactly the needed comparison, including equality cases.

Summing before taking a positive part preserves the signed deficit. Rounding costs at most one per power. The prime log sum from gap-dispersion.md line 57 gives \(O(T/\log T)\) large primes, and the remaining count is \(O(\sqrt T\log T)\). This also covers the exceptional lifts. Capping actual labels retains every tested event, giving \(V=0\) and absolute aggregate deficit bounded by the number of rows. Conversely the repair estimate transfers either claimed scale. For capped labels the highest common power of each prime is tested, proving both directions of the gcd criterion.

## Positive pass and scope

For claim 4, one residue class per label gives the score estimate directly by \((1+T/k)\min(1,k/T)\le2\), in agreement with [weighted-windows.md](../weighted-windows.md) lines 28–52. The individual maximum is strictly below 1 eventually, so for \(k\le T\) the probability is below \(1/k\le\lceil T/k\rceil/T\). Above T the bound is \(o(1/T)\). The support at the upper endpoint is \(o(T/(\log T)^{1-\epsilon})\) for each fixed positive \(\epsilon\).

The two-sided orders in Theorem 1 use the unchanged first measure. The optional rank argument in Lemma 3 deliberately guarantees less. The proof also gives a strict deficit on every unselected row by lines 365–369. The exact rows and this strictness identify precisely where the upper count is attained. Equation (11) supplies nonnegative row costs even when the signed total deficit is negative. Neither the real-weight construction nor the spatial implication supplies an array with small support and small aggregate errors. The [project statement](https://www.erdosproblems.com/461) and the cited project results give no upgrade for claim 1.

No unsupported hedge, finite-computation claim or Lean proof claim occurs. All dependencies used for these conclusions are pen-and-paper arguments. No corrections remain.

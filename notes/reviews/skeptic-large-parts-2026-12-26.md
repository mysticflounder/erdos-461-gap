# Math Skeptic Audit · Erdős #461 large prime factors and shorter intervals

- **Target** [docs/461/large-parts.md](../large-parts.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 10 confirmed, no label changes required. All PROVEN entries below are pen-and-paper results.

## Claim ledger

| ID | Target lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q | 5–13, 223 | Uniform lower bound in the original question | CONJECTURED | OK |
| A | 54, 109, 159, 179 | Scope of the cited distribution theorem, prime sums and selection input | PROVEN | OK |
| P1 | 58–65, 77–82, 86–115, 216 | Positive normalization, visits, terminal intervals and rounding | PROVEN | OK |
| P2 | 119–141, 217 | Walk probabilities, success bounds and exact multiplicities | PROVEN | OK |
| P3 | 26–37, 145–151, 218 | Total variation with product-dependent residues and bins | PROVEN | OK |
| P4a | 39–45, 155–177, 219 | Truncated gap bound and both convergence implications | PROVEN | OK |
| P4b | 47, 179, 219, 223 | Selection of intervals and a moving cutoff with distance tending to zero | PROVEN | OK |
| P4c | 47–52, 181–186, 219 | Support bound and cutoffs with distance tending to one | PROVEN | OK |
| P5a | 65–77, 190–198, 220 | Coupling on shorter intervals and error in the gap | PROVEN | OK |
| P5b | 67–71, 200–210, 220 | Average of the distinct counts on shorter intervals | PROVEN | OK |

## Negative pass

- **Q and A.** [Bharadwaj and Rodgers, Theorem 7](https://doi.org/10.4153/S0008439526101982) and [preprint v4, Theorem 7](https://arxiv.org/abs/2402.11884v4) give convergence in distribution of normalized logarithms for a $1$ well-distributed sequence. This citation supplies context only. In [the gap note, Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), the binomial estimate bounds both the floor error in the factorial expansion and the first-moment rounding error here. The higher powers cost a convergent series after normalization. In [the selection theorem](../rough-divisors.md#7-selection-of-shorter-intervals), $(2h+1)a'<1$ permits the required moment of the number of divisors. The reciprocal exponents for that moment and the second moment sum to less than one, so the exceptional positions contribute $o(T)$ for each fixed $\delta$. The diagonal selection then gives both limits used in line 179. None of these inputs settles Q.
- **P1.** Each step costs at least $\log 2$ and a nonterminal vertex admits $2$. In a band the weight on internal edges is the weight of all vertices minus the entry weight. Subtracting this from the outgoing total gives the exit bound even for paths skipping bands. The sum of reciprocal band scales is $2/A$. Each terminal path has one last edge. Comparing the weight ending in $J$ with $|J|/A$ times that ending in $[0,A]$ costs $O(1/R)$ per parent before weighting. A single endpoint contributes at most $1/R$. The shift from $R$ to $\log M$ is at most $\log 2$, covering $M=1$ and both extremes of (6).
- **P2.** A path product dividing $x_i\le T$ makes every prescribed step available. Multiplying the step probabilities gives $w(\pi)$ even if the same prime is used several times. The total probability assigned to powers of that prime accounts for its full remaining exponent. On success the quotient is at most $e^A$, so even a prime equal to $e^A$ respects the strict cut. The failure sum uses at most $2T/d$ eligible positions per vertex. For the reference array the decreasing integrand in line 139 bounds the entire gap sum, including the first multiple.
- **P3.** Extension to all multiples adds a positive measure. Its mass is bounded using $w(\pi)/T=\mu(\pi)e^{-R_\pi}$, including the case $d=T$ prime. For $h=h_{D_A(d)}$, each compatible residue determines one progression of step $dh/\gcd(d,h)$. The sum of the absolute bin errors per path is at most $HKw(\pi)/T$ and also at most $3\mu(\pi)$ since the two masses are at most $2\mu(\pi)$ and $\mu(\pi)$. Equation (9) handles the smaller bound. The independent reference bin leaves only the residue discrepancy.
- **P4a.** The square-root cutoff gives $pq\le T$ for every off-diagonal pair in the second moment. The diagonal uses $\log p\le A$. Truncation loses $O(A/K)$ and dropping $X>T$ loses $O(A\sqrt\rho)$. Integrating level probabilities costs at most $KA\Delta_A$ with the stated convention for distance. Taking $K$ to infinity covers $\Delta_A=0$. Control of negative gaps uses $\rho\to0$ in the reverse implication.
- **P4b.** Passing to strictly increasing lengths preserves the two selected limits. For each fixed $c>0$ the probability of $X\ge cT$ is at most $(1+1/c)f/T$, giving divergence of $g$ in probability. On the $k$th block $A\ge k$ and $\mathbb P(|g|>A/k)<1/k$. This proves the asserted choice on the selected sequence.
- **P4c.** At most $f(n,T)$ values belong to the support. Each reference hit above the threshold uses a multiple of one such value. Below it, either $U<Te^{-u/2}$ or $S_0>e^{u/2}$. All coefficients of the divisor expansion are nonnegative, so the reciprocal bound for each divisor applies without independence. Since $\sigma\le1/2$ and $\sigma\log p\le1/2$, the logarithm of the product is $O(A^{-1}\sum_{p\le e^A}(\log p)/p)=O(1)$. The two tail probabilities sum to $O(e^{-u/(4A)})$. This argument applies to every sequence in the stated range.
- **P5a.** The initial $M$ quotient positions omit at most one multiple. Equality $x_i/d=M$ forces $dM\mid n+i$ and $dM>T/2$, hence at most two exclusions per path in addition to the possible omitted multiple. This also covers $M=1$. On the retained set $x_i/d=s_T(v)<M$ ensures the strict local cutoff. Division by $\max(1,Z)$ leaves both marginals dominated by their targets. Their deficits have equal mass and admit the stated coupling. The gap error uses $T/(dM)<1+1/M$.
- **P5b.** Before the exclusions every occurrence of a fixed label $x\le T$ has exactly the same set of successful paths. The union of the paths retained by any occurrence therefore has weight at most one. It contains every path retained by a chosen representative, so the total shortfall over labels is bounded by the missing mass over positions times $T$, plus at most $\rho T$ for larger labels. Within each path a deleted position can cost at most one short label. The change of weights in line 204 costs at most $|Z-1|+\sum_{\mathcal F}\mu(\pi)d/T=O(1/A)$.

## Positive pass

The marked comparison permits both observations to depend on the product. The terminal estimate covers every subinterval with either endpoint convention. The small-cutoff conclusion in (2a) applies before any selection. The converse uses the square-root restriction at the pair count. No Lean result enters the proof. Line 221 records an open formalization.

**Optional refinement (PROVEN, pen and paper).** In [lines 47–52](../large-parts.md#preamble), the bound “$\Delta_A\ge 1-e^u f(n,T)/T-Ce^{-u/(4A)}$” also holds with $2A$ in place of $4A$. Keep $\sigma=1/(2A)$ and multiply the expansion in line 186 by $(T/U)^\sigma$. For every positive integer $d$,
$$
 \mathbb E\big[(T/U)^\sigma\mathbf1_{d\mid U}\big]
 =\frac{(T/d)^\sigma}{T}\sum_{j\le T/d}j^{-\sigma}
 \le\frac{1}{(1-\sigma)d}\le\frac2d
$$
by integrating from zero to $T/d$. The same product then bounds $\mathbb E[(T/D_A(U))^\sigma]$ up to a factor of two. Markov's inequality gives the refined tail directly. Taking $u=2A\log(T/f)/(2A+1)$ yields $1-\Delta_A\ll (f/T)^{1/(2A+1)}$.

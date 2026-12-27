# Math Skeptic audit of the logarithmic atom for Erdős #461

**Target** [A necessary logarithmic atom for Erdős Problem #461](../logarithmic-atom.md), 448 lines

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 16 groups, all 16 confirmed. No upgrades, downgrades, restatements or clarifications are required. One separate strengthening candidate is recorded below.

## Summary

Theorems 1–4 are **PROVEN (pen and paper)** at their stated scope. The implication from a vanishing distinct fraction to (1) holds for arbitrary starting points. The theorem about the primes left over after selection takes the window limit at each fixed scale before decreasing the scale. The uniform distinct-value bound in the original question remains **CONJECTURED**.

## Claim ledger

Line ranges refer to the [target](../logarithmic-atom.md). P denotes PROVEN by pen and paper, C denotes CONJECTURED. Each row includes the intermediate deductions in the indicated lines. The last two columns compare the stated and supported labels.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 30–32 | Reported background and fixed-threshold estimate | P | P | OK |
| 2 | 34–41 | Spacing, two threshold inequalities and consequences for a counterexample | P | P | OK |
| 3 | 59–80, 93–113 | Summability, characteristic factors, deleted factors and centered matrix bound | P | P | OK |
| 4 | 82–91, 115–136 | Absolute continuity, operator convergence and common subsequence | P | P | OK |
| 5 | 140–168 | Finite-dimensional reduction and almost everywhere sampled constraints | P | P | OK |
| 6 | 153–157, 170–195 | Increment equation, linearity on both signs and finite prefix | P | P | OK |
| 7 | 199–221 | Full rank of the finite ternary rows | P | P | OK |
| 8 | 225–256 | Cutoff, positive event, interval coverage and measure comparison | P | P | OK |
| 9 | 45–55, 258–275 | Uniform mass, dilation and finite boxes of Theorem 2 | P | P | OK |
| 10 | 279–287 | Prime reciprocal sums and passage to product measures | P | P | OK |
| 11 | 289–303 | Upper moments, duplicate primes, convex hull and added marks | P | P | OK |
| 12 | 20–28, 305–320 | Retention at fixed scale, cutoff bound and atom of Theorem 1 | P | P | OK |
| 13 | 324–334, 345–363 | Limiting law, exact finite restrictions and total mass | P | P | OK |
| 14 | 336–344, 365–385 | Conditional gap and iterated convergence of Theorem 3 | P | P | OK |
| 15 | 389–419 | Lower and upper exponents in Theorem 4 | P | P | OK |
| 16 | 30, 421–448 | Uniform distinct-value conjecture and scope of the conclusions | C | C | OK |

## Findings from the negative pass

### 1–2. Quantifiers and threshold

The quotation at lines 5–9 agrees with the [source statement](https://www.erdosproblems.com/461) including the strict cutoff. The Erdős–Graham attribution is the report in the source notes. [Foundation-0, §3, Theorem 1](https://github.com/Foundation-0/math0/blob/4a0c1ec70d673565fa245065851b2f3c6f371dac/studies/erdos-open-progress-2/erdos_461/PROOFS.md) has the cited fixed-$\epsilon$ and fixed-$\theta$ ranges. Its proof counts $k$ and $k+1$ distinct prime divisors in a short exponent interval. The inequality $(1-\epsilon/2)(1+1/k)<1$ holds for $k\ge2/\epsilon$, so both counts have vanishing aggregate rounding error. This comparison contributes no premise to Theorem 1.

At line 39, “Thus $f(n,T)/T\to0$ forces $s_T(n+I)/T\to0$ in probability, which implies (1).” A label at least $cT$ occurs at most $1+(T-1)/(cT)$ times by divisibility, proving the first direction. At most $cT$ values can be smaller than $cT$, proving the reverse implication after $c\downarrow0$.

### 3–4. Fourier limit

At line 113, “Coordinatewise convergence from $L_m\to L$ thus gives convergence $B_m(t)\to B_\infty(t)$ also in mean square over those locations.” The bound for marked coordinates is deterministic after fixing the counts. The sum of squared single-coordinate bounds is $O_N(1+\log(2+|t|))$, so the off-diagonal pair bound is its square. Product decay survives the deletion of two factors because $1/3<e^{-1}$ and the count loss is bounded. The expected squared tail beyond $e^m$ is at most a constant times
$$
e^{(1-\delta)m}\int_{e^m}^\infty (1+\log t)^2 t^{-2}\,dt
=O((1+m)^2e^{-\delta m}).
$$
The Gaussian identity applies to each finite signed measure and to differences. Nonnegative squared norms permit summation over entries. The scalar diagonal is separated before the matrix norm estimate, avoiding an infinite squared norm for a nonzero multiple of the identity. The residual linear and quadratic multipliers tend to zero and $1/3$, respectively. At line 136 the cap is applied before averaging over counts, so no integrability of the count-dependent constant is assumed. The diagonal choice handles every rational width and interval on the same subsequence.

### 5–6. Kernel and the measurable increment equation

At line 163, “On $V$, a basis and its pairwise sums suffice by polarization to make (4) agree with conditional moments for all $w\in V$ outside one null set in $y$.” Fixing $X,U_1$ first makes $V$ deterministic at this step. The remaining samples supply independent blocks for each pattern. Division by one plus the operator norm preserves the kernel and bounds all entries. The almost everywhere identity on a basis of the expected kernel extends simultaneously to that kernel by nonnegativity. This justifies selecting a vector after seeing all targets.

The change of variables in lines 176–182 has unit Jacobian. The two increments use independently varying points in an overlap of positive measure. Equality almost everywhere on its square forces a constant there. The two-pair application requires only the overlap at $r+s$, with no requirement that the successive intermediate points belong to $F$. Local boundedness on a set of positive measure gives essential boundedness near zero via its differences. Convolution on a smaller interval supplies a continuous additive representative. Sufficiently many restricted independent differences have positive density on the entire bounded range needed to connect both signs. Oddness eliminates the common constant. Variance then recovers $w=\lambda X$. A descending sequence of subspaces in finite dimension can drop in dimension only finitely many times.

### 7. Finite rank

At line 221, “Consequently $A_m(v,w,\lambda ah)=0$.” The dot product calculation uses precisely $L_m-s\cdot U=ahz$. The vector $w$ has no coordinates in the artificial diagonal extension. The new scalar coordinate lies perpendicular to $(Z_m,0)$, as does the remaining pair $(v,w)$. Norm convergence and the squared projection bound at lines 210–214 preserve the positive gap on the moving perpendicular space. Hence $\lambda ah=0$ at each sufficiently large finite truncation. Merely taking a limit of $\lambda ah$ would lose this conclusion.

### 8–9. Restricted measure and dilation

At line 256, “We use this restricted measure without renormalizing.” This is essential. The target law multiplied by the initial event indicator is bounded by $\delta_0^{-K}$ on the indicated cube before the unseen tail is integrated out. Sorting within each Poisson shell cancels its factorial, leaving density $h$ on the truncated sorted list. At most $(R_0+K)^K$ assignments of the ordered targets occur, and multiplying by $B_0^K$ suffices for the change from Lebesgue measure. The extra targets already force the ratio of the largest raw mark to the total below $\theta$, even before any shell samples are included.

The interval of dilations has logarithmic length at least $H/2$. Its lower endpoint exceeds $1/(2B)$ and its upper endpoint is below $1/A$. With $H=h/(4B)$ these give the strict lower mark bound, rank tolerance and coverage tolerance in Theorem 2. Integrating the dilation count cancels $h$ in (12). Strict inequalities and compactness of the covered target interval permit a dyadic selection at half the mass bound. The constants in (14) are independent of the index $j$.

### 10–12. Arithmetic moment transfer

Equation (15) follows from the log factorial expansion with prime powers bounded by the convergent series in line 285. In (16), counting a single congruence class is uniform in the start. Grouping repeated prime selections even when intervals overlap leaves a squarefree product with exponent at most $m\cdot d<1$. Each product allows boundedly many assignments in the fixed dimension. Thus the total rounding error tends to zero and the reciprocal sums are bounded. The finite convex combination gives a genuine moment of order greater than one.

At line 309, “On $\{S_T\le1\}$ there is at most one list.” The union of two different counted prime sets has weight greater than $1-H+2H$. A repeated count of one set is excluded by the ordering and disjoint boxes. The moment bound therefore allows removal of all exceptional positions under (1), leaving the exact limit in (18). Each interval $[1-H_j,1]$ is closed and has the same lower bound in the weak limit. Decreasing intersection gives an atom, with no exchange of the scale and window limits.

### 13–14. Remaining marks

The recursion in line 355 is initially an equation for the ordered factorial measures. The candidate measure contributes the factors $1-\sigma(z)$ and $\sum_i z_i$. Their sum is one. Iterating the omitted-first-mark term makes the difference between two solutions vanish on $[b,1]^k$ because the residual product has expectation $2^{-m}$. Decreasing order then counts each subset exactly once. Inclusion-exclusion in lines 357–363 uses $1/l!$ only for the additional ordered marks. Conditioning on the first uniform variable gives the defining integral for $\rho$.

For the transfer, $3\eta R\ge 3\eta H/2>\eta H$ gives a strict margin even on the closure of the inner region. The extension rows in Lemma 6.3 remain independent modulo the old coordinates when extra marks coincide. A finite cover controls the absolute count by an integrable power, allowing removal of (1)'s exceptional positions. The factor $\mu(D_j)$ cancels on division by the retention probability. In the outer region the bound $2/D$ is valid through $D=T$, and the limiting thickness tends to zero for fixed $b,k$. Finite subset inversion proves (20). The one-mark integral of $z$ up to $1-3\eta$ is $1-3\eta-b$. Prime multiplicities in $S_T$ can only increase the tested mass bound at line 377, giving (19) with the stated direction.

### 15–16. Rate and unresolved scale

At line 406, “Since $\theta K\to1/(1-\gamma)$, the lower limit of $\theta\log D(\theta)/\log(1/\theta)$ is at least $-1/(1-\gamma)$ for every $\gamma$.” The initial event and all of its constants are chosen before $\theta$ at fixed $\gamma$. The cost in (12) is $K\log K+O_\gamma(K)$ on the log scale. No rate in $\gamma$ is required. The independent upper bound uses $n=0$, which satisfies (1). The nonnegative divisor coefficients telescope, the sum of quadratic Euler-factor remainders is uniformly bounded for $v\le1/4$, and the convexity estimate uses (15). The limits in $T$, then $\alpha$, then $\theta$ give the asserted leading exponent.

## Positive pass and scope

The [quadratic criteria](../quadratic-criteria.md) impose additional conditions on the start. The [divisor-marginal construction](../divisor-marginals.md) concerns a relaxation of interval data. The earlier reductions and small cases (a working note of the development repository, not included here) give no unrestricted linear bound. None supplies a proof of row 15 of the completion matrix. The theorem statements retain the common rational subsequence, the prescribed cutoff, the uniformity in $\epsilon$, the exact retention limit, the relative gap and the full finite restrictions of the limiting law.

**Strengthen candidate, separate from the stated results.** At line 320, “Every retained position has $1-H_j<S_{T,\theta}\le S_T\le1$ because the counted primes are below $T^\theta$.” The choice of $S_T$ in the retention event allows the conclusion about all remaining primes below $T$ in §7. For the cutoff atom alone, a variant could use the exceptional event $S_{T,\theta}>1$. This would require defining the retention event with that cutoff throughout the uniqueness and removal arguments. Such a variant would give no control of the primes between the cutoffs by that argument.

The key scope check is line 445, “It takes $T\to\infty$ at each fixed $j$.” The proof supplies no estimates when $H_j\log T$ stays bounded. The numerical example at line 41 demonstrates the loss of scale without asserting that such a window exists. No upgrade to the uniform distinct-value conjecture is supported.

## Final checks

No proof-context hedge, finite-to-universal inference or unsupported label change was found. No Lean lemma, custom axiom or solver result is invoked. No base revision was supplied for a label-drift comparison. Nothing further is required for certification of the stated results.

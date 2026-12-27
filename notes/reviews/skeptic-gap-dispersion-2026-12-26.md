# Math Skeptic audit of gap dispersion for Erdős Problem #461

**Target** [Dispersion of the logarithmic gap](../gap-dispersion.md), 26 December 2026.

**Verdict** CERTIFIED. All ten obligations in the completion matrix have the stated labels. Theorem 1 and its application are **PROVEN** by pen and paper. The uniform linear lower bound in Problem #461 remains **CONJECTURED**.

The theorem gives a fixed positive probability outside any one band of fixed endpoint ratio once both the scale and the window length are sufficiently large. It allows the logarithmic gap to diverge in probability across a spread of scales. The exponential estimate in Lemma 5 concerns the exceptional incidence density. The final probability bound is qualitative.

## Claim ledger

Line references follow the 283-line version of the target. All nine confirmed proofs are pen-and-paper arguments. The last row records the remaining conjecture.

| Claim | Lines | Stated and supported label | Evidence |
|---|---|---|---|
| O1. Interval tests and gap divergence | 26–34 | PROVEN | Divisibility by each tested integer survives taking the smooth part. Occurrences of a label are separated by at least its value. Counting distinct labels below a fixed fraction of the window proves the converse implication. |
| O2. Prime sums and uniform sieve | 48–84 | PROVEN | The prime-power remainder in the log factorial is bounded by a convergent sum times the argument. The block expansion has unique squarefree terms, with a summable relative error in the independent model. |
| O3. Reduction to subpower scales | 86–90 | PROVEN | Every product through order $k+1$ has exponent below one. The positive limiting factorial moment at order $k$ and bounded next moment force a positive probability of exceeding the proposed label cap. |
| O4. Point process and sum density | 94–118 | PROVEN | Factorial moments determine the limiting count vectors. Truncation handles powers at or above $T$ using only tests below $T$. The auxiliary uniform integer identifies the density of the limiting sum. |
| O5. Joint limit and incidence counts | 122–160 | PROVEN | The scaled prime marks admit a common subsequence with the clipped gap. Separating small primes from the rough divisor bounds the number of assignments to each tested product. Good outcomes supply at most one qualifying rough divisor. |
| O6. Exceptional incidence density | 164–196 | PROVEN | The extended tuple counts supply the first and second moments with the stated normalization. The recursion is uniform in the tuple length. The variable intervals give the exponential estimate. |
| O7. Conditional law and insertion | 200–218 | PROVEN | Rational thresholds give a measurable distribution kernel. The factorial in the Poisson probabilities cancels the ordered selection count. The probability of no residual mark above $V$ is $V/z$. |
| O8. Selection given the union | 222–251 | PROVEN | Two independent selections given the union have a shared Poisson part with vanishing mean. A finite net of shifts supplies uniform convergence in mean for the conditional expectations. |
| O9. Uniform dispersion | 13–24, 253–259 | PROVEN | The insertion upper bound and the selection lower bound are incompatible after choosing the parameters in the stated order. The contradiction excludes failure of the uniform constants. |
| O10. Uniform linear lower bound | 34, 276–283 | CONJECTURED | The proof leaves open divergence of the gap with a broad distribution. The fractional construction shows why a dispersion estimate alone permits this behavior. |

## Adversarial checks

**Sieve and truncation.** In Lemma 2 each expanded product has at most $Y^{2K+6}$ distinct moduli. At fixed $K$ the total counting error divided by $P(Y)$ tends to zero even after summing over the blocks, since $Y=T^{o(1)}$ and $X\ge\sqrt T$. The independent relative remainder then tends to zero with $K$. In Lemma 3 the largest $p$-power $q<T$ satisfies $q\ge T/p$. An occurrence of a power at least $T$ entails $q\mid L$, with probability at most $(p+A)/T$. The union cost tends to zero. This argument allows arbitrarily large values on the excluded event. The only quotient sieve in the density calculation concerns the auxiliary uniform integer.

**Exceptional outcomes.** In Lemma 4 the cutoff $u-s\ge a>0$ bounds the number of possible products by $T\exp(-ay)$. Each has at most $k!$ orderings. On good outcomes an omitted rough factor would force $L>dY>T$. The compact-mark count moments allow removal of clipped exceptional outcomes from the expression with this single candidate divisor. The full incidence count on exceptional outcomes remains in the total measure. Subtraction therefore preserves positivity and domination by the reference measure.

**Uniformity in the tuple length.** In Lemma 5 one additional mark leaves residual below $0.96\beta$, and two leave residual above $0.10v$. The ordered extensions count $N$ and $N(N-1)$ exactly. Possible collisions and moving endpoints are null for the reference measure and for the dominated exceptional measure. For a test weight of reference mass $M$, weighted Cauchy–Schwarz gives

$$
(\kappa\lambda M)^2\le
\left(\int wD_S(v)\,d\nu_k\right)(\lambda+\lambda^2)M.
$$

The same argument works for each variable interval at lines 192–196. Its one-mark residual factor is bounded by $1-\eta/4-\eta^2/8$, and the two-mark residual exceeds $\eta v/8$. The negative logarithm of the bound after $j$ steps is at most $\sum_{\ell<j}2^{j-1-\ell}\log(16(\ell+2)^2)$. The covered width grows at least as a fixed positive constant times $2^j$. At the first step reaching $V$ these estimates give the claimed exponent.

**Conditioning and limits.** In Lemma 6, the inserted tuple shifts the total by $s$, which cancels the translation in the test. The exceptional sets of tuples may depend on their length. Each positive length has a density under the random insertion law, and the empty tuple is handled directly. In Lemma 7 the draw of $H$ uses the union and fresh randomness. Given the combined configuration the original labels still have independent assignments. The mean supremum estimate for the shifted tests therefore applies to the realized shift. Restoring the small marks costs at most $2K_g\epsilon$. Each translated test uses only the interval where the total has density $c/V$.

The proof chooses $\epsilon$, then $m$, then $z$, and finally extracts the joint subsequence for that fixed $z$. The choice of $m$ works for every permitted conditional law. The three errors together are less than $3\kappa cJ/(4V)$, which leaves a strictly positive gap between (10) and (11).

## Findings and positive pass

**Resolved clarification at line 44.** The revised overview says “Its conditional expectation approaches its unconditional expectation in mean, uniformly over shifts of the test by a gap in the band.” This describes the estimate at lines 239–245. Conditioning separately on each possible value of the gap would require additional evidence. The proof uses the uniform estimate for translates.

**Scope of the comparisons at lines 38 and 283.** The [corpus note](https://www.erdosproblems.com/461#additional-notes) reports the bound attributed to Erdős and Graham. The [logarithmic atom theorem](../logarithmic-atom.md) and the [fractional construction](../divisor-marginals.md) have the scopes described. The latter tests every $d<T$ and gives exact real-weight marginals. These comparisons supply context. The proof of Theorem 1 is self-contained.

**Additional corollary (PROVEN, pen and paper).** Theorem 1 at lines 13–24 starts with “Fix real numbers $C\ge 1$ and $A\ge 0$.” For each fixed $C\ge1$ and $0<\tau<1$, its conclusion also holds with constants depending only on $C,\tau$ if the divisor error allowed at the tested scale $y$ is $\exp(\tau y)/T$ for every $d<T$.

Indeed, when $y>\log T$ the band is empty. Otherwise put $M=\lceil T\exp(-\tau y)\rceil$. We have $T^{1-\tau}\le M\le T$ and $\exp(\tau y)/T\le 2/M$. The tests cover all $d<M$. On the original band,

$$
(1-\tau)y\le\log(M/L)\le Cy.
$$

Apply Theorem 1 with window parameter $M$, error constant $2$, scale $(1-\tau)y$ and ratio $C/(1-\tau)$. Both required thresholds are reached uniformly for large $T,y$. The endpoint $\tau=1$ fails. Taking $y=\log T$ and $L=1$ identically gives allowable error one and band probability one.

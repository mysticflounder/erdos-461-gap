# Math Skeptic Audit of the fractional divisor-marginal obstruction

- **Target** [docs/461/divisor-marginals.md](../divisor-marginals.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED for the pen-and-paper scope of the target
- **Claims audited** 13 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates

## Summary

Theorem 1 constructs real-weight laws with at most $N$ positive integer support points, exact tested marginals, vanishing relative tails and a diverging entropy deficit. Corollary 4 proves the conditional identities for both laws and the simultaneous conditional tail bounds for the law before support reduction. The interval comparison identifies which numerical constraints these laws satisfy. The proof of the linear lower bound for actual intervals remains open.

## Claim ledger

Line numbers refer to the target. For the proof rows, **PROVEN** denotes a pen-and-paper result, including the published analytic input in C4 and the attributed forum proof in C13.

| ID | Lines | Claim | Stated label | Supported label | Verdict |
|---|---|---|---|---|---|
| C1 | 19–23, 129–139 | Marginals, support, vanishing tail and entropy deficit for a common law | PROVEN | PROVEN | OK |
| C2 | 27–29, 178 | Interval marginal bounds, criterion using a positive tail, and scope of the obstruction | PROVEN | PROVEN | OK |
| C3 | 33–55 | Trapezoid remainder, uniform gap and total variation | PROVEN | PROVEN | OK |
| C4 | 100, 168, 184 | Prime number theorem input for Möbius sums | PROVEN | PROVEN | OK |
| C5 | 68–92 | Möbius identities and upper bound for the masses | PROVEN | PROVEN | OK |
| C6 | 94–102 | Uniform cancellation and positivity | PROVEN | PROVEN | OK |
| C7 | 106–116 | Finite probability law and divisibility under projection | PROVEN | PROVEN | OK |
| C8 | 118–125 | Parameter diagonal and unconditional tail for the finite law | PROVEN | PROVEN | OK |
| C9 | 129–131 | Support reduction preserves the divisibility tests and controls the objective | PROVEN | PROVEN | OK |
| C10 | 133–139 | Unconditional tail and entropy bounds for the sparse law | PROVEN | PROVEN | OK |
| C11 | 143–160 | Conditional tests in both laws and conditional tails before support reduction | PROVEN | PROVEN | OK |
| C12 | 5–13, 174 | Linear lower bound for actual intervals | CONJECTURED | CONJECTURED | OK |
| C13 | 180–184 | Prior entropy obstruction for actual intervals | PROVEN | PROVEN | OK |

## Adversarial-negative pass

### F1. Interval criterion and relaxation scope

- **Location** [target, lines 27–29 and 178](../divisor-marginals.md#relation-to-interval-data)
- **Quote** “Theorem 1 also respects the bound of $N$ distinct labels.”
- **Evidence** Divisibility of the label by a tested integer agrees with divisibility of the corresponding interval member. Counting multiples gives the floor and ceiling. For $v\ge\varepsilon N$, the number of rows with label $v$ is at most $\lceil N/v\rceil$ because each such row lies in the single class of multiples of $v$. Conversely, fewer than $cN/2$ distinct positive integers lie below $cN/2$, so a support of size at least $cN$ requires at least $cN/2$ rows at or above the threshold. The model exhibits real-weight laws within the stated marginal bounds. For any tested $d$ with $d\nmid N$, the marginal $1/d$ lies strictly between the two normalized endpoint counts.
- **Verdict** OK. The claims address the assumptions of the relaxation and the conditional implication for actual intervals.

### F2. Uniform power-sum estimates

- **Location** [target, lines 33–55](../divisor-marginals.md#power-sum-estimates)
- **Quote** “On each fixed $[1,B]$, $B\ge1$, the bound improves to $1-\delta_B$ for some $\delta_B>0$ independent of $a$”
- **Evidence** The trapezoid errors telescope to the upper bound $R_m\le m^{-s}/2$. For each fixed $m$, the first integral supplies a lower bound with positive minimum as a function of $s\in[1/2,1]$. The strict trapezoid slack on $[1,2]$ also has a positive minimum on that compact parameter interval. This supplies the negative-side strict gap for $1\le y<2$. The positive-side gap for bounded $y$ uses the uniform lower bound on $R_{m+1}$. The derivative between jumps has absolute value at most $2$, and each jump has magnitude $1$.
- **Verdict** OK. The extrema used for uniformity are extrema of individual integrals or of the individual trapezoid slack.

### F3. Inversion and Möbius cancellation

- **Location** [target, lines 68–102 and 180](../divisor-marginals.md#nonnegative-masses)
- **Quote** “First taking $x\to\infty$ with $B$ fixed and then taking $B\to\infty$ proves $\sup_{0<a\le1/2}|E_a(x)|\to0$.”
- **Evidence** In the divisor test, $r=(k/d)m$ groups each pair exactly once and the Möbius sum leaves only $r=1$. In the power-sum expansion, the coefficient at $r=mj$ is $r^{-s}\sum_{m\mid r}\mu(m)$, again leaving $r=1$. The terms $m\le x/B$ each have absolute value at most $1/x$. Summation by parts for the remaining terms has two boundary terms and the variation term, each bounded uniformly in $a$ times $\max_{v\le x}|M(v)|/x$. Apostol, Theorem 4.14, gives $M(v)/v\to0$ from the prime number theorem proved in §13.7. For positivity the argument chooses $X_0(K)$ at fixed $K$ before taking $N$ large. On the bounded range the strict gap for $u_a$ dominates the deviation of $x^{-a}$ from $1$. [Apostol, *Introduction to Analytic Number Theory*](https://doi.org/10.1007/978-1-4757-5579-4)
- **Verdict** OK. The large-$x$ cancellation is uniform over every $0<a\le1/2$ and the eventual positivity is stated at fixed $K$.

### F4. Probability law, diagonal and sparse minimizer

- **Location** [target, lines 106–139](../divisor-marginals.md#the-finite-law)
- **Quote** “The minimizer therefore gives a law $F_N$ with at most $N$ support points.”
- **Evidence** Exponent truncation at $v_p(L)$ preserves every test for $d\le N$, and the $d=1$ test gives total mass $N$ before normalization. Removing the prime $N$ from the labels for prime $N$ preserves each requested test and weakly decreases the labels. The thresholds imply $a\to0$, $K\to\infty$, $T_N\to\infty$ and a tail bounded by $2a/T_N+2\sqrt a+e^{-K}$. The sparse minimum exists on a finite simplex slice. Its kernel perturbation preserves normalization and has both signs, so both small perturbations are feasible. A zero objective slope lets the perturbation reach a face with fewer positive coordinates. The entropy bound splits the probabilities of the same minimizing law at $T_N$ and uses the correct cardinality upper bound within each group.
- **Verdict** OK. The exact tests, tail, support and entropy bounds hold for a common $F_N$.

### F5. Conditional claims

- **Location** [target, lines 143–160](../divisor-marginals.md#conditional-divisor-tests)
- **Quote** “For $G_N$ before support reduction, every $d\in\mathcal D_N$ also satisfies”
- **Evidence** Conditioning is valid because $1/d>0$. The identity uses the test at $md\le N$, whose prime factors are all below $N$, including when $m$ and $d$ share primes. The tail from the low labels is bounded by the sum over $dj$ with $cX\le j\le X$, divided by $X$, since $\mathbb P(d\mid G_N)=1/d$. The other component contributes $CN^{s-1}d^{-s}d=CX^{-a}$. Projection at prime $N$ preserves the event being conditioned on and only decreases the quotient there. For $X\ge N^\delta$ the term $X^{-a}$ is at most $e^{-\delta K}$. The sparse optimization preserves the tests used in the conditional ratio. Its single objective controls the full distribution at $T_N$.
- **Verdict** OK. The quantitative conditional tail conclusion applies to $G_N$.

### F6. Prior entropy obstruction

- **Location** [target, lines 180–184](../divisor-marginals.md#prior-entropy-obstruction)
- **Quote** “The forum argument of 19 July 2026 already rules out a uniform $O(1)$ Shannon-entropy deficit for actual intervals.”
- **Evidence** Every label $u\le Q<N$ uses primes below $N$ with each required exponent below the cutoff. For a given position and prime $p$, the proportion of residues giving exact valuation $j$ below the cutoff is $(1-1/p)p^{-j}$. Their product gives $Q/(Nu)$, and linearity gives the expected multiplicity. The Chinese remainder theorem gives each joint residue a positive representative, and the prescribed exponents for small labels are fixed throughout that residue class. For any realized interval the identity $N(\log N-H(S))=\sum_u m_u\log m_u$ comes from probabilities $m_u/N$. All its terms are nonnegative. Jensen's bound over $u\le\sqrt Q$, with $Q\asymp N/\log N$ by Apostol's Theorem 13.13, gives the claimed order. The expectation over finitely many residues implies existence of at least one such interval for each sufficiently large $N$. [Pr_Huang's forum comment](https://www.erdosproblems.com/forum/thread/461#post-7850)
- **Verdict** OK. The prior argument controls entropy for actual intervals, and the separate fractional theorem exhibits the vanishing tail under its exact marginal conditions.

## Adversarial-positive pass

Proposition 3 proves strict positivity for sufficiently large $N$ at fixed $K$, and the argument states that fact at line 102. The final entropy inequality records the bound jointly with the sparse tail. The conditional section states the explicit estimate in addition to its fixed-scale consequence. The interval result remains labelled CONJECTURED, with the open obligation identified in the completion matrix. The analytic dependency is used as a published pen-and-paper theorem. The Lean obligation is recorded as open.

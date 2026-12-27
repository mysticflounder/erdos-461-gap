# Math Skeptic audit of rough divisors in Erdős Problem #461

**Target** [rough-divisors.md](../rough-divisors.md), 2026-12-26. The first ledger uses the 234-line draft. The second ledger covers the later addition of Theorem 4. Equation numbers are those of the target.

**Final verdict** CERTIFIED for the revised 323-line note. **Claims audited** 25 groups, all 25 confirmed after revision. Theorems 1 and 4 and Propositions 2–3 are **PROVEN (pen and paper)**. Theorem 4 supplies both limiting properties on selected quotient windows for every parent sequence with $f(n,T)/T\to0$. Whether the same logarithmic convergence holds on the original sequence remains open in this note. All six findings below are resolved.

**First review** CERTIFIED after review of the revised 234-line note. **Claims audited** 17 groups, all 17 confirmed on revision. The initial draft had five groups requiring upgrades and two scope clarifications. Theorem 1 and Propositions 2–3 are **PROVEN (pen and paper)**. The argument for (9) proves an implication with two hypotheses on the sequence of windows. The conjecture in the [problem statement](https://www.erdosproblems.com/461) stays **CONJECTURED**.

## Claim ledger and adversarial-negative pass

The table groups the initial inventory by proof step. Every entry marked PROVEN concerns a pen-and-paper result. The completion matrix at lines 215–225 repeats the claims in the ledger. The term “conditional” for (9) records the hypotheses of the implication, with no assertion that sequences satisfying them exist.

| ID | Draft lines | Claim | Stated | Supported | Check |
|---|---|---|---|---|---|
| 1 | 13, 21–35 | Coverage in a length-T window | PROVEN | PROVEN | Absolute error from (1) at B=1. See F1 about the interpretation of the opening summary. |
| 2 | 27, 43–48 | Size, lcm and disjointness | PROVEN | PROVEN | For d<e with d not dividing e, d/gcd(d,e) is a divisor of d greater than one. Hence the lcm is at least eP⁻(d)>T. Every d in the family is supported on primes below T. Two dividing m would have their lcm dividing L(m). Also d²≥dP⁻(d)>T. |
| 3 | 50–59 | Reduction to the tests at all cutoffs | PROVEN | PROVEN | Failure gives d>T/x≥T/Y>1, least prime at least x and d≤T/B. Descent to a minimal divisor preserves the upper bound. Equality d=T forces T to divide m and costs ≤N/T+1 ≪ N/log T. For B>T^(1/10) the bound with constant 10 already covers N. |
| 4 | 63–69 | Prime estimates | PROVEN | PROVEN | [Gap dispersion, Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), lines 48–63, derives the weighted sum from the central binomial bound and log factorial with O(x) total error. Partial summation integrates the bounded error against 1/(t log² t), and the quadratic terms of the log product converge. Changing the endpoint prime changes the product by a factor at most 2. This uses no asymptotic sieve at a power of T. |
| 5 | 73–81 | Upper sieve | PROVEN | PROVEN | Q<z ensures coprimality on the sifted set. Möbius inversion gives the Ramanujan sum used there. Distinct reduced fractions, including 1, have circular distance ≥Q⁻². The off-diagonal cost is O(Q⁴/M) ≪ T^(4/15−1/2). On the diagonal the φ(d) entries give μ(d)²/φ(d) in total. At least (2−π²/6)D integers up to integral D are squarefree by the indicated union bound. Thus G ≫ log Q by partial summation, with the d=1 term covering bounded z. Division by G² gives the stated fraction. |
| 6 | 85–91 | Comparison of stopped products | PROVEN | PROVEN | A crossing has prior prefix a/z<Y and a<Y². Its event fixes valuations below z exactly and the valuation at z only from below. With no crossing all primes below Y have exact valuations, also when a=1. The quotient interval has N/a+O(1) terms, error ≤1, with N/a≥T^(1/2). Multiplying the sieve bound by its relative length gives domination at each atom, hence on every union. At x equal to the crossing prime the strict cutoff still gives the prefix with that entire prime omitted. For x above it the whole valuation is included and the test holds automatically. |
| 7 | 95–108 | Mean, stopping rule and expectation | PROVEN | PROVEN | Each valuation has mean 1/(p−1). The correction to (5) is summable and an endpoint costs O(1). There are finitely many deterministic jump opportunities. Inclusion of each depends only on earlier values, with a tie at zero excluded. On each path the included times form a prefix after the start, possibly open at the end. Their summed means therefore differ from elapsed time by O(1), also on the paths stopped before the next jump. |
| 8 | 101–110 | Survival bound (6) | PROVEN | PROVEN | The start lies in [0,H/2]. On survival the extra unit avoids every zero, including a left limit. Four late jumps add at least 8H/3 against descent at most H. In each of the four fixed exponent bands the hit probability is at least 1−exp(−∑1/p), bounded below by (5) and partial summation for large Y. The increasing events are positively associated by the stated covariance identity and successive conditioning. The expectation in group 7 now bounds their intersection and hence survival. |
| 9 | 114–129 | First crossing and (1) | PROVEN | PROVEN | At B=1 the test starts at 0. For 1<B≤Y^(1/2) the product over primes in (max(2,B),Y^(1/2)] bounds the late probability by O((1+log B)/H), including B<2 and B=Y^(1/2). For each possible early crossing q, that event is measurable through q. Conditioning on those valuations leaves the future independent. The right limit at q gives the initial balance log U+S(τ)−τ. The left limits at later jumps and the exclusion of Y implement the strict cutoff. The excess beyond log U+b is bounded by the sum over all p of (v_p−1)₊ log p, whose mean is bounded by the geometric tails. This avoids an independence assumption at the selected prime. Since log U≥log 2, averaging proves (1). |
| 10 | 29–32, 133–141 | Cardinality, reciprocal sum and coverage up to T | PROVEN | PROVEN | Each retained real interval has length at least 2T^(9/10), so rounding is harmless. A member in the interval exceeds T/B_j and has no smaller family divisor. The omitted tail has size O(T^(9/10)). The weights (j+2)2^(−j) sum to a constant. For the reverse bound (5) gives log C+O(1) on (T/C,T), with absolute error, and those primes exceed √T for T>C². For bounded T the family is nonempty since T−1 is rough and has a minimal rough divisor. The fixed-B sum costs O(T log(2B)/log T), including the possible endpoint T. The sum of floor errors is at most the cardinality. |
| 11 | 145–161, 180 | Restriction formula (7) | CONJECTURED | PROVEN | J_d runs from floor(n/d)+1 to floor((n+T)/d). Since d<T, L(dv)=d s_T(v) even if v shares a factor with d. Outside E the quotient is ≤M_d, so its primes are exactly those retained by the cutoff M_d+1. By (3), rough divisors of a common label ≤T form a divisibility chain, including the endpoint T. Those above d have form da with a>1 in the quotient. Every prime of a is ≤M_d<P⁻(d), so da is rough precisely when the integer aP⁻(a)>floor(T/d). At M_d=1 both sides of the second formula are empty. |
| 12 | 163–171, 182 | Pair count and lost coverage (8) | CONJECTURED | PROVEN | The pair count is T times the reciprocal mass plus an error at most the cardinality. There are exactly T−\|E\|−C_B pairs outside E because these progressions are disjoint there. Subtraction proves the first relation. Split the uncovered positions at T/U, including equality in (1), to obtain the second. See F2 for the two contributions to the error. |
| 13 | 173–178, 184–190 | Conditional transfer (9) | CONJECTURED | PROVEN | For fixed c>0 each label ≥cT occurs ≤1+1/c times by spacing. Thus the small-f hypothesis gives o(T) such positions and in particular o(T) in E. Apply (8) with U=T^η for fixed 0<η<1. Logarithmic convergence controls the low tail, and taking limsup before η decreases to 0 gives C_B=o(T) under the stated size restriction on B. Incidences in E then total o(T), including repetitions. The first M_d positions of J_d give the required window, and s_{M_d} divides s_T. Since dM_d≥T/2, a local label ≥cM_d forces L≥cT/2. Outside E disjointness bounds such incidences by o(T) too. Low distinct labels number at most cM_d even for M_d=1. The weight per high position is at most 2/T. First fix c, then let it decrease to 0. See F3 for the wider B range. |
| 14 | 194–207 | Maximal divisor and local bound for (10) | CONJECTURED | PROVEN | D divides L≤T, giving 0≤g≤V. For W<4 use 1≤4G/W. The case D=1 implies absence of any family divisor, so (1) applies with U=exp G in [2,T]. Otherwise X≥exp W forces d<T, M≥54. The factorization from (7) uses only roughness of d. A rough factor of the quotient at M would give a larger rough divisor at T. The boundary a=M is excluded because M itself is rough at M. Consequently a<M and s_M(v)=s_{M+1}(v) even for prime M. Every member of the local family dividing v would divide a, a contradiction. If G≤log M, apply (1) at threshold M with U=exp G, including equality. For larger G the trivial count works because log M is comparable to log X. |
| 15 | 200–209 | Summation proving (10) | CONJECTURED | PROVEN | The last divisor need not be minimal. Sum over all rough d with X≥exp W. In the kth band, d>√T forces k≤log T/2. For k≥4 we have 2≤exp(2k/5)≤T^(1/5), and floor(T exp(−k))≥√T/2. The sieve gives O(T exp(−k)/k) choices. Each weight 1/(d log X) is ≤exp(k+1)/(Tk). The tail of ∑1/k² starting at floor W is O(1/W). |
| 16 | 35, 39, 229–234 | Overlap and references | PROVEN | PROVEN | A multiple of the lcm of the whole family can be placed in a shifted interval. The cardinality grows by (2), and (3) forces the resulting label above T. The descriptions match [progression overlap, Theorem 1](../progression-overlap.md), [gap dispersion, Theorem 1](../gap-dispersion.md) and [logarithmic atom, Theorem 1](../logarithmic-atom.md) at θ=1 under the small-f hypothesis. These comparisons supply no inference in (1)–(10). |
| 17 | 13, 225, 231–234 | Uniform linear lower bound | CONJECTURED | CONJECTURED | The exceptional count concerns positions in a band. It gives neither the omitted convergence hypothesis nor an iteration with controlled losses. The two closing questions assert no answers. |

## Findings and revision checks

### F1. Denominator for the exceptional count

- **Pass** Negative
- **Location** [rough-divisors.md](../rough-divisors.md), initial line 13
- **Quote** “We exhibit a family of progressions that partitions almost all positions with smooth component between $T/U$ and $T$.”
- **Stated label** PROVEN, implicit
- **Evidence present** (1) and disjointness
- **Actual label** PROVEN (pen and paper) for the absolute count
- **Verdict** CLARIFY, resolved
- **Reason** The estimate is relative to the window length, and at $U=T$ its upper bound is of order T. No lower bound for the size of the band occurs in this argument.
- **Revision** Line 13 now gives the absolute exceptional count and says that every other position in the band belongs to exactly one progression.

### F2. Error in the incidence formula

- **Pass** Negative
- **Location** [rough-divisors.md](../rough-divisors.md), initial line 35
- **Quote** “Proposition 2 gives an exact count of the lost coverage up to the rounding error in (2).”
- **Stated label** PROVEN, implicit
- **Evidence present** (2) and (8)
- **Actual label** PROVEN (pen and paper) with both sources of error included
- **Verdict** CLARIFY, resolved
- **Reason** Replacing each progression count by T/d costs O(T/log T). Replacing the reciprocal mass by 1 costs O(T log(2B)/log T) after multiplication by T. At B=T the family is empty, so the latter error need not be a rounding effect.
- **Revision** Line 35 now includes both the error in (2) and rounding.

### F3. Restriction and transfer

- **Pass** Positive
- **Location** [rough-divisors.md](../rough-divisors.md), initial lines 156, 173 and 223
- **Quote** “**Proposition 2 (CONJECTURED, pending independent audit).**” “If $\log B=o(\log T)$ then”
- **Stated label** CONJECTURED
- **Evidence present** Lines 180–190, checked in groups 11–13
- **Actual label** PROVEN (pen and paper)
- **Verdict** UPGRADE TO PROVEN and widen the B range, resolved
- **Reason** Under the two hypotheses on the sequence, first obtain (9) for B=1 by group 13. For every $1\le B\le T$ each summand is nonnegative, independent of the cutoff B once d is fixed, and the family is a subset of the one at B=1. Thus the same o(1) bound holds simultaneously for all B. This monotonicity argument concerns (9). The smallness of $C_1$ used in its proof need not extend to $C_B$ for arbitrary B.
- **Revision** Lines 173 and 184 now state and prove uniformity in B using only $C_1=o(T)$. Lines 156 and 223 carry the corrected proof label.

### F4. Last rough divisor

- **Pass** Positive
- **Location** [rough-divisors.md](../rough-divisors.md), initial lines 200 and 224
- **Quote** “**Proposition 3 (CONJECTURED, pending independent audit).**”
- **Stated label** CONJECTURED
- **Evidence present** Lines 207–209, checked in groups 14–15
- **Actual label** PROVEN (pen and paper)
- **Verdict** UPGRADE TO PROVEN, resolved
- **Reason** Both uses of (1) and the sieve in the sum meet the required size bounds. The exclusion of a=M justifies the change in prime cutoff. Maximality applies to every rough divisor of the label, including its endpoint.
- **Revision** Lines 200 and 224 carry the corrected proof label.

## Adversarial-positive pass and scope

The positive pass checked the prime estimates and the related statements in the three linked project notes. The proof of (9) itself removes the cutoff restriction as detailed in F3. The logarithmic atom result cited at the end of the target gives a positive lower bound on the mass at 1 under its hypotheses. It does not state concentration of the entire law at 1. No cited statement discharges the additional convergence hypothesis of the transfer on the original windows. The new selection argument supplies it after a change of windows.

**PROVEN (pen and paper), optional extension of (10).** The proof also works for intervals of length $N\ge T\exp(-W/10)$, normalizing by N and taking E in that interval. Indeed $W\le\log T$ gives $N\ge T^{9/10}$ for the D=1 term. For $W\ge4$ each relevant $X=T/d\ge\exp W$ satisfies $N/d\ge X^{9/10}$. The quotient interval has $N/d+O(1)$ entries with error less than 1. Appending at most one integer at its right end ensures length at least $M^{9/10}$ for $M=\lfloor X\rfloor$. An upper bound on the extended interval bounds the original count. Group 14 now gives $O((N/d)G/\log X)$ per d, and the same sum in group 15 proves the assertion. For smaller W the trivial estimate suffices. This extension is independent of the validity of the stated length-T case.

## Selection of quotient windows, independent negative pass

The second ledger refers to lines 37–42 and 218–323 of the expanded 323-line draft, before the pending labels changed. In this draft the first ledger's lines 37–210 moved down seven lines. The matrix and final questions moved to lines 298–323. All eight new groups inherit the **CONJECTURED** label at line 37 and rows 9–10. The supported label for each group is **PROVEN (pen and paper)**. The theorem proves implications. It does not assert existence of windows violating the proposed uniform bound.

| ID | Draft lines | Claim | Independent check |
|---|---|---|---|
| 18 | 220–229 | Deficit and failure sequence | A label above K occurs at most once among K consecutive positions. Thus the upper tail has proportion at most f/K. Markov bounds the lower tail at distance ε by A/ε. Conversely A is bounded by ε plus the lower-tail probability. A sequence with f/K tending to zero has K tending to infinity since f≥1. The K=1 convention therefore creates no logarithmic endpoint. |
| 19 | 229–238 | Parameters and mass | Write α=ha and β=ha′ in the specified interval with α<β. Then 2β<1, so h large enough gives (2+1/h)β<1. Ordered h-tuples with a repeated prime have total weight at most a constant depending on h times ∑1/p² times a bounded power of the band mass. This is O_h(T^(−a)) for fixed parameters. Unique factorization counts each squarefree product h! times. The limiting mass λ is positive for fixed δ and need not stay positive uniformly as δ decreases. |
| 20 | 240–251 | Moment bounds (11) | Each monomial of Q has expectation at most 1/b+1/T≤2/b for the product b of its distinct primes. This uses (2h+1)a′<1, even when all slots differ. Grouping the slots by their equal indices bounds the sum by finitely many powers of the prime reciprocal mass. H≤Q^h gives the indicated moment. For Z the same bound for pairs applies up to the inclusive square-root cutoff. The diagonal uses (log p/log T)²≤log p/log T and P(p divides m)≤2/p. |
| 21 | 253–259 | Pair count and local f | The first M_d quotients are in J_d. The pair count differs from T times the reciprocal sum by at most the number of products, at most √T. The multiplicity of m is bounded by H(m), also when its last possible quotient is discarded. For any set of o(T) positions, Hölder and (11) give o(T) pairs, hence o(1) of the pair mass for fixed δ. Local labels ≥cM_d force global labels ≥cT/2 because d divides the smooth component and dM_d≥T/2. The total low distinct-label count is ≤c∑M_d. The pair mean of f/M_d is exactly ∑f/∑M_d. Take the limit before letting c tend to zero. |
| 22 | 261–270 | Retention of the logarithmic mean | The quotient interval average of Z(v) differs from its reciprocal main term by at most √T/M_d, uniformly o(1) for fixed δ. Z(v)≤Z(dv). For p=2+1/h the unused reciprocal exponent in Hölder is 1−1/p−1/2=1/(4h+2)>0. Thus the contribution of pairs above E, divided by T, is bounded by a constant depending on δ times ( \|E\| /T )^(1/(4h+2)) and tends to zero. Dividing by the pair count preserves this limit for fixed δ. |
| 23 | 270–281 | Local deficit and diagonal choice | On a pair outside E put r=log M_d/log T and z=Z(v). Then 1/2≤r≤1/2+2δ and log s_{M_d}(v)/log T≥z because M_d>√T. Thus the positive deficit is ≤(r−z)₊/r≤2(1/2+2δ−z), where the last right side is nonnegative by L(dv)≤T. The excluded pairs have vanishing fraction and vanishing contribution to the mean of z. The retained contribution to the mean of z is 1/2+o(1), giving a mean deficit ≤4δ+o(1). The two nonnegative quantities A and f/M_d are averaged using identical pair weights. Some d therefore works for both. Taking later parent indices separately for each fixed δ avoids any uniformity requirement on h, λ or the moments. |
| 24 | 285–290 | Discarded terms of (12) | For fixed 0<η<1/10 and large T, 2T^η≤T. If M_d<T^η then T/d<M_d+1<2T^η. Thus subtracting the mass in (2) at B=2T^η from that at B=1 bounds this cost by O(η)+o(1), with absolute coefficient of η. For the rest, (8) at B=1 gives o(T) incidences above E as in group 13. Off E the only discrepancy between s_{M_d} and s_{M_d+1} requires prime M_d dividing v. Since L/d≤M_d this forces equality. There is at most one such multiple in the first M_d quotients, so the stated bound of two suffices. |
| 25 | 292–296 | Remaining terms and weights in (12) | Outside the discarded cases, s_{M_d}=L/d and log M_d≥η log T. The positive numerator log(M_d d/L) is bounded by log(T/L). Disjointness off E counts each position at most once, so the sum of deficits is at most TA(n,T)/η. Each pair weight is 1/(dM_d)≤2/T, and each discarded individual deficit is ≤1. Take the large-T limit first and then η down to zero. |

## Selection, adversarial-positive pass

### F5. Choice of a quotient window

- **Pass** Positive
- **Location** [rough-divisors.md](../rough-divisors.md), expanded draft lines 37, 42, 229–281 and 312
- **Quote** “**Theorem 4 (CONJECTURED, pending independent audit).**” “The sequence can be chosen by restricting to progressions of multiples in a sequence violating the proposed lower bound.”
- **Stated label** CONJECTURED
- **Evidence present** Groups 18–23
- **Actual label** PROVEN (pen and paper)
- **Verdict** UPGRADE TO PROVEN, resolved
- **Reason** Every parent sequence with $f(n,T)/T\to0$ permits the selection. For each fixed δ the estimates apply to all sufficiently late parents. Take a decreasing sequence of δ values tending to zero and strictly increasing starting indices beyond which the combined error at the corresponding fixed δ is at most δ and the size bounds hold. Use each δ until the next starting index. This gives one quotient per sufficiently late parent, with $\log M_d/\log T\to1/2$ by the bounds on d. The factor H in (11) counts a separate family of products, so this step does not require a deficit hypothesis on the parents.
- **Revision** Lines 37, 42, 281 and 312 now give the selection with $\log M_d/\log T\to1/2$ for every sufficiently late parent. The selected d is squarefree because the band products use distinct primes.

### F6. Deficit transfer

- **Pass** Positive
- **Location** [rough-divisors.md](../rough-divisors.md), expanded draft lines 285–296 and 313
- **Quote** “Now suppose both limits in Theorem 4 hold in the original intervals. Then in addition to (9) we have” followed by (12).
- **Stated label** CONJECTURED
- **Evidence present** Groups 24–25 and the direct estimate below
- **Actual label** PROVEN (pen and paper)
- **Verdict** UPGRADE TO PROVEN, resolved
- **Reason** Joint transfer uses both limits. For the deficit sum alone it suffices that the parent deficit and the proportion above T tend to zero. Restricting either nonnegative sum to any subfamily preserves the upper bound. The mass at a fixed bounded local length is negligible by group 24. For longer lengths, the local upper-tail probability is bounded by the local f ratio and the lower tail by the local deficit divided by the desired tolerance. This proves the advertised mean transfer of probabilities as well as of the two bounded quantities.
- **Revision** Line 290 now applies Markov's inequality to the parent deficit at fixed ξ. Sending ξ down to zero after taking the large-T limit bounds the incidence count independently of the assumption on f. Lines 290 and 313 include the wider scope and the proof label.

**PROVEN (pen and paper), quantitative form of one transfer.** Write $\rho=f(n,T)/T$ and $A=A(n,T)$. The same argument gives
$$
\sum_{d\in\mathcal D(T)}\frac{A(n_d,M_d)}d
 \ll \frac{|E|}{T}+\sqrt A+\frac1{\log T},\qquad
\sum_{d\in\mathcal D(T)}\frac{f(n_d,M_d)}{d M_d}
 \ll \sqrt\rho+\sqrt A+\frac1{\log T}.
$$
To check this, put $\eta=\max(\sqrt A,1/\log T)$. If $\eta\ge1/10$, the bounded reciprocal mass in (2) suffices. Otherwise $2\le T^\eta\le T$. Markov's inequality bounds the proportion below $T^{1-\eta}$ by $A/\eta$. Thus (8) at $B=1$ gives at most $|E|/T+O(A/\eta+\eta+1/\log T)$ incidences above E per unit of T. Groups 24–25 bound the short-length mass by $O(\eta+1/\log T)$, the cutoff discrepancy by $O(1/\log T)$ after weighting, and the remaining deficit by $2A/\eta$. This proves the first estimate. For the second, split the local labels at $cM_d$ with $c=\sqrt\rho$. The low distinct labels cost $O(c)$ by (2). Outside E, positions above the cutoff number at most $(1+2/c)f(n,T)$ by disjointness and global label spacing. Inside E use the incidence bound just proved and $|E|\le f(n,T)$. Each position carries weight at most $2/T$. This gives the second estimate. These estimates alone do not control the accumulated losses through an unbounded number of steps.

## Audit scope

No Lean dependency, computational verification or base commit is involved. The proof uses elementary estimates with local pen-and-paper proofs. The audit does not address priority or novelty. No further corrections are required for certification.

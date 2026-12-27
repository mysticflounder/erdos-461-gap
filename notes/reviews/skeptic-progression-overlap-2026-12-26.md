# Mathematical audit of overlapping progressions

- **Target** [Overlapping progressions in Erdős Problem #461](../progression-overlap.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** Twelve mathematical obligations in the completion matrix. All twelve labels in the corrected manuscript are supported. The audit upgrades nine provisional labels and clarifies the finite-set hypothesis of Lemma 4.

Theorem 1 is **PROVEN** (pen and paper) as a finite statement for fixed $0<\epsilon<1/4$ and sufficiently large $B=\min(T/f(n,T),\log T)$. Its application along a sequence is the implication that $f(n,T)/T\to0$ along that sequence forces the theorem to apply eventually. Proposition 6 is **PROVEN** (pen and paper using Ford's published divisor-interval theorem). It supplies windows with the same progression conclusions at a free parameter $b\to\infty$, a sparse union $U_b$, and at least $T/10$ distinct labels above $T$ outside that union. The unrestricted linear lower bound remains **CONJECTURED**.

## Claim inventory

| ID | Location | Claim | Final label | Evidence |
|---|---|---|---|---|
| A1 | Lines 57–65 | The two prime sums in (4) and the reciprocal Euler product | PROVEN (pen and paper) | [Gap dispersion, Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap) and logarithmic expansion of the product |
| A2 | Lines 75–123 | Positive harmonic weight with bounded $\Phi$ | PROVEN (pen and paper) | Lemma 2, independent prime inclusion and the summable shell bound |
| A3 | Lines 127–161 | The initial progressions, positive weight and (7) | PROVEN (pen and paper) | Lemma 3, including separation of the three prime ranges |
| A4 | Lines 165–180 | Bound on charged deletions from a shrinking set | PROVEN (pen and paper) | Lemma 4 and injection into ordered coprime pairs |
| A5 | Lines 184–186 | Cost of deleting progressions meeting a label below $T$ | PROVEN (pen and paper) | Injection from deleted progressions into distinct small labels |
| A6 | Lines 188–219 | Tuple moment, summed charge bound and reciprocal loss | PROVEN (pen and paper) | Least common multiples, Hölder's inequality and exponent bounds |
| A7 | Lines 35–51, 219–223 | Theorem 1, progression lengths and sequence application | PROVEN (pen and paper) | Weighted survival, absence of removable cores and divisibility along a progression |
| A8 | Lines 225–227 | Distinct witness cores and primes | PROVEN (pen and paper) | Greedy selection under (2) and disjointness over positions |
| F1 | Lines 246–253 | Divisor-interval estimate (14) in the stated range | PROVEN (published proof) | [Ford, Theorem 1(v), third case, p. 371](https://annals.math.princeton.edu/2008/168-2/p01) |
| F2 | Lines 255–278 | Mean size of $U_b$ and at least $T/10$ distinct high labels outside it on a shift satisfying (13) | PROVEN (pen and paper) | Reduction modulo the least common multiple, Ford's theorem, Markov's inequality and the Chinese remainder theorem |
| F3 | Lines 280 and 304 | Progression conclusions at the external parameter $b$ on the selected shift | PROVEN (pen and paper) | Initial family in $U_b$ and the same charged-deletion argument with $|U_b|\le T/b$ |
| A9 | Lines 5–13 and 298–307 | The unrestricted uniform lower bound $f(n,T)\gg T$ | CONJECTURED | The manuscript formulates the remaining problem after the structural theorem |

Matrix entry F4 records future work on Lean support for Ford's estimate.

## Negative pass

### A1 and A2. Uniformity at the last shell

**PROVEN** (pen and paper). The referenced prime-sum proof starts with the central-binomial bound on $\sum_{p\le X}\log p$, compares $\log(\lfloor X\rfloor!)$ with its prime-power expansion and then uses partial summation. The resulting error in the reciprocal prime sum is $O(1/\log X)$, which suffices even for the intersections of short logarithmic intervals used in Lemma 2.

For every shell used in lines 88–123, including the last one, $(\log V_j)/(\log y)\in[e^j,e^{j+1}]$. Thus the mean $\mathbb E N_j=j+O(1)$ is uniform. The Chernoff failure probabilities sum to $O_t(e^{-tD})$. Multiplication by $2^{-N_j}$ factorizes over the included primes, with normalizer at most $\exp(-\mathbb E N_j/2)\ll e^{-j/2}$ and inclusion probabilities $1/(2p+1)$ for the primes that enter $F_j$.

For fixed allocations of the smaller primes, each of the two allocations of the largest prime imposes an interval of length at most $2\log y$ in its logarithm. Its tilted inclusion mass is $O(e^{-j})$. The allocations of all smaller primes then contribute at most the product at manuscript lines 114–116, bounded by $O(e^{0.55j})$. Restoring the original measure on $G$ gives exponent $1.1\log 2-1/2-1+0.55<0$. The empty pair contributes at most one. The size cutoff loses at most $1/10$ of the harmonic probability, and the bounds on $G^c$ and on $\{G,\Phi(W)>C\}$ each cost at most another $1/10$. This leaves the positive weight in (6).

### A3. Prime ranges, reciprocal weight and balanced pairs

**PROVEN** (pen and paper). The cutoff $a\le\sqrt y$ retains a positive fraction by Markov's inequality applied to $\log a$. Fixing $\epsilon$, one has $\log y=o(\log T)$ and $za=T^{o(1)}$ uniformly. Thus the smaller endpoint in (8) exceeds $T^{1-\epsilon}$, so $P$ is identified by a prime range disjoint from the ranges for $a$ and $w$. The prime interval contributes $\gg_\epsilon(\log B)/\log T$ because its log-ratio is $(\epsilon/2)\log B$. The three factors of reciprocal weight multiply to $\gg_\epsilon1$ by $\log y=A\log z$.

Any ordered coprime pair containing $P$ has the ratio of its larger member to its smaller member at least $P/w>T^{1-3\epsilon/2}>y$. Therefore the balanced-pair weight of $wP$ is that of $w$. Also the ratio of any two cores and its reciprocal are at most $(z/x)\sqrt y\le y$, giving the second estimate in (7).

### A4. Distinct charged members and sequential exceptions

**PROVEN** (pen and paper). The corrected requirement in line 165 is “a finite set $\mathcal C$.” A multiset interpretation would permit repeated copies of a removable integer and would invalidate the injection. Each charged core in a set appears once in the deletion sequence.

At the first charge, the ignored set can contain at most $K$ future charged cores. All remaining charges group by the same added subset outside $c_1$, with at most $2^m$ groups. Each group's first charge sees all later members of that group. It can again exclude at most $K$ of them. After dividing a remaining $c_j$ and the group's first $c_h$ by their gcd, the two factors divide $c_1$ because all primes outside $c_1$ cancel. The numerator has at most $m$ primes and the ratio satisfies (7). Distinct $c_j$ give distinct ordered pairs for this $c_h$, and each pair has weight at least $10^{-m}$ in $\Phi(c_1)$. Summing the resulting bound over groups gives (10), including the initial exceptions.

### A5 and A6. Deletion count and moment exponents

**PROVEN** (pen and paper). Two initial divisors cannot divide the same numerical label below $T$, even if the label occurs at different positions. Divisibility between distinct divisors is excluded by the ratio bound $z/x<z$ and the lower bound on their prime factors. Their squarefreeness then gives $\operatorname{lcm}(d,d')>dz\ge T$. Assigning one small label to each deleted divisor charges at most $f$ divisors, so the reciprocal loss is at most $z/B=B^{-\epsilon/2}$.

In the $r$th moment, each tuple least common multiple is at most $y^{r/2}<T$, so the uniform incidence bound is at most twice its reciprocal. After this replacement, the product over primes has the stated $2^r-1$ nonempty assignments to the tuple entries. Its bound is $O_\epsilon(A^{2^r-1})=O_\epsilon(B)$. Hölder's inequality and $|H|\le T/B$ then give (12). At each charged position at most $M_i$ progressions are removed per charged core. Other positions may lose cores by the same deletion, precisely the uncharged operations in Lemma 4. The final loss exponent is $-\epsilon/2+3\epsilon/16+2/r\le-\epsilon/16$. The initial family has a fixed positive reciprocal sum, so both losses leave a positive sum for all sufficiently large $B$.

### A7 and A8. Surviving witnesses and scope

**PROVEN** (pen and paper). At termination each present core satisfies (2) for every exceptional set of cardinality at most $K$. All primes in the surviving union divide some progression divisor below $T$ through the position, so they belong to $L_i$. They exceed $y$ and lie outside the baseline divisor, giving $L_i\ge d y^{m+1}$. A common witness prime at two positions of a fixed progression would divide the nonzero integer $(i-j)/d$ of absolute value below $z<y$. This proves the disjointness. A fixed prime occurring at two positions in general forces those positions to be congruent modulo the prime, as stated in the closing discussion.

For the corollary, $K\ge m$ for sufficiently large $B$. Ignoring the cores already used leaves at least $m+1$ possible primes. With at most $m$ primes used, the next choice can use a fresh prime and a fresh core. The interval of $T$ positions has between $\lfloor T/d\rfloor$ and $\lceil T/d\rceil$ positions in the relevant residue class. The size bound $|H_d|\ge\lfloor x\rfloor$ and disjointness then give at least $(m+1)\lfloor x\rfloor$ distinct primes along the progression.

### F1 and F2. The published range and the selected shift

**PROVEN** (published proof, F1). I checked the formula and the applicable range against the third case of Theorem 1(v) in the journal edition. The comparison constants are absolute there. For the manuscript's substitution, $Y=T/b$ grows, $2Y\le Z=T\le Y^2$, and $Z\le\sqrt M$ follows from $M\ge\operatorname{lcm}(T,T-1,T-2)\ge T(T-1)(T-2)/2$. This audit takes Ford's published theorem as the source of (14). [Ford, Theorem 1(v), p. 371](https://annals.math.princeton.edu/2008/168-2/p01)

**PROVEN** (pen and paper, F2). Each integer $d\le T$ divides $M$. The uniformly distributed representative of $n+i$ in $\{1,\ldots,M\}$ therefore preserves the event counted by the interval divisor test. Switching from $(Y,Z]$ to $[Y,Z)$ changes the probability by at most $1/Y+1/T$. For each fixed $\lambda>0$, the limits for $u$ and $\log(2/u)$ in lines 261–264 give $\mathbb E(|U_b|/T)\asymp1/F(T)$. The comparison constants can be taken independent of fixed $\lambda$, with the threshold in $T$ depending on $\lambda$. The endpoint error is $o(1/F(T))$ since $b\le\log T$ eventually. Taking $\lambda$ sufficiently small gives the $1/80$ bound by Markov's inequality.

For each fixed position, the primes in $(\sqrt T,T)$ divide $n+i$ independently under the finite uniform sample. Their reciprocal sum tends to $\log 2$ and their squared reciprocal sum tends to zero. Hence the probability of at least two such primes tends to $1-(1+\log 2)/2>1/8$. Write $R$ for those positions, and $E$ for $|U_b|\le T/b$. On $E$, the fraction of $R$ lost to $U_b$ is at most $1/b$. On $E^c$, the fraction of $R$ lost from the expectation is at most $\mathbb P(E^c)\le1/80$. The expected fraction in $R\setminus U_b$ restricted to $E$ thus exceeds $1/8-1/80-1/b>1/10$ eventually. Each selected position has two primes with product above $T$, so its label is above $T$ and unique in the window. The conclusion uses periodicity of the divisor tests, with the full values $L_i$ taken on the selected actual interval.

### F3. Running the pruning with an external parameter

**PROVEN** (pen and paper). With $b$ substituted in (1), the initial-family and moment proofs apply since $b\to\infty$ and $b\le\log T$. Every initial divisor is at least $T/z\ge T/b$ and below $T$. All its positions therefore lie in $U_b$ from the outset, and the charged-deletion bound uses $|U_b|\le T/b$ directly in Hölder's inequality. The remaining parts of Theorem 1 and Corollary 5 concern the surviving cores, their witnesses and progression lengths. Their proofs still apply, and the union has size at most $T/b\le f$ for sufficiently large $T$. On this shift $f\ge T/10$ means the original tied parameter satisfies $B\le10$. The two-sided Ford-scale estimate concerns the mean over shifts, while the construction obtains the claimed upper bound on the union size for the selected shift.

## Positive pass and final labels

The original “CONJECTURED, pending audit” label on Theorem 1, Lemmas 2–4 and Corollary 5 understated the evidence. The derivations above support the full finite ranges in the corrected manuscript, and A2–A8 carry the **PROVEN** (pen and paper) labels. The same correction applies to Proposition 6 and its two proof obligations F2 and F3. A1 retains its proved label, and F1 records the published proof used by Proposition 6. The open linear lower bound in A9 retains the **CONJECTURED** label.

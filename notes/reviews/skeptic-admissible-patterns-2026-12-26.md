# Math Skeptic audit of simultaneous patterns in Erdős Problem #461

**Target** [admissible-patterns.md](../admissible-patterns.md), 192 lines, 26 December 2026.

**Verdict** CERTIFIED after revision. All 13 claim groups have the stated support. Theorems 1 and 2 are **PROVEN by pen and paper**. The revision repairs the cost of the last block in (4), specifies the residue representatives in (8) and names the common parameter range in line 38.

## Claim ledger

All proof labels in this ledger refer to pen-and-paper arguments. The open Lean rows are bookkeeping, with no formalization used as a premise.

| ID | Target lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| Q1 | 13, 184, 188 | Uniform linear lower bound | CONJECTURED | CONJECTURED | OK |
| P1 | 15–19, 44–51 | Admissibility and reduction to (1) | PROVEN | PROVEN | OK |
| E1 | 53–59, 154, 180 | Prime sums | PROVEN | PROVEN | OK |
| E2 | 36, 127, 181, 192 | Prime number theorem input | PROVEN | PROVEN | OK |
| P2 | 63–79 | Block survival and product bound | PROVEN | PROVEN | OK after revision |
| P3 | 79–89 | Initial counts in each progression | PROVEN | PROVEN | OK |
| P4 | 93–116 | Concentration and induction | PROVEN | PROVEN | OK |
| P5 | 120–129 | Exact realization and all exclusions | PROVEN | PROVEN | OK |
| P6 | 133–154 | Admissibility and sieve for the larger sets | PROVEN | PROVEN | OK after clarification |
| P7 | 156–167 | Sampling and probability estimate | PROVEN | PROVEN | OK |
| T1 | 23–28 | Infinitely many starts realizing all specified sets | PROVEN | PROVEN | OK |
| T2 | 30–36 | Bound on simultaneous inclusion | PROVEN | PROVEN | OK |
| R | 38, 188 | Order of the universal cardinality threshold on the common range | PROVEN | PROVEN | OK after clarification |

## Negative pass

**P1, PROVEN (pen and paper).** In line 19, “Each $B_y(n,T)$ is admissible.” For $p<T$ the omitted offset class is $-\lfloor n/y\rfloor\bmod p$. If a quotient had a factor $p<T$, the full smooth part would exceed $y$. The parity bound uses $2<T$. With $n\bmod y_j=s_j$ and $0\le s_j<y_j$, offset $q$ forces position $q y_j-s_j$ and quotient $\lfloor n/y_j\rfloor+q$. The first $\lfloor T/y_j\rfloor$ positive offsets all give positions, and at most one more offset can do so.

**E1 and E2, PROVEN (pen and paper).** Equation (2) uses [the proof of Lemma 2 on gap dispersion](../gap-dispersion.md), lines 48–62. The binomial coefficient bounds the sum of $\log p$, the factorial expansion gives $\sum_{p\le v}\log(p)/p=\log v+O(1)$, and partial summation gives the reciprocal sum with the displayed error. The logarithmically weighted estimate is also used at line 154. [Apostol, *Introduction to Analytic Number Theory*, Chapter 13, §13.7](https://link.springer.com/book/10.1007/978-1-4757-5579-4) supplies the prime number theorem. The needed consequence also follows from [the upper-bound proof, (6)](../upper-bound.md#sizes-of-the-parameters), with [its review](skeptic-upper-bound-2026-12-26.md). The number of primes between $v$ and $2v$ is asymptotic to $v/\log v$ even with either endpoint excluded. This supplies both the labels at $v=T^{3/4}$ and the auxiliary primes at $v=T/2$.

**P2, PROVEN (pen and paper) after correction.** At lines 73–77 the original first bound in (4) charged only one $\log H$ besides the first primes of the blocks before the last. Number the nonempty blocks $1,\ldots,b$. Summing $U_i\le P_{i+1}$ for $i<b$ brings in $P_b$, which need not meet the stopping threshold. The revised sentence “The last $U$ and the first prime of the last block each cost at most $\log H$” accounts for both endpoints. For each earlier block $\log P_i\le32m\sum_{p\ \mathrm{in\ block}\ i}1/p$. Thus the revised bound costs at most $0.52X+32m(K+O(1))<0.56X$ for small fixed $c$. For one block the two charges suffice, and the empty product gives $D=1$. The last crossing in a block costs at most $2m/z$, so the upper bound on the block sum used for (3) also holds for the final block.

**P3, PROVEN (pen and paper).** At lines 79–89 the three groups of moduli are coprime across groups. The primes through $2m$ give one fixed class modulo $W$ for each label. The next primes up to $z$ give at most $m$ forbidden classes apiece. The modulus $D$ uses primes above $z$. For a fixed progression the independent product is at least $e^{-2\lambda}$ since $\nu_j(p)/p\le1/2$. For omitted orders $r\ge100(1+\lambda)-2$, the bound $\lambda^r/r!\le(e/100)^r$ gives a geometric tail smaller than $e^{-2\lambda}/10$. The case $\lambda=0$ has zero tail. For $m<\sqrt X$ the estimate $\lambda=o(X/K)$ allows any fixed $c>0$ once $T$ is large. Otherwise $\lambda\ll m$ uniformly. Hence a single sufficiently small $c$ makes the logarithm of the total rounding bound at most $0.1X$. The corrected modulus bound leaves $y_j/(WD)\ge T^{0.19-o(1)}$, and $e^{-2\lambda}=T^{-o(1)}$. The rounding error is negligible even on the shortest progression, proving both initial count bounds.

**P4, PROVEN (pen and paper).** At lines 93–108 the old and new forbidden classes at $p$ cover at most $2m$ classes together. Each intersects the fixed progression in one class modulo $Dp$. That modulus was retained before the block, giving (6) regardless of the other random choices. The conditional exponential-moment argument uses interval length $c_p$, so the exponent $-2t^2/\sum c_p^2$ is valid for the two-sided estimate with prefactor 2. The denominator is $O(m^2W_j(D,u)^2/P)$ and the squared deviation is at least $X^{-6}P^{-1/4}W_j(D,u)^2/16$. The magnitude of the negative exponent therefore dominates $X^2$, using $P>X^{20}$ and $m\le X$. The revised total of $O(T^{1.37})$ tests comes from $1/4+2(0.56)=1.37$. The union bound works at each stage conditional on all earlier successful choices. The relative changes have product $\exp(O(X^{-2}))$. For (7), $\log W=o(X)$ and the other loss in the exponent is at most $2m(K+O(1))$. Taking $c$ small makes their sum plus $\log 4$ less than $0.05X$.

**P5, PROVEN (pen and paper).** At lines 120–129, excluding a collision with an earlier $V_i$ costs at most one candidate for each of its points. Excluding $V_j\cap J_i$ costs at most one for each pair in $A_j\times J_i$. The combined loss is $O(T^{1/2}m)=o(T^{0.70})$. This prevents a desired point for one label from belonging to any other selected label progression. The lift from $y_j$ to $y_j^2$ determines $\lfloor n/y_j\rfloor\bmod y_j$, with at most $m$ choices forbidden. For $e\in E$, the nonzero differences $e-v$ have absolute value less than $T$ and exclude at most one prime in $(T/2,T)$ each. The total number of excluded or previously used auxiliary primes at any stage is $O(T^{1/2}+km)=o(T/\log T)$. All other unused primes exceed $H\ge |V|$. The resulting classes are compatible. Every unwanted point on a selected progression has an extra prime divisor, including any final offset outside the specified range. Empty sets require no positive occurrences and the exclusions still apply.

**P6, PROVEN (pen and paper).** Lines 133–154 give $\log N_j=(1/4+o(1))X$ uniformly. Thus $N_j>m$ eventually, and prime moduli at most $m$ see only the zero class in $A_j$. At larger primes at most $m$ residues occur. In (8) the integer representative matters because its residue modulo $p$ can change under a different lift modulo $y_j$. Line 139 now says “Fix arbitrary integer representatives $0\le s_j<y_j$ and residues $n_p$ modulo each prime $m<p\le Z=T^{1/8}$.” The factor $Qy_j$ is invertible modulo $p$, so the forbidden class of $v$ is unique. In the mean square each reduced fraction occurs once modulo one, including $1/1$ at frequency zero. The diagonal is $G$. The off-diagonal bound uses total absolute coefficient mass at most $D$ and spacing $D^{-2}$, giving $O(D^4/N_j)=O(N_j^{-1/2})$. For the lower bound on $G$ the normalized weights select each prime with probability $1/p$. The expected logarithm is at most $(\log D)/4+O(1)$, so eventually more than half the mass lies on $d\le D$. Since $\log Z_0\asymp X$, the resulting $G\gg X/\log m$ proves the required fraction bound. The [earlier sieve](../rough-divisors.md#an-upper-sieve) provides the method. This proof derives the size estimate for its own set of moduli.

**P7, PROVEN (pen and paper).** If $S$ among $N_j$ values survive, drawing $m$ of them without replacement succeeds with probability zero when $S<m$, and otherwise with probability at most $(S/N_j)^m$ by the product of successive fractions. The subsets are independent for fixed residues. Every successful start determines a collection counted at lines 156–165, so the union bound requires no independence across collections. Since $Z=o(kX)$ and $mK=(3/4+\epsilon)X+O(K)$, the logarithm is bounded by $-\epsilon kX+o(kX)$. The error is uniform in the selected labels for fixed $\epsilon$.

## Positive pass

**T1, PROVEN (pen and paper).** The conclusion at line 28 reads “Then infinitely many starts $n$ satisfy $B_{y_j}(n,T)=A_j$ for every $j$ at once.” The construction at lines 127–129 gives a whole residue class of starts modulo the product of the finitely many chosen prime powers. Every nonnegative representative works. The exact sets, including the possible extra offset, are controlled throughout that class. There is no independence assumption on the prescribed sets in this theorem.

**T2 and R, PROVEN (pen and paper).** The probability bound at lines 30–35 tends to zero and holds for every fixed choice of the distinct labels in the stated range. In particular, for each such choice and large enough $T$ at least one family of admissible sets of size $m$ fails even simultaneous inclusion. Write $M$ for the largest cardinality up to which all admissible families of that choice are simultaneously realizable exactly. For $k=\lfloor T^{1/4}\rfloor$ and $T^{3/4}\le y_j\le2T^{3/4}$, the two theorems give
$$
 \lfloor cX/K\rfloor\le M\le\lceil(3/4+\epsilon)X/K\rceil-1
$$
for every fixed $\epsilon>0$ once $T$ is sufficiently large. This verifies the revised line 38, which now identifies both restrictions. The estimate on the larger sets concerns subsets of multiples of $Q$. It does not supply a probability bound for an arbitrary distribution on admissible families.

**Q1, CONJECTURED.** The [original question](https://www.erdosproblems.com/461) concerns every interval and all its labels. Prescribing the complete patterns for the chosen primes does not constrain all other labels. The obstruction for random larger sets gives no requirement that the labels of a putative counterexample have these offsets. The discussion at line 188 respects this scope.

## Completion matrix and label changes

The pending labels in the draft were appropriate until the review of (4). In the final target, lines 23, 30, 44 and 133 and rows P1–P7 at lines 173–179 use the pen-and-paper label. Rows E1 and E2 give the two prime inputs audited above. Lines 182–183 leave formalization open. The proof uses no Lean theorem or finite experiment. The review requires no further changes.

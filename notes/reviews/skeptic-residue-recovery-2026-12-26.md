# Math Skeptic Audit of residue recovery

- **Target** [docs/461/residue-recovery.md](../residue-recovery.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 21 confirmed, 0 downgraded, 0 upgraded, 0 to restate, 0 to clarify, 0 strengthen candidates in the final text.

## Summary

**PROVEN, pen and paper.** Theorem 1 and Corollary 2 hold with the stated uniformity, including the composite moduli. The two risks from shared prime factors are handled separately. In the Fourier estimate only the exact reduced denominator survives. In the second moment the gcd grouping controls the cost of common divisors.

**CONJECTURED.** The unrestricted [Erdős Problem #461](https://www.erdosproblems.com/461) remains open. The estimates allow small lists that contain all the observed residues.

## Claim ledger

Line numbers refer to the target. Every **PROVEN** label below denotes a pen-and-paper proof in that file. The completion matrix repeats these claims.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 243 | Uniform linear bound for the full problem | CONJECTURED | CONJECTURED | OK |
| 2 | 39, 231 | Positions in $E$ have distinct, unique smooth parts | PROVEN | PROVEN | OK |
| 3 | 55–61 | Bounded reciprocal sum (2) and bounded factor count | PROVEN | PROVEN | OK |
| 4 | 63–73 | Deterministic selection with $\eta\le\lambda\le2\eta$ | PROVEN | PROVEN | OK |
| 5 | 75–85, 232 | Exponent margins (3) and the proper-divisor bound | PROVEN | PROVEN | OK |
| 6 | 89–99, 233 | Dependence on the chosen residues and implication (4) | PROVEN | PROVEN | OK |
| 7 | 101–108 | Product-mass estimates (5) | PROVEN | PROVEN | OK |
| 8 | 119–124 | Relative error $T^{-\kappa}$ in both class moments | PROVEN | PROVEN | OK |
| 9 | 110–118, 125–136, 234 | Indicator bounds and uniform concentration (6) | PROVEN | PROVEN | OK |
| 10 | 140–159 | Reduced fractions, inversion, cancellation of the constant | PROVEN | PROVEN | OK |
| 11 | 159–165, 235 | Discrepancy on the lists and energy estimate (7) | PROVEN | PROVEN | OK |
| 12 | 167–173 | Circular spacing, arc estimate and derivative bound | PROVEN | PROVEN | OK |
| 13 | 173–177, 236 | Weighted list bound (8) | PROVEN | PROVEN | OK |
| 14 | 181–194 | First moment on $F$ and its control by $E$ in (9) | PROVEN | PROVEN | OK |
| 15 | 195–201, 237 | Second moment from least common multiples and gcd grouping | PROVEN | PROVEN | OK |
| 16 | 201 | Missed mass in one interval, including $A=0$ | PROVEN | PROVEN | OK |
| 17 | 30–37, 201, 238 | Uniform simultaneous lists and both estimates in (1) | PROVEN | PROVEN | OK |
| 18 | 39, 243 | Consequences for positive missed mass and for $f=o(T)$ | PROVEN | PROVEN | OK |
| 19 | 205–211, 219–221 | Joint support in (10) under agreement on $\mathcal A$ | PROVEN | PROVEN | OK |
| 20 | 212–221 | Intersections for overlapping sets in (11) | PROVEN | PROVEN | OK |
| 21 | 223, 239 | Size cutoff for prime and composite moduli | PROVEN | PROVEN | OK |

## Findings

### Negative pass on the construction

**OK, PROVEN, pen and paper, claims 2–9.** Equal smooth parts force divisibility of the position difference by the same radical. For a position in $E$ its size exceeds every possible nonzero difference. The dyadic estimate counts at most $m\log(4)/\log m$ primes in $(m,2m]$. The sum of powers through degree $J$ in (2) covers every allowed product. Selection from the first qualifying bin terminates since its mass is at least $2\eta$, and the overshoot is at most $T^{-a_0}$.

The strict inequality $ha>1-x$ holds even at integral $(1-x)/a$. The total width error is at most $(h+2)\xi\le\kappa$, leaving $x'-\delta+(h+1)a'\le1-\kappa$. For a proper divisor $v$, a missing prime gives $d/v>T^\delta$. This ensures $vq\le T^{1-\kappa}$ even with $h+1$ small factors. The small factors are distinct and coprime to $d$. At a hit by $d$ on $F$ the radical thus exceeds $T$. On a class modulo $v$, the single CRT class modulo $vq$ has error at most one, or relative error at most $T^{-\kappa}$. Both moment estimates hold class by class, including $v=1$. Repeated primes in the ordered expansion cost at most $\binom h2 T^{-a_0}/\lambda$ as a fraction of its mass. The lower indicator polynomial has value $(1-u+h)\binom uh$ for $u\ge h$, so the next moment accounts for all extra hits in (6).

### Negative pass on reduced denominators

At [line 159](../residue-recovery.md#3-the-lists-and-the-large-sieve) the critical sentence reads “The remaining terms cost at most $2^J 2^{-J-3}\mu$ by (6), so $|P_d(r)|\ge\mu/4$.”

**OK, PROVEN, pen and paper, claims 10–13.** Grouping the geometric sums includes $0/1$ exactly once. The squarefree divisor sum cancels every lower denominator and every constant. There are fewer than $2^J$ proper divisors. Hence the discrepancy exceeds $\mu/2-\mu/8$, enough for (7). Averaging over $r$ cancels the off-diagonal terms and leaves the factor $T^{-2}$. Reduced fractions are distinct even across composite denominators, and circular separation is at least $1/(dd')$. The arcs can meet only at endpoints. The derivative of $|G|^2$ is bounded in modulus by $2|G||G'|$. Integrating and using $\|G'\|_2\le2\pi T\|G\|_2$ yields the stated constant $1+4\pi$.

### Negative pass on overlap in the missed moduli

At [line 201](../residue-recovery.md#4-the-mass-of-missed-residues) the critical sentence reads “For each $v$ these quotients are distinct, hence the contribution is bounded by (2).”

**OK, PROVEN, pen and paper, claims 14–16.** For fixed $d,v$, the map $d'\mapsto d'/v$ is injective and includes the possible quotient $1$. Its range stays inside the full family enlarged by $1$, even though it need not stay in the original exponent interval. Counting multiples costs at most twice the expected count because $\operatorname{lcm}(d,d')\le T$. The lower first moment counts every missed hit on $F$ with its multiplicity. Such hits lie in $E$, so Cauchy–Schwarz on $E$ permits the second moment estimate. Division by $A$ occurs only when $A>0$.

### Independent positive pass and uniformity

At [line 37](../residue-recovery.md#preamble) the quantifier reads “The same lists work for every $n$ realizing the given residues.”

**OK, PROVEN, pen and paper, claims 2–18.** Reconstructing the estimates with common constants gives the following check. Let $B_\delta$ bound the left side of (2) and put
$$
c_*=\frac{\eta^{H_*}}{2(H_*)!}.
$$
Choose $T$ large enough that $T^{-a_0}\le\eta$, $\binom{H_*}2T^{-a_0}\le\eta/2$, and $T^{-\kappa}\le2^{-J-7}$. The distinct part of the ordered moment then has at least half its mass, so $\mu\ge c_*$. The two class moments have errors small enough for (6) because $\lambda\le2^{-J-7}$. Squaring the denominator discrepancy and summing bounds the weighted list size in one bin by $16(1+4\pi)/c_*^2$. Independently, the normalized second moment of $K$ is at most $2^{J+1} B_\delta A$. Squaring the first-moment estimate gives $A\le 2^{J+3} B_\delta |E|/(c_*^2T)$. Thus a common choice is
$$
C=\frac{m'}{c_*^2}\max\{16(1+4\pi),2^{J+3}B_\delta\}.
$$
All choices precede the test of the target residues. This works for every qualifying $\mathcal B$ and every start realizing its data. A fixed positive missed mass yields a linear lower bound. Conversely, $f=o(T)$ forces the missed mass to tend to zero.

### Underclaims and scope of Corollary 2

At [line 219](../residue-recovery.md#5-joint-residues-and-several-sets-of-small-primes) the refinement reads “In (10) it suffices that the starts agree on the subset $\mathcal A$ selected from $\mathcal B$ in §1, since that selection uses no residues and the subsequent construction uses only those on $\mathcal A$.” Line 212 adds “The sets may be disjoint or overlap.”

**OK, PROVEN, pen and paper, claims 19–21.** Selection depends only on the prime set and fixed parameters. Every subsequent list uses just the chosen residues. For each squarefree $d$, CRT assigns each distinct tuple to one class. Classes on a common list can be charged once and each other class can be charged to a start witnessing the miss. The intersection is contained in the first list and its missed set is a union. These arguments preserve the same $C$ even for growing finite $s$. Finally $\mathbf 1_{\{|L_d|>M\}}\le |L_d|/M$ for every $M>0$. Both refinements identified during review appear in the final text.

## Scope conflation

**OK, CONJECTURED, claim 1.** Neither a positive lower bound for the missed mass nor a shape theorem for the lists is proved. The comparison with the [progression criterion](../progression-criterion.md) supplies no hypothesis of that criterion. The forum post and the criterion are background only.

## Label drift and remaining checks

The final theorem, corollary and O1–O9 carry the pen-and-paper label. No unresolved hedge, unsupported strengthening or unused restriction remains. No Lean or computational result is invoked. No baseline commit was supplied.

## Required before CERTIFIED

None.

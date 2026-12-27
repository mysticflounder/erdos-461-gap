# Math Skeptic audit of the cubic criterion for Erdős #461

**Target** [A cubic congruence criterion for Erdős #461](../cubic-criterion.md), 356 lines, SHA-256 prefix `d0f88bd701c81688`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 32 groups, all confirmed in the installed version. No outstanding label changes, restatements, clarifications or strengthening candidates.

## Summary

Theorem 1, Corollary 2 and the example are **PROVEN** by pen and paper. The uniform bound over arbitrary offsets remains **CONJECTURED**. The proof needs a fixed cubic or a fixed finite family carrying positive reciprocal mass. The two main checks were the independence of the variance bound from the number of transformations and the survival of a simple pole through every permitted shift. The example separates the hypothesis from earlier rational and quadratic criteria.

## Claim ledger

The stated and supported labels agree in every row. The proofs in rows 2–32 are written arguments, with a published theorem in row 25. C1–C10 repeat these claims in the paper's completion matrix. C7L records potential formalization work.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 338, 356 | Uniform linear bound for arbitrary offsets | CONJECTURED | OK |
| 2 | 15–23, 324 | Theorem 1, both singleton conclusions and the modulus sizes | PROVEN | OK |
| 3 | 27–41 | Monic cubic, norm, nonvanishing and elimination | PROVEN | OK |
| 4 | 43–55 | Short triples, transformations and local independence | PROVEN | OK |
| 5 | 63–65 | Upper and lower ideal counts, including restricted indices | PROVEN | OK |
| 6 | 59–61, 67–69 | Local ideal counts, Euler product and reciprocal root estimate (2) | PROVEN | OK |
| 7 | 71–77 | Norm densities and sieve denominator | PROVEN | OK |
| 8 | 79–91 | Sieve coefficients, value on the original triples and average (3) | PROVEN | OK |
| 9 | 95–108 | Products of primes, separation from the sieve and the uniform bound on counts | PROVEN | OK |
| 10 | 121–125 | Coset discrepancies and the projected spacings in (6) | PROVEN | OK |
| 11 | 129 | Single-congruence error | PROVEN | OK |
| 12 | 131–138 | Paired index, kernels, shortest-vector multiplicity and aggregate error | PROVEN | OK |
| 13 | 110–117, 142–144 | Sieve costs and the three moment estimates (5) | PROVEN | OK |
| 14 | 146–150 | Variance and dependence on the number of transformations in (7) | PROVEN | OK |
| 15 | 154–162 | Small values, prime divisibility, common factors and square extraction | PROVEN | OK |
| 16 | 164–168 | Root lifting, planar lattice count and summation over square divisors | PROVEN | OK |
| 17 | 170–180 | Exact first powers, (9) and the transfer from triples to represented primes | PROVEN | OK |
| 18 | 186–201 | Dyadic losses, retained masses, parameters and numerator congruence | PROVEN | OK |
| 19 | 203–210 | Ordinary and extended tuple bounds (10) | PROVEN | OK |
| 20 | 212–223 | Progression residue, Fourier expansion and high-frequency tail | PROVEN | OK |
| 21 | 227–247 | Assignment weights, smooth variation and Cauchy–Schwarz in (14) | PROVEN | OK |
| 22 | 249–259 | Joint inverses, integrality tests and periods | PROVEN | OK |
| 23 | 261–267 | Periodic differencing and successive shifts | PROVEN | OK |
| 24 | 271–284 | Local factorizations and nonzero reciprocal coefficient | PROVEN | OK |
| 25 | 286 | Surviving simple pole and complete sums with linear twists | PROVEN | OK |
| 26 | 288–298 | Complementary factor, modulus bounds and twisted product | PROVEN | OK |
| 27 | 300–314 | Completion, box estimate (13), summation and incidence asymptotic (11) | PROVEN | OK |
| 28 | 318–324 | Two incidence counts, truncation and distinct positions | PROVEN | OK |
| 29 | 328–330 | Corollary 2 for a fixed finite family | PROVEN | OK |
| 30 | 332 | Four cubic polynomials covering the relevant primes | PROVEN | OK |
| 31 | 334–336 | Excluding lower-degree congruences under two different height quantifiers | PROVEN | OK |
| 32 | 338 | Necessary decay of the reciprocal mass on a sequence with vanishing ratio | PROVEN | OK |

## Adversarial-negative pass

### Algebra and the sieve

**3–4.** Substitution gives the stated monic cubic and preserves irreducibility. A polynomial of degree at most two vanishing at a root must be zero. The homogeneous form also has no nontrivial rational zero, including when $t=0$. In the quotient, $tY^2-(s^2-ut^2)Y=-W\theta-2vst^2$ and $Y=-r$, so elimination uses no inverse of $t$. The box has more than $p$ triples. Its nonzero difference has norm $O_F(U)$ and evaluation kills every multiple, forcing a singular multiplication matrix modulo $p$. Multiplication by $1+k\theta$ is invertible over $\mathbb Q$. For $k\ne k'$ proportionality in (1) forces $z=-1/k'$ and $z'=-1/k$ outside primes at most $M$. Irreducibility leaves only finitely many further exceptions.

**5–6.** Each ideal has a short principal subideal of bounded relative index. The elements killed by a fixed integer $C$ in a three-generator finite abelian group number at most $C^3$. Taking a factorial bounds the number of possible subgroups. The congruence box for the lower count avoids the ignored primes in the norm, and equal ideals yield units in a bounded conjugate box, hence only boundedly many integral coordinate vectors. The local calculation works directly in the order. The inverse of the product of the other factors in each residue field determines the correction in the lift. In each resulting ring modulo $\ell^j$ every element outside $(\ell)$ is a unit, giving the claimed index counts. Partial summation gives the lower bound for the Euler product. The local expected exponent is $O(1/\ell)$, so the expected log index is $O(\log x)$ by the [elementary prime estimate](../quadratic-criteria.md#1-selecting-primes). Markov's inequality and the upper ideal count give the reverse bound. The local logarithmic errors are summable.

**7–9.** Distinct linear evaluation kernels meet in codimension two. Larger field factors contribute at most $O(\ell^{-2})$. The product with inclusion probability $g(\ell)$ has mean log index $O(\epsilon\log Z)+O(1)$, so a fixed small $\epsilon$ suffices. The origin gives $g(d)\ge d^{-3}$. Expanding (3) and summing over divisors of the gcd gives the displayed Möbius inversion. No allowed prime below $Z$ divides the original norm. In (4), $\log(0.01/\xi)$ can dominate the bounded error in (2), and $my\le1.005(1.08+0.01)<1.12$. Repetitions cost $o(1)$ since every weight tends uniformly to zero and the number of slots is bounded in terms of $F$. The replacement cutoff stays a fixed power of $R$. Once $R$ is large enough for fixed $M$, nonzero $W_k$ has at most $4/\xi$ prime divisors above $R^\xi$, independently of $M$.

### Lattices and exceptional representations

**10–12.** Primitive vectors and lifts of shortest projected vectors extend to the triangular basis in (6). Replacing a sum at spacing $a$ by the integral divided by $a$ costs at most the total variation by integration on adjacent cells. For the area function, integrate the variation of the indicator along lines parallel to the third axis. Each line contributes at most two on a projected set of area $O(R^2)$. Reducing a lift by a nearest multiple of a shortest vector gives the factor $\sqrt3/2$ at both stages. In a single congruence the map to $(s_k,t_k)$ factors through the projection away from its kernel. Hence nonzero projected vectors have length $\gg_{F,M}D^{1/3}$. Summing (6) with (4) costs $O_{F,M}(R^{2.12}+R^{2+2(1.12)/3})$. For a pair, a shared prime contributes index $\ell^2$ by (1). A nonzero vector of length $O(R^{2.24/3})$ on either kernel line would have its multiplier divisible by the entire other modulus, of size at least $R^{1.08}$. Away from both lines the two nonzero form values have boundedly many eligible divisors and roots. Counting candidate shortest vectors gives $O_{F,M}(L^3)$ choices per dyadic range and aggregate error $O_{F,M}(R^{2+2.24/3})$.

**13–14.** Reduction of a congruence lattice modulo $q$ is surjective because its index is coprime to $q$. Its kernel is $q\Lambda$. The $Z^{14}$ sieve loss is at most $R^{0.014}$, leaving both discrepancy exponents below $2.9$. Only one raw count can be large off the origin on a deleted line. At the origin the cost is $O_F(Z^8R^{2.24})$. In (5) the paired main term therefore includes shared primes. After centering it cancels. The diagonal costs $O_F(MV/H_Z)$ plus fixed-$M$ errors by row 9. Division by $M^2\omega_0^2$ and the value one of the sieve on the starting triples give the uniform first term of (7).

**15–17.** A small product forces a small complex linear factor and a short interval for $s$. For $p\mid W\ne0$, the cubic in $r$ is monic and the $r$ interval shorter than $p$. Removing $g^4\le R^{\epsilon_0/3}$ leaves repeated powers of product exceeding $R^{2\epsilon_0/3}$ in the exceptional primitive value. Since $\lfloor a/2\rfloor\ge a/3$ for $a\ge2$, the extracted $b_1$ is large enough. A prime dividing both $t'$ and $b_1$ would divide $s'$ as well. At a bad prime, two roots agreeing modulo $\ell^{a_0+1}$ have difference quotient of valuation at most $a_0$ by the derivative bound. This gives at most $\ell^{2a_0+1}$ roots for high powers. The projected planar spacing is at least $\sqrt3/2$ times the shortest length. Summing the area, boundary and constant terms gives respective exponents $2-2\epsilon_0/9$, $3/2$ and $3/2+\epsilon_0/12$, up to $o(1)$. The lower exponent of $D_1$ is $1.08-0.001$. The quotient has exponents $3-0.001-1.12$ and $3-1.079$. The original norm cannot have two distinct prime factors above $U$ for large $U$. Each transformation is injective, so summing the losses in (8) over fixed $M$ preserves a power saving.

### Frequencies and locations

**18–20.** Over the relevant dyadic blocks $\sum 1/\log U=O_\delta(1)$, and $\sum U^{-c_2}=o(1)$. Thus $M$ can be fixed before taking $T$ large. The sign in $C$ gives $Bn+C=\operatorname{sgn}(3aW)((3an+b)W-A)$, divisible by $p$. The finitely many exponent intervals have fixed positive widths. The $y$ exponent differs from $\nu$ by at most $\tau+\kappa/10<\nu/2$, and the balanced groups including the extra slot have exponent below $d_0/8$. The ordinary product has exponent at least $1+3\kappa/2-\kappa/5>1+\kappa$. Each slot excludes boundedly many primes because $B=O_{G,M}(T)$, so both reciprocal sums retain positive mass. Solving for the integer auxiliary variable in $Bi=C+pl$ imposes integrality and all the small-prime conditions. Incrementing it by $BQy$ increments $i$ by $D'$, giving (12) with the stated sign. The fourth-power Fourier decay saves $3(8h_*-2\kappa-2h_*)=17.4h_*$ in the tail per tuple, more than needed.

**21–23.** Once $s,t,j$ and the ordered $Q$ slots are fixed, $B$ and the admissible choices for $y$ are independent of $r$. The assignments are indicators because $N/j$ determines $p$. The two real arguments have boundedly many monotonicity intervals. The bounds on $T/(UQY)$ and $R^{\epsilon_0}/T$ give variation $O_\psi(T^\sigma)$ even at the frequency cutoff. Cauchy–Schwarz removes the indicator and the diagonal costs $O(1/Y)$. A common inverse modulo $BQyw$ gives (15) even when $y,w$ overlap. The removed periods are coprime to the complementary one. The test $j\mid N$ and the residue of $N/j$ modulo $B'yw$ are preserved by shifts of $|j|B'yw$ without coprimality between $j$ and $B'$. For every period $q$ removed, $qH\le R$ follows from $q\le T^{d_0/8}$ or $q\le R^{0.01}$ and $R\ge T^{d_0/3}$. Averaging over the translates, then counting the diagonal and the differences of shift indices, gives the displayed periodic inequality. Products of translated weights retain the stated variation since $J$ is bounded.

**24–25.** For every retained prime, $t$ is a unit. The two other roots of the cubic give the same value $-t(u+\gamma^2)$ even when roots coincide. The stated factorization leaves $A/N=-t/(r-t(u+\gamma^2))$ off the excluded residues. All other multipliers are units. Applying one difference to a leading term $c r^{-b}$ gives $-bc\eta r^{-b-1}$. Thus the coefficient in line 286 is nonzero even if some shifted poles coincide. No finite pole has higher order than one and at least one survives. A linear twist preserves it.

I checked [Cochrane and Pinner's manuscript, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf) and the [journal version, Theorem 1.1](https://doi.org/10.1016/j.jnt.2005.04.001). In (1.5)–(1.7) take $g=1$, the prime field, a nontrivial additive character, extension index one, and $b$ distinct linear poles of multiplicity one. Then $1\le b\le2^J$, $L=2b$, and the polynomial part has degree parameter zero or one. Condition (1.12) holds. Formula (1.13) has at most $2b$ terms of absolute value at most $\sqrt\ell$. The additional unit-test exclusions cost at most $2^{J+1}$ terms.

**26–27.** Outside the repeated part of $W$, primes dividing $3a$ cost at most a fixed additional factor $|3a|\operatorname{rad}(|3a|)$. The other excluded first powers divide the fixed primorial or $jz(w-y)\prod u_i$. This gives the displayed estimate for $B_2$. Chinese remaindering works for every linear twist since $B_1$ is coprime to $|j|B_2yw$. The constant raised to $\omega(B_1)$ is subpolynomial by a fixed cutoff. Also $m\ll R^{1.921}T^{4\nu}\le R^{1.92112}$, so the overview's strict upper bound holds eventually. The lower bound $m\gg R^{1.879}$ makes the interval completion loss subpolynomial. After partial summation the $R$ exponent is $(1.921+0.001)/2=0.961$. The claimed $T$ exponent permits slack since $(J_*+4)\sigma+6\nu<7\nu<0.039d_0/3$. Each differencing step takes a square root with diagonal $O(T^{-\sigma})$. One more square root in (14) leaves at least $\sigma/2^{J_*+1}$ of saving. Summing the $O(R^2)$ pairs and boundedly many other choices yields (13). Finally $2\kappa+10h_*-\rho_*=-89.8h_*<0$, which absorbs the logarithmic number of boxes.

**2, 28.** The nonnegative tests give a lower bound for ordinary incidences and an upper bound for extended ones. Appending the extra slot is injective when the original tuple and the extra prime are recorded. Rows with $Z_i>L_0$ therefore carry at most $O(T)/(L_0-m_*-O(1))$ ordinary incidences. On the rest each contributing prime divides $G(-i)\ne0$. Its size bound and $p>T^\delta$ give a bounded number of prime choices, and the remaining slots have boundedly many choices as well. A repeated radical or smooth part would force the radical above $T^{1+\kappa}$ to divide a nonzero difference below $T$.

### Scope

**29–32.** Assigning each prime once gives one family member weight at least $\alpha/k$. Taking extrema over the finite family makes the constants uniform over the assignment. The image of cubing on $\mathbb F_p^\times$ has index at most three and the quotient has exponent dividing three. If 2 and 3 both represent nonidentity classes, they are inverse or equal, making 6 or 12 a cube. None of the four positive integers is a rational cube. The Chinese remainder theorem and the prime sum in the quadratic paper give the claimed mass.

At any such prime a lower-degree relation forces divisibility of a nonzero cubic norm. For a polynomial of height $T^\eta$ the norm has size $O(T^{3\eta})$, ruling out every hit for fixed $\eta<\delta/3$ even if the polynomial changes with the prime. The height exponent chosen in [the quadratic proof, (2)](../quadratic-criteria.md#1-selecting-primes) lies in this range. For one polynomial of height $T^{K'}$, the product of the four norms has magnitude $O(T^{12K'})$, giving at most $12K'/\delta+O(1)$ primes above $T^\delta$. This includes the numerator and denominator ranges in [Lopez's first theorem](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L62-L72). Only that hypothesis is used in the comparison. Finally, any subsequence retaining a fixed positive reciprocal mass would contradict the assumed vanishing ratio by Theorem 1. The ratio forces $T$ to tend to infinity since $f(n,T)\ge1$.

## Adversarial-positive pass

I checked for stronger statements in the project papers, the problem overview, the repository proof records and Lean sources. I found no proof of the general bound in row 1. The installed argument includes both singleton conclusions, the strict divisor threshold, the fixed-family consequence and the full fixed range $0<\eta<\delta/3$ supplied by the norm estimate. In particular the example permits the small polynomial to vary with the prime. The polynomial of arbitrary fixed polynomial height must be common to all the primes it covers, since the product of four norms then depends on that polynomial.

The proof uses irreducibility to exclude zeros of the norm and the binary form, and again to ensure $G(-i)\ne0$. Fixed coefficients control the constants in the ideal count, the exceptional primes, the initial norm multiplier, the transformations and the number of periods. The positive lower exponent bounds the dyadic loss and the multiplicity on each row. The positive mass fixes the number of transformations and gives the lower bound for the weighted tuples. No uniform result for unbounded families follows from the finite minimum in Corollary 2.

## Reconciliation

The installed text reflects the corrected overview bound and both passes' scope checks. I found no outstanding overclaim, underclaim, unsupported hedge or discrepancy between the proof and the completion matrix. No claim relies on a finite computation or Lean dependency. No base commit was supplied for a historical label comparison.

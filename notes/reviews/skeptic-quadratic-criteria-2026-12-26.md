# Math Skeptic audit of the quadratic criteria for Erdős problem #461

**Target** [Quadratic congruences and distinct smooth parts in Erdős problem #461](../quadratic-criteria.md), 26 December 2026, 332 lines. The audited file has SHA-256 prefix `9be43a3b5909ca84`.

**Verdict** CERTIFIED. Theorem 1 and Corollary 2 are **PROVEN** by pen and paper. Both require a positive reciprocal sum of primes on which there is polynomial agreement. The unrestricted bound is **CONJECTURED**.

**Claims audited** 24 groups, all confirmed in the reviewed version. The matrix's Q9 is a formalization task and makes no claim of a Lean proof.

## Claim ledger

Line numbers refer to the linked paper. The stated and supported labels agree in each row. All proofs here are written mathematical arguments. The published input in row 14 and the manuscript input in row 20 are distinguished below.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| 1 | 5–13, 332 | Unrestricted linear bound for arbitrary offsets | CONJECTURED | OK |
| 2 | 19–27, 31–39 | Theorem 1, uniqueness and bounded lengths | PROVEN | OK |
| 3 | 43–51 | Uniform prime reciprocal estimate and retained mass | PROVEN | OK |
| 4 | 52–67 | Exponent ranges, disjoint prime sets and block counts | PROVEN | OK |
| 5 | 69–80 | Product bounds and reciprocal mass of both tuple families | PROVEN | OK |
| 6 | 84–94 | Integral representation and recovery of the selected prime | PROVEN | OK |
| 7 | 96–120 | Residue, Fourier expansion and tail | PROVEN | OK |
| 8 | 122–142 | Box sizes, discarded denominators and interval decomposition | PROVEN | OK |
| 9 | 144–154 | Separation of weights, unit tests and variation | PROVEN | OK |
| 10 | 156–168 | Cauchy–Schwarz and common inverse, including overlapping products | PROVEN | OK |
| 11 | 172–184 | Modular factors and their periods | PROVEN | OK |
| 12 | 188–207 | Shift inequality, repeated differencing and excluded factors | PROVEN | OK |
| 13 | 212–217 | Nonzero Laurent coefficient and simple pole after twisting | PROVEN | OK |
| 14 | 219, 326 | Cochrane–Pinner bound in the stated special case | PROVEN | OK |
| 15 | 221–238 | Complete sums, Fourier completion and partial summation | PROVEN | OK |
| 16 | 240–250 | Repeated square roots, box estimate and the asymptotic (6) | PROVEN | OK |
| 17 | 254–260 | Smooth cutoffs and the extra-prime truncation | PROVEN | OK |
| 18 | 262–269 | Row bounds for both hypotheses and the singleton conclusion | PROVEN | OK |
| 19 | 273–280 | Primitive linear factors and mass split | PROVEN | OK |
| 20 | 280–285, 329 | Lopez's rational agreement input in the exceptional branch | PROVEN | OK |
| 21 | 287–293 | Rational substitution, unaligned primes and large common divisors | PROVEN | OK |
| 22 | 295–307 | Surviving prime factors and the shorter completion modulus | PROVEN | OK |
| 23 | 29, 307 | Corollary 2, including its distinct-value threshold | PROVEN | OK |
| 24 | 311–315 | Root choices, simultaneous failure and limits of the proof | PROVEN | OK |

## Adversarial negative pass

### Quantifiers and selection of primes

**1–3.** The statement in the preamble matches the [corpus question](https://www.erdosproblems.com/461). The two hypotheses specify additional arithmetic data. The estimates below are independent of the size of $n$. For bounded positive integral $T$ there is always one smooth value, enough for the last assertion of Theorem 1 after decreasing $c$.

The binomial coefficient bound on dyadic intervals gives $\vartheta(y)\ll y$, so $\sum_{j\ge2}\vartheta(y^{1/j})\ll\sqrt y\log y$. Rounding the factorial valuations therefore costs $O(y)$. Removing the higher powers and dividing by $y$ gives $\sum_{p\le y}(\log p)/p=\log y+O(1)$. Partial summation between $T^a$ and $T^b$ gives (1) with error $O(1/(a\log T))$. The original lower cutoff exceeds $T^d$. Discarding the top band loses at most $\log(1/(1-d))+o(1)$, leaving the claimed mass. If $\delta\ge 1/2$, hypothesis 2 has no instances.

**4–5.** Write $\theta=1+3\kappa/2-\lambda$. Then $d\le\theta<1$, $1/h\le M<1/h+1$, and the auxiliary exponents lie between $(\theta-\kappa/10)/M$ and $(\theta+\kappa/10)/M$. These bounds imply $dh/3<x_q<2h$. In particular the primes in $\mathcal S$ exceed every possible $|j|\ll T^\eta$ for large $T$. The interval for $\mathcal S$ has fixed positive width for each of finitely many midpoints. Estimate (1) applies throughout.

There is at least one $v$ slot since $\tau< h<\nu$, and their number is at most $M/100$ since $\theta\ge d$. The remaining slots exceed $K$ in number. The largest extended group has at most $M/K+2$ slots, giving the upper exponent in line 75, strictly below $d/8$. The $v$ exponent differs from $\nu$ by less than $\nu/2$. Before the extra prime, the exponent of $D$ is within $\kappa/5$ of $1+3\kappa/2$. The extra slot adds less than $2h$. This verifies all the inequalities in (3). Since $s\le3\sqrt p$, fewer than $4/(dh)$ auxiliary primes divide $s$ for large $T$. The bound for the mass removed at each slot tends to zero with the number of slots fixed. Successive summation gives (4) with ordered multiplicities included.

### Smoothed counting and removal of the prime condition

**6–7.** Pigeonholing gives a nonzero difference of pairs. If its second coordinate were zero, the first would be divisible by $p$ and strictly smaller in absolute value. Thus $1\le s<p$ after choosing the sign. Substitution gives $F(r,s)\equiv s^2G_p(n)\pmod p$. Irreducibility gives $F(r,s)\ne0$, and $|F(r,s)|\le12pT^\eta$ for large $p$. At fixed coefficients the signed quotient $j$ determines $p$ from $r,s$.

For $si=r+p\ell$ the condition on $\ell$ gives $sQv\mid r+p\ell+sn$. This enforces integrality and $Qv\mid n+i$. The remaining divisibility by $p$ follows from $r+sn\equiv0\pmod p$ and $(s,p)=1$. Conversely each multiple counted in (6) yields exactly one such $\ell$. Increasing $\ell$ by $sQv$ increases $i$ by $D$. Dividing $i$ by $D$ gives precisely the plus sign in (7).

The periodized function in line 120 is smooth and locally a finite sum. Substitution $y=(k+x)D/T$ gives the Fourier coefficient $(T/D)\widehat W(zT/D)$, with evaluation at $\Phi$ contributing $e(z\Phi)$. Four integrations by parts give an absolutely summable series. Put $u=T/D$. For $Z=\lfloor T^{8h}\rfloor$, one has $Zu\gg T^{5.8h}$, so
$$
\sum_{|z|>Z} u\,|\widehat W(zu)|\ll_W (Zu)^{-3}\ll_W T^{-15h}.
$$
The number of tuples is at most $(\max D)\sum 1/D$. Hence the tail summed over all tuples is $O_W(T^{1-12.8h})$.

**8–9.** A nonempty box has $U\ge T^d/2$, $V\ge T^{\nu/2}/2$ and $UQV\ge D/4$. In particular $Q_j T^\sigma\le R$ for large $T$. For $a\ge2$ one has $\lfloor a/2\rfloor\ge a/3$. The sum of $3R/b^2$ over $b>T^{\sigma/3}$ gives the claimed saving. Each discarded $s$ costs $O_W(RV)$ at fixed $j$, since the selected prime is determined and the number of orders per $v$ is bounded.

The inequalities defining $I$ cut the real line into boundedly many intervals even for negative $j$. On each interval the real function $p=F(r,s)/j$ stays positive. At fixed $s,j$ and polynomial the selection and representative tests depend only on $r$. The number of allowed orders of $v$ depends on the fixed slots and on $s$. The tests $j\mid F$ and $(p,sQv)=1$ remain in the summand after Cauchy–Schwarz. Thus there is no inverse of a nonintegral or nonunit value.

For $x=T/(pQv)$ and $y=r/(spQv)$ we have $x=O(1)$ and $y=O(T^{\sigma-1})$. Each has boundedly many monotonicity intervals, so the same bounds hold for their variations. The derivative of $\widehat W$ is bounded by $2\pi\int |uW(u)|\,du$. Applying the product rule to $x\widehat W(zx)e(zy)$ gives the required $O_W(T^\sigma)$ variation, uniformly for both signs of $z$.

**10–11.** Cauchy–Schwarz in $r$ costs $O(R)$ in the square. The diagonal then contributes $O(1/V)$ after normalization. On the joint units an inverse modulo $sQvw$ reduces to both original inverses. The difference of the two phases has numerator $z(w-v)(-r-sn)\bar p_{sP}$ as in (13). This computation also holds if some prime divides both $v$ and $w$.

The factors $Q_j$ are pairwise coprime and coprime to $vw$. All these moduli are coprime to $sj$. The entire block $vw$ can be used as one modulus, including prime squares. Integrality and the quotient modulo $s$ are preserved when $r$ increases by $|j|s$. For $\ell\parallel s$ coprime to $Aj$, the local inverse is $j\bar A_\ell\bar r_\ell^2$ on the units. Multiplication by $-r-sn$ and the Chinese remainder multiplier gives exactly the negative coefficient in (14). After extracting the good primes, the other test has period $|j|s_2$ by the same polynomial expansion. No inverse of $j$ modulo $s_2$ is needed.

### Cancellation and completion

**12–13.** The translated support in (15) has length $O(R)$. Expanding after Cauchy–Schwarz gives $L$ diagonal terms and at most $L$ pairs for each displacement. After each application the other periodic factors retain their periods and the support is still an interval. Products of the at most $2^K$ smooth translates have variation $O_{K,W}(T^\sigma)$. The excluded first powers in $s$ divide the product of the primes up to $K$ times $Ajz(w-v)\prod k_b$. The squarefull part contributes at most $T^\sigma$, proving (16).

At every retained prime the shifts are nonzero. The leading term of $\Delta_a(r^{-m})$ at infinity is $-ma r^{-m-1}$ for $1\le m\le K<\ell$. The resulting coefficient $(-1)^K K!\prod a_b$ cannot vanish. The sum of the translated reciprocal functions has at most simple finite poles, even if some translations coincide. A nonzero rational function tending to zero at infinity must have at least one finite pole. Any added linear twist preserves it.

**14.** I checked [Cochrane and Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf), in particular (1.5)–(1.7), (1.12) and (1.13). The [published article](https://doi.org/10.1016/j.jnt.2005.04.001) concerns mixed and pure additive sums. Here $g=1$, the field is prime, the additive character is nontrivial and the extension index is one. The polynomial degree parameter is zero or one, and each denominator factor is linear with multiplicity one. With $m_0$ poles this gives $L=2m_0$ in their notation. Their formula has at most $2m_0$ terms of modulus at most $\sqrt\ell$. This covers every linear twist. There are at most $2^K$ additional excluded points, costing $O_K(1)$.

**15–16.** The complete sum factors because $(s_1,|j|s_2vw)=1$. The remaining factor is bounded by its length. For fixed $K$ the product of the constants at the good primes is $T^{o(1)}$, as seen by splitting at the cutoff in line 227. On any subinterval the normalized Fourier coefficient of the interval at zero is $O(R/m)$ and the coefficient at $1\le a<m$ is $O(1/\min(a,m-a))$. This gives the completion cost in line 229, also for intervals longer than a period. Since $m\ge RT^{-\sigma}$ and $\log m=O(\log T)$, completion and partial summation cost at most $O_W(T^{2\sigma})$ together.

After division by $R$, (18) has exponent at most
$$
-d/4+(K/2+3)\sigma+5\nu+2\eta+o(1)<-\sigma.
$$
Indeed $(K/2+4)\sigma<d/10000$, $5\nu=d/20$ and $\eta<d/10000$. Each use of (15) replaces a normalized bound $B$ by $O_{K,W}((T^{-\sigma}+B)^{1/2})$. The diagonal in (12) is smaller than the resulting $T^{-\sigma/2^K}$. One further square root gives saving $\sigma/2^{K+1}=16\rho$. The discarded $s$ give a stronger saving. Summing over $O(T^\eta)$ choices of $j$ leaves more than $\rho$.

There are $O(\log^2 T)$ boxes per choice of the ordered $Q$ slots. Their reciprocal sum over $Q$ is bounded by a fixed power of the auxiliary prime harmonic sum. The frequency and polynomial counts cost $O(T^{8h+3\eta})$. The exponent saved in line 248 is $\rho-2\kappa-10h-3\eta>29h$, enough to absorb the logarithms. Together with the Fourier tail this proves (6) uniformly in $n$.

### From incidences to rows

**17–18.** The lower smooth weight counts only rows in the desired interval and the upper weight covers all of them. The two inequalities use different tuple families, as required. The extra prime has a specified slot, so deleting it recovers a unique ordinary tuple. For $B_0>M+4/(dh)$,
$$
\sum_{Z_i>B_0} I_i\le\frac{\sum_i J_i}{B_0-M-4/(dh)}.
$$
Taking $B_0$ sufficiently large retains a positive multiple of $T$ incidences. Each surviving anchor admits at most $B_0^M$ ordered choices.

For the common polynomial, every active prime divides $G(-i)\ne0$, which gives $A_i\le(2+\eta+o(1))/d$. For varying polynomials, the reciprocal lcm sum is bounded by the prime harmonic sum plus its square. There are at most $T$ pairs by the cutoff. Thus $\sum_i A_i^2\ll T$ in both cases. Cauchy–Schwarz gives a positive multiple of $T$ rows. Each such row has a squarefree divisor $D\ge T^{1+\kappa}$ supported on primes below $T$. Repetition of its radical or its smooth part would force $D$ to divide a nonzero distance smaller than $T$.

### Linear factors and the cited rational theorem

**19–20.** The selected primes exceed the height, hence also the content. The rational root theorem bounds the numerator and denominator of a primitive factor when the constant coefficient is nonzero. Extracting $X$ handles constant coefficient zero, and removing the content of a linear polynomial gives the same bounds. A nonzero constant cannot receive a selected prime. Splitting by class retains at least half the original mass. All these primes are at most $\sqrt T$, so the same $d$ works.

The averaging strategy in line 37 is attributed to [Javi Lopez, *Distinct smooth components from agreement in any fixed prime exponent range*](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex), dated 22 December 2026. The explicit invocation in line 285 matches the [first theorem in Section 1](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L62-L72). Use $K=2$, $\delta'=dh/3$, mass $\beta/2$ and the reduced fraction from (19). The conclusion is a linear number of distinct restricted radicals of size at least a fixed positive multiple of $T$.

I checked the manuscript argument in the range needed here. In its notation $H=bT$ since $|a|\le T^\eta<T$, so $\gamma=0$. Lines 94–105 and 143–172 give the reduction to a fixed product length and a subsequence. Lines 212–289 and 312–435 give the mixed count when an unaligned subband is available or the denominator has positive limiting exponent. In the former estimate one unaligned prime gives a power saving by the fourth-moment bound. With all three auxiliary primes aligned and positive denominator exponent, removing large common divisors leaves a Ramanujan sum bounded by the gcd of the coefficient and the denominator. The size conditions absorb the incomplete periods and the smooth variation. The nonzero linear values bound row multiplicity.

For the remaining case, lines 439–548 compare the small-prime products in the interval and the linear progression. The two Bonferroni truncations have summable relative error over the bands. With truncation exponent $B$ and progression length $L$ the total rounding error is $O((1+\log\log y)y^{3B}/L)$, negligible for the chosen small power $y$. The products are exchangeable in the independent model. The aligned divisors have bounded multiplicity on nonzero rows. Removing the negligible unaligned mass and bounding the mean logarithmic loss from repeated factors gives the required radical threshold. This checks the manuscript input as a written proof.

**21–23.** When (20) fails, the unaligned auxiliary primes have reciprocal mass at least $\beta/2$ for every fixed fraction. Only the $v$ slots need this restriction. Substituting $r=-a$, $s=b$ gives the numerator $z(w-v)(a-bn)$ in the modular phase. The sum is over the anchor variable directly, without the quadratic identity (5). The smooth factor again has variation $O_W(T^\sigma)$ since $|r|/s\le T^\eta$. For $D_0=T^{\nu/4}$ the number of discarded pairs is at most $\sum_{m>D_0}\lfloor2V/m\rfloor^2\ll V^2/D_0$, including the diagonal.

The squarefree product $v$ loses at most $\gcd(v,w)|z|\prod k_j$ when forming $g$. Since $(K+1)\sigma\le\nu/20$, one gets $g\ge T^{\nu/5}$. Each prime of $g$ is unaligned, divides no shift and occurs once in $bvw$. The preceding simple-pole estimate applies. The normalized completion bound is $O_W(T^{\sigma-\nu/10+o(1)})$ since $\eta+4\nu<d$. This saves more than $\sigma$. The discarded pairs are also within the required bound. There are $O(T^{2\eta})$ fractions. The distinguished extra slot remains free of the alignment restriction. This justifies both counts and the truncation. Distinct restricted radicals force distinct smooth parts. The weaker common threshold in Corollary 2 is necessary in general, as $G_p=X$ and $n=0$ allow all primes to align while $R_T(i)\le T$.

## Adversarial positive pass and scope

**24.** For $p\equiv1\pmod4$, inverse pairing in the nonzero residues and pairing $x$ with $-x$ give the displayed square root of $-1$. The two roots are distinct and the Chinese remainder theorem permits independent choices. In the opposite example, removing powers of $X$ from a nonzero polynomial leaves an integer constant coefficient of absolute value between 1 and $T^\eta$. The integer $-r$ cannot be a root. The bound $3T^{\eta+d/2}<T^d$ then excludes every prime in the indicated range. The same pair $(r,1)$ can therefore correspond to arbitrarily many primes. The example satisfies Lopez's rational criterion with $a=-r$, $b=1$ and any fixed mass smaller than $\log(1/\delta)$ for large $T$. The implications of Theorem 1 and Corollary 2 preclude a sequence with $f(n,T)/T\to0$ from satisfying either hypothesis infinitely often at fixed parameters.

The positive pass found two useful consequences of the displayed estimates.

* **PROVEN** by the calculations for groups 7 and 16, the error in (6) is $O_W(T^{1-12h})$. The paper uses only the stated $o(T)$.
* **PROVEN** by groups 17–18, the same large-divisor conclusion holds for varying irreducible quadratics throughout the full band if one also assumes $\sum_i A_i^2\le C T$ for the chosen prime set. The lower bound then depends on $C$. Restricting the set to one exponent interval only decreases each $A_i$. The argument gives no such uniform second moment for unrestricted assignments above $\sqrt T$.

The current text keeps the quadratic representation out of the rational branch, restricts the content argument to selected primes and specifies split simple poles in the character-sum bound. The updated labels of Q1–Q8 match the evidence. Q9 records potential Lean work and Q10 remains open. No further changes are required for certification.

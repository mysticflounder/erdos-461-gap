# Math Skeptic audit of the large-denominator criterion

**Target** [Larger denominators in the rational agreement criterion for Erdős Problem #461](../large-denominators.md), 235 lines, SHA-256 `2c6b3d53b35edd3a40324e29dde7c13785e141de0af568b7ff8151f8881a3389`.

**Date** 2026-12-26

**Verdict** CERTIFIED

**Claims audited** 19 groups, all confirmed in the reviewed version. The separator between the two alternative hypotheses was corrected in the draft.

## Summary

**PROVEN (pen and paper).** Theorem 2 gives a positive proportion of positions with radical greater than $T$ under (2) and either (3) or (4). Theorem 1 combines case (3) with the agreement theorem of Lopez to obtain linearly many distinct radicals of size at least $cT$ throughout the range (1). The distinction between the two conclusions is necessary in the proof. The unrestricted interval problem remains **CONJECTURED**.

## Claim ledger

Locations refer to the target. P means PROVEN by pen and paper and C means CONJECTURED.

| ID | Lines | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | 5–13, 231–235 | Status of the unrestricted question | C | C | Confirmed |
| 2 | 15–28 | Agreement, distinct radicals and the implication for smooth components | P | P | Confirmed |
| 3 | 30–46 | Two sufficient height conditions, either one used with (2) | P | P | Confirmed |
| 4 | 48–60 | Comparison with earlier criteria and the numerical band | P | P | Confirmed |
| 5 | 64–76 | Weyl estimate and passage to induced characters | P | P | Confirmed |
| 6 | 78–80 | Partial summation, functional equation and Gauss sum | P | P | Confirmed |
| 7 | 84–94 | Parameter bounds in both cases | P | P | Confirmed |
| 8 | 96–102 | Disjoint groups, unique products and lower reciprocal mass | P | P | Confirmed |
| 9 | 104–109 | Positive support after choosing the sign | P | P | Confirmed |
| 10 | 111–125 | Uniform Mellin bounds | P | P | Confirmed |
| 11 | 129–135 | Character expansion on the units | P | P | Confirmed |
| 12 | 137–147 | Principal contribution and uniform relative error | P | P | Confirmed |
| 13 | 149–165 | Mean squares without residue collisions | P | P | Confirmed |
| 14 | 167–172 | Inversion and both contour shifts | P | P | Confirmed |
| 15 | 174–178 | Error under (3) | P | P | Confirmed |
| 16 | 179–185 | Error under (4) | P | P | Confirmed |
| 17 | 187 | Multiplicity and the conclusion of Theorem 2 | P | P | Confirmed |
| 18 | 191–200 | Uniform trimming and the finite exponent split | P | P | Confirmed |
| 19 | 202–205 | Parameters of the two branches and conclusion of Theorem 1 | P | P | Confirmed |


## Adversarial pass

**PROVEN (pen and paper), groups 5–6.** I checked the conductor restriction in [Petrow and Young, Theorem 1.1, preprint v3](https://arxiv.org/pdf/1908.10346v3#page=1) ([journal record](https://doi.org/10.1215/00127094-2022-0069)). The hybrid Weyl estimate holds for primitive characters of arbitrary conductor. For an imprimitive nonprincipal character the inducing character is also nonprincipal. The extra factors in [DLMF (25.15.4)](https://dlmf.nist.gov/25.15.E4) have product of absolute values at most $2^{\omega(b)}\le\tau(b)\ll_\nu b^{\nu/2}$ on both lines. The divisor estimate follows by bounding $j+1$ by $p^{j\nu/2}$ for large primes and absorbing a bounded factor at each remaining prime.

On the lower line put $Q_*=q(1+|t|)$ for the primitive conductor $q$. Cutting at $Q_*$ on the reflected line gives $O_\nu(Q_*^\nu)$ from the initial segment and $O_\nu(q(1+|t|)Q_*^{\nu-1})$ from the tail. Primitivity forces the finite Fourier transform to vanish at nonunits by twisting by a unit congruent to $1$ modulo the corresponding proper divisor of $q$. Parseval then gives Gauss sum modulus $\sqrt q$. In [DLMF (25.15.5)](https://dlmf.nist.gov/25.15.E5), [vertical Stirling](https://dlmf.nist.gov/5.11.E9) cancels the possible exponential growth for either parity. The power left over is $Q_*^{1/2-\nu}$, with bounded $t$ covered by continuity of the gamma factor. This proves the claimed estimate after induction.

**PROVEN (pen and paper), groups 7–10.** The extreme choices of $a$ and $b$ matter. In (3), $b\le T^{3/4-\eta}$. In (4), $H\ge bT$ and $D\ge T^{1+\eta}$ give $b\le T^{1-2\eta}$. Since $P^{r-1}\le b$, both give $D\le bP\le bT^{1-\theta}$. A greedy split overshoots each threshold by at most $T^{-(1+\eta)/r}$. Disjoint groups ensure that a product of chosen primes recovers its factors and is squarefree. Coprimality of $a,b$ excludes any agreeing prime dividing $b$.

The signed support lies between $M-5bT/16$ and $M-3bT/16$. Its lower end is at least $3M/8$ even if the original interval straddles zero. The congruence forces an integer index strictly between $0$ and $T$. On this support each derivative in $\log y$ costs at most a factor of order $\Lambda$. Four integrations by parts suffice in (10), since $\Lambda\ge1$ and $b\Lambda=H/T$.

**PROVEN (pen and paper), groups 11–16.** Nonunit terms vanish on both sides of the character expansion. For the principal character, summation over each step $uve$ costs at most the total variation of $w$, uniformly even for steps longer than the support. The relative error for each pair is therefore $O_w(\tau(b)^2uv/(bT))=o(1)$. This permits summation over the entire set of pairs. For the other characters, the distinct residues needed for the two mean squares hold separately in $[1,b]$. Cauchy gives $1+\log b$ on the critical line and at most $\sqrt{P P^{r-1}}=\sqrt D$ on the lower line. No distinctness of the products modulo $b$ is needed.

The smooth support permits [Mellin inversion](https://dlmf.nist.gov/2.5.E2) and absolute summation on the initial line. Nonprincipal partial sums are bounded by $b$, giving holomorphy and polynomial growth throughout the strip used. The horizontal integrals vanish for fixed $T$. With $\nu=\theta/20$, substitution in (3) gives an error bounded by a constant times $(\log T)T^{1-2\eta/3+\nu}$. In (4), $H\le T^2$ gives the factor $H^\nu(H/T)^\nu\le T^{3\nu}$ and the remaining factor is $\sqrt{DH/T}\le T^{1-\eta/2}$. Both bounds are $o(T)$.

## Positive pass and scope

**PROVEN (pen and paper), groups 2–4 and 17.** Each contributing index has $0<|a+bi|\le 2T^2$. Since every selected prime is at least $T^{(1+\eta)/r}$, only $O_r(1)$ of them can divide this integer. Each selected subset determines at most one triple, and the weight is at most one. Consequently the lower bound for the count gives linearly many indices. Agreement transfers divisibility to $b(n+i)$ and hence to $n+i$. The product $uv>T$ divides $R_i$, which precludes repetition at another index. Distinct radicals give distinct smooth components.

For the example at line 58, $p^2\ge T^{1.04}$ and $HD\le T^{1.8+1.10}<T^{2.97}$. In (5) the choice $k=1$ misses the lower endpoint and $k\ge2$ exceeds the upper endpoint. The comparisons with the [common-intercept](../large-prime-lines.md), [varying-intercept](../varying-intercepts.md) and [affine band](../affine-band.md) hypotheses concern the supplied data. They make no exclusion claim about other possible agreements for the same start.

**PROVEN (pen and paper), groups 18–19.** By [Gap dispersion, Lemma 2](../gap-dispersion.md#1-prime-sums-a-sieve-estimate-and-the-scale-of-the-gap), the reciprocal mass of each discarded interval after intersection with $[\delta,1]$ is $O_\delta(\xi+1/\log T)$, including the possible endpoint contribution $T^{-\delta}$. Since $k=\lfloor1/x_p\rfloor$, one has $1/2<kx_p\le1$ and $(k+1)x_p>1$. The surviving primes supply one branch with mass at least $\alpha/(4K_0)$. In the upper branch the trimmed inequalities give precisely the window required by [Lopez, Theorem 2](https://github.com/Javilop/erdos-461-smooth-components/blob/main/paper.tex#L81-L93), with $K=2$, the fixed integer $k$, and margin $\xi$. In the lower branch $r=k+1\ge2$ and $\eta=\min(\xi,\epsilon)$ give (2) and (3). Taking the minimum constant and maximum threshold over finitely many branches is valid. The shift at $n=0$ preserves every prime divisibility test involved.

**CONJECTURED, group 1.** The completion matrix reflects these dependencies. This audit certifies the two conditional statements on paper. Lean formalization and the general lower bound remain open.

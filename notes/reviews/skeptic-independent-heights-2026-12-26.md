# Math Skeptic audit of independent start heights for Erdős #461

- **Target** [docs/461/independent-heights.md](../independent-heights.md)
- **Date** 2026-12-26
- **Verdict** CERTIFIED
- **Claims audited** 13 confirmed, no label changes required

## Summary

**PROVEN (pen and paper).** The two average bounds hold with $a$ and $u$ fixed as stated. The completion matrix correctly separates the published input, the paper deductions and the outstanding formalization work. The estimate in Lemma 4 concerns limiting probabilities. The error in Lemma 3 is uniform in the row and threshold. Neither theorem bounds the minimum over the starts.

## Claim ledger

Line numbers refer to the target. All PROVEN entries are pen-and-paper results, including the published input H2.

| ID | Lines | Claim | Stated and supported | Verdict |
|---|---|---|---|---|
| Q | 5–13, 185 | Uniform linear lower bound in the original question | CONJECTURED | OK |
| U | 40 | Comparison with the upper construction | PROVEN | OK |
| H1 | 15–28, 166 | Simultaneous realization and uniqueness at the cutoff | PROVEN | OK |
| H2 | 47, 167 | Axler's estimate for $\vartheta$ | PROVEN | OK |
| H3 | 42–47, 168 | Prime counting and uniform reciprocal sums | PROVEN | OK |
| H4 | 55–76, 169 | Cutoff, square errors and cofactor decomposition | PROVEN | OK |
| H5 | 53–78, 170 | Lemma 3 and uniform convergence in (3) | PROVEN | OK |
| H6 | 82–94, 171 | Recursion and bounds (4) | PROVEN | OK |
| H7 | 82, 96–127, 172 | Bounds (5) for the limiting probabilities | PROVEN | OK |
| H8 | 131–133, 173 | First moment and the ordered pair condition | PROVEN | OK |
| H9 | 135–146, 174 | Conditional majorant and (6) | PROVEN | OK |
| H10 | 148–158, 175 | Numerical estimates and error absorption | PROVEN | OK |
| H11 | 22–36, 135–158, 176, 183 | Theorem 2, its specialization to Theorem 1 and both lower limits | PROVEN | OK |

## Findings from the negative pass

**U, PROVEN (pen and paper).** The [upper construction](../upper-bound.md), lines 15–23, has a negative term of order $1/\log\log T$ dominating its smaller errors. Lines 92–116 and 146–157 of that proof choose the large-prime residues separately from the averaged window. Its split varies with $T$. For fixed $a<1$ here the gain $(-\log a)/200$ is positive. This comparison does not transfer the hypotheses on residues between the two arguments.

**H2–H3, PROVEN (pen and paper).** [Axler's journal Theorem 1, (1.4)–(1.5)](https://math.colgate.edu/~integers/s52/s52.pdf) and [preprint Theorem 1.1](https://arxiv.org/abs/1703.08032) both give the two sides of $\vartheta(y)=y+O(y/\log^3 y)$ for sufficiently large $y$. I checked the two versions separately. In the [upper-bound proof](../upper-bound.md), lines 59–82, partial summation gives $\pi(y)=y/\log y+O(y/\log^2 y)$. The reciprocal sum then has endpoint errors $O(1/\log b)$ and integrated error bounded by a constant times $\int_b^\infty dt/(t\log^2 t)=1/\log b$. This verifies uniformity in $c\ge b\ge3$ after enlarging the constant on a bounded initial interval. See also the [earlier audit](skeptic-upper-bound-2026-12-26.md), lines 23–28.

**PROVEN (pen-and-paper), H1, H4 and H5.** One finite modulus per prime fixes every valuation in its positive window. Two positions with the same label at least $T$ would have a nonzero difference below $T$ divisible by that label. If $T$ is prime and $a=1$, its extra divisibility costs at most $1/T+O(T^{-u})$ per row. Above $z$ the square estimate is summable, with at most $O_{u,a}(1)$ prime factors and therefore bounded subset weights. The strict inequality at the cofactor cutoff is valid even at $z^2=T$, because two omitted factors each exceed $z$. For $x=1$ the cofactor is always at least 1 and (3) has zero length.

For each fixed length, fixing all primes except the last costs a bounded product of reciprocal sums. The last contributes $O_a(T^u/(D\log T))$ choices when $3T^u/D\ge z$, and zero otherwise. This absorbs the rounding error uniformly over rows, even with an extra distinguished prime. In the limiting product measures every strip boundary is a hyperplane of measure zero. A finite grid of strip centers bounds the moving strip error uniformly in $x$ since the projected measure has no atoms. The extra prime integrates to $\log\max(1,\lambda-v)$, with $0\le\lambda-v\le t\le2$. No uniformity as $u$ grows is needed.

**PROVEN (pen-and-paper), H6 and H7.** Multiplying by the sum of the convolution coordinates cancels one denominator in each summand. Symmetry replaces $k/k!$ by $1/(k-1)!$. The stated extremum at $7/4$ and the bounds propagated from $3\omega(3)$ give (4). For $x\ge a$, the left endpoint in (3) is at least $\lambda-t+1\ge2-d$ and $\rho\le1$. This gives the second part of (5). When $\lambda\le t+1$, any exceptional prime must be at most $3z$. Its reciprocal mass and the total rounding error tend to zero. At $\lambda=3$ the closed limiting triple region is a singleton. Differentiating the pair integral yields the stated derivative, continuous through $\lambda=2$. In the variable $s=\lambda-1$, for $s<1$ the slope of the derivative is at most $-1/4$. Above 1 its first summand is $-1/[s(1+s)]\le-1/6$ and the other is negative. Integration through the corner therefore gives $d/10+d^2/12$.

**PROVEN (pen-and-paper), H7.** For $1<b<4/3$, $\rho$ is Lipschitz on the integration range, so its corner causes no extra term. Since $\rho'\le0$, the integral is at most $(\rho(t)-1)/2$. The derivative bound becomes $1/14-\rho(t)/4<-1/280$. At $b=1$ the left derivative is positive. Lines 117 and 122 use continuity, avoiding a two-sided derivative there.

The tangent gives $25H(2)\ge25h+16(2-2h)-4(9/4-2h)=23+h$. The first three terms for $h$ sum to $842/1215>0.693$, and the remainder is at most $1/6804$. Thus
$$
D(2)>\frac{23693}{25000}-\frac{4(3-2\cdot0.693)}7
=\frac{4451}{175000}>\frac1{40}.
$$
For $t\ge7/4$ the excess is below $0.035\cdot5/7=1/40$. For $t\le7/4$ the derivative supplies the additional $3(4/7-4/11)/40>0.01$. The logarithm comparisons in lines 94 and 127 follow by direct substitution in the displayed polynomial bounds for the exponential.

**PROVEN (pen-and-paper), H8 and H9.** The unconditional first moment uses the uniform row to average arbitrary fixed residues. For distinct ordinary sets independence holds after fixing the row. Within a set the rounding error summed over partners of a fixed $p$ is $O_a(1/(p\log T))$. Every $p$ belongs to one set, avoiding any factor depending on the number of sets. In the extension, conditioning on the row and upper hits preserves the law of $B$. Higher powers may only increase the product. The uniform error enters once on rows with zero or one hit. For $N\ge3$, replacing each $F_x$ by $F_0$ in the term with nonpositive coefficient gives exactly $F_0$ as a lower bound on the majorant. The symmetric nonnegative continuous pair kernel admits (2), with factor $1/2$ converting ordered pairs to unordered pairs.

**PROVEN (pen-and-paper), H10 and H11.** The extended $G$ has increasing derivative up to the zero plateau. For $d>1/4$ the margin after dividing by $d$ is at least
$$
0.545(1/10+1/48)-0.455/7=41/48000.
$$
Bounded continuous test functions preserve the pair error bounds of Lemma 5, and uniformity in Lemma 3 allows a single error after averaging over the rows. The chord gives $(4/7)(1/2+1/3)r^2$. Integrating the logistic derivative estimate and multiplying by $C$ gives the polynomial as printed. At $r=0$ the improvement vanishes, as allowed by (1).

## Positive pass and label drift

**PROVEN (pen-and-paper).** In [independent-heights.md, line 158](../independent-heights.md), the author writes “The parenthesis is below $-1/200$ by $0.693<h<0.7$ and $0\le r<0.7$, using the lower bound on $h$ in the negative term and the upper bounds in all positive terms.” These bounds give
$$
-0.193+0.225(0.7)+0.49/24+0.343/48=-127/16000.
$$
Thus the coefficient $127/16000$ is also available in (1). The choice $1/200$ is a valid specialization.

## Scope and completion matrix

**Q, CONJECTURED.** The uniform lower bound in [the corpus question](https://www.erdosproblems.com/461) concerns every start.

**H11, PROVEN (pen and paper).** The lower limits at line 183 follow by taking a lower limit in (1) for each fixed pair of parameters. The joint-law extension requires independence of the upper residues from $B$ and condition (2). The exceptional choices mentioned at lines 13 and 185 are outside what this expectation estimate controls.

The promoted argument preserves the estimates and endpoint conventions in the audited draft. The amended line 82 reads “The function $\omega$ satisfies (4), and the limiting probabilities $F_x$ in (3) satisfy (5) below.” This wording keeps the exact bounds on $F_x$ separate from the finite-$T$ errors. The ordered pairs at lines 30–36 agree with the conversion at lines 139–144.

Rows H1–H11 at lines 166–176 match the ledger. Lines 162 and 177–179 classify H2L, H3L and HL as open formalization work. None is a premise of a paper result. No changes are required for certification.

# Logarithmic gaps for distinct smooth components in short intervals (Erdős Problem #461)

Problem page: https://www.erdosproblems.com/461

For $1 \le i \le T$ let $X_i = s_T(n+i)$ be the part of $n+i$ supported on primes strictly below
$T$, with multiplicity, and let $f(n,T)$ be the number of distinct values among $X_1, \ldots, X_T$.
Erdős Problem #461 asks whether $f(n,T) \gg T$ uniformly in $n$ and $T$. The paper in this
repository proves a restriction on sequences along which that bound would fail. Take $I$ uniform on
$\{1, \ldots, T\}$. If $f(n,T)/T \to 0$ and $\log X_I / \log T \to 1$ in probability, then for every
fixed $K > 0$ the probability that $\log(T/X_I) \le K (\log\log T)^2$ tends to zero. Consequently the
value at a uniform position occurs more than $\exp(K(\log\log T)^2)$ times with probability tending
to one, and from any sequence with $f(n,T)/T \to 0$ one can select quotient intervals on which the
gap $G$ satisfies $G/\log M \to 0$ and $G/(\log\log M)^2 \to \infty$ in probability, where $M$ is
the new length. The uniform linear bound itself remains open.

## Status

- **Manuscript.** **PROVEN** by pen and paper. *Logarithmic gaps for distinct smooth components in
  short intervals* proves the normalized gap theorem, its multiplicity consequence, and the
  quotient selection that applies it to any sequence with $f(n,T)/T \to 0$.
- **Linear bound.** The unrestricted linear lower bound $f(n,T) \gg T$ is **CONJECTURED**.
- **Lean.** The Lean development does not prove the main theorem outright. In Lean the profile
  estimates and the discarded incidence mass bound are explicit hypotheses. The checked deductions
  use no admitted proofs and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## The paper

[`paper/erdos-461-gap.pdf`](paper/erdos-461-gap.pdf) (61 pages). The LaTeX source is
[`paper/erdos-461-gap.tex`](paper/erdos-461-gap.tex) with the files it inputs. To rebuild:

```bash
cd paper
latexmk -pdf erdos-461-gap.tex
```

Section 2 of the paper discusses related work. A literature search on 26 December 2026 found no
proof or counterexample for the unrestricted bound and no source stating the normalized gap theorem.
The search was not exhaustive, and we make no claim of priority. If you know of earlier work, please
open an issue.

## Lean formalization

Lean v4.37.0 and mathlib v4.37.0. The library `Erdos461` (29 files, about 7,500 lines) is in
[`Erdos461/`](Erdos461/), with root [`Erdos461.lean`](Erdos461.lean).

The headline theorems are stated in
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean), which imports mathlib
only and restates every definition they use. It is the one Lean file to read.

| Headline theorem (`Erdos461/…`) | Hypotheses | Conclusion |
|---|---|---|
| `gapEscapes_of_selected_profile_and_discarded_mass` (`Reduction.lean`) | the sequence is normalized (`T → ∞`, $f(n,T)/T \to 0$, $\log X_I/\log T \to 1$ in probability); for each window $M$, tolerance $\varepsilon$ and mass parameter, the selected divisor family satisfies the interval-mass estimates `ProfileEstimates`, and its discarded ordinary incidence mass in $[-M, 0]$ is eventually at most $\varepsilon$ | `GapEscapes`: for every $K > 0$, $\mathbb P(\log(T/X_I) \le K(\log\log T)^2) \to 0$ |
| `multiplicity_tends_to_one_of_gapEscapes` (`Multiplicity.lean`) | `T → ∞` and `GapEscapes` | for every $K > 0$, the value $X_I$ occurs more than $\exp(K(\log\log T)^2)$ times with probability tending to one (Corollary 2) |
| `exists_quotients_with_gap_limits` (`QuotientGap.lean`) | $f(n,T)/T \to 0$; the finite weighted quotient estimate `HasWeightedQuotients` holds eventually for every $\varepsilon > 0$; the normalized gap statement `NormalizedGapStatement` | quotient intervals by squarefree $d$ with $\log(T/d)/\log T \to 1/2$, distinct count $o(T/d)$, and both gap limits of Corollary 3 |

`ProfileEstimates` collects the interval-mass estimates used in Section 3 of the paper. In the
paper they are supplied by transfer, signed cancellation, sparse counting and shifts (Appendices
D to I). The first headline theorem is derived from `gapEscapes_of_transfer_and_capture` and also
discharges the prime-hit and small-part terms of the capture loss, so only the discarded mass
remains as a capture hypothesis. Section 2 of the paper names the three headline theorems.

What is checked and what remains, by part of the paper:

| Part of the paper | Lean result | Outstanding proof obligation |
| --- | --- | --- |
| Smooth components and exceptional rows (§1) | [`Basic.lean`](Erdos461/Basic.lean) checks the strict prime cutoff, multiplicity and exact progression counts. | |
| Prime sums and rough divisor weights (App. A) | [`WeightedPrimeSums.lean`](Erdos461/WeightedPrimeSums.lean) proves bounded error for the log-weighted prime sum and error of order 1/log u for the reciprocal sum on (u,v]. [`RoughWindow.lean`](Erdos461/RoughWindow.lean) and [`RoughWindowPrimeBounds.lean`](Erdos461/RoughWindowPrimeBounds.lean) prove the rough divisor window bound with an absolute constant. | The thin-bin comparisons use a stronger prime number theorem remainder. |
| Quotient selection (App. B, Corollary 3) | [`NormalizationRestriction.lean`](Erdos461/NormalizationRestriction.lean) checks progression length and label recovery. [`QuotientDistinctCount.lean`](Erdos461/QuotientDistinctCount.lean) derives weighted distinct-count decay from coverage and moment bounds. [`NormalizationAveraging.lean`](Erdos461/NormalizationAveraging.lean) checks first moments and the Hölder bound for the weighted logarithmic deficit. [`NormalizationSelection.lean`](Erdos461/NormalizationSelection.lean) proves diagonal selection from finite cost bounds. [`QuotientGap.lean`](Erdos461/QuotientGap.lean) deduces the two gap limits from weighted quotient existence and the normalized gap theorem. | Establish coverage and moment bounds for the actual squarefree divisor family and assemble its weighted cost estimate. |
| Selected divisors (§3.1, App. E) | [`TransferFamily.lean`](Erdos461/TransferFamily.lean) constructs the finite pool with distinguished primes and reserved batches. | Construct the retained prime sets and prove asymptotic transfer. |
| Inverse sieve (App. C) | [`InverseInterpolation.lean`](Erdos461/InverseInterpolation.lean) proves exact vanishing from modular agreement with sampled zeros and the integer height bound. | Construct the sample and polynomial, complete the coverage argument, and prove the progression criterion. The criterion uses López’s rational agreement theorem and the Cochrane–Pinner rational character-sum estimate. |
| Progressions and independent marks (App. D) | [`CRTTransfer.lean`](Erdos461/CRTTransfer.lean) checks joint inclusion, exact-pattern comparisons and truncated inclusion-exclusion. [`SubsetMoments.lean`](Erdos461/SubsetMoments.lean) checks the signed even-moment expansion and its integral. | Bound the summed errors and the individual moment terms, and prove the Poisson comparison. |
| Crowding (App. F) | [`Crowding.lean`](Erdos461/Crowding.lean) checks the deficient index, progression summation and mesh iteration. [`FailedAssignment.lean`](Erdos461/FailedAssignment.lean) checks largest failure, subset completions and the deduction from the trimmed mesh estimate. | Prove the signed estimate on the trimmed progressions, the discarded mass bound and the typicality and activity estimates. |
| Signed sums and sparse positions (App. G, H) | [`Signs.lean`](Erdos461/Signs.lean) proves the adaptive trial estimate. [`Sparse.lean`](Erdos461/Sparse.lean) proves finite weighted counts, endpoint reconstruction and compensator window bounds. | Establish the readiness and pivot estimates, and apply the rough window and red-pattern bounds to the paper's mesh. |
| Shifting within a row (App. I) | [`Shifts.lean`](Erdos461/Shifts.lean) checks the paired involution, loss and ratio estimates, and slot charging. | Construct the arithmetic templates and prove their endpoint mass bounds. |
| Incidence exhaustion (§3.2, §3.3) | [`LimitProfile.lean`](Erdos461/LimitProfile.lean), [`SmoothProfiles.lean`](Erdos461/SmoothProfiles.lean), [`Incidences.lean`](Erdos461/Incidences.lean) and [`Assembly.lean`](Erdos461/Assembly.lean) prove the exhaustion deduction for the divisor measures. | Supply the smooth-test transfer, failed-class cancellation, vanishing late mass and shift estimates. |
| Label capture (§3.4, Corollary 2) | [`Capture.lean`](Erdos461/Capture.lean) bounds the small-gap row count by incidences plus errors. [`CapturePrimeBounds.lean`](Erdos461/CapturePrimeBounds.lean) bounds the small-prime-power error. [`PrimeHitMoments.lean`](Erdos461/PrimeHitMoments.lean) and [`CapturePrimeRanges.lean`](Erdos461/CapturePrimeRanges.lean) control missing-prime errors. [`GapEscape.lean`](Erdos461/GapEscape.lean) deduces gap escape from profile estimates and a capture bound. [`Reduction.lean`](Erdos461/Reduction.lean) derives gap escape from the selected profile and discarded incidence mass. [`Multiplicity.lean`](Erdos461/Multiplicity.lean) gives multiplicity from gap escape. | Prove that the guards discard vanishing incidence mass in each fixed capture window. |

The Lean files were written in a larger development repository, where the library was
`ErdosFormal.P0461`. This repository holds the same files with the module prefix renamed to
`Erdos461`; declaration names are unchanged. Comments in the Lean files cite the working notes in
[`notes/`](notes/), which hold the arguments section by section before they were collected into the
paper. The AI review reports on those notes are in [`notes/reviews/`](notes/reviews/). The notes also
cover side results on the problem (upper-bound constructions and the threshold criterion) that the
paper does not include; [`notes/prior-art-2026-12-26.md`](notes/prior-art-2026-12-26.md) is the
literature search.

### Build and check

```bash
lake exe cache get                  # mathlib build cache
lake build                          # the library Erdos461
lake build Headline                 # comparator/Headline: Challenge and Solution
comparator/check-conformance.sh     # builds Headline and audits the axioms (needs jq)
```

The full [leanprover/comparator](https://github.com/leanprover/comparator) run also checks that the
proved statements and all definitions they use agree with `Challenge.lean`, and rechecks the proofs
with two kernels (nanoda and Lean). The commands and the pinned tool versions are in
[`comparator/README.md`](comparator/README.md); the workflow
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) runs both checks.

## How this was produced and checked

- AI agents wrote the pen-and-paper arguments, the manuscript and the Lean development on 26 and
  27 December 2026, in one OpenAI Codex (ChatGPT) session and the subagents it started. The logs
  record `gpt-6.3-astra` for most of their turns and `gpt-6.2-sol` for the rest; the automatic
  reviews that Codex ran on agent actions used `codex-auto-review`.
- AI review passes, recorded in [`notes/reviews/`](notes/reviews/), checked the pen-and-paper arguments. Lean checks the formal deductions;
  whether the definitions say what they should is for the reader to judge from `Challenge.lean`.
- An AI agent (Claude Opus 5.5) assembled this repository on 2026-12-27 from the development
  repository and wrote the comparator gate.
- No human has reviewed the manuscript or the Lean development.

## How to cite

Concept DOI (all versions): [10.5281/zenodo.25698270](https://doi.org/10.5281/zenodo.25698270).
See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos461Gap,
  author       = {McKenna, Adam},
  title        = {Logarithmic gaps for distinct smooth components in short intervals},
  year         = {2026},
  doi          = {10.5281/zenodo.25698270},
  howpublished = {\url{https://github.com/mysticflounder/erdos-461-gap}},
  note         = {Manuscript and Lean formalization}
}
```

## Licence

See [`LICENSE`](LICENSE). The paper (the LaTeX sources and the PDF in `paper/`) and the other text
of this repository are under CC BY 4.0. The code, including all Lean code, is under the Apache
License 2.0.

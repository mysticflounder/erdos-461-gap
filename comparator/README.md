# comparator/: how to check the claim

This directory lets a reader check the Lean results without trusting the project's own definitions.
It is set up for [leanprover/comparator](https://github.com/leanprover/comparator). It answers one
question: are the stated theorems proved, exactly as stated? It says nothing about novelty, and it
does not turn the explicit hypotheses of the theorems into proofs.

There is one group, [`Headline/`](Headline/).

| File | Purpose |
|---|---|
| `Challenge.lean` | imports Mathlib only; all definitions and the headline theorems, with `sorry` as proofs |
| `Solution.lean` | imports the project; the same definitions and statements, with proofs |
| `config.json` | the comparator configuration: modules, theorem names, permitted axioms |
| `axiom-audit.lean` | one `#print axioms` line per headline theorem |
| `formalization.yaml` | metadata: sources, scope, how it was produced, review status |

To know what is claimed, read `Challenge.lean`.

| Name | Project theorem | Hypotheses | Conclusion |
|---|---|---|---|
| `Headline.gapEscapes_of_selected_profile_and_discarded_mass` | `Erdos461.gapEscapes_of_selected_profile_and_discarded_mass` | `Normalized n T`; for every window `M`, tolerance `ε` and mass parameter, a choice of the selected divisor family that satisfies `ProfileEstimates` and has discarded ordinary incidence mass eventually at most `ε` | `GapEscapes n T` |
| `Headline.multiplicity_tends_to_one_of_gapEscapes` | `Erdos461.multiplicity_tends_to_one_of_gapEscapes` | `T → ∞`; `GapEscapes n T` | for every `K > 0`, the label at a uniform row occurs more than `exp (K (log log T)²)` times with probability tending to one |
| `Headline.exists_quotients_with_gap_limits` | `Erdos461.exists_quotients_with_gap_limits` | `T > 0` eventually; distinct count `o(T)`; `HasWeightedQuotients` eventually for every `ε > 0`; `NormalizedGapStatement` | squarefree `d` whose quotient intervals have `log (T/d) / log T → 1/2`, distinct count `o(T/d)`, gap `o(log (T/d))` in probability, and `GapEscapes` |

Both modules use the namespace `Headline`, because the comparator looks up each name in both. The
definitions are restated in both files with the same bodies as in the namespace `Erdos461`; the
comparator compares them too. Three of them are structures (`DivisorIncidence`, `DivisorFamily`,
`TransferParams`) and one is an inductive type (`ExceptionalClass`), so the copies are new types.
`Solution.lean` maps them to the project types and proves that masses, profiles, the selected
families and the discarded mass agree before it applies the project theorems.

## Quick check

From the repository root (needs `lake` and `jq`):

```bash
lake exe cache get                  # mathlib build cache
comparator/check-conformance.sh     # builds the group and audits the axioms
```

This does not compare the two modules. The next step does.

## Full comparator run

The comparator exports both modules with `lean4export`, checks that definitions and statements agree
and that only `propext`, `Quot.sound` and `Classical.choice` are used, and rechecks the proofs with
the [nanoda](https://github.com/ammkrn/nanoda_lib) kernel and with the Lean kernel. A successful run
ends with `Your solution is okay!`.

leanprover/comparator has no tag for Lean v4.37. We build commit
`865edc14486c3388e9225daa971da8e157488c3e` with the toolchain of this repository. One line of its
dependency `lean4export` (commit `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe`) must be changed:
`Export/Parse.lean` calls `Json.Parser.anyCore.run`, which Lean v4.37.0 no longer has, and
`Json.parse` takes its place. The change affects only how a line of the export file is parsed as
JSON. Do not run `lake update` there.

```bash
REPO="$PWD"                         # root of this repository
TOOLS="$(mktemp -d)"

git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
cd "$TOOLS/cmp"
git checkout 865edc14486c3388e9225daa971da8e157488c3e
cp "$REPO/lean-toolchain" lean-toolchain
lake build                          # fetches lean4export, then fails in Export/Parse.lean
sed -i.bak 's/Json\.Parser\.anyCore\.run line/Json.parse line/' \
  .lake/packages/lean4export/Export/Parse.lean
lake build comparator lean4export

git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
cd "$TOOLS/nanoda"
git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release

cd "$REPO"
lake build Erdos461 Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

`fake-landrun.sh` is the comparator's stand-in for systems without the Linux sandbox
[landrun](https://github.com/Zouuup/landrun), such as macOS. It gives no isolation. On Linux use the
real `landrun`, as [the workflow](../.github/workflows/comparator.yml) does.

Local run on 2026-12-27 (macOS, `fake-landrun.sh`), last lines:

```text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

(One warning line from `fake-landrun.sh`, with local paths, is left out.) As a check that the
comparison is active, changing the strict cutoff `p < T` in `smoothPart` to `p ≤ T` in
`Challenge.lean` alone makes the same run stop with
`Const does not match between challenge and target 'Headline.smoothPart'`.

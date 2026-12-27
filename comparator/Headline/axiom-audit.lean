import Headline.Solution

/-
Axiom audit. Prints the axioms of every theorem listed in `config.json`. Each report must be a
subset of {propext, Classical.choice, Quot.sound}: no `sorryAx`, no custom axiom and no
`Lean.ofReduceBool`.

Run after `lake build Headline`: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.gapEscapes_of_selected_profile_and_discarded_mass
#print axioms Headline.multiplicity_tends_to_one_of_gapEscapes
#print axioms Headline.exists_quotients_with_gap_limits

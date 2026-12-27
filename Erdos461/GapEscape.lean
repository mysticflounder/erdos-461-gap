module

public import Erdos461.Incidences
public import Erdos461.Multiplicity

/-!
# Gap escape under interval profile estimates

The conclusion of Theorem 1 in docs/461/gap-escape.md follows once the
selected divisor families satisfy the interval estimates and capture the small
gap event up to arbitrarily small errors. Both inputs are explicit here.
-/

open Filter Set
open scoped Topology

namespace Erdos461

public section

/-- The sequence-level statement of Theorem 1 of docs/461/gap-escape.md. -/
@[expose] def NormalizedGapStatement : Prop :=
  ∀ n T : ℕ → ℕ, Normalized n T → GapEscapes n T

theorem rowProbability_le_mass_of_witness {n T : ℕ}
    (F : DivisorFamily n T) (A : ℝ) (S : Set ℝ) {P : Fin T → Prop}
    (H : ∀ i, P i → ∃ j ∈ F.pool, j.row = i ∧ DivisorFamily.coord A j ∈ S ∧
      ¬F.exceptional j) :
    rowProbability T P ≤ F.mass A S (fun j => ¬F.exceptional j) := by
  classical
  let good := F.pool.filter (fun j => DivisorFamily.coord A j ∈ S ∧ ¬F.exceptional j)
  have hsubset : Finset.univ.filter P ⊆ good.image DivisorIncidence.row := by
    intro i hi
    obtain ⟨j, hj, hrow, ht, he⟩ := H i (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ht, he⟩, hrow⟩
  have hcard := (Finset.card_le_card hsubset).trans Finset.card_image_le
  have hmass : F.mass A S (fun j => ¬F.exceptional j) = (good.card : ℝ) / T := by
    rw [DivisorFamily.mass]
    calc
      _ = ∑ j ∈ good, (1 : ℝ) / (T : ℝ) := by
        dsimp only [good]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : DivisorFamily.coord A j ∈ S ∧ ¬F.exceptional j <;> simp [h]
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hmass, rowProbability_eq_filter]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg T)

/-- The gap implication with explicit remaining hypotheses. The family may
vary with the fixed window and error tolerance. Errors can include exceptional
rows, small prime powers and divisors omitted by the selection rule. -/
theorem gapEscapes_of_divisor_estimates {n T : ℕ → ℕ}
    (hA : ∀ᶠ k in atTop, 0 < gapScale (T k))
    (est : ∀ (K ε : ℝ), 0 < K → 0 < ε →
      ∃ (family : ∀ k, DivisorFamily (n k) (T k)) (C c M : ℝ),
        0 ≤ C ∧ 0 < c ∧ 0 < M ∧
        ProfileEstimates family (fun k => gapScale (T k)) C c ∧
        ∀ᶠ k in atTop, rowProbability (T k) (fun i =>
          logGap (n k) (T k) i ≤ K * gapScale (T k)) ≤
          ordinaryProfile family (fun k => gapScale (T k)) k (Icc (-M) 0) + ε) :
    GapEscapes n T := by
  intro K hK
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro δ hδ
    exact Eventually.of_forall (fun k => hδ.trans_le (rowProbability_nonneg _ _))
  · intro δ hδ
    obtain ⟨family, C, c, M, hC, hc, hM, hEst, hb⟩ := est K (δ / 2) hK (by positivity)
    have hmass := incidence_exhaustion family _ hC hc hA hEst hM
    filter_upwards [hb, hmass.eventually_lt_const (show 0 < δ / 2 by positivity)] with k hk hm
    linarith

end

end Erdos461

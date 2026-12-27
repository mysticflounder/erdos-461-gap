module

public import Erdos461.GapEscape
public import Erdos461.NormalizationRestriction
public import Erdos461.NormalizationSelection

/-!
# Normalization and the quotient gap conclusion

The distinct-count comparison in Appendix B and the deduction of Corollary 3
in paper/erdos-461-gap.tex.
-/

open Filter
open scoped Topology

namespace Erdos461

@[expose] public section

/-- The fraction of rows carrying a label at least a fixed fraction of the
interval length is bounded by the distinct-label density. -/
theorem largeLabel_probability_le (n T : ℕ) (c : ℝ) (hT : 0 < T) (hc : 0 < c) :
    rowProbability T (fun i => c * T ≤ (label n T i : ℝ)) ≤
      (1 + 1 / c) * ((distinctCount n T : ℝ) / T) := by
  classical
  let rows : Finset (Fin T) := Finset.univ.filter (fun i => c * T ≤ (label n T i : ℝ))
  let labels : Finset ℕ := Finset.univ.image (label n T)
  have hmap : (rows : Set (Fin T)).MapsTo (label n T) labels := fun i _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [rowProbability_eq_filter]
  change (rows.card : ℝ) / T ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  have hbound : ∀ y ∈ labels,
      ((rows.filter (fun i => label n T i = y)).card : ℝ) ≤ 1 + 1 / c := by
    intro y _
    by_cases hy : c * T ≤ (y : ℝ)
    · have hTc : (0 : ℝ) < T := by exact_mod_cast hT
      have hy' : 0 < (y : ℝ) := (mul_pos hc hTc).trans_le hy
      have hyn : 0 < y := by exact_mod_cast hy'
      have hcard : (rows.filter (fun i => label n T i = y)).card ≤ T / y + 1 := by
        refine (Finset.card_le_card (t := Finset.univ.filter
          (fun i : Fin T => y ∣ label n T i)) ?_).trans (card_divisible_labels_le n T y hyn)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2 ▸ dvd_rfl⟩
      have hdiv : ((T / y : ℕ) : ℝ) ≤ T / (c * T) := by
        apply (le_div_iff₀ (mul_pos hc hTc)).mpr
        exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans
          (by exact_mod_cast Nat.div_mul_le_self T y)
      have heq : (T : ℝ) / (c * T) = 1 / c := by field_simp
      rw [heq] at hdiv
      have hcard' : ((rows.filter (fun i => label n T i = y)).card : ℝ) ≤
          ((T / y : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · have hempty : rows.filter (fun i => label n T i = y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi, hiy⟩ := Finset.mem_filter.mp hi
        exact hy (hiy ▸ (Finset.mem_filter.mp hi).2)
      simp [hempty]
      positivity
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hbound) (Nat.cast_nonneg T)).trans
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (distinctCount n T : ℝ) * (1 + 1 / c) / T ≤ _
  rw [mul_comm, mul_div_assoc]

/-- Each interval of positive length contains at least one distinct label. -/
theorem distinctCount_pos (n T : ℕ) (hT : 0 < T) : 0 < distinctCount n T := by
  apply Finset.card_pos.mpr
  exact ⟨label n T ⟨0, hT⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- A sequence of nonempty intervals with sublinear distinct counts has lengths
tending to infinity. -/
theorem length_tendsto_atTop_of_distinctCount {n T : ℕ → ℕ}
    (hT : ∀ᶠ j in atTop, 0 < T j)
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / T j) atTop (𝓝 0)) :
    Tendsto T atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have hb : (0 : ℝ) < 1 / (B + 1) := by positivity
  filter_upwards [hT, hDistinct.eventually_lt_const hb] with j hj hd
  by_contra! hsmall
  have hj' : (0 : ℝ) < T j := by exact_mod_cast hj
  have hmul := (div_lt_iff₀ hj').mp hd
  have hcount : (1 : ℝ) ≤ distinctCount (n j) (T j) := by
    exact_mod_cast distinctCount_pos (n j) (T j) hj
  have hupper : (1 / ((B : ℝ) + 1)) * T j ≤ 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity : (0 : ℝ) < B + 1)).mpr
      (by exact_mod_cast (show T j ≤ B + 1 by omega))
  linarith

/-- A sublinear distinct count rules out every fixed positive fraction of the
interval length as a typical label. -/
theorem largeLabel_probability_tendsto_zero {n T : ℕ → ℕ}
    (hT : ∀ᶠ j in atTop, 0 < T j)
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / T j) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun j => rowProbability (T j) (fun i => c * (T j) ≤
      (label (n j) (T j) i : ℝ))) atTop (𝓝 0) := by
  have hb := hDistinct.const_mul (1 + 1 / c)
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall (fun _ => rowProbability_nonneg _ _)) ?_ hb
  exact hT.mono (fun j hj => largeLabel_probability_le (n j) (T j) c hj hc)

/-- Normalized quotient intervals and the normalized gap theorem give the two
gap limits of the manuscript's corollary. -/
theorem quotient_gap_limits {n T d : ℕ → ℕ}
    (hnorm : Normalized (fun j => n j / d j) (fun j => T j / d j))
    (hgap : NormalizedGapStatement) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      rowProbability (T j / d j) (fun i =>
        ε * Real.log ((T j / d j : ℕ) : ℝ) ≤ |logGap (n j / d j) (T j / d j) i|))
        atTop (𝓝 0)) ∧
    GapEscapes (fun j => n j / d j) (fun j => T j / d j) :=
  ⟨logarithmic_gap_probability_tendsto_zero hnorm, hgap _ _ hnorm⟩

/-- Corollary 3 from the two remaining manuscript inputs: weighted quotient
existence and the normalized gap theorem. -/
theorem exists_quotients_with_gap_limits {n T : ℕ → ℕ}
    (hT : ∀ᶠ j in atTop, 0 < T j)
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / T j) atTop (𝓝 0))
    (hFamilies : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, HasWeightedQuotients (n j) (T j) ε)
    (hGap : NormalizedGapStatement) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, 0 < d j ∧ Squarefree (d j)) ∧
      Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun j => (distinctCount (n j / d j) (T j / d j) : ℝ) /
        ((T j / d j : ℕ) : ℝ)) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        rowProbability (T j / d j) (fun i =>
          ε * Real.log ((T j / d j : ℕ) : ℝ) ≤ |logGap (n j / d j) (T j / d j) i|))
        atTop (𝓝 0)) ∧
      GapEscapes (fun j => n j / d j) (fun j => T j / d j) := by
  obtain ⟨d, hd, hnorm, hRatio⟩ := exists_normalized_quotients_of_eventual_weighted_cost
    (length_tendsto_atTop_of_distinctCount hT hDistinct) hFamilies
  exact ⟨d, hd, hRatio, hnorm.2.1, quotient_gap_limits hnorm hGap⟩

end

end Erdos461

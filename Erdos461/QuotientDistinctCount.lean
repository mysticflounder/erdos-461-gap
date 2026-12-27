module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Erdos461.Multiplicity
public import Erdos461.NormalizationRestriction

/-!
# The finite distinct-count estimate for quotient intervals

This is the counting step in the selection of quotient intervals in Appendix B
of the Erdős 461 manuscript (paper/normalization.tex). Summing the
distinct counts corresponds to weighting the normalized distinct counts by
the lengths of their quotient intervals.
-/

open Filter Finset
open scoped Topology

namespace Erdos461.NormalizationRestriction

@[expose] public section

/-- Rounding down the quotient length keeps at least half of the original
length after multiplication by the divisor. -/
theorem le_two_mul_floor_length {T d : ℕ} (hd : 0 < d) (hdT : d ≤ T) :
    T ≤ 2 * (d * (T / d)) := by
  have hquot : 1 ≤ T / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdT)
  have hmul : d ≤ d * (T / d) := by
    simpa using Nat.mul_le_mul_left d hquot
  have hdecomp := Nat.div_add_mod T d
  have hrem := Nat.mod_lt T hd
  omega

/-- The quotient distinct count is bounded by the small label range and by
the number of parent rows above the corresponding threshold on the progression. -/
theorem quotientDistinctCount_le {n T d : ℕ} (hd : 0 < d) (hdT : d < T)
    {c : ℝ} (hc : 0 ≤ c) :
    (distinctCount (n / d) (T / d) : ℝ) ≤ c * ((T / d : ℕ) : ℝ) +
      (((univ : Finset (Fin T)).filter (fun r =>
        (c / 2) * (T : ℝ) ≤ (label n T r : ℝ) ∧ d ∣ label n T r)).card : ℝ) := by
  classical
  let M := T / d
  let threshold := c * (M : ℝ)
  let below (y : ℕ) : Prop := (y : ℝ) < threshold
  let results := (univ : Finset (Fin M)).image (label (n / d) M)
  let localRows := (univ : Finset (Fin M)).filter (fun i => ¬ below (label (n / d) M i))
  let parentRows := (univ : Finset (Fin T)).filter (fun r =>
    (c / 2) * (T : ℝ) ≤ (label n T r : ℝ) ∧ d ∣ label n T r)
  have hnonneg : 0 ≤ threshold := mul_nonneg hc (Nat.cast_nonneg M)
  have hsmall : ((results.filter below).card : ℝ) ≤ threshold := by
    have hsub : results.filter below ⊆ Icc 1 ⌊threshold⌋₊ := by
      intro y hy
      obtain ⟨hy, hlt⟩ := mem_filter.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr ⟨label_pos _ _ _, (Nat.le_floor_iff hnonneg).mpr hlt.le⟩
    have hcard : (results.filter below).card ≤ ⌊threshold⌋₊ := by
      simpa using card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hnonneg)
  have hM := div_le_quotientLength n T d hd
  let lift : Fin M → Fin T := quotientRow n T d hd ∘ Fin.castLE hM
  have hmaps : Set.MapsTo lift localRows parentRows := by
    intro i hi
    have hlarge : threshold ≤ (label (n / d) M i : ℝ) :=
      le_of_not_gt (mem_filter.mp hi).2
    have hdiv : d * label (n / d) M i ∣ label n T (lift i) :=
      mul_label_dvd_parent hd hdT hM i
    have hdvd : d ∣ label n T (lift i) := (dvd_mul_right d _).trans hdiv
    have hlabel : (d : ℝ) * (label (n / d) M i : ℝ) ≤ (label n T (lift i) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (label_pos n T (lift i)) hdiv
    have hhalf : (T : ℝ) ≤ 2 * ((d : ℝ) * (M : ℝ)) := by
      exact_mod_cast le_two_mul_floor_length hd hdT.le
    have hparent : (c / 2) * (T : ℝ) ≤ (label n T (lift i) : ℝ) :=
      calc
        _ ≤ (c / 2) * (2 * ((d : ℝ) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = (d : ℝ) * threshold := by dsimp [threshold]; ring
        _ ≤ (d : ℝ) * (label (n / d) M i : ℝ) :=
          mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg d)
        _ ≤ _ := hlabel
    exact mem_filter.mpr ⟨mem_univ _, hparent, hdvd⟩
  have hinj : Function.Injective lift :=
    (quotientRow_injective n T d hd).comp (Fin.castLE_injective hM)
  have hlarge : (results.filter (fun y => ¬ below y)).card ≤ parentRows.card := by
    have himage : results.filter (fun y => ¬ below y) = localRows.image (label (n / d) M) :=
      filter_image
    rw [himage]
    exact card_image_le.trans (card_le_card_of_injOn lift hmaps hinj.injOn)
  have hsplit := card_filter_add_card_filter_not (s := results) below
  have hsplitR : (distinctCount (n / d) M : ℝ) =
      ((results.filter below).card : ℝ) + ((results.filter (fun y => ¬ below y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hsplitR]
  exact add_le_add hsmall (Nat.cast_le.mpr hlarge)

/-- Summing the quotient distinct counts charges a large parent row once per
divisor in the given family that divides its smooth component. -/
theorem sum_quotientDistinctCount_le (n T : ℕ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ d < T) {c : ℝ} (hc : 0 ≤ c) :
    ∑ d ∈ D, (distinctCount (n / d) (T / d) : ℝ) ≤
      c * (∑ d ∈ D, ((T / d : ℕ) : ℝ)) +
        ∑ r ∈ (univ : Finset (Fin T)).filter (fun r => (c / 2) * (T : ℝ) ≤ (label n T r : ℝ)),
          ((D.filter (fun d => d ∣ label n T r)).card : ℝ) := by
  classical
  let H := (univ : Finset (Fin T)).filter (fun r => (c / 2) * (T : ℝ) ≤ (label n T r : ℝ))
  have hcounts :
      (∑ d ∈ D, ((H.filter (fun r => d ∣ label n T r)).card : ℝ)) =
        ∑ r ∈ H, ((D.filter (fun d => d ∣ label n T r)).card : ℝ) := by
    simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    exact sum_comm
  calc
    _ ≤ ∑ d ∈ D, (c * ((T / d : ℕ) : ℝ) +
        ((H.filter (fun r => d ∣ label n T r)).card : ℝ)) := by
      apply sum_le_sum
      intro d hd
      simpa only [H, filter_filter, and_comm] using
        (quotientDistinctCount_le (n := n) (hD d hd).1 (hD d hd).2 hc)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hcounts]

/-- The mean quotient distinct-label density, weighting by quotient length. -/
noncomputable def quotientDistinctDensity (n T : ℕ) (D : Finset ℕ) : ℝ :=
  (∑ d ∈ D, (distinctCount (n / d) (T / d) : ℝ)) / ∑ d ∈ D, ((T / d : ℕ) : ℝ)

/-- A second-moment bound for divisor hits controls the contribution of
the large-label parent rows to the weighted quotient distinct density. -/
theorem quotientDistinctDensity_le {n T : ℕ} {D : Finset ℕ}
    (hT : 0 < T) (hD : ∀ d ∈ D, 0 < d ∧ d < T)
    {b C c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hLength : b * (T : ℝ) ≤ ∑ d ∈ D, ((T / d : ℕ) : ℝ))
    (hMoment : ∑ r : Fin T, ((D.filter (fun d => d ∣ n + (r.val + 1))).card : ℝ) ^ 2 ≤
      C * (T : ℝ)) :
    quotientDistinctDensity n T D ≤ c +
      Real.sqrt (C * rowProbability T (fun r => (c / 2) * (T : ℝ) ≤ (label n T r : ℝ))) / b := by
  classical
  let H := (univ : Finset (Fin T)).filter (fun r => (c / 2) * (T : ℝ) ≤ (label n T r : ℝ))
  let hits (r : Fin T) : ℝ := ((D.filter (fun d => d ∣ label n T r)).card : ℝ)
  let parentHits (r : Fin T) : ℝ := ((D.filter (fun d => d ∣ n + (r.val + 1))).card : ℝ)
  let total : ℝ := ∑ d ∈ D, ((T / d : ℕ) : ℝ)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hbt := mul_pos hb hTr
  have htotal : 0 < total := hbt.trans_le hLength
  have hhits (r : Fin T) : 0 ≤ hits r := Nat.cast_nonneg _
  have hhit_le (r : Fin T) : hits r ≤ parentHits r := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro d hd
    obtain ⟨hdD, hdLabel⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hdD, hdLabel.trans (label_dvd n T r)⟩
  have hsecond : ∑ r ∈ H, hits r ^ 2 ≤ C * (T : ℝ) := by
    calc
      _ ≤ ∑ r ∈ H, parentHits r ^ 2 := sum_le_sum (fun r _ =>
        pow_le_pow_left₀ (hhits r) (hhit_le r) _)
      _ ≤ ∑ r : Fin T, parentHits r ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun r _ _ => sq_nonneg _)
      _ ≤ _ := hMoment
  have hsq :
      ((∑ r ∈ H, hits r) / (T : ℝ)) ^ 2 ≤
        C * rowProbability T (fun r => (c / 2) * (T : ℝ) ≤ (label n T r : ℝ)) := by
    rw [div_pow, rowProbability_eq_filter]
    change (∑ r ∈ H, hits r) ^ 2 / (T : ℝ) ^ 2 ≤ C * ((H.card : ℝ) / T)
    calc
      _ ≤ (H.card : ℝ) * (C * (T : ℝ)) / (T : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          ((sq_sum_le_card_mul_sum_sq (s := H) (f := hits)).trans
            (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg H.card))) (sq_nonneg _)
      _ = _ := by field_simp
  have hroot := Real.le_sqrt_of_sq_le hsq
  have hsum : 0 ≤ ∑ r ∈ H, hits r := sum_nonneg (fun r _ => hhits r)
  calc
    _ ≤ (c * total + ∑ r ∈ H, hits r) / total :=
      div_le_div_of_nonneg_right (sum_quotientDistinctCount_le n T D hD hc) htotal.le
    _ = c + (∑ r ∈ H, hits r) / total := by rw [add_div, mul_div_cancel_right₀ _ htotal.ne']
    _ ≤ c + (∑ r ∈ H, hits r) / (b * (T : ℝ)) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hsum hbt hLength)
    _ = c + ((∑ r ∈ H, hits r) / (T : ℝ)) / b := by rw [div_div, mul_comm b]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hroot hb.le)

/-- The weighted distinct-label density of quotient intervals vanishes when
large parent labels are rare and the divisor-hit second moment stays bounded. -/
theorem quotientDistinctDensity_tendsto_zero {n T : ℕ → ℕ} {D : ℕ → Finset ℕ}
    (hT : ∀ᶠ k in atTop, 0 < T k)
    (hD : ∀ᶠ k in atTop, ∀ d ∈ D k, 0 < d ∧ d < T k)
    {b C : ℝ} (hb : 0 < b)
    (hLength : ∀ᶠ k in atTop, b * (T k : ℝ) ≤ ∑ d ∈ D k, ((T k / d : ℕ) : ℝ))
    (hMoment : ∀ᶠ k in atTop,
      ∑ r : Fin (T k), (((D k).filter (fun d => d ∣ n k + (r.val + 1))).card : ℝ) ^ 2 ≤
        C * (T k : ℝ))
    (hLarge : ∀ c : ℝ, 0 < c → Tendsto (fun k =>
      rowProbability (T k) (fun r => c * (T k : ℝ) ≤ (label (n k) (T k) r : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun k => quotientDistinctDensity (n k) (T k) (D k)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    exact Eventually.of_forall fun k => hx.trans_le (by unfold quotientDistinctDensity; positivity)
  · intro ε hε
    let c := ε / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have htail := (hLarge (c / 2) (by positivity)).const_mul C
    have herror : Tendsto (fun k => Real.sqrt (C * rowProbability (T k)
        (fun r => (c / 2) * (T k : ℝ) ≤ (label (n k) (T k) r : ℝ))) / b) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto _).comp htail).div_const b
    filter_upwards [hT, hD, hLength, hMoment, herror.eventually_lt_const hc]
      with k hk hDk hLk hMk he
    exact (quotientDistinctDensity_le hk hDk hb hc.le hLk hMk).trans_lt (by dsimp [c] at *; linarith)

end

end Erdos461.NormalizationRestriction

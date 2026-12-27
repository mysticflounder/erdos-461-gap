module

public import Erdos461.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Normalized gap and multiplicity for Erdős Problem #461

Definitions for Theorem 1 and proof of Corollary 2 in docs/461/gap-escape.md.
The corollary takes the conclusion about the logarithmic gap as a hypothesis.
-/

open Filter
open scoped Topology

namespace Erdos461

@[expose] public section

/-- Uniform row probability, with value zero when there are no rows. -/
noncomputable def rowProbability (T : ℕ) (P : Fin T → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (T : ℝ)

theorem rowProbability_eq_filter (T : ℕ) (P : Fin T → Prop) [DecidablePred P] :
    rowProbability T P = ((Finset.univ.filter P).card : ℝ) / (T : ℝ) := by
  unfold rowProbability
  rw [Finset.filter_congr_decidable]

/-- The scaled gap uses the square of the second iterated logarithm. -/
noncomputable def gapScale (T : ℕ) : ℝ :=
  (Real.log (Real.log (T : ℝ))) ^ 2

/-- The logarithmic gap for a smooth component, allowing negative values. -/
noncomputable def logGap (n T : ℕ) (i : Fin T) : ℝ :=
  Real.log ((T : ℝ) / (label n T i : ℝ))

/-- The sequence hypotheses in Theorem 1 of docs/461/gap-escape.md. -/
def Normalized (n T : ℕ → ℕ) : Prop :=
  Tendsto T atTop atTop ∧
  Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / (T j : ℝ)) atTop (𝓝 0) ∧
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => rowProbability (T j) (fun i =>
      ε ≤ |Real.log (label (n j) (T j) i : ℝ) / Real.log (T j : ℝ) - 1|))
      atTop (𝓝 0)

/-- The conclusion in Theorem 1 of docs/461/gap-escape.md. -/
def GapEscapes (n T : ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 < K →
    Tendsto (fun j => rowProbability (T j) (fun i =>
      logGap (n j) (T j) i ≤ K * gapScale (T j))) atTop (𝓝 0)

theorem rowProbability_nonneg (T : ℕ) (P : Fin T → Prop) :
    0 ≤ rowProbability T P := by
  unfold rowProbability
  positivity

theorem rowProbability_mono (T : ℕ) {P Q : Fin T → Prop} (h : ∀ i, P i → Q i) :
    rowProbability T P ≤ rowProbability T Q := by
  classical
  simp only [rowProbability_eq_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Finset.mem_filter.mp hi).2⟩) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card)

theorem rowProbability_or_le (T : ℕ) (P Q : Fin T → Prop) :
    rowProbability T (fun i => P i ∨ Q i) ≤ rowProbability T P + rowProbability T Q := by
  classical
  have hUnion : (Finset.univ.filter (fun i => P i ∨ Q i) : Finset (Fin T)) =
      Finset.univ.filter P ∪ Finset.univ.filter Q := by ext i; simp
  simp only [rowProbability_eq_filter]
  rw [hUnion, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_union_le (Finset.univ.filter P) (Finset.univ.filter Q)

theorem rowProbability_add_not (T : ℕ) (P : Fin T → Prop) (hT : 0 < T) :
    rowProbability T P + rowProbability T (fun i => ¬ P i) = 1 := by
  classical
  have hcount : (((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬ P i)).card : ℝ)) = (T : ℝ) := by
    exact_mod_cast
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T))) P).trans
        (by simp)
  simp only [rowProbability_eq_filter]
  rw [← add_div, hcount, div_self (by exact_mod_cast (Nat.ne_of_gt hT))]

theorem gapScale_tendsto_atTop {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => gapScale (T j)) atTop atTop := by
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hT
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)
  exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlog

/-- The exceptional rows have vanishing probability under the distinct-count
hypothesis alone. -/
theorem exceptional_probability_tendsto_zero {n T : ℕ → ℕ}
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / (T j : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun j => rowProbability (T j) (fun i => T j < label (n j) (T j) i))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => rowProbability_nonneg _ _) ?_ hDistinct
  intro j
  classical
  rw [rowProbability_eq_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_exceptionalRows_le_distinctCount (n j) (T j)

/-- Normalization rules out gaps comparable to the logarithm of the interval
length, whether positive or negative. -/
theorem logarithmic_gap_probability_tendsto_zero {n T : ℕ → ℕ}
    (h : Normalized n T) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => rowProbability (T j) (fun i =>
      ε * Real.log (T j : ℝ) ≤ |logGap (n j) (T j) i|)) atTop (𝓝 0) := by
  refine (h.2.2 ε hε).congr' ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop (1 : ℕ))] with j hj
  congr 1
  funext i
  have hlog : 0 < Real.log (T j : ℝ) := Real.log_pos (by exact_mod_cast hj)
  have hT : (T j : ℝ) ≠ 0 := by positivity
  have hlabel : (label (n j) (T j) i : ℝ) ≠ 0 := by
    exact_mod_cast (label_pos (n j) (T j) i).ne'
  have heq :
      Real.log (label (n j) (T j) i : ℝ) / Real.log (T j : ℝ) - 1 =
        -logGap (n j) (T j) i / Real.log (T j : ℝ) := by
    rw [logGap, Real.log_div hT hlabel]
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hlog]
  exact propext (le_div_iff₀ hlog)

private theorem rowProbability_small_labels_few_occurrences_le
    (n T : ℕ) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    rowProbability T (fun i => (label n T i : ℝ) ≤ B ∧
      (multiplicity n T (label n T i) : ℝ) ≤ M) ≤ (B * M) / (T : ℝ) := by
  classical
  have h : ∀ i : Fin T, ((label n T i : ℝ) ≤ B ∧
        (multiplicity n T (label n T i) : ℝ) ≤ M) →
      label n T i ≤ ⌊B⌋₊ ∧ multiplicity n T (label n T i) ≤ ⌊M⌋₊ :=
    fun _ hi => ⟨Nat.le_floor hi.1, Nat.le_floor hi.2⟩
  refine (rowProbability_mono T h).trans ?_
  rw [rowProbability_eq_filter]
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  refine (show (↑((Finset.univ.filter
          (fun i : Fin T => label n T i ≤ ⌊B⌋₊ ∧
            multiplicity n T (label n T i) ≤ ⌊M⌋₊)).card) : ℝ) ≤
        ((⌊B⌋₊ * ⌊M⌋₊ : ℕ) : ℝ) by
    exact_mod_cast card_small_labels_and_few_occurrences_le n T ⌊B⌋₊ ⌊M⌋₊).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le hB) (Nat.floor_le hM) (by positivity) hB

/-- A bound at a single interval. The additive error counts small labels whose
multiplicity is below the prescribed threshold. -/
theorem few_occurrences_probability_le (n T : ℕ) (hT : 0 < T) (K : ℝ) :
    rowProbability T (fun i =>
      (multiplicity n T (label n T i) : ℝ) ≤ Real.exp (K * gapScale T)) ≤
    rowProbability T (fun i => logGap n T i ≤ (K + 1) * gapScale T) +
      Real.exp (-gapScale T) := by
  let B := (T : ℝ) * Real.exp (-(K + 1) * gapScale T)
  let M := Real.exp (K * gapScale T)
  let P (i : Fin T) := logGap n T i ≤ (K + 1) * gapScale T
  let Q (i : Fin T) := (label n T i : ℝ) ≤ B ∧
    (multiplicity n T (label n T i) : ℝ) ≤ M
  have hsubset (i : Fin T) (hi : (multiplicity n T (label n T i) : ℝ) ≤ M) :
      P i ∨ Q i := by
    by_cases hp : P i
    · exact Or.inl hp
    · right
      refine ⟨?_, hi⟩
      have hlabel : 0 < (label n T i : ℝ) := by exact_mod_cast label_pos n T i
      have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
      have hlog : (K + 1) * gapScale T < Real.log ((T : ℝ) / (label n T i : ℝ)) :=
        lt_of_not_ge hp
      have hexp := (Real.lt_log_iff_exp_lt (div_pos hT' hlabel)).mp hlog
      have hprod := (lt_div_iff₀ hlabel).mp hexp
      have hle := (le_div_iff₀ (Real.exp_pos ((K + 1) * gapScale T))).mpr
        (show (label n T i : ℝ) * Real.exp ((K + 1) * gapScale T) ≤ (T : ℝ) by
          simpa [mul_comm] using hprod.le)
      rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hle
      exact hle
  have hproduct : B * M / (T : ℝ) = Real.exp (-gapScale T) := by
    change ((T : ℝ) * Real.exp (-(K + 1) * gapScale T)) *
      Real.exp (K * gapScale T) / (T : ℝ) = Real.exp (-gapScale T)
    rw [mul_assoc, ← Real.exp_add,
      show -(K + 1) * gapScale T + K * gapScale T = -gapScale T by ring]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.ne_of_gt hT))
  calc
    _ ≤ rowProbability T (fun i => P i ∨ Q i) := rowProbability_mono T hsubset
    _ ≤ rowProbability T P + rowProbability T Q := rowProbability_or_le T P Q
    _ ≤ _ := by
      apply add_le_add_right
      simpa only [hproduct] using
        rowProbability_small_labels_few_occurrences_le n T B M (by dsimp [B]; positivity)
          (by dsimp [M]; positivity)

/-- Corollary 2 of docs/461/gap-escape.md. The multiplicity at a uniformly
sampled position exceeds every fixed exponential in the gap scale with
probability tending to one. -/
theorem multiplicity_tends_to_one_of_gapEscapes {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hGap : GapEscapes n T)
    (K : ℝ) (hK : 0 < K) :
    Tendsto (fun j => rowProbability (T j) (fun i =>
      Real.exp (K * gapScale (T j)) < (multiplicity (n j) (T j) (label (n j) (T j) i) : ℝ)))
      atTop (𝓝 1) := by
  let Q (j : ℕ) (i : Fin (T j)) :=
    (multiplicity (n j) (T j) (label (n j) (T j) i) : ℝ) ≤ Real.exp (K * gapScale (T j))
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (gapScale_tendsto_atTop hT)
  have hbound : Tendsto (fun j =>
      rowProbability (T j) (fun i =>
        logGap (n j) (T j) i ≤ (K + 1) * gapScale (T j)) + Real.exp (-gapScale (T j)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_add] using (hGap (K + 1) (by linarith)).add he
  have hpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually (eventually_gt_atTop 0)
  have hQ : Tendsto (fun j => rowProbability (T j) (Q j)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun j => rowProbability_nonneg _ (Q j))) ?_ hbound
    filter_upwards [hpos] with j hj
    exact few_occurrences_probability_le (n j) (T j) hj K
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hQ
  refine (show Tendsto (fun j => 1 - rowProbability (T j) (Q j)) atTop (𝓝 1) by
    simpa using ht).congr' ?_
  filter_upwards [hpos] with j hj
  have hadd := rowProbability_add_not (T j) (Q j) hj
  have hdis : 1 - rowProbability (T j) (Q j) =
      rowProbability (T j) (fun i => ¬ Q j i) := by linarith
  simpa only [Q, not_le] using hdis

end

end Erdos461

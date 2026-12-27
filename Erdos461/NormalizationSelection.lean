module

public import Erdos461.Multiplicity
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# Selection of normalized quotient intervals for Erdős Problem #461

This module proves the weighted selection and diagonal argument in §7 of
`docs/461/rough-divisors.md`. The arithmetic estimates that supply the finite
weighted families are explicit inputs to the sequence theorem.
-/

open Filter
open scoped BigOperators Topology

namespace Erdos461

@[expose] public section

/-- The mean positive deficit of the logarithmic size of a label, set to zero at lengths at most one. -/
noncomputable def meanLogDeficit (n T : ℕ) : ℝ :=
  if 1 < T then
    (∑ i : Fin T, max 0 (1 - Real.log (label n T i : ℝ) / Real.log (T : ℝ))) / T
  else 0

/-- The two quantities minimized in the selection of quotient intervals. -/
noncomputable def quotientSelectionCost (n T : ℕ) : ℝ :=
  (distinctCount n T : ℝ) / T + meanLogDeficit n T

/-- The logarithmic size of the quotient length relative to the original length. -/
noncomputable def quotientLogRatio (T d : ℕ) : ℝ :=
  Real.log ((T / d : ℕ) : ℝ) / Real.log (T : ℝ)

/-- A squarefree integer used to take a quotient, with its length in the required range. -/
def QuotientScaleWithin (T d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ Squarefree d ∧ 2 ≤ T / d ∧ |quotientLogRatio T d - 1 / 2| ≤ ε

/-- The finite estimate for a family of quotients, weighting each window by its number of rows. -/
def HasWeightedQuotients (n T : ℕ) (ε : ℝ) : Prop :=
  ∃ D : Finset ℕ, (∀ d ∈ D, QuotientScaleWithin T d ε) ∧
    0 < (∑ d ∈ D, ((T / d : ℕ) : ℝ)) ∧
    (∑ d ∈ D, ((T / d : ℕ) : ℝ) * quotientSelectionCost (n / d) (T / d)) ≤
      ε * (∑ d ∈ D, ((T / d : ℕ) : ℝ))

theorem meanLogDeficit_nonneg (n T : ℕ) : 0 ≤ meanLogDeficit n T := by
  by_cases hT : 1 < T
  · rw [meanLogDeficit, ite_eq_left hT]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) (by positivity)
  · simp [meanLogDeficit, hT]

theorem meanLogDeficit_le_one (n T : ℕ) : meanLogDeficit n T ≤ 1 := by
  by_cases hT : 1 < T
  · rw [meanLogDeficit, ite_eq_left hT]
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    apply (div_le_iff₀ hTpos).2
    calc
      _ ≤ ∑ _i : Fin T, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => max_le zero_le_one ?_
        exact sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      _ = 1 * (T : ℝ) := by simp
  · simp [meanLogDeficit, hT]

/-- Markov's inequality for the logarithmic lower tail. -/
theorem rowProbability_log_lower_le_meanLogDeficit (n T : ℕ) (hT : 1 < T) {ε : ℝ} (hε : 0 < ε) :
    rowProbability T (fun i => ε ≤ 1 - Real.log (label n T i : ℝ) / Real.log (T : ℝ)) ≤
      meanLogDeficit n T / ε := by
  classical
  let f (i : Fin T) := 1 - Real.log (label n T i : ℝ) / Real.log (T : ℝ)
  let S := (Finset.univ : Finset (Fin T)).filter fun i => ε ≤ f i
  have hcount : (S.card : ℝ) * ε ≤ ∑ i : Fin T, max 0 (f i) := by
    calc
      (S.card : ℝ) * ε = ∑ _i ∈ S, ε := by simp
      _ ≤ ∑ i ∈ S, max 0 (f i) := Finset.sum_le_sum fun i hi =>
        ((Finset.mem_filter.mp hi).2 : ε ≤ f i).trans (le_max_right _ _)
      _ ≤ ∑ i : Fin T, max 0 (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_left _ _
  apply (le_div_iff₀ hε).2
  rw [rowProbability_eq_filter, div_mul_eq_mul_div₀, meanLogDeficit, ite_eq_left hT]
  exact div_le_div_of_nonneg_right hcount (by positivity)

/-- With few distinct labels, the upper tail vanishes and the mean deficit controls the lower tail. -/
theorem normalized_of_meanLogDeficit_tendsto_zero {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop)
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / (T j : ℝ)) atTop (𝓝 0))
    (hDeficit : Tendsto (fun j => meanLogDeficit (n j) (T j)) atTop (𝓝 0)) :
    Normalized n T := by
  refine ⟨hT, hDistinct, ?_⟩
  intro ε hε
  have hUpper := exceptional_probability_tendsto_zero hDistinct
  have hLower := hDeficit.div_const ε
  rw [zero_div] at hLower
  have hBound := hLower.add hUpper
  rw [add_zero] at hBound
  refine squeeze_zero' (Eventually.of_forall (fun j => rowProbability_nonneg (T j) _)) ?_ hBound
  filter_upwards [hT.eventually_gt_atTop 1] with j hj
  have hlog : 0 < Real.log (T j : ℝ) := Real.log_pos (by exact_mod_cast hj)
  refine (rowProbability_mono (T j) fun i hi => ?_).trans
    ((rowProbability_or_le (T j) _ _).trans
      (add_le_add (rowProbability_log_lower_le_meanLogDeficit (n j) (T j) hj hε) le_rfl))
  by_cases h : T j < label (n j) (T j) i
  · exact Or.inr h
  · have hle : (label (n j) (T j) i : ℝ) ≤ (T j : ℝ) := by exact_mod_cast le_of_not_gt h
    have hlogle := (Real.log_le_log_iff (by exact_mod_cast label_pos (n j) (T j) i)
      (by positivity)).2 hle
    have hratio : Real.log (label (n j) (T j) i : ℝ) / Real.log (T j : ℝ) ≤ 1 :=
      (div_le_one hlog).2 hlogle
    rw [abs_of_nonpos (sub_nonpos.mpr hratio), neg_sub] at hi
    exact Or.inl hi

/-- A positive finite weighted average has an entry at most its upper bound. -/
theorem exists_quotient_of_weighted_cost {n T : ℕ} {ε : ℝ} (h : HasWeightedQuotients n T ε) :
    ∃ d, QuotientScaleWithin T d ε ∧ quotientSelectionCost (n / d) (T / d) ≤ ε := by
  obtain ⟨D, hD, hMass, hCost⟩ := h
  have hNonempty : D.Nonempty := by
    by_contra hd
    simp [Finset.not_nonempty_iff_eq_empty.mp hd] at hMass
  by_contra! hAll
  have hStrict :
      (∑ d ∈ D, ((T / d : ℕ) : ℝ) * ε) <
        ∑ d ∈ D, ((T / d : ℕ) : ℝ) * quotientSelectionCost (n / d) (T / d) := by
    refine Finset.sum_lt_sum_of_nonempty hNonempty fun d hd => ?_
    have hWeight : 0 < ((T / d : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < T / d from lt_of_lt_of_le (by decide) (hD d hd).2.2.1)
    exact mul_lt_mul_of_pos_left (hAll d (hD d hd)) hWeight
  rw [← Finset.sum_mul, mul_comm _ ε] at hStrict
  exact (not_lt_of_ge hCost) hStrict

private theorem diagonal_eventual_choices {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ k : ℕ, ∀ᶠ j in atTop, ∃ d, P j k d) :
    ∃ d k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ j in atTop, P j (k j) (d j) := by
  classical
  choose N hN using fun k => (eventually_atTop.1 (h k))
  let k (j : ℕ) := Nat.findGreatest (fun m => N m ≤ j) j
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (max m (N m))] with j hj
    exact Nat.le_findGreatest ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
  have hValid : ∀ᶠ j in atTop, N (k j) ≤ j := by
    filter_upwards [eventually_ge_atTop (N 0)] with j hj
    exact Nat.findGreatest_spec (P := fun m => N m ≤ j) (Nat.zero_le j) hj
  have hChoice : ∀ j, ∃ d, N (k j) ≤ j → P j (k j) d := by
    intro j
    by_cases hj : N (k j) ≤ j
    · obtain ⟨d, hd⟩ := hN (k j) j hj
      exact ⟨d, fun _ => hd⟩
    · exact ⟨1, fun h' => (hj h').elim⟩
  choose d hd using hChoice
  exact ⟨d, k, hk, hValid.mono hd⟩

private theorem quotient_length_tendsto_atTop {T d : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hM : ∀ᶠ j in atTop, 2 ≤ T j / d j)
    (hRatio : Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun j => T j / d j) atTop atTop := by
  have hlogT := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  have hQuarter := hlogT.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hratioBound : ∀ᶠ j in atTop, (1 / 4 : ℝ) < quotientLogRatio (T j) (d j) :=
    (tendsto_order.1 hRatio).1 _ (by norm_num)
  have hlogM : Tendsto (fun j => Real.log ((T j / d j : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hQuarter
    filter_upwards [hT.eventually_gt_atTop 1, hratioBound] with j hj hq
    have hlog : 0 < Real.log (T j : ℝ) := Real.log_pos (by exact_mod_cast hj)
    exact ((lt_div_iff₀ hlog).mp hq).le
  refine tendsto_natCast_atTop_iff.mp ((Real.tendsto_exp_atTop.comp hlogM).congr' ?_)
  filter_upwards [hM] with j hj
  exact Real.exp_log (by exact_mod_cast (show 0 < T j / d j by omega))

/-- Diagonal selection of quotient intervals satisfying both normalization limits. -/
theorem exists_normalized_quotients_of_eventual_choices {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop)
    (hChoices : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ d, QuotientScaleWithin (T j) d ε ∧ quotientSelectionCost (n j / d) (T j / d) ≤ ε) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, 0 < d j ∧ Squarefree (d j)) ∧
      Normalized (fun j => n j / d j) (fun j => T j / d j) ∧
      Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2)) := by
  let tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  obtain ⟨d, k, hk, hSelection⟩ := diagonal_eventual_choices
    (fun k => hChoices (tolerance k) (by dsimp [tolerance]; positivity))
  have htolerance : Tendsto (fun j => tolerance (k j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have hLogErr : Tendsto (fun j => |quotientLogRatio (T j) (d j) - 1 / 2|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hSelection.mono fun _ hj =>
      hj.1.2.2.2) htolerance
  have hRatio : Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2)) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using hLogErr)
  have hM := quotient_length_tendsto_atTop hT (hSelection.mono fun _ hj => hj.1.2.2.1) hRatio
  have hDistinct : Tendsto (fun j => (distinctCount (n j / d j) (T j / d j) : ℝ) /
      ((T j / d j : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ htolerance
    refine hSelection.mono fun j hj => ?_
    exact (le_add_of_nonneg_right (meanLogDeficit_nonneg (n j / d j) (T j / d j))).trans hj.2
  have hDeficit : Tendsto (fun j => meanLogDeficit (n j / d j) (T j / d j)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => meanLogDeficit_nonneg _ _) ?_ htolerance
    refine hSelection.mono fun j hj => ?_
    exact (le_add_of_nonneg_left (show 0 ≤ (distinctCount (n j / d j) (T j / d j) : ℝ) /
        ((T j / d j : ℕ) : ℝ) by positivity)).trans hj.2
  exact ⟨d, hSelection.mono fun _ hj => ⟨hj.1.1, hj.1.2.1⟩,
    normalized_of_meanLogDeficit_tendsto_zero hM hDistinct hDeficit, hRatio⟩

/-- The weighted selection step, with the finite family estimates as explicit inputs. -/
theorem exists_normalized_quotients_of_eventual_weighted_cost {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop)
    (hFamilies : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, HasWeightedQuotients (n j) (T j) ε) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, 0 < d j ∧ Squarefree (d j)) ∧
      Normalized (fun j => n j / d j) (fun j => T j / d j) ∧
      Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2)) :=
  exists_normalized_quotients_of_eventual_choices hT
    (fun ε hε => (hFamilies ε hε).mono fun _ hj => exists_quotient_of_weighted_cost hj)

end

end Erdos461

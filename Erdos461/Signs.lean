module

public import Mathlib

/-!
# Adaptive trials for the signed sum

The conditional survival estimate from `docs/461/gap-escape-signs.md`, §5.
The shell trial construction and its readiness and success bounds are separate inputs.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Erdos461

/-- Product of the weighted failure indicators of the trials already exposed. -/
noncomputable def trialPotential {Ω : Type*} (p : ℝ) (ready failure : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | j+1 => fun x => trialPotential p ready failure j x *
      Real.exp (p * ready j x) * failure j x

/-- A lower bound on conditional success for ready trials gives an exponential upper
bound on survival through many ready trials. The current readiness is measured before
the trial and its failure indicator after the trial. The functions in `[0,1]` allow
the usual indicator case and bounded real weights. -/
theorem adaptive_trial_survival_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (ready failure : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hready : ∀ j, Measurable[ℱ j] (ready j))
    (hfailure : ∀ j, Measurable[ℱ (j+1)] (failure j))
    (hr : ∀ j x, ready j x ∈ Icc 0 1) (hf : ∀ j x, failure j x ∈ Icc 0 1)
    (hconditional : ∀ j, μ[failure j | ℱ j] ≤ᵐ[μ] fun x => 1 - p * ready j x)
    (n : ℕ) (k : ℝ) (S : Set Ω) (hS : MeasurableSet S)
    (hSurvives : ∀ x ∈ S, (∀ j < n, failure j x = 1) ∧
      k ≤ ∑ j ∈ Finset.range n, ready j x) :
    μ.real S ≤ Real.exp (-p*k) := by
  let P := trialPotential p ready failure
  have hPmeas (j : ℕ) : Measurable[ℱ j] (P j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      have hmon := ℱ.mono (Nat.le_succ j)
      have hprev := ih.mono hmon le_rfl
      have hready' := (hready j).mono hmon le_rfl
      change Measurable[ℱ (j+1)] (fun x => P j x * Real.exp (p * ready j x) * failure j x)
      exact (hprev.mul (measurable_const.mul hready').exp).mul (hfailure j)
  have hExp (j : ℕ) (x : Ω) : Real.exp (p*ready j x) ≤ Real.exp p := by
    apply Real.exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left (hr j x).2 hp
  have hPbound (j : ℕ) (x : Ω) : 0 ≤ P j x ∧ P j x ≤ (Real.exp p)^j := by
    induction j with
    | zero => simp [P, trialPotential]
    | succ j ih =>
      change 0 ≤ P j x * Real.exp (p*ready j x) * failure j x ∧
        P j x * Real.exp (p*ready j x) * failure j x ≤ (Real.exp p)^(j+1)
      refine ⟨mul_nonneg (mul_nonneg ih.1 (Real.exp_pos _).le) (hf j x).1, ?_⟩
      have H := mul_le_mul ih.2 (hExp j x) (Real.exp_pos _).le (by positivity)
      have H' := mul_le_mul H (hf j x).2 (hf j x).1 (by positivity)
      simpa [pow_succ] using H'
  have hint (j : ℕ) : Integrable (P j) μ := by
    refine (integrable_const ((Real.exp p)^j)).mono'
      ((hPmeas j).mono (ℱ.le j) le_rfl).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hPbound j x).1]
      exact (hPbound j x).2
  have nonincrease (j : ℕ) : (∫ x, P (j+1) x ∂μ) ≤ ∫ x, P j x ∂μ := by
    let W : Ω → ℝ := fun x => P j x * Real.exp (p * ready j x)
    have hW : Measurable[ℱ j] W := (hPmeas j).mul (measurable_const.mul (hready j)).exp
    have hWpos (x : Ω) : 0 ≤ W x := mul_nonneg (hPbound j x).1 (Real.exp_pos _).le
    have hfint : Integrable (failure j) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        ((hfailure j).mono (ℱ.le (j+1)) le_rfl).aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hf j x).1]
        exact (hf j x).2
    have hwf : Integrable (W * failure j) μ := hint (j+1)
    have hpull := condExp_mul_of_stronglyMeasurable_left hW.stronglyMeasurable hwf hfint
    change (∫ x, (W * failure j) x ∂μ) ≤ _
    rw [← integral_condExp (f := W * failure j) (ℱ.le j)]
    apply integral_mono_ae integrable_condExp (hint j)
    filter_upwards [hpull, hconditional j] with x hpull' hc
    rw [hpull']
    change W x * (μ[failure j | ℱ j]) x ≤ P j x
    refine (mul_le_mul_of_nonneg_left hc (hWpos x)).trans ?_
    have he : 1 - p * ready j x ≤ Real.exp (-(p * ready j x)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p * ready j x))
    have hexp : Real.exp (p * ready j x) * (1 - p * ready j x) ≤ 1 := by
      calc
        _ ≤ Real.exp (p * ready j x) * Real.exp (-(p * ready j x)) :=
          mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [W]
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hexp (hPbound j x).1
  have htotal (j : ℕ) : (∫ x, P j x ∂μ) ≤ 1 := by
    induction j with
    | zero => simp [P, trialPotential]
    | succ j ih => exact (nonincrease j).trans ih
  have hevent (j : ℕ) (x : Ω) (hx : ∀ l < j, failure l x = 1) :
      P j x = Real.exp (p * ∑ l ∈ Finset.range j, ready l x) := by
    induction j with
    | zero => simp [P, trialPotential]
    | succ j ih =>
      change P j x * Real.exp (p*ready j x) * failure j x = _
      rw [ih (fun l hl => hx l (Nat.lt_succ_of_lt hl)), hx j (Nat.lt_succ_self j),
        mul_one, ← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hpoint : S.indicator (fun _ => Real.exp (p*k)) ≤ P n := by
    intro x
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, hevent n x (hSurvives x h).1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hSurvives x h).2 hp)
    · rw [indicator_of_notMem h]
      exact (hPbound n x).1
  have hm := integral_mono ((integrable_const (Real.exp (p*k))).indicator hS) (hint n) hpoint
  rw [integral_indicator_const _ hS, smul_eq_mul] at hm
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos (p*k))).2 (hm.trans (htotal n))

/-- The survival probability for the event used in the signed-sum trial argument. -/
theorem adaptive_trial_all_fail_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (ready failure : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hready : ∀ j, Measurable[ℱ j] (ready j))
    (hfailure : ∀ j, Measurable[ℱ (j+1)] (failure j))
    (hr : ∀ j x, ready j x ∈ Icc 0 1) (hf : ∀ j x, failure j x ∈ Icc 0 1)
    (hconditional : ∀ j, μ[failure j | ℱ j] ≤ᵐ[μ] fun x => 1 - p * ready j x)
    (n : ℕ) (k : ℝ) :
    μ.real {x | (∀ j < n, failure j x = 1) ∧ k ≤ ∑ j ∈ Finset.range n, ready j x} ≤
      Real.exp (-p*k) := by
  refine adaptive_trial_survival_le μ ℱ ready failure p hp hready hfailure hr hf hconditional
    n k _ ?_ (fun _ hx => hx)
  have hmeas : Measurable (fun x => ∑ j ∈ Finset.range n, ready j x) :=
    Finset.measurable_sum _ fun j _ => (hready j).mono (ℱ.le _) le_rfl
  have hfailEvent : MeasurableSet {x | ∀ j < n, failure j x = 1} := by
    rw [show {x | ∀ j < n, failure j x = 1} =
        ⋂ j : Fin n, {x | failure j.val x = 1} by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩]
    exact MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((hfailure j.val).mono (ℱ.le _) le_rfl) measurable_const
  exact hfailEvent.inter (measurableSet_le measurable_const hmeas)

end Erdos461

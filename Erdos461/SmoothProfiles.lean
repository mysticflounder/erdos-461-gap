module

public import Erdos461.Incidences
public import Erdos461.LimitProfile

/-!
# From smooth incidence tests to interval profiles

Apply the vanishing-moment argument to the finite incidence measures of §3
of docs/461/gap-escape.md. The smooth-test estimate itself remains a premise.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos461

@[expose] public section

namespace DivisorFamily

variable {n T : ℕ} (F : DivisorFamily n T)

noncomputable def atom (A : ℝ) (j : DivisorIncidence T) : Measure ℝ :=
  ENNReal.ofReal (1 / (T : ℝ)) • Measure.dirac (coord A j)

noncomputable def measure (A : ℝ) (P : DivisorIncidence T → Prop) : Measure ℝ := by
  classical
  exact ∑ j ∈ F.pool, if P j then atom A j else 0

theorem measure_mono (A : ℝ) {P Q : DivisorIncidence T → Prop} (h : ∀ j, P j → Q j) :
    F.measure A P ≤ F.measure A Q := by
  classical
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : P j
  · simp [hp, h j hp]
  · rw [ite_eq_right hp]
    exact Measure.zero_le _

private theorem measure_apply (A : ℝ) (P : DivisorIncidence T → Prop) (S : Set ℝ) :
    F.measure A P S = (by
      classical
      exact ∑ j ∈ F.pool, if coord A j ∈ S ∧ P j then ENNReal.ofReal (1 / (T : ℝ)) else 0) := by
  classical
  rw [measure, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : P j <;> by_cases hj : coord A j ∈ S <;>
    simp [hp, hj, atom, Measure.dirac_apply]

instance (A : ℝ) (P : DivisorIncidence T → Prop) : IsFiniteMeasure (F.measure A P) where
  measure_univ_lt_top := by
    classical
    rw [F.measure_apply A P univ]
    exact ENNReal.sum_lt_top.mpr (fun j _ => by split <;> simp)

theorem measure_real (A : ℝ) (P : DivisorIncidence T → Prop) (S : Set ℝ) :
    (F.measure A P).real S = F.mass A S P := by
  classical
  rw [measureReal_def, F.measure_apply A P S, ENNReal.toReal_sum (by
    intro j _
    split <;> simp)]
  unfold mass
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

end DivisorFamily

variable {n T : ℕ → ℕ} (family : ∀ k, DivisorFamily (n k) (T k)) (A : ℕ → ℝ)

noncomputable def totalMeasure (k : ℕ) : Measure ℝ :=
  (family k).measure (A k) (fun _ => True)

noncomputable def classMeasure (cl : ExceptionalClass) (k : ℕ) : Measure ℝ :=
  (family k).measure (A k) (fun j => (family k).exceptional j ∧ (family k).classOf j = cl)

instance (k : ℕ) : IsFiniteMeasure (totalMeasure family A k) := by
  unfold totalMeasure
  infer_instance

instance (cl : ExceptionalClass) (k : ℕ) : IsFiniteMeasure (classMeasure family A cl k) := by
  unfold classMeasure
  infer_instance

/-- Transfer on smooth tests and moment cancellation supply the total and
failed interval estimates. Late exclusion and shifting are separate premises. -/
theorem profileEstimates_of_smooth {c C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hTotal : ∀ f : SmoothTest c,
      Tendsto (fun k => ∫ x, f x ∂(totalMeasure family A k)) atTop (𝓝 (C * testIntegral c f)))
    (hFailed : ∀ f : SmoothTest c, testMoments c m f = 0 →
      Tendsto (fun k => ∫ x, f x ∂(classMeasure family A .failed k)) atTop (𝓝 0))
    (hLate : ∀ a b : ℝ, a < b → b < c →
      Tendsto (fun k => classProfile family A .late k (Ioo a b)) atTop (𝓝 0))
    (hShift : ∀ (σ : ℕ → ℕ) (θ : ℝ), Tendsto σ atTop atTop →
      (∀ a b : ℝ, 0 < a → a < b → b < c →
        Tendsto (fun k => classProfile family A .early (σ k) (Ioo a b))
          atTop (𝓝 (θ * (b - a)))) →
      ∀ a b : ℝ, a < b → b < 0 → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ k in atTop, θ * (b - a) - δ < classProfile family A .early (σ k) (Ioo a b)) :
    ProfileEstimates family A C c where
  totalOpen a b hab hbc := by
    simpa [totalMeasure, DivisorFamily.measure_real, totalProfile] using
      tendsto_interval_mass_of_smooth_tests (totalMeasure family A) hC hab hbc hTotal
        measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  totalClosed a b hab hbc := by
    simpa [totalMeasure, DivisorFamily.measure_real, totalProfile] using
      tendsto_interval_mass_of_smooth_tests (totalMeasure family A) hC hab hbc hTotal
        measurableSet_Icc Ioo_subset_Icc_self Subset.rfl
  failedSubsequence σ hσ := by
    have hle : ∀ n, classMeasure family A .failed n ≤ totalMeasure family A n :=
      fun n => (family n).measure_mono (A n) (fun _ _ => trivial)
    obtain ⟨β, hβ, φ, hφ, hlim⟩ := exists_constant_interval_subsubsequence
      (classMeasure family A .failed) (totalMeasure family A) hle hFailed hTotal σ hσ
    refine ⟨φ, hφ.tendsto_atTop, β, hβ, ?_⟩
    intro a b hab hbc
    simpa [classMeasure, DivisorFamily.measure_real, classProfile] using
      hlim a b hab hbc (Ioo a b) measurableSet_Ioo Subset.rfl Ioo_subset_Icc_self
  late := hLate
  shift := hShift

end

end Erdos461

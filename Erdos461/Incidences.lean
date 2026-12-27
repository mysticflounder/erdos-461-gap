module

public import Erdos461.Basic
public import Erdos461.Assembly
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite divisor incidences

The pool in §3 of docs/461/gap-escape.md is an input. The counts retain both
distinguished primes and distinguish the three classes on exceptional rows.
-/

open Filter Set
open scoped Topology

namespace Erdos461

@[expose] public section

structure DivisorIncidence (T : ℕ) where
  row : Fin T
  divisor : ℕ
  p : ℕ
  q : ℕ
  deriving DecidableEq

inductive ExceptionalClass where
  | failed
  | early
  | late
  deriving DecidableEq

private theorem ExceptionalClass.cases_eq (c : ExceptionalClass) :
    c = .failed ∨ c = .early ∨ c = .late := by
  cases c <;> simp

structure DivisorFamily (n T : ℕ) where
  pool : Finset (DivisorIncidence T)
  pos : ∀ j ∈ pool, 0 < j.divisor
  dvd : ∀ j ∈ pool, j.divisor ∣ label n T j.row
  classOf : DivisorIncidence T → ExceptionalClass

namespace DivisorFamily

variable {n T : ℕ} (F : DivisorFamily n T)

noncomputable def coord (A : ℝ) (j : DivisorIncidence T) : ℝ :=
  (Real.log (j.divisor : ℝ) - Real.log (T : ℝ)) / A

noncomputable def mass (A : ℝ) (S : Set ℝ) (P : DivisorIncidence T → Prop) : ℝ := by
  classical
  exact (∑ j ∈ F.pool, if coord A j ∈ S ∧ P j then (1 : ℝ) / T else 0)

def exceptional (_F : DivisorFamily n T) (j : DivisorIncidence T) : Prop :=
  T < label n T j.row

theorem exceptional_of_coord_pos {A : ℝ} (hA : 0 < A)
    {j : DivisorIncidence T} (hj : j ∈ F.pool) (h : 0 < coord A j) :
    F.exceptional j := by
  have hT : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt j.row.isLt)
  have hp : (0 : ℝ) < j.divisor := by exact_mod_cast F.pos j hj
  have hd : (Real.log (T : ℝ)) < Real.log (j.divisor : ℝ) := by
    unfold coord at h
    have h' := (div_pos_iff_of_pos_right hA).mp h
    linarith
  have hlt := (Real.log_lt_log_iff hT hp).mp hd
  have hdvd := Nat.le_of_dvd (label_pos n T j.row) (F.dvd j hj)
  exact lt_of_lt_of_le (by exact_mod_cast hlt) hdvd

theorem mass_nonneg (A : ℝ) (S : Set ℝ) (P : DivisorIncidence T → Prop) :
    0 ≤ F.mass A S P := by
  classical
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem mass_split_pos (A a b : ℝ) (hA : 0 < A) (ha : 0 < a) :
    F.mass A (Ioo a b) (fun _ => True) =
      F.mass A (Ioo a b) (fun j => F.exceptional j ∧ F.classOf j = .failed) +
      F.mass A (Ioo a b) (fun j => F.exceptional j ∧ F.classOf j = .early) +
      F.mass A (Ioo a b) (fun j => F.exceptional j ∧ F.classOf j = .late) := by
  classical
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  by_cases h : coord A j ∈ Ioo a b
  · have he := F.exceptional_of_coord_pos hA hj (ha.trans h.1)
    rcases (F.classOf j).cases_eq with hcl | hcl | hcl <;> simp [h, he, hcl]
  · simp [h]

theorem mass_split_le (A : ℝ) (S : Set ℝ) :
    F.mass A S (fun j => ¬F.exceptional j) +
      F.mass A S (fun j => F.exceptional j ∧ F.classOf j = .failed) +
      F.mass A S (fun j => F.exceptional j ∧ F.classOf j = .early) ≤
      F.mass A S (fun _ => True) := by
  classical
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h : coord A j ∈ S
  · by_cases he : F.exceptional j
    · rcases (F.classOf j).cases_eq with hcl | hcl | hcl <;> simp [h, he, hcl]
    · simp [h, he]
  · simp [h]

theorem mass_cover (A M u : ℝ) :
    F.mass A (Icc (-M) 0) (fun j => ¬F.exceptional j) ≤
      F.mass A (Ioo (-M - 1) (-u)) (fun j => ¬F.exceptional j) +
      F.mass A (Icc (-u) 0) (fun _ => True) := by
  classical
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases h : coord A j ∈ Icc (-M) 0 ∧ ¬F.exceptional j
  · by_cases hx : coord A j < -u
    · have hleft : coord A j ∈ Ioo (-M - 1) (-u) := ⟨by linarith [h.1.1], hx⟩
      rw [ite_eq_left h, ite_eq_left (And.intro hleft h.2)]
      split <;> simp
    · have hright : coord A j ∈ Icc (-u) 0 := ⟨le_of_not_gt hx, h.1.2⟩
      rw [ite_eq_left h, ite_eq_left (And.intro hright trivial)]
      split <;> simp
  · rw [ite_eq_right h]
    split <;> split <;> positivity

end DivisorFamily

variable {n T : ℕ → ℕ} (family : ∀ k, DivisorFamily (n k) (T k)) (A : ℕ → ℝ)

noncomputable def totalProfile (k : ℕ) (S : Set ℝ) : ℝ :=
  (family k).mass (A k) S (fun _ => True)

noncomputable def classProfile (cl : ExceptionalClass) (k : ℕ) (S : Set ℝ) : ℝ :=
  (family k).mass (A k) S (fun j => (family k).exceptional j ∧ (family k).classOf j = cl)

noncomputable def ordinaryProfile (k : ℕ) (S : Set ℝ) : ℝ :=
  (family k).mass (A k) S (fun j => ¬(family k).exceptional j)

/-- Interval-mass estimates needed in §3 of docs/461/gap-escape.md. In the paper
these are supplied by transfer, signed cancellation, sparse counting and shifts. -/
structure ProfileEstimates (C c : ℝ) : Prop where
  totalOpen : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => totalProfile family A k (Ioo a b)) atTop (𝓝 (C * (b - a)))
  totalClosed : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => totalProfile family A k (Icc a b)) atTop (𝓝 (C * (b - a)))
  failedSubsequence : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
    ∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧ ∃ β : ℝ, β ∈ Icc 0 C ∧
      ∀ a b : ℝ, a < b → b < c →
        Tendsto (fun k => classProfile family A .failed (σ (ρ k)) (Ioo a b))
          atTop (𝓝 (β * (b - a)))
  late : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => classProfile family A .late k (Ioo a b)) atTop (𝓝 0)
  shift : ∀ (σ : ℕ → ℕ) (θ : ℝ), Tendsto σ atTop atTop →
    (∀ a b : ℝ, 0 < a → a < b → b < c →
      Tendsto (fun k => classProfile family A .early (σ k) (Ioo a b))
        atTop (𝓝 (θ * (b - a)))) →
    ∀ a b : ℝ, a < b → b < 0 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, θ * (b - a) - δ < classProfile family A .early (σ k) (Ioo a b)

/-- The ordinary incidence count below zero given the interval-mass estimates. -/
theorem incidence_exhaustion {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hA : ∀ᶠ k in atTop, 0 < A k) (est : ProfileEstimates family A C c)
    {M : ℝ} (hM : 0 < M) :
    Tendsto (fun k => ordinaryProfile family A k (Icc (-M) 0)) atTop (𝓝 0) := by
  apply ordinary_mass_tendsto_zero (totalProfile family A) (classProfile family A .failed)
    (classProfile family A .early) (classProfile family A .late) (ordinaryProfile family A)
    C c hc hC est.totalOpen est.totalClosed est.failedSubsequence est.late _ est.shift _ _ _ M hM
  · filter_upwards [hA] with k hk a b ha _ _
    exact (family k).mass_split_pos (A k) a b hk ha
  · intro k a b _ _
    exact (family k).mass_split_le (A k) (Ioo a b)
  · intro k M u _ _
    exact (family k).mass_cover (A k) M u
  · intro k S
    exact (family k).mass_nonneg (A k) S _

end

end Erdos461

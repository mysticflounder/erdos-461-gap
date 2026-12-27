module

public import Mathlib

/-!
# Finite moment expansion of a subset-sum profile

Appendix D of `paper/erdos-461-gap.tex`,
in the subsection on integrating one term of the moment.
Point indices remain distinct even if their real coordinates coincide.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos461

/-- Sum a translated test over an admissible family of subsets of the point indices. -/
noncomputable def subsetProfile {ι : Type*} (family : Finset (Finset ι))
    (x : ι → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ S ∈ family, φ (t - ∑ i ∈ S, x i)

/-- The column of the binary incidence matrix corresponding to point `i`. -/
def subsetColumn {ι : Type*} [DecidableEq ι] {m : ℕ}
    (S : Fin m → Finset ι) (i : ι) (r : Fin m) : ℝ :=
  if i ∈ S r then 1 else 0

/-- One moment term, evaluated at the argument vector `t • 1 - ∑ i, x i • b i`. -/
noncomputable def subsetMomentTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (x : ι → ℝ) (φ : ℝ → ℝ) (S : Fin m → Finset ι) (t : ℝ) : ℝ :=
  ∏ r, φ (t - ∑ i, subsetColumn S i r * x i)

/-- Expand the even absolute moment into terms indexed by ordered tuples of
admissible subsets. The real factors keep the signs of the test function. -/
theorem subsetProfile_abs_pow_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (family : Finset (Finset ι)) (x : ι → ℝ) (φ : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    |subsetProfile family x φ t| ^ (2 * k) =
      ∑ S ∈ Fintype.piFinset (fun _ : Fin (2 * k) => family), subsetMomentTerm x φ S t := by
  rw [← abs_pow, abs_of_nonneg ((even_two_mul k).pow_nonneg _), subsetProfile,
    Finset.sum_pow']
  refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun r _ => ?_
  simp only [subsetColumn, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem subsetMomentTerm_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) (x : ι → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (S : Fin m → Finset ι) : Integrable (subsetMomentTerm x φ S) := by
  have hcont : Continuous (subsetMomentTerm x φ S) := by
    unfold subsetMomentTerm
    exact continuous_finsetProd _ fun r _ => hφ.comp (continuous_id.sub continuous_const)
  apply hcont.integrable_of_hasCompactSupport
  let r : Fin m := ⟨0, hm⟩
  let first : ℝ → ℝ := fun t => φ (t - ∑ i, subsetColumn S i r * x i)
  have hfirst : HasCompactSupport first := hφc.comp_homeomorph (Homeomorph.subRight _)
  refine HasCompactSupport.of_support_subset_isCompact hfirst ?_
  intro t ht
  apply subset_tsupport first
  intro hzero
  exact ht (Finset.prod_eq_zero (Finset.mem_univ r) hzero)

/-- Integrate the even moment term by term for a continuous compactly supported
test. A positive moment order ensures every term contains a compactly supported
factor. -/
theorem subsetProfile_integral_abs_pow_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (family : Finset (Finset ι)) (x : ι → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (k : ℕ) (hk : 0 < k) :
    (∫ t, |subsetProfile family x φ t| ^ (2 * k)) =
      ∑ S ∈ Fintype.piFinset (fun _ : Fin (2 * k) => family), ∫ t, subsetMomentTerm x φ S t := by
  simp_rw [subsetProfile_abs_pow_eq_sum]
  exact integral_finsetSum _ fun S _ => subsetMomentTerm_integrable (by omega) x hφ hφc S

end Erdos461

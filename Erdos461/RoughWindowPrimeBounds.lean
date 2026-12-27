module

public import Erdos461.RoughWindow
public import Erdos461.WeightedPrimeSums

/-!
# Uniform prime bounds for Erdős Problem 461's rough divisor windows

This discharges the two prime-estimate inputs of `rough_window_divisor_sum_le`
using the weighted prime-sum and reciprocal prime-interval estimates.
-/

public section

open scoped BigOperators
open Finset

namespace Erdos461

private theorem sum_primes_closed_le (S : Finset ℕ) (f : ℕ → ℝ) (a b E : ℝ)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hf : ∀ p, 0 ≤ f p)
    (hS : ∀ p ∈ S, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b)
    (hedge : ∀ p : ℕ, (p : ℝ) = a → f p ≤ E) :
    ∑ p ∈ S, f p ≤ (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f p) + E := by
  classical
  have hlower : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) = a), f p ≤ E := by
    by_cases he : (⌊a⌋₊ : ℝ) = a
    · calc
        ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) = a), f p ≤
            ∑ p ∈ ({⌊a⌋₊} : Finset ℕ), f p := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
          intro p hp
          rw [mem_singleton]
          exact_mod_cast (mem_filter.mp hp).2.trans he.symm
        _ ≤ E := by simpa using hedge ⌊a⌋₊ he
    · have hempty : S.filter (fun p : ℕ => (p : ℝ) = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hpa := (mem_filter.mp hp).2
        exact he (by rw [← hpa, Nat.floor_natCast])
      simpa [hempty] using hE
  have hupper : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) = a), f p ≤
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f p := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
    intro p hp
    obtain ⟨hpS, hne⟩ := mem_filter.mp hp
    obtain ⟨hpprime, hl, hr⟩ := hS p hpS
    have hlt : a < (p : ℝ) := hl.lt_of_ne (fun he => hne he.symm)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr hlt, Nat.le_floor hr⟩, hpprime⟩
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) = a)]
  linarith

private theorem weighted_prime_interval_eq {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) / p =
      weightedPrimeSum ⌊b⌋₊ - weightedPrimeSum ⌊a⌋₊ := by
  classical
  have hsubset : (Icc 0 ⌊a⌋₊).filter Nat.Prime ⊆ (Icc 0 ⌊b⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI, hpprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,
      (mem_Icc.mp hpI).2.trans (Nat.floor_mono hab)⟩, hpprime⟩
  have hsdiff : (Icc 0 ⌊b⌋₊).filter Nat.Prime \ (Icc 0 ⌊a⌋₊).filter Nat.Prime =
      (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, mem_filter, mem_Icc, Nat.zero_le, true_and, mem_Ioc]
    constructor
    · rintro ⟨⟨hpb, hpp⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun hpa => hnot ⟨hpa, hpp⟩), hpb⟩, hpp⟩
    · rintro ⟨⟨hpa, hpb⟩, hpp⟩
      exact ⟨⟨hpb, hpp⟩, fun h => hpa.not_ge h.1⟩
  have hsum := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ) / p) hsubset
  rw [hsdiff] at hsum
  rw [weightedPrimeSum, weightedPrimeSum, Nat.primesLE_eq_filter_Icc_zero,
    Nat.primesLE_eq_filter_Icc_zero]
  linarith

private theorem closed_of_log_bounds {A l r : ℝ} (hA : 0 < A) {p : ℕ}
    (hp : p.Prime) (hl : l ≤ roughWindowCoordinate A p) (hr : roughWindowCoordinate A p ≤ r) :
    Real.exp (A * l) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (A * r) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · calc
      Real.exp (A * l) ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr (by
        simpa [mul_comm] using (le_div_iff₀ hA).mp hl)
      _ = (p : ℝ) := Real.exp_log hp0
  · apply (Real.log_le_iff_le_exp hp0).mp
    simpa [mul_comm] using (div_le_iff₀ hA).mp hr

/-- The scaled local prime moment is bounded uniformly in the translated window. -/
theorem rough_window_prime_local_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A y v H u : ℝ, 1 ≤ A → 1 ≤ y → 1 ≤ H →
      (∑ p ∈ (roughWindowPrimes A y v).filter
        (fun p => u ≤ roughWindowCoordinate A p ∧ roughWindowCoordinate A p ≤ u + H),
        roughWindowCoordinate A p * (p : ℝ)⁻¹) ≤ C * H := by
  classical
  obtain ⟨B, hB, hweighted⟩ := weighted_prime_sum_real_bounded_error
  refine ⟨2 + 2 * B, by linarith, ?_⟩
  intro A y v H u hA hy hH
  have hA0 : 0 < A := by linarith
  let x := roughWindowCoordinate A
  let S := (roughWindowPrimes A y v).filter (fun p => u ≤ x p ∧ x p ≤ u + H)
  let l := max y u
  let r := u + H
  have hlu : u ≤ l := le_max_right _ _
  have hl1 : 1 ≤ l := hy.trans (le_max_left _ _)
  have hS : ∀ p ∈ S, p.Prime ∧ l ≤ x p ∧ x p ≤ r := by
    intro p hp
    obtain ⟨hpP, hlp, hrp⟩ := mem_filter.mp hp
    have hpP' := (mem_filter.mp hpP).2
    exact ⟨hpP'.1, max_le hpP'.2.1 hlp, hrp⟩
  by_cases hlr : l ≤ r
  · let a := Real.exp (A * l)
    let b := Real.exp (A * r)
    have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have hab : a ≤ b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlr hA0.le)
    have hb1 : 1 ≤ b := ha1.trans hab
    have hf : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / p := fun p =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hedge : ∀ p : ℕ, (p : ℝ) = a → Real.log (p : ℝ) / p ≤ 1 := by
      intro p hp
      have hp0 : 0 < (p : ℝ) := by rw [hp]; exact Real.exp_pos _
      apply (div_le_iff₀ hp0).mpr
      linarith [Real.log_le_sub_one_of_pos hp0]
    have hsum := sum_primes_closed_le S (fun p => Real.log (p : ℝ) / p) a b 1 ha0
      zero_le_one hf (fun p hp => ⟨(hS p hp).1,
        closed_of_log_bounds hA0 (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2⟩) hedge
    rw [weighted_prime_interval_eq hab] at hsum
    have haerr := (abs_le.mp (hweighted a ha1)).1
    have hberr := (abs_le.mp (hweighted b hb1)).2
    have halog : Real.log a = A * l := Real.log_exp _
    have hblog : Real.log b = A * r := Real.log_exp _
    have hwidth : r - l ≤ H := by dsimp [r]; linarith
    have hscaled : A * r - A * l ≤ A * H := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left hwidth hA0.le
    have hmass : ∑ p ∈ S, Real.log (p : ℝ) / p ≤ A * H + (2 * B + 1) := by
      linarith [halog, hblog]
    change (∑ p ∈ S, x p * (p : ℝ)⁻¹) ≤ _
    have hrewrite (p : ℕ) : x p * (p : ℝ)⁻¹ = (Real.log (p : ℝ) / p) / A := by
      simp only [x, roughWindowCoordinate, div_eq_mul_inv]
      ring
    simp_rw [hrewrite, ← sum_div]
    apply (div_le_iff₀ hA0).mpr
    have hAH : 1 ≤ A * H := one_le_mul_of_one_le_of_one_le hA hH
    have herr : 2 * B + 1 ≤ (2 * B + 1) * (A * H) :=
      le_mul_of_one_le_right (by linarith) hAH
    nlinarith only [hmass, herr]
  · have hS0 : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hlr ((hS p hp).2.1.trans (hS p hp).2.2)
    change ∑ p ∈ S, x p * (p : ℝ)⁻¹ ≤ _
    rw [hS0, sum_empty]
    positivity

/-- The reciprocal Euler product over the rough-window primes is bounded by `K * v / y`. -/
theorem rough_window_prime_product_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A y v : ℝ, 1 ≤ A → 1 ≤ y → y ≤ v →
      ∏ p ∈ roughWindowPrimes A y v, (1 + (p : ℝ)⁻¹) ≤ K * v / y := by
  classical
  obtain ⟨B, hB, hrecip⟩ := prime_reciprocal_interval_bounded_error
  refine ⟨Real.exp (B + 1), (Real.exp_pos _).le, ?_⟩
  intro A y v hA hy hyv
  have hA0 : 0 < A := by linarith
  have hy0 : 0 < y := by linarith
  have hv0 := hy0.trans_le hyv
  let a := Real.exp (A * y)
  let b := Real.exp (A * v)
  let P := roughWindowPrimes A y v
  have ha1 : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos hA0 hy0)
  have hab : a ≤ b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyv hA0.le)
  have ha0 : 0 < a := Real.exp_pos _
  have hS : ∀ p ∈ P, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b := by
    intro p hp
    obtain ⟨hpprime, hpl, hpr⟩ := (mem_filter.mp hp).2
    exact ⟨hpprime, closed_of_log_bounds hA0 hpprime hpl hpr⟩
  have hsum := sum_primes_closed_le P (fun p => (p : ℝ)⁻¹) a b a⁻¹ ha0.le
    (inv_nonneg.mpr ha0.le) (fun p => by positivity) hS
    (fun p hp => by rw [hp])
  have hl : Real.log a = A * y := Real.log_exp _
  have hr : Real.log b = A * v := Real.log_exp _
  have hratio : Real.log b / Real.log a = v / y := by
    rw [hl, hr, mul_div_mul_left _ _ hA0.ne']
  have hAy : 1 ≤ Real.log a := by rw [hl]; exact one_le_mul_of_one_le_of_one_le hA hy
  have herror : B / Real.log a ≤ B := div_le_self hB hAy
  have hedge : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
  have hupper := (abs_le.mp (hrecip a b ha1 hab)).2
  rw [hratio] at hupper
  have hmass : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ Real.log (v / y) + (B + 1) := by linarith
  calc
    ∏ p ∈ P, (1 + (p : ℝ)⁻¹) ≤ ∏ p ∈ P, Real.exp ((p : ℝ)⁻¹) := by
      apply prod_le_prod₀
      · intro p _
        positivity
      · intro p _
        simpa [add_comm] using Real.add_one_le_exp ((p : ℝ)⁻¹)
    _ = Real.exp (∑ p ∈ P, (p : ℝ)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (v / y) + (B + 1)) := Real.exp_le_exp.mpr hmass
    _ = Real.exp (B + 1) * v / y := by
      rw [Real.exp_add, Real.exp_log (div_pos hv0 hy0), mul_comm, mul_div_assoc]

/-- The rough-window divisor estimate holds with an absolute constant, for every finite set
of squarefree integers satisfying the logarithmic window and roughness conditions. -/
theorem rough_window_divisor_sum_le_of_prime_estimates :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Finset ℕ) (A v H y : ℝ),
      1 ≤ A → 1 ≤ H → 1 ≤ y →
      (∀ d ∈ D, Squarefree d) →
      (∀ d ∈ D, v - H ≤ roughWindowCoordinate A d ∧ roughWindowCoordinate A d ≤ v) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, y ≤ roughWindowCoordinate A p) →
      ∑ d ∈ D, (d : ℝ)⁻¹ ≤ C * (1 + H / y) := by
  obtain ⟨K, hK, hprod⟩ := rough_window_prime_product_bound
  obtain ⟨L, hL, hlocal⟩ := rough_window_prime_local_bound
  have hmax : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  let c := 2 * K * max 1 L
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨1 + c, by positivity, ?_⟩
  intro D A v H y hA hH hy hsq hwindow hrough
  have hA0 : 0 < A := by linarith
  have hy0 : 0 < y := by linarith
  have hH0 : 0 ≤ H := by linarith
  calc
    ∑ d ∈ D, (d : ℝ)⁻¹ ≤ 1 + 2 * K * max 1 L * H / y :=
      rough_window_divisor_sum_le D A v H y L K hA0 hy0 hH0 hK hsq hwindow hrough
        (hprod A y v hA hy) (fun u => hlocal A y v H u hA hy hH)
    _ = 1 + c * (H / y) := by rw [mul_div_assoc]
    _ ≤ (1 + c) * (1 + H / y) := by nlinarith only [hc, div_nonneg hH0 hy0.le]

end Erdos461

module

public import Mathlib

/-!
# Divisor weights in logarithmic intervals for Erdős Problem 461

The finite argument behind `paper/auxiliary.tex`, Lemma `lem:rough-window`.
The analytic estimates for primes enter as explicit finite-sum and product hypotheses.
-/

public section

open scoped BigOperators
open Finset

namespace Erdos461

private theorem sum_weighted_subsets_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : Finset (Finset ι)) (x w : ι → ℝ) (v H M : ℝ)
    (hF : F ⊆ s.powerset)
    (hx : ∀ p ∈ s, 0 ≤ x p) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hwindow : ∀ S ∈ F, v - H ≤ ∑ p ∈ S, x p ∧ ∑ p ∈ S, x p ≤ v)
    (hlocal : ∀ u : ℝ, (∑ p ∈ s.filter (fun p => u ≤ x p ∧ x p ≤ u + H),
      x p * w p) ≤ M) :
    ∑ S ∈ F, (∑ p ∈ S, x p) * (∏ p ∈ S, w p) ≤ M * ∏ p ∈ s, (1 + w p) := by
  classical
  let X (S : Finset ι) := ∑ p ∈ S, x p
  let W (S : Finset ι) := ∏ p ∈ S, w p
  let window (S : Finset ι) := s.filter (fun p => v - H - X S ≤ x p ∧ x p ≤ v - H - X S + H)
  let remove : (Σ _ : Finset ι, ι) → (Σ _ : Finset ι, ι) := fun z => ⟨z.1.erase z.2, z.2⟩
  have hSsub : ∀ S ∈ F, S ⊆ s := fun S hS => mem_powerset.mp (hF hS)
  have hW : ∀ S ∈ s.powerset, 0 ≤ W S := fun S hS =>
    prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp)
  change ∑ S ∈ F, X S * W S ≤ _
  calc
    ∑ S ∈ F, X S * W S = ∑ z ∈ F.sigma id, x z.2 * W z.1 := by
      simp_rw [X, sum_mul, sum_sigma']
      rfl
    _ ≤ ∑ z ∈ s.powerset.sigma window, W z.1 * (x z.2 * w z.2) := by
      refine sum_le_sum_of_injOn remove ?_ ?_ ?_ ?_
      · rintro ⟨S, p⟩ ha ⟨B, q⟩ hb he
        have hp : p ∈ S := (mem_sigma.mp ha).2
        have hq : q ∈ B := (mem_sigma.mp hb).2
        have hpq : p = q := congrArg (fun z : Σ _ : Finset ι, ι => z.2) he
        subst q
        have hSB : S.erase p = B.erase p := congrArg Sigma.fst he
        have hSB' : S = B := by rw [← insert_erase hp, hSB, insert_erase hq]
        subst B
        rfl
      · intro z hz
        obtain ⟨⟨S, p⟩, hSp, rfl⟩ := mem_image.mp hz
        obtain ⟨hS, hp⟩ := mem_sigma.mp hSp
        have hadd := sum_erase_add S x (show p ∈ S from hp)
        have hbounds := hwindow S hS
        refine mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset p S).trans (hSsub S hS)), ?_⟩
        exact mem_filter.mpr ⟨hSsub S hS hp, by
          change v - H - X (S.erase p) ≤ x p ∧ x p ≤ v - H - X (S.erase p) + H
          change X (S.erase p) + x p = X S at hadd
          change v - H ≤ X S ∧ X S ≤ v at hbounds
          constructor <;> linarith [hbounds.1, hbounds.2]⟩
      · rintro ⟨S, p⟩ hz
        have hp := (mem_sigma.mp hz).2
        change x p * W S ≤ W (S.erase p) * (x p * w p)
        have hprod : W (S.erase p) * w p = W S := prod_erase_mul S w hp
        rw [← hprod]
        ring_nf
        exact le_rfl
      · rintro ⟨S, p⟩ hz -
        obtain ⟨hS, hp⟩ := mem_sigma.mp hz
        have hp' : p ∈ s := (mem_filter.mp hp).1
        exact mul_nonneg (hW S hS) (mul_nonneg (hx p hp') (hw p hp'))
    _ = ∑ S ∈ s.powerset, W S * ∑ p ∈ window S, x p * w p := by
      rw [sum_sigma]
      simp_rw [mul_sum]
    _ ≤ ∑ S ∈ s.powerset, W S * M := by
      exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hlocal _) (hW S hS)
    _ = M * ∏ p ∈ s, (1 + w p) := by rw [← sum_mul, prod_one_add, mul_comm]

/-- The reciprocal product and translated local moment estimates bound the total weight of
subsets whose additive coordinate lies in a window of width `H`. -/
theorem rough_window_subset_weight_le {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (F : Finset (Finset ι)) (x w : ι → ℝ) (v H y C K : ℝ)
    (hy : 0 < y) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hF : F ⊆ P.powerset) (hx : ∀ p ∈ P, y ≤ x p) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hwindow : ∀ S ∈ F, v - H ≤ ∑ p ∈ S, x p ∧ ∑ p ∈ S, x p ≤ v)
    (hproduct : y ≤ v → ∏ p ∈ P, (1 + w p) ≤ K * v / y)
    (hlocal : ∀ u : ℝ, (∑ p ∈ P.filter (fun p => u ≤ x p ∧ x p ≤ u + H),
      x p * w p) ≤ C * H) :
    ∑ S ∈ F, ∏ p ∈ S, w p ≤ 1 + 2 * K * max 1 C * H / y := by
  classical
  let X (S : Finset ι) := ∑ p ∈ S, x p
  let W (S : Finset ι) := ∏ p ∈ S, w p
  have hSsub : ∀ S ∈ F, S ⊆ P := fun S hS => mem_powerset.mp (hF hS)
  have hW : ∀ S ∈ P.powerset, 0 ≤ W S := fun S hS =>
    prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp)
  have hx' : ∀ p ∈ P, 0 ≤ x p := fun p hp => hy.le.trans (hx p hp)
  have hmax : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
  have hboundnonneg : 0 ≤ 2 * K * max 1 C * H / y := by positivity
  change ∑ S ∈ F, W S ≤ _
  by_cases hv : y ≤ v
  · have hsumprod : ∑ S ∈ P.powerset, W S ≤ K * v / y := by
      rw [← prod_one_add]
      exact hproduct hv
    have hvpos : 0 < v := hy.trans_le hv
    by_cases hlow : v ≤ 2 * H
    · calc
        ∑ S ∈ F, W S ≤ ∑ S ∈ P.powerset, W S :=
          sum_le_sum_of_subset_of_nonneg hF fun S hS _ => hW S hS
        _ ≤ K * v / y := hsumprod
        _ ≤ 2 * K * max 1 C * H / y := by
          apply div_le_div_of_nonneg_right _ hy.le
          calc
            K * v ≤ K * (2 * H) := mul_le_mul_of_nonneg_left hlow hK
            _ = 2 * K * 1 * H := by ring
            _ ≤ 2 * K * max 1 C * H := by gcongr; exact le_max_left _ _
        _ ≤ _ := by linarith
    · have hmoment := sum_weighted_subsets_le P F x w v H (C * H) hF hx' hw hwindow hlocal
      have hprodnonneg : 0 ≤ ∏ p ∈ P, (1 + w p) :=
        prod_nonneg fun p hp => by linarith [hw p hp]
      have hCH : C * H ≤ max 1 C * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH
      calc
        ∑ S ∈ F, W S ≤ (2 / v) * ∑ S ∈ F, X S * W S := by
          rw [mul_sum]
          apply sum_le_sum
          intro S hS
          have hXS : v - H ≤ X S := (hwindow S hS).1
          have hfac : 1 ≤ 2 / v * X S := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hvpos]
            linarith
          calc
            W S = 1 * W S := (one_mul _).symm
            _ ≤ (2 / v * X S) * W S := mul_le_mul_of_nonneg_right hfac (hW S (hF hS))
            _ = _ := mul_assoc _ _ _
        _ ≤ (2 / v) * (C * H * ∏ p ∈ P, (1 + w p)) :=
          mul_le_mul_of_nonneg_left hmoment (by positivity)
        _ ≤ (2 / v) * (max 1 C * H * (K * v / y)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hCH (hproduct hv) hprodnonneg (mul_nonneg hmax hH)) (by positivity)
        _ = 2 * K * max 1 C * H / y := by field_simp
        _ ≤ _ := by linarith
  · have hempty : F ⊆ {∅} := by
      intro S hS
      apply mem_singleton.mpr
      by_contra hSne
      obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp hSne
      have hyx := hx p (hSsub S hS hp)
      have hxX : x p ≤ X S := single_le_sum (fun q hq => hx' q (hSsub S hS hq)) hp
      exact hv (hyx.trans (hxX.trans (hwindow S hS).2))
    calc
      ∑ S ∈ F, W S ≤ ∑ S ∈ ({∅} : Finset (Finset ι)), W S := by
        apply sum_le_sum_of_subset_of_nonneg hempty
        intro S hS _
        rw [mem_singleton.mp hS]
        simp [W]
      _ = 1 := by simp [W]
      _ ≤ _ := by linarith

/-- The logarithmic coordinate used to specify the divisor windows. -/
@[expose] noncomputable def roughWindowCoordinate (A : ℝ) (m : ℕ) : ℝ := Real.log m / A

/-- The eligible primes with logarithmic coordinate between `y` and `v`. -/
@[expose] noncomputable def roughWindowPrimes (A y v : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊Real.exp (A * v)⌋₊ + 1)).filter fun p =>
    p.Prime ∧ y ≤ roughWindowCoordinate A p ∧ roughWindowCoordinate A p ≤ v

/-- A finite form of the rough-window bound for squarefree divisors. The hypotheses on the
reciprocal product and the local weighted prime sum are the analytic inputs of Appendix A.
The finite set `D` can be taken to be all eligible divisors up to `exp (A * v)`. -/
theorem rough_window_divisor_sum_le
    (D : Finset ℕ) (A v H y C K : ℝ)
    (hA : 0 < A) (hy : 0 < y) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hsq : ∀ d ∈ D, Squarefree d)
    (hwindow : ∀ d ∈ D, v - H ≤ roughWindowCoordinate A d ∧ roughWindowCoordinate A d ≤ v)
    (hrough : ∀ d ∈ D, ∀ p ∈ d.primeFactors, y ≤ roughWindowCoordinate A p)
    (hproduct : y ≤ v → ∏ p ∈ roughWindowPrimes A y v, (1 + (p : ℝ)⁻¹) ≤ K * v / y)
    (hlocal : ∀ u : ℝ,
      (∑ p ∈ (roughWindowPrimes A y v).filter
        (fun p => u ≤ roughWindowCoordinate A p ∧ roughWindowCoordinate A p ≤ u + H),
        roughWindowCoordinate A p * (p : ℝ)⁻¹) ≤ C * H) :
    ∑ d ∈ D, (d : ℝ)⁻¹ ≤ 1 + 2 * K * max 1 C * H / y := by
  classical
  let x := roughWindowCoordinate A
  let w (p : ℕ) : ℝ := (p : ℝ)⁻¹
  let P := roughWindowPrimes A y v
  let F := D.image Nat.primeFactors
  have hlog : ∀ d ∈ D, ∑ p ∈ d.primeFactors, x p = x d := by
    intro d hd
    change ∑ p ∈ d.primeFactors, Real.log (p : ℝ) / A = Real.log (d : ℝ) / A
    rw [← sum_div, ← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hsq d hd)]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  have hweight : ∀ d ∈ D, ∏ p ∈ d.primeFactors, w p = w d := by
    intro d hd
    simp only [w, prod_inv_distrib]
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hsq d hd)]
  have hsum : ∑ S ∈ F, ∏ p ∈ S, w p = ∑ d ∈ D, w d := by
    change (∑ S ∈ D.image Nat.primeFactors, ∏ p ∈ S, w p) = _
    rw [sum_image]
    · exact sum_congr rfl hweight
    · intro d hd e he hde
      calc
        d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq d hd)).symm
        _ = ∏ p ∈ e.primeFactors, p := by rw [hde]
        _ = e := Nat.prod_primeFactors_of_squarefree (hsq e he)
  have hsubset : F ⊆ P.powerset := by
    intro S hS
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hS
    refine mem_powerset.mpr ?_
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpx : x p ≤ x d := by
      have hpd := Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq d hd).ne_zero) (Nat.dvd_of_mem_primeFactors hp)
      apply div_le_div_of_nonneg_right _ hA.le
      exact Real.log_le_log (by exact_mod_cast hpprime.pos) (by exact_mod_cast hpd)
    have hpv : x p ≤ v := hpx.trans (hwindow d hd).2
    have hpexp : (p : ℝ) ≤ Real.exp (A * v) := by
      apply (Real.log_le_iff_le_exp (by exact_mod_cast hpprime.pos)).mp
      have hlogp := (div_le_iff₀ hA).mp hpv
      simpa [mul_comm] using hlogp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpexp)),
      hpprime, hrough d hd p hp, hpv⟩
  have hbounds : ∀ S ∈ F, v - H ≤ ∑ p ∈ S, x p ∧ ∑ p ∈ S, x p ≤ v := by
    intro S hS
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hS
    rw [hlog d hd]
    exact hwindow d hd
  change ∑ d ∈ D, w d ≤ _
  rw [← hsum]
  exact rough_window_subset_weight_le P F x w v H y C K hy hH hK hsubset
    (fun p hp => (mem_filter.mp hp).2.2.1) (fun p _ => by positivity) hbounds hproduct hlocal

end Erdos461

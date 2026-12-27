module

public import Erdos461.CRTTransfer

/-!
# Modular interpolation for Erdős problem 461

The sample argument in `paper/inverse-sieve.tex` produces a polynomial
vanishing on the sample. Each matching prime can use a different sample point.
Once their product exceeds the height bound at the candidate point, the same
polynomial vanishes there over the integers.
-/

public section

open Finset

namespace Erdos461.InverseInterpolation

/-- Agreement with integral zeros modulo distinct primes forces an integral
zero if the absolute value of the evaluation is below the product of the primes. -/
theorem interpolation_forces_zero {σ : Type*} (F : MvPolynomial σ ℤ) (x : σ → ℤ)
    (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (hmatch : ∀ q ∈ s, ∃ y : σ → ℤ, MvPolynomial.eval y F = 0 ∧
      ∀ j, (x j : ZMod q) = (y j : ZMod q))
    (hsmall : (MvPolynomial.eval x F).natAbs < ∏ q ∈ s, q) :
    MvPolynomial.eval x F = 0 := by
  have hdiv : (∏ q ∈ s, q) ∣ (MvPolynomial.eval x F).natAbs := by
    apply (CRTTransfer.prime_prod_dvd_iff hs).mpr
    intro q hq
    obtain ⟨y, hy, hxy⟩ := hmatch q hq
    let φ := Int.castRingHom (ZMod q)
    have heq : φ ∘ x = φ ∘ y := funext hxy
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    change φ (MvPolynomial.eval x F) = 0
    rw [MvPolynomial.map_eval, heq, ← MvPolynomial.map_eval, hy, map_zero]
  by_contra hn
  exact (Nat.not_le.mpr hsmall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv)

/-- Logarithmic form used when the tested primes have a lower bound on their
total logarithm and the polynomial evaluation has an exponential upper bound. -/
theorem interpolation_forces_zero_of_log_lt {σ : Type*}
    (F : MvPolynomial σ ℤ) (x : σ → ℤ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q)
    (hmatch : ∀ q ∈ s, ∃ y : σ → ℤ, MvPolynomial.eval y F = 0 ∧
      ∀ j, (x j : ZMod q) = (y j : ZMod q))
    {H : ℝ} (hbound : ((MvPolynomial.eval x F).natAbs : ℝ) ≤ Real.exp H)
    (hlog : H < ∑ q ∈ s, Real.log q) :
    MvPolynomial.eval x F = 0 := by
  apply interpolation_forces_zero F x s hs hmatch
  have hq : ∀ q ∈ s, 0 < (q : ℝ) := fun q h ↦ by exact_mod_cast (hs q h).pos
  have hpos : 0 < ∏ q ∈ s, (q : ℝ) := Finset.prod_pos hq
  rw [← Real.log_prod (fun q h ↦ (hq q h).ne')] at hlog
  have hlt := hbound.trans_lt (Real.exp_lt_exp.mpr hlog)
  rw [Real.exp_log hpos] at hlt
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_prod]
  exact hlt

/-- Evaluation on a box of radius `T` when each coefficient is bounded by `H`.
The support counts only the monomials actually present in the polynomial. -/
theorem eval_natAbs_le {σ : Type*} (F : MvPolynomial σ ℤ) (x : σ → ℤ)
    {T H d : ℕ} (hT : 1 ≤ T) (hx : ∀ j, (x j).natAbs ≤ T)
    (hd : F.totalDegree ≤ d)
    (hcoeff : ∀ e ∈ F.support, (F.coeff e).natAbs ≤ H) :
    (MvPolynomial.eval x F).natAbs ≤ F.support.card * (H * T ^ d) := by
  rw [MvPolynomial.eval_eq]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  rw [Int.natAbs_mul, Int.natAbs_prod]
  apply Nat.mul_le_mul (hcoeff e he)
  calc
    _ ≤ ∏ j ∈ e.support, T ^ e j := by
      apply Finset.prod_le_prod
      intro j _
      rw [Int.natAbs_pow]
      exact Nat.pow_le_pow_left (hx j) _
    _ = T ^ (∑ j ∈ e.support, e j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ d := Nat.pow_le_pow_right hT ((MvPolynomial.le_totalDegree he).trans hd)

/-- Each exponent in two variables is at most `d`, hence less than `T^d`. -/
theorem bivariate_support_bound (F : MvPolynomial (Fin 2) ℤ)
    {T d : ℕ} (hT : 1 < T) (hd : F.totalDegree ≤ d) :
    F.support.card ≤ T ^ (2 * d) := by
  let exponents : F.support → (Fin 2 → Fin (T ^ d)) := fun e i ↦
    ⟨e.val i, lt_of_le_of_lt
      (MvPolynomial.degreeOf_le_iff.mp ((F.degreeOf_le_totalDegree i).trans hd) _ e.prop)
      (Nat.lt_pow_self hT)⟩
  have hinj : Function.Injective exponents := by
    intro e e' he
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun he i)
  rw [Nat.mul_comm 2 d, pow_mul]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective exponents hinj

/-- The height and logarithmic threshold used in the sample argument.
Subtracting two polynomials with coefficients in `[0,T^(3d)]` bounds each
coefficient of their difference by `T^(3d)` in absolute value. -/
theorem interpolation_forces_zero_of_height
    (F : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q)
    (hmatch : ∀ q ∈ s, ∃ y : Fin 2 → ℤ, MvPolynomial.eval y F = 0 ∧
      ∀ j, (x j : ZMod q) = (y j : ZMod q))
    {T d : ℕ} (hT : 1 < T) (hx : ∀ j, (x j).natAbs ≤ T)
    (hd : F.totalDegree ≤ d)
    (hcoeff : ∀ e ∈ F.support, (F.coeff e).natAbs ≤ T ^ (3 * d))
    (hlog : 6 * (d : ℝ) * Real.log T < ∑ q ∈ s, Real.log q) :
    MvPolynomial.eval x F = 0 := by
  apply interpolation_forces_zero_of_log_lt F x s hs hmatch _ hlog
  have hcard := bivariate_support_bound F hT hd
  have hval := (eval_natAbs_le F x hT.le hx hd hcoeff).trans (Nat.mul_le_mul_right _ hcard)
  rw [← pow_add, ← pow_add, show 2 * d + (3 * d + d) = 6 * d by omega] at hval
  rw [show 6 * (d : ℝ) = ((6 * d : ℕ) : ℝ) by norm_cast, Real.exp_natCast_mul,
    Real.exp_log (by exact_mod_cast (show 0 < T by omega))]
  exact_mod_cast hval

end Erdos461.InverseInterpolation

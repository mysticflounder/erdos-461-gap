module

public import Mathlib

/-!
# Weighted sums over primes

The sum of `log p / p` over primes up to a cutoff differs from the log of that cutoff
by a bounded amount. The proof uses Legendre's formula to control the log of a
factorial, then uses partial summation to estimate the reciprocal mass of primes
in an interval.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace Erdos461

/-- Logarithmically weighted prime reciprocal sum. -/
noncomputable def weightedPrimeSum (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)

private theorem log_factorial_sum_primesLE (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hs : N.factorial.primeFactors = Nat.primesLE N := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨hp.dvd_factorial.mp hd, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, N.factorial_ne_zero⟩
  rw [hs]

private theorem factorization_factorial_lower {N p : ℕ} (hp : p.Prime) :
    (N : ℝ) / (p : ℝ) - 1 ≤ (N.factorial.factorization p : ℝ) := by
  let B := max 2 (Nat.log p N + 1)
  have hB : Nat.log p N < B := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hi : 1 ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr
    ⟨le_rfl, (show 1 < 2 by decide).trans_le (le_max_left _ _)⟩
  have hq : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp hB]
    simpa using Finset.single_le_sum (f := fun i => N / p^i) (fun _ _ => Nat.zero_le _) hi
  refine le_trans ?_ (Nat.cast_le.mpr hq)
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hp').mpr
  have he : (p : ℝ) * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N p
  have hm : ((N % p : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt _ hp.pos)
  nlinarith only [he, hm]

private theorem factorization_factorial_upper {N p : ℕ} (hp : p.Prime) :
    (N.factorial.factorization p : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
  rw [mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le, ← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Nat.sub_one_mul_factorization_factorial (n := N) hp).le.trans
    (Nat.sub_le _ _))

private noncomputable def higherPrimePowerBound : ℝ :=
  4 * ∑' n : ℕ, (n : ℝ) ^ (-(3/2 : ℝ))

/-- The geometric-series error from higher powers has a uniform upper bound. -/
private theorem sum_prime_power_error_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      higherPrimePowerBound := by
  have hS : Summable (fun n : ℕ => (n : ℝ) ^ (-(3/2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, 4 * (p : ℝ) ^ (-(3/2 : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hsqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp0)
        rw [Real.log_sqrt hp0.le] at h
        linarith
      have hpow : (p : ℝ) ^ (-(3/2 : ℝ)) * (p : ℝ)^2 = Real.sqrt (p : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hp0, Real.sqrt_eq_rpow]
        norm_num
      have hnonneg := Real.rpow_nonneg hp0.le (-(3/2 : ℝ))
      have hx : (p : ℝ)^2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by
        nlinarith only [mul_nonneg hp0.le (show 0 ≤ (p : ℝ)-2 by linarith)]
      refine (div_le_iff₀ (mul_pos hp0 (by linarith))).mpr ?_
      nlinarith only [hsqrt, hpow, mul_le_mul_of_nonneg_right hx hnonneg]
    _ = 4 * ∑ p ∈ Nat.primesLE N, (p : ℝ) ^ (-(3/2 : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun p _ => ?_)) (by norm_num)
      exact Real.rpow_nonneg (Nat.cast_nonneg p) _

/-- The bounded-error version of the logarithmically weighted prime reciprocal sum. -/
theorem weighted_prime_sum_bounded_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |weightedPrimeSum N - Real.log (N : ℝ)| ≤ C := by
  refine ⟨max (Real.log 4) (1 + higherPrimePowerBound),
    (Real.log_nonneg (by norm_num)).trans (le_max_left _ _), ?_⟩
  intro N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_upper : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have h := Real.log_le_log (show 0 < (N.factorial : ℝ) by positivity)
      (show (N.factorial : ℝ) ≤ ((N^N : ℕ) : ℝ) from Nat.cast_le.mpr (Nat.factorial_le_pow _))
    simpa only [Nat.cast_pow, Real.log_pow] using h
  have hf_lower : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) := by
    simpa only [Real.sum_log_eq_log_factorial] using Real.le_sum_log_nat N
  have ht := Chebyshev.theta_le_log4_mul_x hn.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hlow : (N : ℝ) * weightedPrimeSum N - ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) ≤
      Real.log (N.factorial : ℝ) := by
    rw [log_factorial_sum_primesLE, weightedPrimeSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
    have h := mul_le_mul_of_nonneg_right (factorization_factorial_lower (N := N) hp')
      (Real.log_nonneg hp1)
    calc
      _ = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ _ := h
  have hupp : Real.log (N.factorial : ℝ) ≤
      (N : ℝ) * (weightedPrimeSum N + higherPrimePowerBound) := by
    have ht' := sum_prime_power_error_le N
    have hplus : weightedPrimeSum N +
        (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        weightedPrimeSum N + higherPrimePowerBound := by linarith only [ht']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hplus hn.le)
    rw [log_factorial_sum_primesLE, weightedPrimeSum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp'.one_lt
    have hh := mul_le_mul_of_nonneg_right (factorization_factorial_upper (N := N) hp')
      (Real.log_nonneg hp1.le)
    refine hh.trans_eq ?_
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  have h₁ : weightedPrimeSum N ≤ Real.log (N : ℝ) + Real.log 4 := by
    apply le_of_mul_le_mul_left ?_ hn
    nlinarith only [hlow, ht, hf_upper]
  have h₂ : Real.log (N : ℝ) ≤ weightedPrimeSum N + (1 + higherPrimePowerBound) := by
    apply le_of_mul_le_mul_left ?_ hn
    nlinarith only [hupp, hf_lower]
  apply abs_le.mpr
  exact ⟨by linarith [le_max_right (Real.log 4) (1 + higherPrimePowerBound)],
    by linarith [le_max_left (Real.log 4) (1 + higherPrimePowerBound)]⟩

/-- The weighted estimate with an arbitrary real cutoff. -/
theorem weighted_prime_sum_real_bounded_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |weightedPrimeSum ⌊x⌋₊ - Real.log x| ≤ C := by
  obtain ⟨C, hC, h⟩ := weighted_prime_sum_bounded_error
  refine ⟨C + Real.log 2, add_nonneg hC (Real.log_nonneg (by norm_num)), ?_⟩
  intro x hx
  have hx₀ : 0 ≤ x := by linarith
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx₀).mpr (by exact_mod_cast hx)
  have hcast : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (⌊x⌋₊ : ℝ) := by linarith
  have hlog₀ := Real.log_le_log hpos (Nat.floor_le hx₀)
  have hlog₁ : Real.log x ≤ Real.log (⌊x⌋₊ : ℝ) + Real.log 2 := by
    rw [← Real.log_mul (ne_of_gt hpos) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h _ hN)
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩

/-- Natural floors encode the open lower endpoint and closed upper endpoint of the real interval. -/
theorem mem_prime_real_Ioc {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℕ) :
    p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime ↔
      u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ p.Prime := by
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hu, Nat.le_floor_iff hv, and_assoc]

/-- The reciprocal mass of primes in a real interval has error at most `C / log u`. -/
theorem prime_reciprocal_interval_bounded_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, 1 < u → u ≤ v →
      |(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) -
        Real.log (Real.log v / Real.log u)| ≤ C / Real.log u := by
  obtain ⟨C, hC, herr⟩ := weighted_prime_sum_real_bounded_error
  refine ⟨2 * C, by positivity, ?_⟩
  intro u v hu huv
  let f (t : ℝ) := (Real.log t)⁻¹
  let k (t : ℝ) := t⁻¹ / (Real.log t)^2
  let j (t : ℝ) := t⁻¹ / Real.log t
  let c (p : ℕ) := if p.Prime then Real.log (p : ℝ) / (p : ℝ) else 0
  let S (t : ℝ) := weightedPrimeSum ⌊t⌋₊
  have hS (t : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p) = S t := by
    simp only [S, weightedPrimeSum, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter, c]
  have htOne {t : ℝ} (ht : t ∈ Set.Icc u v) := hu.trans_le ht.1
  have htPos {t : ℝ} (ht : t ∈ Set.Icc u v) : 0 < t := by linarith [htOne ht]
  have htLog {t : ℝ} (ht : t ∈ Set.Icc u v) := Real.log_pos (htOne ht)
  have hSBounds (t : ℝ) (ht : t ∈ Set.Icc u v) :
      Real.log t - C ≤ S t ∧ S t ≤ Real.log t + C := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (herr t (htOne ht).le)
    dsimp only [S]
    constructor <;> linarith
  have hf (t : ℝ) (ht : t ∈ Set.Icc u v) : HasDerivAt f (-k t) t := by
    change HasDerivAt (Real.log⁻¹) (-k t) t
    simpa only [k, neg_div] using
      (Real.hasDerivAt_log (htPos ht).ne').inv (htLog ht).ne'
  have hj (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt (fun x => Real.log (Real.log x)) (j t) t := by
    simpa only [j, div_eq_mul_inv, mul_comm, Function.comp_def] using
      (Real.hasDerivAt_log (htLog ht).ne').comp t (Real.hasDerivAt_log (htPos ht).ne')
  have hlogCont : ContinuousOn Real.log (Set.Icc u v) := fun _ ht =>
    (Real.continuousAt_log (htPos ht).ne').continuousWithinAt
  have hinvCont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc u v) :=
    continuousOn_id.inv₀ fun _ ht => (htPos ht).ne'
  have hkCont : ContinuousOn k (Set.Icc u v) :=
    hinvCont.div (hlogCont.pow 2) fun _ ht => pow_ne_zero _ (htLog ht).ne'
  have hjCont : ContinuousOn j (Set.Icc u v) :=
    hinvCont.div hlogCont fun _ ht => (htLog ht).ne'
  have hkInt : IntervalIntegrable k volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr hkCont.integrableOn_Icc
  have hjInt : IntervalIntegrable j volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr hjCont.integrableOn_Icc
  have hderiv : IntegrableOn (deriv f) (Set.Icc u v) := by
    apply hkCont.neg.integrableOn_Icc.congr_fun _ measurableSet_Icc
    intro t ht
    exact (hf t ht).deriv.symm
  have hu0 : 0 ≤ u := by linarith
  have hkS : IntervalIntegrable (fun t => k t * S t) volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    simpa only [hS] using integrableOn_mul_sum_Icc c (m := 0) hu0 hkCont.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hu0 huv
    (fun t ht => (hf t ht).differentiableAt) hderiv
  rw [← intervalIntegral.integral_of_le huv] at habel
  simp only [hS] at habel
  have hsum :
      (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f p * c p) =
        ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      simp only [f, c, hp, ite_true, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ (Real.log_pos hp1).ne', one_mul]
    · simp [c, hp]
  rw [hsum, show (∫ t in u..v, deriv f t * S t) = ∫ t in u..v, -(k t * S t) from by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le huv]
    intro t ht
    change deriv f t * S t = -(k t * S t)
    rw [(hf t ht).deriv, neg_mul], intervalIntegral.integral_neg, sub_neg_eq_add] at habel
  have hkEval : (∫ t in u..v, k t) = f u - f v := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (f' := fun t => -k t) (by simpa only [Set.uIcc_of_le huv] using hf) hkInt.neg
    rw [intervalIntegral.integral_neg] at hh
    linarith
  have hjEval : (∫ t in u..v, j t) = Real.log (Real.log v) - Real.log (Real.log u) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [Set.uIcc_of_le huv] using hj)
      hjInt
  have hkLog (t : ℝ) (ht : t ∈ Set.Icc u v) : k t * Real.log t = j t := by
    dsimp only [k, j]
    field_simp [(htLog ht).ne']
  have hkBounds (t : ℝ) (ht : t ∈ Set.Icc u v) :
      j t - C * k t ≤ k t * S t ∧ k t * S t ≤ j t + C * k t := by
    obtain ⟨hlo, hhi⟩ := hSBounds t ht
    have hnonneg : 0 ≤ k t := by
      dsimp only [k]
      positivity [htPos ht]
    have hl := mul_le_mul_of_nonneg_left hlo hnonneg
    have hh := mul_le_mul_of_nonneg_left hhi hnonneg
    rw [mul_sub, hkLog t ht] at hl
    rw [mul_add, hkLog t ht] at hh
    simpa only [mul_comm C (k t)] using And.intro hl hh
  have hlInt := intervalIntegral.integral_mono_on huv (hjInt.sub (hkInt.const_mul C)) hkS
    (fun t ht => (hkBounds t ht).1)
  have hhInt := intervalIntegral.integral_mono_on huv hkS (hjInt.add (hkInt.const_mul C))
    (fun t ht => (hkBounds t ht).2)
  rw [intervalIntegral.integral_sub hjInt (hkInt.const_mul C),
    intervalIntegral.integral_const_mul, hkEval, hjEval] at hlInt
  rw [intervalIntegral.integral_add hjInt (hkInt.const_mul C),
    intervalIntegral.integral_const_mul, hkEval, hjEval] at hhInt
  have hfBounds (t : ℝ) (ht : t ∈ Set.Icc u v) :
      1 - C * f t ≤ f t * S t ∧ f t * S t ≤ 1 + C * f t := by
    obtain ⟨hlo, hhi⟩ := hSBounds t ht
    have hnonneg : 0 ≤ f t := inv_nonneg.mpr (htLog ht).le
    have hcancel : f t * Real.log t = 1 := inv_mul_cancel₀ (htLog ht).ne'
    have hl := mul_le_mul_of_nonneg_left hlo hnonneg
    have hh := mul_le_mul_of_nonneg_left hhi hnonneg
    rw [mul_sub, hcancel] at hl
    rw [mul_add, hcancel] at hh
    simpa only [mul_comm C (f t)] using And.intro hl hh
  obtain ⟨hlu, hhu⟩ := hfBounds u ⟨le_rfl, huv⟩
  obtain ⟨hlv, hhv⟩ := hfBounds v ⟨huv, le_rfl⟩
  rw [Real.log_div (Real.log_pos (hu.trans_le huv)).ne' (Real.log_pos hu).ne']
  rw [show 2 * C / Real.log u = 2 * C * f u by rfl]
  exact abs_le.mpr ⟨by linarith only [habel, hlv, hhu, hlInt],
    by linarith only [habel, hhv, hlu, hhInt]⟩

end Erdos461

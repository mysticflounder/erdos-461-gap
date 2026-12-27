module

public import Erdos461.Capture
public import Erdos461.WeightedPrimeSums
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Reciprocal mass of the distinguished primes

The two distinguished ranges have limiting reciprocal mass `lambda`. For the
dyadic range, the complete blocks contain the interval obtained by moving the
lower endpoint up and the upper endpoint down by a factor of two.
-/

open Filter Finset
open scoped BigOperators Topology

@[expose] public section

namespace Erdos461

open TransferParams Asymptotics

private noncomputable def primesBetween (u v : ℝ) : Finset ℕ :=
  (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime

private theorem mem_primesBetween {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℕ) :
    p ∈ primesBetween u v ↔ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧ p.Prime :=
  mem_prime_real_Ioc hu hv p

private theorem tendsto_log_nat_atTop :
    Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem tendsto_scaled_power (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun T : ℕ => c * (T : ℝ)^a) atTop atTop :=
  ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc

private theorem tendsto_log_scaled_power_div_log (a c : ℝ) (hc : 0 < c) :
    Tendsto (fun T : ℕ => Real.log (c * (T : ℝ)^a) / Real.log (T : ℝ)) atTop (𝓝 a) := by
  have hsmall := tendsto_log_nat_atTop.const_div_atTop (Real.log c)
  have h := (tendsto_const_nhds (x := a)).add hsmall
  refine (show Tendsto (fun T : ℕ => a + Real.log c / Real.log (T : ℝ)) atTop (𝓝 a) by
    simpa only [add_zero] using h).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with T hT
  have hT₀ : 0 < (T : ℝ) := zero_lt_one.trans hT
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hT₀ a).ne', Real.log_rpow hT₀]
  field_simp [(Real.log_pos hT).ne']
  ac_rfl

private theorem tendsto_prime_mass_in_scaled_powers
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun T : ℕ =>
      ∑ p ∈ primesBetween (c * (T : ℝ)^a) (d * (T : ℝ)^b), (p : ℝ)⁻¹)
      atTop (𝓝 (Real.log (b / a))) := by
  let u (T : ℕ) := c * (T : ℝ)^a
  let v (T : ℕ) := d * (T : ℝ)^b
  let r (T : ℕ) := Real.log (v T) / Real.log (u T)
  let m (T : ℕ) := ∑ p ∈ primesBetween (u T) (v T), (p : ℝ)⁻¹
  have hb := ha.trans hab
  have hu := tendsto_scaled_power a c ha hc
  have hv := tendsto_scaled_power b d hb hd
  have hr : Tendsto r atTop (𝓝 (b / a)) := by
    refine ((tendsto_log_scaled_power_div_log b d hd).div
      (tendsto_log_scaled_power_div_log a c hc) ha.ne').congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with T hT
    dsimp only [r, u, v, Pi.div_apply]
    rw [div_div_div_cancel_right₀ (Real.log_pos hT).ne']
  have hr₁ : 1 < b / a := (lt_div_iff₀ ha).mpr (by simpa using hab)
  have huv : ∀ᶠ T in atTop, 1 < u T ∧ u T ≤ v T := by
    filter_upwards [hu.eventually_gt_atTop 1, hv.eventually_gt_atTop 1,
      hr.eventually (lt_mem_nhds hr₁)] with T huT hvT hrT
    have hlog := (lt_div_iff₀ (Real.log_pos huT)).mp hrT
    exact ⟨huT, (Real.log_le_log_iff (zero_lt_one.trans huT) (zero_lt_one.trans hvT)).mp
      (by simpa using hlog.le)⟩
  obtain ⟨C, _, hC⟩ := prime_reciprocal_interval_bounded_error
  have hsmall : Tendsto (fun T => C / Real.log (u T)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hu).const_div_atTop C
  have he : Tendsto (fun T => m T - Real.log (r T)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsmall.neg) hsmall ?_ ?_
    · filter_upwards [huv] with T hT
      exact (abs_le.mp (hC (u T) (v T) hT.1 hT.2)).1
    · filter_upwards [huv] with T hT
      exact (abs_le.mp (hC (u T) (v T) hT.1 hT.2)).2
  have hlog := (Real.continuousAt_log (div_pos hb ha).ne').tendsto.comp hr
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, m, u, v] using he.add hlog

private theorem eventually_isMark_in_powers {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ p : ℕ, p.Prime → (T : ℝ)^a < p → (p : ℝ) ≤ (T : ℝ)^b →
      IsMark T p := by
  have hGrowth := (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 zero_lt_one).comp_tendsto
    tendsto_log_nat_atTop
  have hW := hGrowth.bound ha
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    tendsto_log_nat_atTop.eventually_gt_atTop 1, hW] with T hT hL hW
  have hW' : windowScale T ≤ a * Real.log (T : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_one, Real.rpow_two,
      Real.norm_of_nonneg (show 0 ≤ Real.log (T : ℝ) by linarith),
      Real.norm_of_nonneg (sq_nonneg _), windowScale, logLogLength, logLength] using hW
  have hW₀ : 0 < windowScale T := sq_pos_of_pos (Real.log_pos hL)
  intro p hp hp₁ hp₂
  have hT₀ : 0 < (T : ℝ) := zero_lt_one.trans hT
  have hpt : p < T := by
    have h := hp₂.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hT hb)
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hpl := Real.log_lt_log (Real.rpow_pos_of_pos hT₀ a) hp₁
  rw [Real.log_rpow hT₀] at hpl
  exact ⟨hp, hpt, (le_div_iff₀ hW₀).mpr (by simpa only [one_mul] using hW'.trans hpl.le)⟩

private theorem exists_dyadic_block {p : ℕ} (hp : 1 < p) :
    ∃ k : ℕ, 2^k < p ∧ p ≤ 2 * 2^k := by
  let k := Nat.log 2 (p - 1)
  refine ⟨k, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 (x := p - 1) (by omega)
    change 2^k ≤ p - 1 at h
    omega
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
    change p - 1 < 2^(k+1) at h
    rw [pow_succ, mul_comm] at h
    omega

namespace TransferParams

/-- Every captured prime in the first range is prime. -/
theorem captureP_prime (D : TransferParams) {T p : ℕ} (hp : p ∈ D.captureP T) :
    p.Prime := by
  classical
  exact (Finset.mem_filter.mp hp).2.1.1

/-- Every captured prime in the dyadic range is prime. -/
theorem captureQ_prime (D : TransferParams) {T p : ℕ} (hp : p ∈ D.captureQ T) :
    p.Prime := by
  classical
  exact (Finset.mem_filter.mp hp).2.1.1

private theorem card_le_of_le_cutoff (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ p ∈ s, (p : ℝ) ≤ x) : (s.card : ℝ) ≤ x + 1 := by
  have hs : s ⊆ range (⌊x⌋₊ + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr (h p hp)))
  have hs' := card_le_card hs
  rw [card_range] at hs'
  have hcast : (s.card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hs'
  linarith [Nat.floor_le hx]

/-- The first distinguished prime set has cardinality at most `T^(1/3) + 1`. -/
theorem captureP_card_le (D : TransferParams) (T : ℕ) :
    ((D.captureP T).card : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  classical
  refine card_le_of_le_cutoff _ _ (Real.rpow_nonneg (Nat.cast_nonneg T) _) ?_
  intro p hp
  exact (Finset.mem_filter.mp hp).2.2.2

/-- The dyadic distinguished prime set also has cardinality at most `T^(1/3) + 1`. -/
theorem captureQ_card_le (D : TransferParams) {T : ℕ} (hT : 1 < T)
    (ha : D.a ≤ 1 / 3) :
    ((D.captureQ T).card : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  classical
  refine card_le_of_le_cutoff _ _ (Real.rpow_nonneg (Nat.cast_nonneg T) _) ?_
  intro p hp
  obtain ⟨_, _, hu, hm⟩ := (Finset.mem_filter.mp hp).2.2
  have hup := (Nat.cast_le.mpr hm.2).trans hu
  exact hup.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT.le) ha)

private theorem log_band_ratio (b lam : ℝ) (hb : 0 < b) :
    Real.log (b / (b * Real.exp (-lam))) = lam := by
  rw [div_mul_eq_div_div, div_self hb.ne', one_div, Real.log_inv, Real.log_exp, neg_neg]

/-- The first distinguished prime range has limiting reciprocal mass `lambda`. -/
theorem tendsto_captureP_reciprocal_mass (D : TransferParams) (hLam : 0 < D.lambda) :
    Tendsto (fun T : ℕ => ∑ p ∈ D.captureP T, (p : ℝ)⁻¹) atTop (𝓝 D.lambda) := by
  classical
  let a := (1 / 3 : ℝ) * Real.exp (-D.lambda)
  have ha : 0 < a := mul_pos (by norm_num) (Real.exp_pos _)
  have hab : a < 1 / 3 := by
    dsimp only [a]
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hLam)) (by norm_num : (0 : ℝ) < 1 / 3)
  have h := tendsto_prime_mass_in_scaled_powers ha hab
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  rw [log_band_ratio _ _ (by norm_num)] at h
  refine h.congr' ?_
  filter_upwards [eventually_isMark_in_powers ha (by norm_num : (1 / 3 : ℝ) < 1)]
    with T hmark
  have hl : 0 ≤ (T : ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg T) _
  have hu : 0 ≤ (T : ℝ)^(1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  simp only [one_mul]
  congr 1
  ext p
  rw [mem_primesBetween hl hu, captureP, mem_filter, mem_range]
  change _ ↔ p < T ∧ IsMark T p ∧ (_ < (p : ℝ) ∧ (p : ℝ) ≤ _)
  constructor
  · rintro ⟨hp₁, hp₂, hp⟩
    have hm := hmark p hp hp₁ hp₂
    exact ⟨hm.2.1, hm, hp₁, hp₂⟩
  · rintro ⟨_, hm, hp₁, hp₂⟩
    exact ⟨hp₁, hp₂, hm.1⟩

/-- The complete dyadic blocks in the second range have limiting reciprocal mass
`lambda`. -/
theorem tendsto_captureQ_reciprocal_mass (D : TransferParams) (ha : 0 < D.a)
    (ha₁ : D.a < 1) (hLam : 0 < D.lambda) :
    Tendsto (fun T : ℕ => ∑ p ∈ D.captureQ T, (p : ℝ)⁻¹) atTop (𝓝 D.lambda) := by
  classical
  let a := D.a * Real.exp (-D.lambda)
  have ha' : 0 < a := mul_pos ha (Real.exp_pos _)
  have hab : a < D.a := by
    simpa only [a, mul_one] using mul_lt_mul_of_pos_left
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hLam)) ha
  have hOuter := tendsto_prime_mass_in_scaled_powers ha' hab
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hInner := tendsto_prime_mass_in_scaled_powers ha' hab
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [log_band_ratio _ _ ha] at hOuter hInner
  simp only [one_mul] at hOuter
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hInner hOuter ?_ ?_
  · filter_upwards [eventually_isMark_in_powers ha' ha₁] with T hmark
    have hl : 0 ≤ (T : ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg T) _
    have hu : 0 ≤ (T : ℝ)^D.a := Real.rpow_nonneg (Nat.cast_nonneg T) _
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    intro p hp
    obtain ⟨hp₁, hp₂, hp⟩ := (mem_primesBetween (by positivity) (by positivity) p).mp hp
    have hlp : (T : ℝ)^a < p := by linarith
    have hup : (p : ℝ) ≤ (T : ℝ)^D.a := by linarith
    have hm := hmark p hp hlp hup
    obtain ⟨k, hk₁, hk₂⟩ := exists_dyadic_block hp.one_lt
    have hk₁' : ((2^k : ℕ) : ℝ) < p := by exact_mod_cast hk₁
    have hk₂' : (p : ℝ) ≤ ((2 * 2^k : ℕ) : ℝ) := by exact_mod_cast hk₂
    push_cast at hk₂'
    refine mem_filter.mpr ⟨mem_range.mpr hm.2.1, hm, ⟨k, ?_, ?_, hk₁, hk₂⟩⟩
    · change (T : ℝ)^a ≤ ((2^k : ℕ) : ℝ)
      push_cast at hk₂' ⊢
      linarith
    · push_cast at hk₁' ⊢
      linarith
  · filter_upwards with T
    have hl : 0 ≤ (T : ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg T) _
    have hu : 0 ≤ (T : ℝ)^D.a := Real.rpow_nonneg (Nat.cast_nonneg T) _
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    intro p hp
    obtain ⟨k, hk₁, hk₂, hpk₁, hpk₂⟩ := (mem_filter.mp hp).2.2
    exact (mem_primesBetween hl hu p).mpr
      ⟨hk₁.trans_lt (Nat.cast_lt.mpr hpk₁), (Nat.cast_le.mpr hpk₂).trans hk₂,
        D.captureQ_prime hp⟩

/-- The first prime set depends on the transfer parameters only through `lambda`. -/
theorem captureP_congr {D E : TransferParams} (T : ℕ) (hlam : D.lambda = E.lambda) :
    D.captureP T = E.captureP T := by
  classical
  unfold captureP
  apply filter_congr
  intro p _
  simp only [InDistinguishedP, hlam]

/-- The second prime set is determined by `a` and `lambda`. -/
theorem captureQ_congr {D E : TransferParams} (T : ℕ)
    (ha : D.a = E.a) (hlam : D.lambda = E.lambda) :
    D.captureQ T = E.captureQ T := by
  classical
  unfold captureQ
  apply filter_congr
  intro p _
  simp only [InDistinguishedQ, ha, hlam]

private theorem tendsto_card_sq_div_nat_of_le (s : ℕ → Finset ℕ)
    (h : ∀ᶠ T in atTop, ((s T).card : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) + 1) :
    Tendsto (fun T : ℕ => ((s T).card : ℝ)^2 / (T : ℝ)) atTop (𝓝 0) := by
  have hpower : Tendsto (fun T : ℕ => (T : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (hpower.const_div_atTop 4)
  filter_upwards [h, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1]
    with T hCard hT
  let x := (T : ℝ) ^ (1 / 3 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hT (by norm_num)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hCube : x^3 = (T : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg T)]
    norm_num
  have hCard' : ((s T).card : ℝ) ≤ 2 * x := by
    change ((s T).card : ℝ) ≤ x + 1 at hCard
    linarith
  calc
    _ ≤ (2 * x)^2 / (T : ℝ) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard' 2) (Nat.cast_nonneg T)
    _ = 4 / x := by
      rw [← hCube]
      field_simp [hx₀.ne']
      ring

/-- The finite counting error from pairs of primes in the first range tends to zero. -/
theorem tendsto_captureP_card_sq_div (D : TransferParams) :
    Tendsto (fun T : ℕ => ((D.captureP T).card : ℝ)^2 / (T : ℝ)) atTop (𝓝 0) :=
  tendsto_card_sq_div_nat_of_le _ (Eventually.of_forall D.captureP_card_le)

/-- The finite counting error from pairs of primes in the dyadic range tends to zero. -/
theorem tendsto_captureQ_card_sq_div (D : TransferParams) (ha : D.a ≤ 1 / 3) :
    Tendsto (fun T : ℕ => ((D.captureQ T).card : ℝ)^2 / (T : ℝ)) atTop (𝓝 0) :=
  tendsto_card_sq_div_nat_of_le _ ((eventually_gt_atTop 1).mono fun _ hT => D.captureQ_card_le hT ha)

end TransferParams
end Erdos461

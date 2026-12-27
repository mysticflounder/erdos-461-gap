module

public import Erdos461.Capture
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The small-part loss in the Erdős 461 capture estimate

On an ordinary row the logarithm of the small part is a sum over hits
of prime powers at most the interval length. The elementary bound via
the logarithm of a factorial suffices for the Markov estimate.
-/

open Filter Finset
open scoped BigOperators Topology

namespace Erdos461

@[expose] public section

/-- Prime bases of the small part, using the strict logarithmic cutoff. -/
noncomputable def smallPrimes (A : ℝ) : Finset ℕ :=
  (range (smallCutoff A)).filter Nat.Prime

private theorem log_smallPart_eq_sum (A : ℝ) (m : ℕ) :
    Real.log (smallPart A m : ℝ) =
      ∑ p ∈ smallPrimes A, Real.log (p : ℝ) * m.factorization p := by
  classical
  rw [smallPart, smoothPart, Nat.cast_prod, Real.log_prod]
  · simp_rw [Nat.cast_pow, Real.log_pow, mul_comm]
    apply sum_subset
    · intro p hp
      obtain ⟨hprime, hcut⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr hcut, Nat.prime_of_mem_primeFactors hprime⟩
    · intro p hp hp'
      have hmem : p ∉ m.primeFactors :=
        fun h => hp' (mem_filter.mpr ⟨h, mem_range.mp (mem_filter.mp hp).1⟩)
      rw [← Nat.support_factorization] at hmem
      simp [Finsupp.notMem_support_iff.mp hmem]
  · intro p hp
    positivity [Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1]

private theorem factorization_eq_card_hits {p m T : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hT : m ≤ T) :
    m.factorization p = #((Icc 1 (Nat.log p T)).filter (fun r => p ^ r ∣ m)) := by
  have hb : m.factorization p ≤ Nat.log p T :=
    (Nat.le_log_iff_pow_le hp.one_lt (hm.trans_le hT).ne').mpr
      ((Nat.le_of_dvd hm ((hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl)).trans hT)
  have he : Icc 1 (m.factorization p) =
      (Icc 1 (Nat.log p T)).filter (fun r => p ^ r ∣ m) := by
    ext r
    simp only [mem_Icc, mem_filter, hp.pow_dvd_iff_le_factorization hm.ne']
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hb⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [← he]
  simp

private theorem rowProbability_divisible_label_le (n T d : ℕ)
    (hT : 0 < T) (hd : 0 < d) :
    rowProbability T (fun i => d ∣ label n T i) ≤ 1 / (d : ℝ) + 1 / (T : ℝ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [rowProbability_eq_filter, div_le_iff₀ hT']
  calc
    _ ≤ ((T / d : ℕ) : ℝ) + 1 := by exact_mod_cast card_divisible_labels_le n T d hd
    _ ≤ (T : ℝ) / d + 1 := by gcongr; exact Nat.cast_div_le
    _ = _ := by field_simp

/-- The finite first-moment bound obtained by expanding the prime powers
of the small part, with the rounding error for counting multiples. -/
theorem ordinary_smallPart_average_le (n T : ℕ) (hT : 0 < T) (A : ℝ) :
    rowAverage T (fun i => if label n T i ≤ T then
        Real.log (smallPart A (label n T i) : ℝ) else 0) ≤
      ∑ p ∈ smallPrimes A, ∑ r ∈ Icc 1 (Nat.log p T),
        Real.log (p : ℝ) * (1 / (p : ℝ) ^ r + 1 / (T : ℝ)) := by
  classical
  let f (i : Fin T) (p r : ℕ) : ℝ :=
    if p ^ r ∣ label n T i then Real.log (p : ℝ) else 0
  have hf (i : Fin T) (p : ℕ) (hp : p ∈ smallPrimes A) (r : ℕ) : 0 ≤ f i p r := by
    have hprime := (mem_filter.mp hp).2
    dsimp [f]
    split
    · exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
    · exact le_rfl
  rw [rowAverage]
  calc
    _ ≤ (∑ i : Fin T, ∑ p ∈ smallPrimes A, ∑ r ∈ Icc 1 (Nat.log p T), f i p r) /
        (T : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      split_ifs with hord
      · rw [log_smallPart_eq_sum]
        apply le_of_eq
        apply sum_congr rfl
        intro p hp
        have hprime := (mem_filter.mp hp).2
        rw [factorization_eq_card_hits hprime (label_pos n T i) hord]
        simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      · exact sum_nonneg (fun p hp => sum_nonneg (fun r _ => hf i p hp r))
    _ = ∑ p ∈ smallPrimes A, ∑ r ∈ Icc 1 (Nat.log p T),
        (∑ i : Fin T, f i p r) / (T : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [sum_comm, sum_mul]
      apply sum_congr rfl
      intro p _
      rw [sum_comm, sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      apply sum_le_sum
      intro r _
      have hprob : (∑ i : Fin T, f i p r) / (T : ℝ) =
          Real.log (p : ℝ) * rowProbability T (fun i => p ^ r ∣ label n T i) := by
        simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, rowProbability_eq_filter]
        ring
      rw [hprob, ← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left
        (rowProbability_divisible_label_le n T (p ^ r) hT (pow_pos hprime.pos _))
        (Real.log_nonneg (by exact_mod_cast hprime.one_le))

private theorem smallPrimes_log_div_le (A : ℝ) (hA : 0 ≤ A) :
    ∑ p ∈ smallPrimes A, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * A := by
  classical
  let N := ⌊Real.exp A⌋₊
  have hN : 0 < N := by
    apply Nat.succ_le_iff.mp
    exact (Nat.le_floor_iff (Real.exp_pos A).le).mpr (by simpa using Real.one_le_exp hA)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hle (p : ℕ) (hp : p ∈ smallPrimes A) : p ≤ N := by
    have hc := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
    exact (Nat.le_floor_iff (Real.exp_pos A).le).mpr hc.le
  have hfact (p : ℕ) (hp : p ∈ smallPrimes A) : N / p ≤ N.factorial.factorization p := by
    have hprime := (mem_filter.mp hp).2
    rw [Nat.factorization_factorial hprime
      (b := max 2 (Nat.log p N + 1)) ((Nat.lt_succ_self _).trans_le (le_max_right _ _))]
    simpa only [pow_one] using
      (single_le_sum (f := fun r => N / p ^ r) (fun r _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (max 2 (Nat.log p N + 1)) from mem_Ico.mpr
          ⟨le_rfl, Nat.one_lt_two.trans_le (le_max_left _ _)⟩))
  have hterm (p : ℕ) (hp : p ∈ smallPrimes A) :
      (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        2 * ((N.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
    have hprime := (mem_filter.mp hp).2
    have hcount : 1 ≤ N / p := Nat.div_pos (hle p hp) hprime.pos
    have hmul : p ≤ p * (N / p) := by
      simpa using Nat.mul_le_mul_left p hcount
    have hNdp : N ≤ 2 * (p * (N / p)) := by
      have h := Nat.div_add_mod N p
      have hmod := Nat.mod_lt N hprime.pos
      omega
    have hbound : N ≤ 2 * (p * N.factorial.factorization p) :=
      hNdp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hfact p hp)))
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hbound' : (N : ℝ) ≤ 2 * ((p : ℝ) * (N.factorial.factorization p : ℝ)) := by
      exact_mod_cast hbound
    have hdiv : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) :=
      (div_le_iff₀ hp').mpr (by linarith only [hbound'])
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      _ = (N : ℝ) / p * Real.log (p : ℝ) := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv hlog
      _ = _ := by ring
  have hweights := sum_le_sum hterm
  rw [← mul_sum, ← mul_sum] at hweights
  have hlogFact : ∑ p ∈ smallPrimes A,
      (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (N.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Nat.support_factorization]
      have hprime := (mem_filter.mp hp).2
      exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_factorial.mpr (hle p hp),
        Nat.factorial_ne_zero N⟩
    · intro p hp _
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hlogN : Real.log (N : ℝ) ≤ A := by
    rw [← Real.log_exp A]
    exact Real.log_le_log hN' (Nat.floor_le (Real.exp_pos A).le)
  have hlogUpper : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * A := by
    calc
      _ ≤ Real.log ((N : ℝ) ^ N) := by
        apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
        exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) * Real.log (N : ℝ) := Real.log_pow _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogN hN'.le
  apply le_of_mul_le_mul_left ?_ hN'
  linarith [hlogFact.trans hlogUpper]

private theorem sum_inv_prime_powers_le (p m : ℕ) (hp : p.Prime) :
    (∑ r ∈ Icc 1 m, 1 / (p : ℝ) ^ r) ≤ 2 / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := by positivity
  have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp'
  rw [← Ico_add_one_right_eq_Icc]
  simp_rw [one_div, ← inv_pow]
  calc
    _ ≤ (p : ℝ)⁻¹ ^ 1 / (1 - (p : ℝ)⁻¹) :=
      geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)
    _ ≤ (p : ℝ)⁻¹ / (1 / 2) := by
      rw [pow_one]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = _ := by ring

private theorem log_mul_natLog_le (p T : ℕ) (hp : p.Prime) (hT : 0 < T) :
    (Nat.log p T : ℝ) * Real.log (p : ℝ) ≤ Real.log (T : ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log
  · positivity [hp.pos]
  · exact_mod_cast Nat.pow_log_le_self p hT.ne'

/-- An unconditional first-moment bound that separates the \(O(A)\)
main term and the error from rounding the hit counts. -/
theorem ordinary_smallPart_average_le_linear (n T : ℕ) (hT : 0 < T)
    (A : ℝ) (hA : 0 ≤ A) :
    rowAverage T (fun i => if label n T i ≤ T then
        Real.log (smallPart A (label n T i) : ℝ) else 0) ≤
      4 * A + (smallCutoff A : ℝ) * (Real.log (T : ℝ) / (T : ℝ)) := by
  classical
  refine (ordinary_smallPart_average_le n T hT A).trans ?_
  calc
    _ ≤ ∑ p ∈ smallPrimes A, (2 * (Real.log (p : ℝ) / (p : ℝ)) +
        Real.log (T : ℝ) / (T : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]
      apply add_le_add
      · calc
          _ ≤ Real.log (p : ℝ) * (2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_prime_powers_le p _ hprime) hlog
          _ = _ := by ring
      · calc
          _ = ((Nat.log p T : ℝ) * Real.log (p : ℝ)) / (T : ℝ) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (log_mul_natLog_le p T hprime hT)
            (Nat.cast_nonneg _)
    _ = 2 * (∑ p ∈ smallPrimes A, Real.log (p : ℝ) / (p : ℝ)) +
        (smallPrimes A).card * (Real.log (T : ℝ) / (T : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : ((smallPrimes A).card : ℝ) ≤ smallCutoff A := by
        exact_mod_cast (show (smallPrimes A).card ≤ smallCutoff A by
          simpa [smallPrimes] using card_filter_le (range (smallCutoff A)) Nat.Prime)
      apply add_le_add
      · linarith [smallPrimes_log_div_le A hA]
      · exact mul_le_mul_of_nonneg_right hcard
          (div_nonneg (Real.log_nonneg (by exact_mod_cast hT)) (Nat.cast_nonneg _))

private theorem eventually_smallPart_rounding_le_one {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) :
    ∀ᶠ k in atTop, (smallCutoff (gapScale (T k)) : ℝ) *
      (Real.log (T k : ℝ) / (T k : ℝ)) ≤ 1 := by
  have hTr : Tendsto (fun k => (T k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have hL := Real.tendsto_log_atTop.comp hTr
  have hgap := (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 zero_lt_one).comp_tendsto hL
  have hlog := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).comp_tendsto hTr
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  filter_upwards [hTr.eventually_ge_atTop 1, hgap.bound hhalf, hlog.bound hhalf] with k hk hgapK hlogK
  let x : ℝ := T k
  have hx : 0 < x := zero_lt_one.trans_le hk
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hk
  have hga : gapScale (T k) ≤ (1 / 2 : ℝ) * Real.log x := by
    simpa only [Function.comp_apply, Real.rpow_two, Real.rpow_one,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hL0, gapScale, x] using hgapK
  have hl : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg hL0,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), x] using hlogK
  have hexp : Real.exp (gapScale (T k)) ≤ x ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
    exact Real.exp_le_exp.mpr hga
  have hc : (smallCutoff (gapScale (T k)) : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have hz := Real.one_le_rpow hk (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    have hceil := Nat.ceil_lt_add_one (Real.exp_pos (gapScale (T k))).le
    change (⌈Real.exp (gapScale (T k))⌉₊ : ℝ) ≤ _
    linarith
  change (smallCutoff (gapScale (T k)) : ℝ) * (Real.log x / x) ≤ 1
  rw [← mul_div_assoc, div_le_iff₀ hx, one_mul]
  calc
    _ ≤ (2 * x ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) :=
      mul_le_mul hc hl hL0 (by positivity)
    _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
    _ = x := by rw [← Real.rpow_add hx]; norm_num

/-- The ordinary small-part loss is eventually bounded by 5 / R,
uniformly in the starting point of the interval. -/
theorem eventually_ordinary_smallPart_probability_le {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ k in atTop, rowProbability (T k) (fun i => label (n k) (T k) i ≤ T k ∧
      R * gapScale (T k) < Real.log (smallPart (gapScale (T k)) (label (n k) (T k) i) : ℝ)) ≤
      5 / R := by
  have ha := (gapScale_tendsto_atTop hT).eventually_ge_atTop 1
  filter_upwards [ha, hT.eventually (eventually_gt_atTop 0),
    eventually_smallPart_rounding_le_one hT] with k hk ht hr
  let A := gapScale (T k)
  have hA : 0 < A := zero_lt_one.trans_le hk
  have hRA := mul_pos hR hA
  refine (ordinary_smallPart_probability_le (n k) (T k) A R hRA).trans ?_
  refine (div_le_div_of_nonneg_right
    (ordinary_smallPart_average_le_linear (n k) (T k) ht A hA.le) hRA.le).trans ?_
  calc
    _ ≤ (5 * A) / (R * A) :=
      div_le_div_of_nonneg_right (by linarith [show 1 ≤ A from hk]) hRA.le
    _ = _ := by field_simp

end

end Erdos461

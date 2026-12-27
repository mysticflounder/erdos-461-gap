module

public import Erdos461.Capture
public import Erdos461.CRTTransfer

/-!
# A second-moment bound for missed primes

The finite bound used in §4 of `docs/461/gap-escape.md`. A single inclusion
test or a test at two distinct primes differs from its independent-model
prediction by at most the reciprocal of the interval length.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos461

private noncomputable def divisorHit (n T d : ℕ) (i : Fin T) : ℝ :=
  if d ∣ n + (i.val + 1) then 1 else 0

private theorem rowAverage_divisorHit_error (n T d : ℕ) (hT : 0 < T) (hd : 0 < d) :
    |rowAverage T (divisorHit n T d) - 1 / (d : ℝ)| ≤ 1 / (T : ℝ) := by
  let C := ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ n + (i.val + 1))).card
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  calc
    _ = |((C : ℝ) - (T : ℝ) / d) / T| := by
      rw [sub_div, div_right_comm (T : ℝ), div_self hT'.ne']
      simp [rowAverage, divisorHit, C]
    _ = |(C : ℝ) - (T : ℝ) / d| / T := by rw [abs_div, abs_of_pos hT']
    _ ≤ 1 / (T : ℝ) :=
      div_le_div_of_nonneg_right (CRTTransfer.abs_card_multiples_error_le n T d hd) hT'.le

private theorem rowAverage_primeHit_product_le (n T p q : ℕ) (hT : 0 < T)
    (hp : p.Prime) (hq : q.Prime) :
    rowAverage T (fun i => divisorHit n T p i * divisorHit n T q i) ≤
      1 / (p : ℝ) * (1 / (q : ℝ)) + (if p = q then 1 / (p : ℝ) else 0) + 1 / (T : ℝ) := by
  by_cases hpq : p = q
  · subst q
    have hsq : (fun i => divisorHit n T p i * divisorHit n T p i) = divisorHit n T p := by
      funext i
      by_cases h : p ∣ n + (i.val + 1) <;> simp [divisorHit, h]
    simp only [hsq, ite_true]
    have herr := (abs_le.mp (rowAverage_divisorHit_error n T p hT hp.pos)).2
    have hnonneg : 0 ≤ (1 / (p : ℝ)) * (1 / (p : ℝ)) := by positivity
    linarith
  · have hdiv (m : ℕ) : p * q ∣ m ↔ p ∣ m ∧ q ∣ m := by
      simpa [Finset.prod_pair hpq] using
        (CRTTransfer.prime_prod_dvd_iff (s := {p, q}) (m := m) (by simp [hp, hq]))
    have hprod : (fun i => divisorHit n T p i * divisorHit n T q i) =
        divisorHit n T (p * q) := by
      funext i
      by_cases hp' : p ∣ n + (i.val + 1) <;> by_cases hq' : q ∣ n + (i.val + 1) <;>
        simp [divisorHit, hdiv, hp', hq']
    have herr := (abs_le.mp (rowAverage_divisorHit_error n T (p * q) hT
      (Nat.mul_pos hp.pos hq.pos))).2
    rw [Nat.cast_mul] at herr
    simp only [hprod, hpq, ite_false, add_zero, one_div_mul_one_div]
    linarith

private theorem rowAverage_centered_mul {T : ℕ} (hT : 0 < T) (f g : Fin T → ℝ) (a b : ℝ) :
    rowAverage T (fun i => (f i - a) * (g i - b)) =
      rowAverage T (fun i => f i * g i) - b * rowAverage T f - a * rowAverage T g + a * b := by
  have hT' : (T : ℝ) ≠ 0 := by positivity
  unfold rowAverage
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem rowAverage_centered_primeHit_le (n T p q : ℕ) (hT : 0 < T)
    (hp : p.Prime) (hq : q.Prime) :
    rowAverage T (fun i => (divisorHit n T p i - 1 / (p : ℝ)) *
      (divisorHit n T q i - 1 / (q : ℝ))) ≤
      (if p = q then 1 / (p : ℝ) else 0) + 3 / (T : ℝ) := by
  have reciprocal_mem (r : ℕ) (hr : r.Prime) : 0 ≤ 1 / (r : ℝ) ∧ 1 / (r : ℝ) ≤ 1 := by
    have hone : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hone⟩
  have lower {c e : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (he : -(1 / (T : ℝ)) ≤ e) :
      -(1 / (T : ℝ)) ≤ c * e := by
    calc
      _ ≤ c * -(1 / (T : ℝ)) := by
        simpa using mul_le_mul_of_nonpos_right hc' (neg_nonpos.mpr
          (show 0 ≤ 1 / (T : ℝ) by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left he hc
  have hp' := reciprocal_mem p hp
  have hq' := reciprocal_mem q hq
  have ep := lower hq'.1 hq'.2 (abs_le.mp (rowAverage_divisorHit_error n T p hT hp.pos)).1
  have eq := lower hp'.1 hp'.2 (abs_le.mp (rowAverage_divisorHit_error n T q hT hq.pos)).1
  rw [rowAverage_centered_mul hT, show 3 / (T : ℝ) = 3 * (1 / (T : ℝ)) by ring]
  nlinarith only [ep, eq, rowAverage_primeHit_product_le n T p q hT hp hq]

private theorem rowAverage_finset_sum {α : Type*} (T : ℕ) (A : Finset α) (f : α → Fin T → ℝ) :
    rowAverage T (fun i => ∑ p ∈ A, f p i) = ∑ p ∈ A, rowAverage T (f p) := by
  unfold rowAverage
  rw [Finset.sum_comm, Finset.sum_div]

/-- The rounding error in each prime pair costs at most `3/T` in the second
moment around the reciprocal mass. A row with no hits contributes `μ²`. -/
theorem missesPrimes_probability_le_reciprocal_mass (n T : ℕ) (A : Finset ℕ)
    (hT : 0 < T) (hprime : ∀ p ∈ A, p.Prime ∧ p < T)
    (hμ : 0 < ∑ p ∈ A, 1 / (p : ℝ)) :
    let μ := ∑ p ∈ A, 1 / (p : ℝ)
    rowProbability T (missesPrimes n T A) ≤
      (μ + 3 * (A.card : ℝ) ^ 2 / T) / μ ^ 2 := by
  let μ := ∑ p ∈ A, 1 / (p : ℝ)
  change rowProbability T (missesPrimes n T A) ≤ (μ + 3 * (A.card : ℝ) ^ 2 / T) / μ ^ 2
  refine (missesPrimes_probability_le_second_moment n T A hμ).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg μ))
  have hcount (i : Fin T) : (primeHitCount n T A i : ℝ) = ∑ p ∈ A, divisorHit n T p i := by
    have heq (p : ℕ) (hp : p ∈ A) : p ∣ label n T i ↔ p ∣ n + (i.val + 1) := by
      obtain ⟨hp', hpT⟩ := hprime p hp
      refine ⟨fun h => h.trans (label_dvd n T i), fun h => dvd_label hp'.ne_zero h ?_⟩
      intro q hq
      exact (Nat.le_of_dvd hp'.pos (Nat.dvd_of_mem_primeFactors hq)).trans_lt hpT
    unfold primeHitCount divisorHit
    rw [← Finset.sum_filter, Finset.filter_congr heq]
    simp
  have hcentered (i : Fin T) : (primeHitCount n T A i : ℝ) - (∑ p ∈ A, 1 / (p : ℝ)) =
      ∑ p ∈ A, (divisorHit n T p i - 1 / (p : ℝ)) := by
    rw [hcount, Finset.sum_sub_distrib]
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, rowAverage T (fun i =>
        (divisorHit n T p i - 1 / (p : ℝ)) * (divisorHit n T q i - 1 / (q : ℝ))) := by
      simp only [hcentered, pow_two, Finset.sum_mul_sum, rowAverage_finset_sum]
    _ ≤ ∑ p ∈ A, ∑ q ∈ A, ((if p = q then 1 / (p : ℝ) else 0) + 3 / (T : ℝ)) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
        rowAverage_centered_primeHit_le n T p q hT (hprime p hp).1 (hprime q hq).1
    _ = ∑ p ∈ A, (1 / (p : ℝ) + (A.card : ℝ) * (3 / (T : ℝ))) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq, hp, nsmul_eq_mul]
    _ = _ := by
      simp [Finset.sum_add_distrib, μ, nsmul_eq_mul]
      ring

end Erdos461

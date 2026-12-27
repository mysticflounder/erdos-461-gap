module

public import Mathlib

/-!
# Paired shifts and weighted ratio estimates

The paired involution, product estimate, weighted convergence of ratios and reverse
counting from `docs/461/gap-escape-shifts.md`, §§3–6.
The arithmetic identification of the weights, averaging over matchings and resulting
shift of the incidence profile are separate obligations.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos461

/-- Partition the integer grid into paired orientations, as in §4. -/
def pairBinShift (leftStep rightStep parity : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 / leftStep % 2 = parity % 2 then
    (z.1 + leftStep, z.2 - rightStep)
  else
    (z.1 - leftStep, z.2 + rightStep)

/-- Reversing orientation within one pair recovers the starting bins. -/
theorem pairBinShift_involutive (leftStep rightStep parity : ℤ) (hStep : leftStep ≠ 0) :
    Function.Involutive (pairBinShift leftStep rightStep parity) := by
  rintro ⟨x,y⟩
  have add_div : (x + leftStep) / leftStep = x / leftStep + 1 := by
    calc
      _ = (1 * leftStep + x) / leftStep := by ring_nf
      _ = _ := by rw [Int.mul_add_ediv_right _ _ hStep, add_comm]
  have sub_div : (x - leftStep) / leftStep = x / leftStep - 1 := by
    calc
      _ = ((-1) * leftStep + x) / leftStep := by ring_nf
      _ = _ := by rw [Int.mul_add_ediv_right _ _ hStep]; ring
  by_cases h : x / leftStep % 2 = parity % 2
  · have h' : ((x + leftStep) / leftStep) % 2 ≠ parity % 2 := by rw [add_div]; omega
    simp [pairBinShift, h, h']
  · have h' : ((x - leftStep) / leftStep) % 2 = parity % 2 := by rw [sub_div]; omega
    simp [pairBinShift, h, h']

/-- When both moves have size `s` in the common coordinates, the pair preserves the sum. -/
theorem pairBinShift_preserves_sum (leftStep rightStep parity : ℤ) (z : ℤ × ℤ)
    (leftWidth rightWidth : ℝ)
    (h : (leftStep : ℝ) * leftWidth = (rightStep : ℝ) * rightWidth) :
    ((pairBinShift leftStep rightStep parity z).1 : ℝ) * leftWidth +
        ((pairBinShift leftStep rightStep parity z).2 : ℝ) * rightWidth =
      (z.1 : ℝ) * leftWidth + (z.2 : ℝ) * rightWidth := by
  unfold pairBinShift
  split <;> simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul] <;> linarith only [h]

/-- Weight of either orientation, with `p` assigned to `false`. -/
def orientationWeight (p : ℝ) : Bool → ℝ
  | false => p
  | true => 1 - p

/-- The mean of a function of a two-point orientation. -/
def orientationMean (p : ℝ) (f : Bool → ℝ) : ℝ :=
  p * f false + (1 - p) * f true

private theorem orientationMean_second (p : ℝ) (f : Bool → ℝ) :
    orientationMean p (fun b => (f b)^2) - (orientationMean p f)^2 =
      p * (1 - p) * (f false - f true)^2 := by
  unfold orientationMean
  ring

/-- The one-pair loss in §4, valid also when one or both orientations have zero mass. -/
theorem orientationMean_sq_le (p gamma : ℝ) (f : Bool → ℝ) (hgamma : 0 ≤ gamma)
    (hp₀ : 1/3 ≤ p) (hp₁ : p ≤ 2/3)
    (hgap : gamma * max (f false) (f true) ≤ |f false - f true|)
    (hf : ∀ b, 0 ≤ f b) :
    (orientationMean p f)^2 ≤
      (1 - gamma^2/9) * orientationMean p (fun b => (f b)^2) := by
  let m := max (f false) (f true)
  have hm : 0 ≤ m := (hf false).trans (le_max_left _ _)
  have hs₀ : (f false)^2 ≤ m^2 := pow_le_pow_left₀ (hf false) (le_max_left _ _) _
  have hs₁ : (f true)^2 ≤ m^2 := pow_le_pow_left₀ (hf true) (le_max_right _ _) _
  have hsecond : orientationMean p (fun b => (f b)^2) ≤ m^2 := by
    unfold orientationMean
    have h :=
      add_le_add (mul_le_mul_of_nonneg_left hs₀ (show 0 ≤ p by linarith))
        (mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 1-p by linarith))
    nlinarith only [h]
  have hdiff : gamma^2 * m^2 ≤ (f false - f true)^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hgamma hm) hgap 2
    simpa only [mul_pow, sq_abs] using h
  have hweight : 1/9 ≤ p * (1-p) := by
    have h := mul_le_mul hp₀ (show 1/3 ≤ 1-p by linarith) (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith
  have h₀ := mul_le_mul_of_nonneg_left hsecond (sq_nonneg gamma)
  have h₁ := mul_le_mul_of_nonneg_right hweight (sq_nonneg (f false - f true))
  nlinarith only [orientationMean_second p f, hdiff, h₀, h₁]

/-- The product distribution of independent two-point orientations factors on products. -/
theorem orientation_product_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : ι → Bool → ℝ) :
    (∑ z : ι → Bool, ∏ i, orientationWeight (p i) (z i) * f i (z i)) =
      ∏ i, orientationMean (p i) (f i) := by
  classical
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => orientationWeight (p i) b * f i b)]
  simp [orientationWeight, orientationMean, add_comm]

/-- All bad pairs contribute multiplicatively to the second-moment loss. The normalized sum
on the left is the mean of the product over the orientations of the entire cell. -/
theorem orientation_product_loss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : ι → Bool → ℝ)
    (bad : Finset ι) (gamma : ℝ) (hgamma₀ : 0 ≤ gamma)
    (hp₀ : ∀ i, 1/3 ≤ p i) (hp₁ : ∀ i, p i ≤ 2/3) (hf : ∀ i b, 0 ≤ f i b)
    (hbad : ∀ i ∈ bad, gamma * max (f i false) (f i true) ≤ |f i false - f i true|) :
    (∑ z : ι → Bool, ∏ i, orientationWeight (p i) (z i) * f i (z i)) ^ 2 ≤
      (1 - gamma^2/9)^bad.card *
        (∑ z : ι → Bool, ∏ i, orientationWeight (p i) (z i) * (f i (z i))^2) := by
  classical
  rw [orientation_product_mean p f,
    orientation_product_mean p (fun i b => (f i b)^2), ← Finset.prod_pow]
  let k := fun i => if i ∈ bad then 1 - gamma^2/9 else 1
  have H := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => sq_nonneg (orientationMean (p i) (f i)))
    (fun i _ => show (orientationMean (p i) (f i))^2 ≤
      k i * orientationMean (p i) (fun b => (f i b)^2) from by
      by_cases hi : i ∈ bad
      · simpa [k, hi] using orientationMean_sq_le _ _ _ hgamma₀ (hp₀ i) (hp₁ i)
          (hbad i hi) (hf i)
      · simpa [k, hi] using orientationMean_sq_le _ 0 _ (by norm_num) (hp₀ i) (hp₁ i)
          (by simp) (hf i))
  have hk : ∏ i, k i = (1 - gamma^2/9)^bad.card := by
    simp [k, Finset.prod_ite_mem]
  rwa [Finset.prod_mul_distrib, hk] at H

/-- The exponential loss is uniform in the total number of paired slots. -/
theorem orientation_product_exp_loss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : ι → Bool → ℝ)
    (bad : Finset ι) (gamma : ℝ) (hgamma₀ : 0 ≤ gamma) (hgamma₁ : gamma ≤ 1)
    (hp₀ : ∀ i, 1/3 ≤ p i) (hp₁ : ∀ i, p i ≤ 2/3) (hf : ∀ i b, 0 ≤ f i b)
    (hbad : ∀ i ∈ bad, gamma * max (f i false) (f i true) ≤ |f i false - f i true|) :
    (∑ z : ι → Bool, ∏ i, orientationWeight (p i) (z i) * f i (z i)) ^ 2 ≤
      Real.exp (-(bad.card : ℝ) * gamma^2/9) *
        (∑ z : ι → Bool, ∏ i, orientationWeight (p i) (z i) * (f i (z i))^2) := by
  refine (orientation_product_loss p f bad gamma hgamma₀ hp₀ hp₁ hf hbad).trans ?_
  rw [orientation_product_mean p (fun i b => (f i b)^2)]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun i _ => by
      exact add_nonneg (mul_nonneg (by linarith [hp₀ i]) (sq_nonneg _))
        (mul_nonneg (by linarith [hp₁ i]) (sq_nonneg _)))
  calc
    (1 - gamma^2/9)^bad.card ≤ (Real.exp (-(gamma^2/9)))^bad.card := by
      refine pow_le_pow_left₀ ?_ ?_ _
      · nlinarith only [pow_le_pow_left₀ hgamma₀ hgamma₁ 2]
      · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(gamma^2/9))
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The factor for retaining distinct ordered primes in a doubled bin has total loss at
most the sum of the individual losses. Apply with `loss i = 1 / N i` in (9). -/
theorem endpoint_product_lower_bound {ι : Type*} (s : Finset ι) (loss : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ loss i) (h₁ : ∀ i, loss i ≤ 1) :
    1 - (∑ i ∈ s, loss i) ≤ ∏ i ∈ s, (1 - loss i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, loss i := Finset.sum_nonneg fun i _ => h₀ i
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ j))
    nlinarith only [h, mul_nonneg (h₀ j) hs]

/-- For a pair of nonnegative ratios, the difference of their square roots and the product
deviation bound the deviation of either square root. This supports the passage from paired
to individual shifts in §5. -/
theorem individual_shift_of_pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - 1| ≤ |Real.sqrt a - Real.sqrt b| + |a * b - 1| := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  change |x - 1| ≤ |x - y| + |a * b - 1|
  have hyx : 0 ≤ x*y := mul_nonneg hx hy
  have h₁ : |x*y - 1| ≤ |a*b - 1| := by
    have hprod : (x*y)^2 = a*b := by
      simp [x, y, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← hprod, show (x*y)^2 - 1 = (x*y - 1)*(x*y + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ x*y+1)]
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ x*y+1 by linarith) (abs_nonneg (x*y-1))
  have h₂ : (x+1)*|x-1| ≤ x*|x-y| + |x*y-1| := by
    have hfactor : (x+1)*(x-1) = x*(x-y) + (x*y-1) := by ring
    have h := abs_add_le (x*(x-y)) (x*y-1)
    rw [← hfactor, abs_mul, abs_mul, abs_of_nonneg hx,
      abs_of_nonneg (show 0 ≤ x+1 by linarith)] at h
    exact h
  have h₃ := mul_nonneg hx (abs_nonneg (a*b-1))
  have h₄ := abs_nonneg (x-y)
  have H : (x+1)*|x-1| ≤ (x+1)*(|x-y|+|a*b-1|) := by nlinarith only [h₁,h₂,h₃,h₄]
  exact le_of_mul_le_mul_left H (by linarith)

/-- Summing masses of cells with a uniform second-moment loss. The upper bound is
independent of the number of cells. -/
theorem sum_cell_mass_le {ι : Type*} (cells : Finset ι) (first second baseline : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (h₂ : ∀ i, 0 ≤ second i) (h₀ : ∀ i, 0 ≤ baseline i)
    (hcell : ∀ i ∈ cells, (first i)^2 ≤ c^2 * baseline i * second i) :
    (∑ i ∈ cells, first i) ≤
      c * Real.sqrt (∑ i ∈ cells, baseline i) * Real.sqrt (∑ i ∈ cells, second i) := by
  calc
    _ ≤ ∑ i ∈ cells, c * (Real.sqrt (baseline i) * Real.sqrt (second i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Real.le_sqrt_of_sq_le (hcell i hi)
      rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg c) (h₀ i)),
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, mul_assoc] at h
    _ = c * (∑ i ∈ cells, Real.sqrt (baseline i) * Real.sqrt (second i)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le cells h₀ h₂) hc

/-- An explicit moment bound for separating paired ratios. The `good` part can be
any set on which the product is at least `1 - ε`. -/
theorem shift_ratio_separation_bound {ι : Type*} (s good : Finset ι) (hgood : good ⊆ s)
    (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hnear : ∀ i ∈ good, 1 - ε ≤ a i * b i) :
    (∑ i ∈ s, w i * (Real.sqrt (a i) - Real.sqrt (b i))^2) ≤
      (∑ i ∈ s, w i * a i) + (∑ i ∈ s, w i * b i) -
        2*(1-ε)*(∑ i ∈ good, w i) := by
  have heq (i : ι) : w i * (Real.sqrt (a i) - Real.sqrt (b i))^2 =
      w i * a i + w i * b i - 2 * (w i * Real.sqrt (a i * b i)) := by
    have ha' := Real.sq_sqrt (ha i)
    have hb' := Real.sq_sqrt (hb i)
    rw [Real.sqrt_mul (ha i)]
    linear_combination w i * ha' + w i * hb'
  simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlow : (1-ε)*(∑ i ∈ good, w i) ≤ ∑ i ∈ s, w i * Real.sqrt (a i * b i) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ good, w i * Real.sqrt (a i * b i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_comm (1-ε)]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (hw i)
        have H := mul_nonneg hε₀ (sub_nonneg.mpr hε₁)
        nlinarith only [H, hnear i hi]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hgood
        (fun i _ _ => mul_nonneg (hw i) (Real.sqrt_nonneg _))
  linarith

/-- Counting moves by their target and ordered labels, each target is charged at most once
after division by its number of possible labels. The label types may vary with the target. -/
theorem shift_charge_le {α β : Type*} {κ : β → Type*}
    (moves : Finset α) (targets : Finset β) (labels : (t : β) → Finset (κ t))
    (destination : α → Sigma κ) (mass : β → ℝ) (hmass : ∀ t, 0 ≤ mass t)
    (hvalid : ∀ j ∈ moves, (destination j).1 ∈ targets ∧
      (destination j).2 ∈ labels (destination j).1)
    (hreverse : Set.InjOn destination (↑moves : Set α)) :
    (∑ j ∈ moves, mass (destination j).1 / ((labels (destination j).1).card : ℝ)) ≤
      ∑ t ∈ targets, mass t := by
  classical
  let pay := fun d : Sigma κ => mass d.1 / ((labels d.1).card : ℝ)
  have hsub : moves.image destination ⊆ targets.sigma labels := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_sigma.mpr (hvalid j hj)
  change (∑ j ∈ moves, pay (destination j)) ≤ _
  calc
    _ = ∑ d ∈ moves.image destination, pay d := (Finset.sum_image hreverse).symm
    _ ≤ ∑ d ∈ targets.sigma labels, pay d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
        exact div_nonneg (hmass d.1) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun t _ => ?_
      simp only [pay, Finset.sum_const, nsmul_eq_mul]
      by_cases h : (labels t).card = 0
      · simpa [h] using hmass t
      · have h' : ((labels t).card : ℝ) ≠ 0 := by exact_mod_cast h
        field_simp [h']
        exact le_rfl

/-- Every negative coordinate comes from a positive interior source after finitely many
backward shifts, when the interval above the threshold has sufficient width. -/
theorem exists_finite_backward_shift {t s c : ℝ} (ht : t < 0) (hs : 0 < s) (hc : 5*s < c) :
    ∃ m : ℕ, 0 < m ∧ 2*s < t + (m : ℝ)*s ∧ t + (m : ℝ)*s < c-2*s := by
  let r := (2*s - t) / s
  have hr : 0 ≤ r := div_nonneg (by linarith) hs.le
  have hlo := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one r)
  have hhi := (le_div_iff₀ hs).mp (Nat.floor_le hr)
  refine ⟨⌊r⌋₊+1, by omega, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    nlinarith only [hc, hhi]

/-- The measure of large deviations of one square root is controlled by the pair-product
error and the second moment of the difference of square roots. -/
theorem shift_root_deviation_mass_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ i ∈ s.filter (fun i => ε < |Real.sqrt (a i) - 1|), w i) ≤
      (∑ i ∈ s.filter (fun i => ε/2 < |a i*b i - 1|), w i) +
        (∑ i ∈ s, w i * (Real.sqrt (a i) - Real.sqrt (b i))^2)/(ε/2)^2 := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ε/2 < |a i*b i - 1|
  · have H : 0 ≤ w i * (Real.sqrt (a i) - Real.sqrt (b i))^2 / (ε/2)^2 := by
      exact div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)
    rw [ite_eq_left h]
    split <;> linarith [hw i]
  · rw [ite_eq_right h, zero_add]
    split
    · rename_i hlarge
      have H : ε/2 ≤ |Real.sqrt (a i) - Real.sqrt (b i)| := by
        linarith [individual_shift_of_pair _ _ (ha i) (hb i), le_of_not_gt h]
      have hsq := pow_le_pow_left₀ (show 0 ≤ ε/2 by linarith) H 2
      rw [sq_abs] at hsq
      exact (le_div_iff₀ (pow_pos (by linarith) 2)).2 (mul_le_mul_of_nonneg_left hsq (hw i))
    · exact div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)

/-- With an upper bound on the first moment of a ratio, small deviations of its square
root suffice to bound its absolute deviation in mean. -/
theorem shift_ratio_l1_bound {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (∑ i ∈ s, w i * |a i - 1|) ≤
      (∑ i ∈ s, w i * a i) - (∑ i ∈ s, w i) + 4*ε*(∑ i ∈ s, w i) +
        2*(∑ i ∈ s.filter (fun i => ε < |Real.sqrt (a i) - 1|), w i) := by
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have H :
      |a i-1| ≤ a i-1 + 4*ε + (if ε < |Real.sqrt (a i)-1| then 2 else 0) := by
    by_cases hbad : ε < |Real.sqrt (a i)-1|
    · simp only [ite_eq_left hbad, abs_le]
      constructor <;> linarith [ha i]
    · have hsqrt : 1-ε ≤ Real.sqrt (a i) := by
        linarith [(abs_le.mp (le_of_not_gt hbad)).1]
      have H := pow_le_pow_left₀ (sub_nonneg.mpr hε₁) hsqrt 2
      rw [Real.sq_sqrt (ha i)] at H
      simp only [ite_eq_right hbad, add_zero, abs_le]
      constructor <;> nlinarith only [H, sq_nonneg ε, hε₀]
  have h := mul_le_mul_of_nonneg_left H (hw i)
  by_cases hbad : ε < |Real.sqrt (a i)-1| <;> simp only [hbad, ite_true, ite_false] at h ⊢ <;>
    linarith only [h]

/-- The analytic implication in §5. For finite weighted samples whose total weight tends
to `m`, convergence of the product in measure together with the two first-moment upper
bounds implies convergence of either ratio to one in weighted `L¹`. The other ratio
follows by swapping `a` and `b`. -/
theorem shift_ratio_l1_tendsto {τ ι : Type*} (l : Filter τ) (s : τ → Finset ι)
    (w a b : τ → ι → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hw : ∀ t i, 0 ≤ w t i) (ha : ∀ t i, 0 ≤ a t i) (hb : ∀ t i, 0 ≤ b t i)
    (hmass : Tendsto (fun t => ∑ i ∈ s t, w t i) l (𝓝 m))
    (hA : ∀ η > 0, ∀ᶠ t in l, (∑ i ∈ s t, w t i * a t i) < m+η)
    (hB : ∀ η > 0, ∀ᶠ t in l, (∑ i ∈ s t, w t i * b t i) < m+η)
    (hprod : ∀ ε > 0, Tendsto
      (fun t => ∑ i ∈ (s t).filter (fun i => ε < |a t i*b t i-1|), w t i) l (𝓝 0)) :
    Tendsto (fun t => ∑ i ∈ s t, w t i * |a t i-1|) l (𝓝 0) := by
  let d₂ := fun t => ∑ i ∈ s t, w t i * (Real.sqrt (a t i) - Real.sqrt (b t i))^2
  have epsilon (η : ℝ) (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ε*m ≤ η := by
    have hm1 : 0 < m+1 := by linarith
    refine ⟨min (1/2) (η/(m+1)), lt_min (by norm_num) (div_pos hη hm1), min_le_left _ _, ?_⟩
    have h := (le_div_iff₀ hm1).1 (min_le_right (1/2) (η/(m+1)))
    linarith [show 0 ≤ min (1/2 : ℝ) (η/(m+1)) by positivity]
  have hD : Tendsto d₂ l (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      exact Filter.Eventually.of_forall fun t => hr.trans_le
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw t i) (sq_nonneg _))
    · intro r hr
      let η := r/16
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨ε, hε, hεhalf, hεm⟩ := epsilon η hη
      have hεone : ε ≤ 1 := by linarith
      filter_upwards [hA η hη, hB η hη,
        (tendsto_order.1 hmass).1 (m-η) (by linarith),
        (tendsto_order.1 (hprod ε hε)).2 η hη] with t ha' hb' hm' hp'
      let good := (s t).filter (fun i => ¬ ε < |a t i*b t i-1|)
      have hcount : m-2*η ≤ ∑ i ∈ good, w t i := by
        have h := Finset.sum_filter_add_sum_filter_not (s t)
          (fun i => ε < |a t i*b t i-1|) (w t)
        change _ + (∑ i ∈ good, w t i) = _ at h
        linarith
      have hbound := shift_ratio_separation_bound (s t) good (Finset.filter_subset _ _)
        (w t) (a t) (b t) (hw t) (ha t) (hb t) ε hε.le hεone (by
          intro i hi
          have h := (Finset.mem_filter.mp hi).2
          linarith [(abs_le.mp (le_of_not_gt h)).1])
      have hgood := mul_le_mul_of_nonneg_left hcount
        (show 0 ≤ 2*(1-ε) by linarith)
      change (∑ i ∈ s t, w t i * (Real.sqrt (a t i) - Real.sqrt (b t i))^2) < r
      nlinarith only [hbound, hgood, hεm, mul_nonneg hε.le hη.le, ha', hb', hr,
        (show η = r/16 from rfl)]
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall fun t => hr.trans_le
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw t i) (abs_nonneg _))
  · intro r hr
    let η := r/16
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨ε, hε, hεhalf, hεm⟩ := epsilon η hη
    have hεone : ε ≤ 1 := by linarith
    have hp : 0 < (ε/2)^2 := by positivity
    filter_upwards [hA η hη,
      (tendsto_order.1 hmass).1 (m-η) (by linarith),
      (tendsto_order.1 hmass).2 (m+η) (by linarith),
      (tendsto_order.1 (hprod (ε/2) (by linarith))).2 η hη,
      (tendsto_order.1 hD).2 (η*(ε/2)^2) (mul_pos hη hp)]
      with t ha' hm' hm'' hp' hd'
    have hdev := shift_root_deviation_mass_le (s t) (w t) (a t) (b t)
      (hw t) (ha t) (hb t) ε hε
    have hL := shift_ratio_l1_bound (s t) (w t) (a t) (hw t) (ha t) ε hε.le hεone
    have hd'' := (div_lt_iff₀ hp).2 hd'
    change (∑ i ∈ s t, w t i * (Real.sqrt (a t i) - Real.sqrt (b t i))^2)/(ε/2)^2 < η at hd''
    have hmul := mul_le_mul_of_nonneg_left hm''.le (show 0 ≤ 4*ε by linarith)
    nlinarith only [hL, hdev, hd'', hmul, hεm, ha', hm', hp', hr,
      mul_le_mul_of_nonneg_right hεhalf hη.le, (show η = r/16 from rfl)]

end Erdos461

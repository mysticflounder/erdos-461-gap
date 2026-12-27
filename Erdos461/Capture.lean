module

public import Erdos461.GapEscape
public import Erdos461.TransferFamily
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Capturing ordinary rows with a small logarithmic gap

The finite assignment in §4 of docs/461/gap-escape.md. Removing the small
prime powers gives the candidate divisor. This file keeps the events lost
from the count explicit.
-/

open Filter Set
open scoped BigOperators Topology

@[expose] public section

namespace Erdos461

/-- The natural-number cutoff implementing the strict condition log p < A. -/
noncomputable def smallCutoff (A : ℝ) : ℕ :=
  ⌈Real.exp A⌉₊

theorem lt_smallCutoff {A : ℝ} {p : ℕ} (hp : 0 < p) :
    p < smallCutoff A ↔ Real.log (p : ℝ) < A := by
  rw [smallCutoff, Nat.lt_ceil, Real.log_lt_iff_lt_exp (by exact_mod_cast hp)]

noncomputable def smallPart (A : ℝ) (m : ℕ) : ℕ :=
  smoothPart (smallCutoff A) m

/-- The complementary factor retains the entire powers of the remaining
primes. -/
noncomputable def markCore (A : ℝ) (m : ℕ) : ℕ :=
  m / smallPart A m

theorem smallPart_pos (A : ℝ) (m : ℕ) : 0 < smallPart A m :=
  smoothPart_pos (smallCutoff A) m

theorem smallPart_mul_markCore (A : ℝ) (m : ℕ) :
    smallPart A m * markCore A m = m :=
  Nat.mul_div_cancel' (smoothPart_dvd (smallCutoff A) m)

theorem markCore_pos (A : ℝ) {m : ℕ} (hm : 0 < m) : 0 < markCore A m := by
  by_contra! h
  have he := smallPart_mul_markCore A m
  have hz : markCore A m = 0 := by omega
  rw [hz, mul_zero] at he
  omega

theorem markCore_dvd (A : ℝ) (m : ℕ) : markCore A m ∣ m :=
  ⟨smallPart A m, (mul_comm _ _).trans (smallPart_mul_markCore A m) |>.symm⟩

theorem markCore_factorization (A : ℝ) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    (markCore A m).factorization p =
      if p < smallCutoff A then 0 else m.factorization p := by
  have hs := (smallPart_pos A m).ne'
  have hc := (markCore_pos A hm).ne'
  have he := congrArg (fun x : ℕ => x.factorization p) (smallPart_mul_markCore A m)
  change (smallPart A m * markCore A m).factorization p = m.factorization p at he
  rw [Nat.factorization_mul hs hc, add_apply, smallPart, smoothPart_factorization] at he
  by_cases h : p < smallCutoff A
  · rw [ite_eq_left h] at he ⊢
    omega
  · rw [ite_eq_right h] at he ⊢
    simpa using he

theorem markCore_prime_large {A : ℝ} {m p : ℕ} (hm : 0 < m)
    (hp : p ∈ (markCore A m).primeFactors) :
    smallCutoff A ≤ p := by
  have hmem : p ∈ (markCore A m).factorization.support := hp
  have hne := Finsupp.mem_support_iff.mp hmem
  by_contra! hl
  exact hne (by rw [markCore_factorization A hm, ite_eq_left hl])

theorem prime_dvd_markCore {A : ℝ} {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hcut : smallCutoff A ≤ p) (hd : p ∣ m) :
    p ∣ markCore A m := by
  apply (hp.dvd_iff_one_le_factorization (markCore_pos A hm).ne').mpr
  rw [markCore_factorization A hm, ite_eq_right (not_lt.mpr hcut)]
  exact (hp.dvd_iff_one_le_factorization hm.ne').mp hd

def largeSquare (A : ℝ) (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ smallCutoff A ≤ p ∧ p ^ 2 ∣ m

theorem squarefree_markCore {A : ℝ} {m : ℕ} (hm : 0 < m)
    (hNoSquare : ¬largeSquare A m) : Squarefree (markCore A m) := by
  apply Nat.squarefree_of_factorization_le_one (markCore_pos A hm).ne'
  intro p
  by_contra! h
  have hmem := Finsupp.mem_support_iff.mpr (show (markCore A m).factorization p ≠ 0 by omega)
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hcut := markCore_prime_large hm hmem
  rw [markCore_factorization A hm, ite_eq_right (not_lt.mpr hcut)] at h
  exact hNoSquare ⟨p, hprime, hcut, (hprime.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)⟩

theorem markCore_coord (n T : ℕ) (i : Fin T) (A : ℝ) (p q : ℕ) :
    DivisorFamily.coord A ⟨i, markCore A (label n T i), p, q⟩ =
      -(logGap n T i + Real.log (smallPart A (label n T i) : ℝ)) / A := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hm : (label n T i : ℝ) ≠ 0 := by exact_mod_cast (label_pos n T i).ne'
  have hs : (smallPart A (label n T i) : ℝ) ≠ 0 := by
    exact_mod_cast (smallPart_pos A (label n T i)).ne'
  have hc : (markCore A (label n T i) : ℝ) ≠ 0 := by
    exact_mod_cast (markCore_pos A (label_pos n T i)).ne'
  have he : (smallPart A (label n T i) : ℝ) *
      (markCore A (label n T i) : ℝ) = (label n T i : ℝ) := by
    exact_mod_cast smallPart_mul_markCore A (label n T i)
  have hlog := congrArg Real.log he
  rw [Real.log_mul hs hc] at hlog
  unfold DivisorFamily.coord logGap
  rw [Real.log_div hT hm]
  congr 1
  linarith

/-- At an ordinary row the complementary prime product lies below the upper
edge of the window. The bounds on the gap and small part give its lower edge. -/
theorem markCore_coord_mem (n T : ℕ) (i : Fin T) {A K R : ℝ} (hA : 0 < A)
    (hOrd : label n T i ≤ T) (hGap : logGap n T i ≤ K * A)
    (hSmall : Real.log (smallPart A (label n T i) : ℝ) ≤ R * A) (p q : ℕ) :
    DivisorFamily.coord A ⟨i, markCore A (label n T i), p, q⟩ ∈ Icc (-(K + R)) 0 := by
  have hm : (0 : ℝ) < label n T i := by exact_mod_cast label_pos n T i
  have hg0 : 0 ≤ logGap n T i := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hm).mpr
    simpa only [one_mul] using (show (label n T i : ℝ) ≤ T by exact_mod_cast hOrd)
  have hs0 : 0 ≤ Real.log (smallPart A (label n T i) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (smallPart_pos A (label n T i)))
  rw [markCore_coord]
  refine ⟨(le_div_iff₀ hA).mpr ?_, div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le⟩
  linarith [add_mul K R A]

def missesPrimes (n T : ℕ) (P : Finset ℕ) (i : Fin T) : Prop :=
  ¬ ∃ p ∈ P, p ∣ label n T i

/-- Finite union bound for a collection of row events. -/
theorem rowProbability_exists_mem_le_sum (T : ℕ) {ι : Type*}
    (J : Finset ι) (P : ι → Fin T → Prop) :
    rowProbability T (fun i => ∃ j ∈ J, P j i) ≤ ∑ j ∈ J, rowProbability T (P j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [rowProbability_eq_filter]
  | @insert j J hj ih =>
    rw [Finset.sum_insert hj]
    have h : ∀ i, (∃ a ∈ insert j J, P a i) → P j i ∨ ∃ a ∈ J, P a i := by
      intro i hi
      obtain ⟨a, ha, hP⟩ := hi
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl hP
      · exact Or.inr ⟨a, ha, hP⟩
    exact (rowProbability_mono T h).trans ((rowProbability_or_le T (P j) _).trans
      (add_le_add_right ih _))

noncomputable def rowAverage (T : ℕ) (v : Fin T → ℝ) : ℝ :=
  (∑ i, v i) / (T : ℝ)

theorem rowProbability_markov (T : ℕ) (v : Fin T → ℝ) (hv : ∀ i, 0 ≤ v i)
    {s : ℝ} (hs : 0 < s) :
    rowProbability T (fun i => s < v i) ≤ rowAverage T v / s := by
  classical
  rw [rowProbability_eq_filter, rowAverage, le_div_iff₀ hs, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => s < v i), s := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => s < v i), v i :=
      Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => hv i)

/-- The small-part mean needs to be estimated on ordinary rows only. -/
theorem ordinary_smallPart_probability_le (n T : ℕ) (A R : ℝ) (hR : 0 < R * A) :
    rowProbability T (fun i => label n T i ≤ T ∧
      R * A < Real.log (smallPart A (label n T i) : ℝ)) ≤
    rowAverage T (fun i => if label n T i ≤ T then
      Real.log (smallPart A (label n T i) : ℝ) else 0) / (R * A) := by
  let v (i : Fin T) :=
    if label n T i ≤ T then Real.log (smallPart A (label n T i) : ℝ) else 0
  have hv (i : Fin T) : 0 ≤ v i := by
    dsimp [v]
    split
    · apply Real.log_nonneg
      exact_mod_cast smallPart_pos A (label n T i)
    · exact le_rfl
  exact (rowProbability_mono T (Q := fun i => R * A < v i)
    (fun i hi => by simpa only [v, ite_eq_left hi.1] using hi.2)).trans
      (rowProbability_markov T v hv hR)

def primeHitCount (n T : ℕ) (P : Finset ℕ) (i : Fin T) : ℕ :=
  (P.filter (fun p => p ∣ label n T i)).card

/-- A finite Chebyshev bound for a missing distinguished prime. -/
theorem missesPrimes_probability_le_second_moment (n T : ℕ) (P : Finset ℕ)
    {μ : ℝ} (hμ : 0 < μ) :
    rowProbability T (missesPrimes n T P) ≤
      rowAverage T (fun i => ((primeHitCount n T P i : ℝ) - μ) ^ 2) / μ ^ 2 := by
  classical
  let v (i : Fin T) := ((primeHitCount n T P i : ℝ) - μ) ^ 2
  let Z (i : Fin T) := missesPrimes n T P i
  have hzero (i : Fin T) (hi : Z i) : primeHitCount n T P i = 0 := by
    unfold primeHitCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ⟨hpP, hpD⟩ := Finset.mem_filter.mp hp
    exact hi ⟨p, hpP, hpD⟩
  have hlam (i : Fin T) (hi : i ∈ Finset.univ.filter Z) : μ ^ 2 ≤ v i := by
    dsimp [v]
    rw [hzero i (Finset.mem_filter.mp hi).2]
    simp
  rw [rowProbability_eq_filter, rowAverage, le_div_iff₀ (pow_pos hμ 2),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  calc
    _ = ∑ i ∈ Finset.univ.filter Z, μ ^ 2 := by simp [nsmul_eq_mul, Z]
    _ ≤ ∑ i ∈ Finset.univ.filter Z, v i := Finset.sum_le_sum hlam
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)

/-- A finite upper bound from the elementary multiple counts for all large
prime squares on ordinary rows. -/
theorem ordinary_largeSquare_probability_le (n T : ℕ) (hT : 0 < T) (A : ℝ) :
    rowProbability T (fun i => label n T i ≤ T ∧ largeSquare A (label n T i)) ≤
      ∑ p ∈ (Finset.range (T + 1)).filter
        (fun p => p.Prime ∧ smallCutoff A ≤ p ∧ p ^ 2 ≤ T), 2 / (p : ℝ) ^ 2 := by
  classical
  let J := (Finset.range (T + 1)).filter (fun p => p.Prime ∧ smallCutoff A ≤ p ∧ p ^ 2 ≤ T)
  have h : ∀ i : Fin T, label n T i ≤ T ∧ largeSquare A (label n T i) →
      ∃ p ∈ J, p ^ 2 ∣ label n T i := by
    intro i hi
    obtain ⟨hOrd, p, hp, hcut, hd⟩ := hi
    have hsq := (Nat.le_of_dvd (label_pos n T i) hd).trans hOrd
    have hpp : p ≤ p ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left p hp.one_le
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpp.trans hsq)),
      hp, hcut, hsq⟩, hd⟩
  refine ((rowProbability_mono T h).trans
    (rowProbability_exists_mem_le_sum T J (fun p i => p ^ 2 ∣ label n T i))).trans ?_
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨_, hpprime, _, hsq⟩ := Finset.mem_filter.mp hp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  rw [rowProbability_eq_filter, div_le_div_iff₀ hT' (pow_pos hp' 2)]
  exact_mod_cast
    (show (((Finset.univ.filter (fun i : Fin T => p ^ 2 ∣ label n T i)).card) * p ^ 2) ≤
      2 * T by simpa only [Nat.mul_comm] using
        mul_card_divisible_labels_le n T (p ^ 2) (pow_pos hpprime.pos 2) hsq)

/-- The probability of a repeated mark on an ordinary row tends to zero as
the interval grows, uniformly in the starting point. -/
theorem ordinary_largeSquare_probability_tendsto_zero {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => rowProbability (T j) (fun i =>
      label (n j) (T j) i ≤ T j ∧ largeSquare (gapScale (T j)) (label (n j) (T j) i)))
      atTop (𝓝 0) := by
  classical
  let w (p : ℕ) : ℝ := 2 / (p : ℝ) ^ 2
  have hw : Summable w := by
    simpa only [w, div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by decide : (1 : ℕ) < 2)).mul_left (2 : ℝ)
  have hl : Tendsto (fun j => smallCutoff (gapScale (T j))) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp (gapScale_tendsto_atTop hT))
  have ht : Tendsto (fun j =>
      (∑' p, w p) - ∑ p ∈ Finset.range (smallCutoff (gapScale (T j))), w p) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (tendsto_const_nhds (x := ∑' p, w p)).sub (hw.hasSum.tendsto_sum_nat.comp hl)
  refine squeeze_zero' (Eventually.of_forall (fun j => rowProbability_nonneg (T j) _)) ?_ ht
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with j hj
  let J := (Finset.range (T j + 1)).filter (fun p =>
    p.Prime ∧ smallCutoff (gapScale (T j)) ≤ p ∧ p ^ 2 ≤ T j)
  refine (ordinary_largeSquare_probability_le (n j) (T j) hj (gapScale (T j))).trans
    (show ∑ p ∈ J, w p ≤ _ from ?_)
  have hdis : Disjoint J (Finset.range (smallCutoff (gapScale (T j)))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.2.1) (Finset.mem_range.mp hp')
  have hsum := hw.sum_le_tsum (J ∪ Finset.range (smallCutoff (gapScale (T j))))
    (fun p _ => show 0 ≤ w p by dsimp [w]; positivity)
  rw [Finset.sum_union hdis] at hsum
  linarith

/-- The enlarged family's admission obligations for a complementary factor.
They are separated from the exceptional tests imposed on the smaller family. -/
def AdmitsMarkCore {n T : ℕ} (F : DivisorFamily n T) (A : ℝ) (P Q : Finset ℕ) : Prop :=
  ∀ (i : Fin T) (p q : ℕ), p ∈ P → q ∈ Q → p ≠ q →
    Squarefree (markCore A (label n T i)) →
    p ∣ markCore A (label n T i) → q ∣ markCore A (label n T i) →
    ⟨i, markCore A (label n T i), p, q⟩ ∈ F.pool

/-- The mass of the enlarged family is bounded by the mass retained in the
selected family and the mass of incidences it omits. -/
theorem mass_le_selected_add_discarded {n T : ℕ} (E F : DivisorFamily n T)
    (A : ℝ) (S : Set ℝ) :
    E.mass A S (fun j => ¬E.exceptional j) ≤
      F.mass A S (fun j => ¬F.exceptional j) +
        E.mass A S (fun j => ¬E.exceptional j ∧ j ∉ F.pool) := by
  classical
  let w (j : DivisorIncidence T) : ℝ :=
    if DivisorFamily.coord A j ∈ S ∧ ¬E.exceptional j then 1 / (T : ℝ) else 0
  have hw (j : DivisorIncidence T) : 0 ≤ w j := by dsimp [w]; split <;> positivity
  have hmass (D : DivisorFamily n T) :
      D.mass A S (fun j => ¬D.exceptional j) = ∑ j ∈ D.pool, w j := by
    rw [DivisorFamily.mass]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : DivisorFamily.coord A j ∈ S ∧ ¬T < label n T j.row
    <;> simp [h, w, DivisorFamily.exceptional]
  have hmd : E.mass A S (fun j => ¬E.exceptional j ∧ j ∉ F.pool) =
      ∑ j ∈ E.pool with j ∉ F.pool, w j := by
    rw [DivisorFamily.mass, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ F.pool <;> simp [hj, w]
  rw [hmass, hmass, hmd]
  have hsum := Finset.sum_filter_add_sum_filter_not E.pool (fun j => j ∈ F.pool) w
  rw [← hsum]
  exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => (Finset.mem_filter.mp hj).2) (fun j _ _ => hw j)) _

/-- Finite small-gap capture. The rejected incidence mass is measured in
the same window and normalization as the retained incidence mass. -/
theorem small_gap_probability_le {n T : ℕ} (E F : DivisorFamily n T) (P Q : Finset ℕ)
    {A K R : ℝ} (hA : 0 < A) (hadmit : AdmitsMarkCore E A P Q)
    (hP : ∀ p ∈ P, p.Prime ∧ smallCutoff A ≤ p)
    (hQ : ∀ q ∈ Q, q.Prime ∧ smallCutoff A ≤ q) (hdis : Disjoint P Q) :
    rowProbability T (fun i => logGap n T i ≤ K * A) ≤
      F.mass A (Icc (-(K + R)) 0) (fun j => ¬F.exceptional j) +
        E.mass A (Icc (-(K + R)) 0) (fun j => ¬E.exceptional j ∧ j ∉ F.pool) +
        rowProbability T (fun i => T < label n T i) +
        rowProbability T (fun i => label n T i ≤ T ∧
          R * A < Real.log (smallPart A (label n T i) : ℝ)) +
        rowProbability T (fun i => label n T i ≤ T ∧ largeSquare A (label n T i)) +
        rowProbability T (missesPrimes n T P) + rowProbability T (missesPrimes n T Q) := by
  classical
  let e (i : Fin T) := T < label n T i
  let s (i : Fin T) := label n T i ≤ T ∧ R * A < Real.log (smallPart A (label n T i) : ℝ)
  let sq (i : Fin T) := label n T i ≤ T ∧ largeSquare A (label n T i)
  let mp := missesPrimes n T P
  let mq := missesPrimes n T Q
  let good (i : Fin T) := logGap n T i ≤ K * A ∧ ¬e i ∧ ¬s i ∧ ¬sq i ∧ ¬mp i ∧ ¬mq i
  have hrow :
      rowProbability T good ≤ E.mass A (Icc (-(K + R)) 0) (fun j => ¬E.exceptional j) := by
    apply rowProbability_le_mass_of_witness
    intro i hi
    obtain ⟨hg, he, hs, hsq, hp', hq'⟩ := hi
    obtain ⟨p, hpP, hp⟩ := not_not.mp hp'
    obtain ⟨q, hqQ, hq⟩ := not_not.mp hq'
    have hpq : p ≠ q := fun eq => Finset.disjoint_left.mp hdis hpP (eq ▸ hqQ)
    let c : DivisorIncidence T := ⟨i, markCore A (label n T i), p, q⟩
    have hm := label_pos n T i
    have hOrd : label n T i ≤ T := le_of_not_gt he
    refine ⟨c, hadmit i p q hpP hqQ hpq (squarefree_markCore hm (fun h => hsq ⟨hOrd, h⟩))
      (prime_dvd_markCore hm (hP p hpP).1 (hP p hpP).2 hp)
      (prime_dvd_markCore hm (hQ q hqQ).1 (hQ q hqQ).2 hq), rfl, ?_, he⟩
    exact markCore_coord_mem n T i hA hOrd hg (le_of_not_gt (fun h => hs ⟨hOrd, h⟩)) p q
  have hl := rowProbability_mono T (Q := fun i => ((((good i ∨ e i) ∨ s i) ∨ sq i) ∨ mp i) ∨ mq i)
    (P := fun i => logGap n T i ≤ K * A) (fun i hg => by
      by_cases he : e i
      · tauto
      by_cases hs : s i
      · tauto
      by_cases hsq : sq i
      · tauto
      by_cases hp : mp i
      · tauto
      by_cases hq : mq i
      · tauto
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hg, he, hs, hsq, hp, hq⟩)))))
  have h₁ := rowProbability_or_le T good e
  have h₂ := rowProbability_or_le T (fun i => good i ∨ e i) s
  have h₃ := rowProbability_or_le T (fun i => (good i ∨ e i) ∨ s i) sq
  have h₄ := rowProbability_or_le T (fun i => ((good i ∨ e i) ∨ s i) ∨ sq i) mp
  have h₅ := rowProbability_or_le T (fun i => (((good i ∨ e i) ∨ s i) ∨ sq i) ∨ mp i) mq
  change _ ≤ _ + _ + rowProbability T e + rowProbability T s + rowProbability T sq +
    rowProbability T mp + rowProbability T mq
  linarith [mass_le_selected_add_discarded E F A (Icc (-(K + R)) 0)]

namespace TransferParams

/-- The distinguished primes in the first range that satisfy the mark
condition of the incidence family. -/
noncomputable def captureP (D : TransferParams) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range T).filter (fun p => IsMark T p ∧ D.InDistinguishedP T p)

/-- The marked primes in the complete dyadic blocks of the second range. -/
noncomputable def captureQ (D : TransferParams) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range T).filter (fun p => IsMark T p ∧ D.InDistinguishedQ T p)

private theorem capture_ranges_disjoint (D : TransferParams) (T : ℕ)
    (hT : 1 < T) (ha : D.a < (1 / 3) * Real.exp (-D.lambda)) :
    Disjoint (D.captureP T) (D.captureQ T) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hpRange := (Finset.mem_filter.mp hp).2.2
  have hqRange := (Finset.mem_filter.mp hq).2.2
  unfold InDistinguishedP at hpRange
  unfold InDistinguishedQ at hqRange
  obtain ⟨v, _, hv, hblock⟩ := hqRange
  unfold InDyadicBlock at hblock
  have hpx := hblock.2
  have hx : (p : ℝ) ≤ ((2 * (2 : ℕ) ^ v : ℕ) : ℝ) := by exact_mod_cast hpx
  have hr := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < T by exact_mod_cast hT) ha
  exact (not_lt_of_ge (hx.trans hv)) (hr.trans hpRange.1)

private theorem markCore_isMark (n T : ℕ) (i : Fin T) (hA : 0 < gapScale T)
    {p : ℕ} (hp : p ∈ (markCore (gapScale T) (label n T i)).primeFactors) :
    IsMark T p := by
  have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hm := label_pos n T i
  have hfac := (hpp.dvd_iff_one_le_factorization hm.ne').mp
    (hpd.trans (markCore_dvd (gapScale T) (label n T i)))
  have hpt : p < T := by
    by_contra! hc
    have hf : (label n T i).factorization p = 0 := by
      rw [label, smoothPart_factorization, ite_eq_right (not_lt.mpr hc)]
    omega
  have hs := markCore_prime_large hm hp
  have hlog : gapScale T ≤ Real.log (p : ℝ) :=
    le_of_not_gt (fun hl => (not_lt_of_ge hs) ((lt_smallCutoff hpp.pos).mpr hl))
  have hsize : 1 ≤ Real.log (p : ℝ) / gapScale T := (le_div_iff₀ hA).mpr (by simpa using hlog)
  unfold IsMark markSize windowScale logLogLength logLength
  exact ⟨hpp, hpt, hsize⟩

private theorem prime_and_cutoff_of_isMark {T p : ℕ} (hA : 0 < gapScale T)
    (hp : IsMark T p) : p.Prime ∧ smallCutoff (gapScale T) ≤ p := by
  unfold IsMark markSize windowScale logLogLength logLength at hp
  have hlog : gapScale T ≤ Real.log (p : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hA).mp hp.2.2
  exact ⟨hp.1, le_of_not_gt (fun h => (not_lt_of_ge hlog) ((lt_smallCutoff hp.1.pos).mp h))⟩

theorem enlarged_admitsMarkCore (D : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (hA : 0 < gapScale T) :
    AdmitsMarkCore (enlargedTransferDivisorFamily D n T classOf) (gapScale T)
      (D.captureP T) (D.captureQ T) := by
  classical
  intro i p q hp hq hpq hsq hpd hqd
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have hc := (markCore_pos (gapScale T) (label_pos n T i)).ne'
  exact mem_enlargedTransferDivisorFamily.mpr ⟨markCore_dvd (gapScale T) (label n T i), {
    squarefree := hsq
    marks := fun _ h => markCore_isMark n T i hA h
    p_factor := Nat.mem_primeFactors.mpr ⟨(prime_and_cutoff_of_isMark hA hp'.1).1, hpd, hc⟩
    q_factor := Nat.mem_primeFactors.mpr ⟨(prime_and_cutoff_of_isMark hA hq'.1).1, hqd, hc⟩
    distinct := hpq
    p_range := hp'.2
    q_range := hq'.2 }⟩

/-- Apply finite small-gap capture to the specific enlarged and selected
transfer families. The discarded mass and rejection probabilities remain
explicit. -/
theorem selected_small_gap_probability_le (D : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (hT : 1 < T)
    (ha : D.a < (1 / 3) * Real.exp (-D.lambda)) (hA : 0 < gapScale T) (K R : ℝ) :
    rowProbability T (fun i => logGap n T i ≤ K * gapScale T) ≤
      (transferDivisorFamily D n T classOf).mass (gapScale T) (Icc (-(K + R)) 0)
        (fun j => ¬(transferDivisorFamily D n T classOf).exceptional j) +
      (enlargedTransferDivisorFamily D n T classOf).mass (gapScale T) (Icc (-(K + R)) 0)
        (fun j => ¬(enlargedTransferDivisorFamily D n T classOf).exceptional j ∧
          j ∉ (transferDivisorFamily D n T classOf).pool) +
      rowProbability T (fun i => T < label n T i) +
      rowProbability T (fun i => label n T i ≤ T ∧
        R * gapScale T < Real.log (smallPart (gapScale T) (label n T i) : ℝ)) +
      rowProbability T (fun i => label n T i ≤ T ∧ largeSquare (gapScale T) (label n T i)) +
      rowProbability T (missesPrimes n T (D.captureP T)) +
      rowProbability T (missesPrimes n T (D.captureQ T)) := by
  classical
  exact small_gap_probability_le _ _ _ _ hA (D.enlarged_admitsMarkCore n T classOf hA)
    (fun p hp => prime_and_cutoff_of_isMark hA (Finset.mem_filter.mp hp).2.1)
    (fun p hp => prime_and_cutoff_of_isMark hA (Finset.mem_filter.mp hp).2.1)
    (D.capture_ranges_disjoint T hT ha)

end TransferParams

end Erdos461

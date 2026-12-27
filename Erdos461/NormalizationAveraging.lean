module

public import Erdos461.NormalizationRestriction
public import Erdos461.NormalizationSelection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Averaging the logarithmic deficit over quotient intervals

This is the weighted-deficit estimate in §7 of `docs/461/rough-divisors.md`.
Quotient rows are mapped to their original positions. The multiplicity of
this map controls the exceptional contribution by finite Hölder inequalities.
-/

open scoped BigOperators

namespace Erdos461

open NormalizationRestriction

@[expose] public section

/-- A quotient row, indexed by its dividing integer and its row in the floor-length window. -/
abbrev QuotientIncidence (T : ℕ) (D : Finset ℕ) := Σ d : D, Fin (T / d.val)

/-- The original row corresponding to a quotient incidence. -/
def quotientIncidenceRow {T : ℕ} {D : Finset ℕ} (n : ℕ)
    (hd : ∀ d ∈ D, 0 < d) (q : QuotientIncidence T D) : Fin T :=
  quotientRow n T q.1 (hd q.1 q.1.property)
    (Fin.castLE (div_le_quotientLength n T q.1 (hd q.1 q.1.property)) q.2)

theorem quotientIncidenceRow_value {T : ℕ} {D : Finset ℕ} (n : ℕ)
    (hd : ∀ d ∈ D, 0 < d) (q : QuotientIncidence T D) :
    n + ((quotientIncidenceRow n hd q).val + 1) = (n / q.1 + (q.2.val + 1)) * q.1 :=
  quotientRow_value n T q.1 (hd q.1 q.1.property) _

/-- The number of family members dividing an original row. -/
def quotientHitCount {T : ℕ} (n : ℕ) (D : Finset ℕ) (r : Fin T) : ℕ :=
  (D.filter fun d => d ∣ n + (r.val + 1)).card

theorem card_quotientIncidence_fiber_le {T : ℕ} {D : Finset ℕ} (n : ℕ)
    (hd : ∀ d ∈ D, 0 < d) (r : Fin T) :
    ((Finset.univ : Finset (QuotientIncidence T D)).filter
      (fun q => quotientIncidenceRow n hd q = r)).card ≤ quotientHitCount n D r := by
  classical
  apply Finset.card_le_card_of_injOn (fun q : QuotientIncidence T D => q.1.val)
  · intro q hq
    have hr := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨q.1.property, ?_⟩
    rw [← hr, quotientIncidenceRow_value]
    exact dvd_mul_left _ _
  · intro a ha b hb hab
    have hr : quotientIncidenceRow n hd a = quotientIncidenceRow n hd b :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    rcases a with ⟨a, i⟩
    rcases b with ⟨b, j⟩
    have hdab : a = b := Subtype.ext hab
    subst b
    have hc := quotientRow_injective n T a (hd a a.property) hr
    have hij : i = j := Fin.ext (congrArg (fun k : Fin (quotientLength n T a) => k.val) hc)
    subst j
    rfl

/-- A sum of logarithms of hit primes, counting each prime once. -/
noncomputable def primeLogStatistic (P : Finset ℕ) (T m : ℕ) : ℝ :=
  (∑ p ∈ P.filter (fun p => p ∣ m), Real.log (p : ℝ)) / Real.log (T : ℝ)

theorem primeLogStatistic_nonneg (P : Finset ℕ) (T m : ℕ) :
    0 ≤ primeLogStatistic P T m :=
  div_nonneg (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p) (Real.log_natCast_nonneg T)

theorem primeLogStatistic_mono_dvd (P : Finset ℕ) (T : ℕ) {u v : ℕ} (h : u ∣ v) :
    primeLogStatistic P T u ≤ primeLogStatistic P T v := by
  refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg T)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
  intro p hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.trans h⟩

private theorem div_sub_one_le_card_multiples (n M p : ℕ) (hp : 0 < p) :
    (M : ℝ) / (p : ℝ) - 1 ≤
      (((Finset.univ : Finset (Fin M)).filter (fun i => p ∣ n + (i.val + 1))).card : ℝ) := by
  rw [card_multiples_in_rows n M p hp]
  have hFloor : M < (M / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hFloor' : (M : ℝ) / (p : ℝ) < ((M / p : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast hFloor)
  have hCount : ((M / p : ℕ) : ℝ) ≤ (((n + M) / p - n / p : ℕ) : ℝ) := by
    exact_mod_cast div_le_quotientLength n M p hp
  linarith

/-- Counting multiples gives the same lower bound for the prime statistic in every
interval of the same length, with at most one unit of counting error per prime. -/
theorem primeLogStatistic_sum_lower (P : Finset ℕ) (T n M : ℕ) (hP : ∀ p ∈ P, 0 < p) :
    (M : ℝ) * ((∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) / Real.log (T : ℝ)) -
        (∑ p ∈ P, Real.log (p : ℝ)) / Real.log (T : ℝ) ≤
      ∑ i : Fin M, primeLogStatistic P T (n + (i.val + 1)) := by
  classical
  let count (p : ℕ) := ((Finset.univ : Finset (Fin M)).filter (fun i => p ∣ n + (i.val + 1))).card
  have hSum : (∑ i : Fin M, primeLogStatistic P T (n + (i.val + 1))) =
      (∑ p ∈ P, (count p : ℝ) * Real.log (p : ℝ)) / Real.log (T : ℝ) := by
    simp only [primeLogStatistic, Finset.sum_filter, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    simp only [count, Finset.sum_const, nsmul_eq_mul]
  rw [hSum, ← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg T)
  refine Finset.sum_le_sum fun p hp => ?_
  calc
    _ = ((M : ℝ) / p - 1) * Real.log (p : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_sub_one_le_card_multiples n M p (hP p hp))
      (Real.log_natCast_nonneg p)

/-- A lower bound for the reciprocal prime sum and a bound on the number of primes
give the first moment needed by `weighted_meanLogDeficit_le`. -/
theorem primeLogStatistic_firstMoment (P : Finset ℕ) {T : ℕ} (n M : ℕ) (hT : 1 < T)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ T) {α β : ℝ}
    (hPrimeSum : 1 / 2 - α ≤ (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) / Real.log (T : ℝ))
    (hCard : (P.card : ℝ) ≤ β * (M : ℝ)) :
    (1 / 2 - (α + β)) * (M : ℝ) ≤ ∑ i : Fin M, primeLogStatistic P T (n + (i.val + 1)) := by
  have hlogT := Real.log_pos (by exact_mod_cast hT : (1 : ℝ) < T)
  have hLogSum : (∑ p ∈ P, Real.log (p : ℝ)) / Real.log (T : ℝ) ≤ (P.card : ℝ) := by
    apply (div_le_iff₀ hlogT).mpr
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    exact (Real.log_le_log_iff (by exact_mod_cast (hP p hp).1)
      (by exact_mod_cast (show 0 < T by omega))).2 (by exact_mod_cast (hP p hp).2)
  have hPrimeSum' := mul_le_mul_of_nonneg_left hPrimeSum (Nat.cast_nonneg M)
  have h := primeLogStatistic_sum_lower P T n M fun p hp => (hP p hp).1
  linarith only [h, hPrimeSum', hLogSum, hCard]

theorem primeLogStatistic_le_log_smoothPart (P : Finset ℕ) (T M m : ℕ) (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p < M) :
    primeLogStatistic P T m ≤ Real.log (smoothPart M m : ℝ) / Real.log (T : ℝ) := by
  let S := P.filter fun p => p ∣ m
  have hsubset : S ⊆ (smoothPart M m).primeFactors := by
    intro p hp
    obtain ⟨hpP, hpm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hlt⟩ := hP p hpP
    have hpSmooth : p ∣ smoothPart M m := by
      apply dvd_smoothPart hprime.ne_zero hm.ne' hpm
      intro q hq
      have : q = p := by simpa [hprime.primeFactors] using hq
      simpa [this] using hlt
    exact Nat.mem_primeFactors.mpr ⟨hprime, hpSmooth, (smoothPart_pos M m).ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ smoothPart M m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsubset).trans (Nat.prod_primeFactors_dvd _)
  have hpos := Nat.pos_of_dvd_of_pos hdvd (smoothPart_pos M m)
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg T)
  change (∑ p ∈ S, Real.log (p : ℝ)) ≤ _
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p (Finset.mem_filter.mp hp).1).1.ne_zero),
    ← Nat.cast_prod]
  exact (Real.log_le_log_iff (by exact_mod_cast hpos) (by exact_mod_cast smoothPart_pos M m)).2
    (by exact_mod_cast Nat.le_of_dvd (smoothPart_pos M m) hdvd)

/-- The total statistic on incidences over a set of parent rows is bounded by the
parent statistic weighted by the number of divisors hitting each row. -/
theorem sum_primeLogStatistic_over_quotient_fibers_le {T : ℕ} {D : Finset ℕ}
    (n : ℕ) (hd : ∀ d ∈ D, 0 < d) (P : Finset ℕ) (E : Finset (Fin T)) :
    (∑ q : QuotientIncidence T D, if quotientIncidenceRow n hd q ∈ E then
      primeLogStatistic P T (n / q.1 + (q.2.val + 1)) else 0) ≤
    ∑ r ∈ E, (quotientHitCount n D r : ℝ) * primeLogStatistic P T (n + (r.val + 1)) := by
  classical
  let parent : QuotientIncidence T D → Fin T := quotientIncidenceRow n hd
  let Z (r : Fin T) := primeLogStatistic P T (n + (r.val + 1))
  have hZ : ∀ r, 0 ≤ Z r := fun r => primeLogStatistic_nonneg _ _ _
  let S := (Finset.univ : Finset (QuotientIncidence T D)).filter (fun q => parent q ∈ E)
  calc
    _ = ∑ q ∈ S, primeLogStatistic P T (n / q.1 + (q.2.val + 1)) := by
      rw [Finset.sum_filter]
    _ ≤ ∑ q ∈ S, Z (parent q) := by
      refine Finset.sum_le_sum fun q _ => ?_
      apply primeLogStatistic_mono_dvd
      rw [quotientIncidenceRow_value]
      exact dvd_mul_right _ _
    _ = ∑ r ∈ E, ∑ q ∈ S.filter (fun q => parent q = r), Z (parent q) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      exact fun _ hq => (Finset.mem_filter.mp hq).2
    _ ≤ _ := by
      refine Finset.sum_le_sum fun r _ => ?_
      calc
        _ = ((S.filter (fun q => parent q = r)).card : ℝ) * Z r := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun q hq => congrArg Z (Finset.mem_filter.mp hq).2
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hZ r)
          exact_mod_cast (Finset.card_le_card (t := Finset.univ.filter (fun q => parent q = r))
            (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans
            (card_quotientIncidence_fiber_le n hd r)

/-- Two applications of finite Hölder, with multiplicity moment exponent strictly above two.
The small exceptional set contributes the positive power `1/2 - 1/p`. -/
theorem sum_exceptional_product_le {ι : Type*} (S E : Finset ι) (hES : E ⊆ S)
    (H Z : ι → ℝ) (hH : ∀ i ∈ S, 0 ≤ H i) (hZ : ∀ i ∈ S, 0 ≤ Z i)
    {p : ℝ} (hp : 2 < p) :
    ∑ i ∈ E, H i * Z i ≤
      (∑ i ∈ S, (H i) ^ p) ^ (1 / p) *
        (∑ i ∈ S, (Z i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (1 / 2 - 1 / p) := by
  let r := (p⁻¹ + (2 : ℝ)⁻¹)⁻¹
  have hpp : 0 < p := (by norm_num : (0 : ℝ) < 2).trans hp
  have hTriple : p.HolderTriple 2 r := Real.HolderTriple.of_pos hpp (by norm_num)
  have hInv : r⁻¹ < 1 := by
    rw [hTriple.inv_eq]
    have hlt : p⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hp
    norm_num at hlt ⊢
    linarith
  have hr : 1 < r := (inv_lt_one₀ hTriple.pos').mp hInv
  let q := Real.conjExponent r
  have hConj : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hqExp : 1 / q = 1 / 2 - 1 / p := by
    have h₂ := hTriple.inv_eq
    simp only [one_div]
    linarith [hConj.inv_add_inv_eq_one]
  have hH' : ∀ i ∈ E, 0 ≤ H i := fun i hi => hH i (hES hi)
  have hZ' : ∀ i ∈ E, 0 ≤ Z i := fun i hi => hZ i (hES hi)
  have hFirst := Real.inner_le_Lp_mul_Lq_of_nonneg (s := E)
    (f := fun i => H i * Z i) (g := fun _ => 1) hConj
    (fun i hi => mul_nonneg (hH' i hi) (hZ' i hi)) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hFirst
  rw [hqExp] at hFirst
  have hSecond := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg E hTriple hH' hZ'
  have hEHp : 0 ≤ ∑ i ∈ E, (H i) ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hH' i hi) _
  have hEZp : 0 ≤ ∑ i ∈ E, (Z i) ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hZ' i hi) _
  have hRoot := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (mul_nonneg (hH' i hi) (hZ' i hi)) r)
    hSecond hConj.one_div_nonneg
  rw [Real.mul_rpow (Real.rpow_nonneg hEHp _) (Real.rpow_nonneg hEZp _),
    ← Real.rpow_mul hEHp, ← Real.rpow_mul hEZp,
    show r / p * (1 / r) = 1 / p by field_simp [hTriple.ne_zero, hTriple.ne_zero'],
    show r / 2 * (1 / r) = 1 / 2 by field_simp [hTriple.ne_zero']] at hRoot
  have hHs : (∑ i ∈ E, (H i) ^ p) ≤ ∑ i ∈ S, (H i) ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hES fun i hi _ => Real.rpow_nonneg (hH i hi) _
  have hZs : (∑ i ∈ E, (Z i) ^ (2 : ℝ)) ≤ ∑ i ∈ S, (Z i) ^ (2 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hES fun i hi _ => Real.rpow_nonneg (hZ i hi) _
  refine hFirst.trans (mul_le_mul_of_nonneg_right (hRoot.trans ?_) (Real.rpow_nonneg (by positivity) _))
  exact mul_le_mul (Real.rpow_le_rpow hEHp hHs (by positivity))
    (Real.rpow_le_rpow hEZp hZs (by norm_num)) (Real.rpow_nonneg hEZp _)
    (Real.rpow_nonneg (hEHp.trans hHs) _)

/-- A subset's total hits are controlled by its size and the full hit moment. -/
theorem sum_exceptional_hits_le {ι : Type*} (S E : Finset ι) (hES : E ⊆ S)
    (H : ι → ℝ) (hH : ∀ i ∈ S, 0 ≤ H i) {p : ℝ} (hp : 1 < p) :
    ∑ i ∈ E, H i ≤ (∑ i ∈ S, (H i) ^ p) ^ (1 / p) * (E.card : ℝ) ^ (1 - 1 / p) := by
  have hConj := Real.HolderConjugate.conjExponent hp
  have hBound := Real.inner_le_Lp_mul_Lq_of_nonneg (s := E)
    (f := H) (g := fun _ => 1) hConj (fun i hi => hH i (hES hi)) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hBound
  simp only [one_div] at hBound ⊢
  rw [← hConj.one_sub_inv] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ ?_ ?_) ?_)
  · exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hH i (hES hi)) _
  · exact Finset.sum_le_sum_of_subset_of_nonneg hES fun i hi _ => Real.rpow_nonneg (hH i hi) _
  · exact hConj.inv_nonneg
  · exact Real.rpow_nonneg (by positivity) _

private theorem logDeficit_bound {L M X Z δ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hMin : L / 2 ≤ M) (hMax : M ≤ (1 / 2 + 2 * δ) * L)
    (hZX : Z * L ≤ X) (hXM : X ≤ M) :
    max 0 (1 - X / M) ≤ 2 * (1 / 2 + 2 * δ - Z) := by
  have hZ : Z ≤ 1 / 2 + 2 * δ :=
    (mul_le_mul_iff_left₀ hL).mp (hZX.trans (hXM.trans hMax))
  have hnonneg : 0 ≤ 1 / 2 + 2 * δ - Z := sub_nonneg.mpr hZ
  refine max_le (by positivity) ?_
  calc
    1 - X / M = (M - X) / M := by rw [sub_div, div_self hM.ne']
    _ ≤ 2 * (1 / 2 + 2 * δ - Z) := by
      apply (div_le_iff₀ hM).mpr
      have hmul := mul_le_mul_of_nonneg_left hMin hnonneg
      linarith only [hmul, hZX, hMax]

private theorem quotientDeficit_le_statistic_bound {n T : ℕ} {D P : Finset ℕ}
    (hT : 1 < T) (hd : ∀ d ∈ D, 0 < d) (hdT : ∀ d ∈ D, d < T)
    (hM : ∀ d ∈ D, 1 < T / d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRange : ∀ d ∈ D, 1 / 2 ≤ quotientLogRatio T d ∧ quotientLogRatio T d ≤ 1 / 2 + 2 * δ)
    (hP : ∀ d ∈ D, ∀ p ∈ P, p.Prime ∧ p < T / d) (q : QuotientIncidence T D) :
    let Z := primeLogStatistic P T (n / q.1 + (q.2.val + 1))
    max 0 (1 - Real.log (label (n / q.1) (T / q.1) q.2 : ℝ) /
      Real.log ((T / q.1 : ℕ) : ℝ)) ≤
      1 + 4 * δ - 2 * Z +
        2 * (if quotientIncidenceRow n hd q ∈ exceptionalRows n T then Z else 0) := by
  dsimp only
  by_cases he : quotientIncidenceRow n hd q ∈ exceptionalRows n T
  · rw [ite_eq_left he]
    have hnonneg : 0 ≤ Real.log (label (n / q.1) (T / q.1) q.2 : ℝ) /
        Real.log ((T / q.1 : ℕ) : ℝ) :=
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have hBound := max_le zero_le_one (sub_le_self 1 hnonneg)
    linarith
  · rw [ite_eq_right he, mul_zero, add_zero]
    let d := q.1.val
    let y := label (n / d) (T / d) q.2
    have hd' := hd d q.1.property
    have hLabel : label n T (quotientIncidenceRow n hd q) ≤ T := by
      simpa [exceptionalRows] using he
    have hDiv : d * y ∣ label n T (quotientIncidenceRow n hd q) :=
      mul_label_dvd_parent hd' (hdT d q.1.property) (div_le_quotientLength n T d hd') q.2
    have hy : y ≤ T / d := (Nat.le_div_iff_mul_le hd').mpr (by
      rw [Nat.mul_comm]
      exact (Nat.le_of_dvd (label_pos n T _) hDiv).trans hLabel)
    have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT)
    have hlogM : 0 < Real.log ((T / d : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hM d q.1.property)
    have hlogy : Real.log (y : ℝ) ≤ Real.log ((T / d : ℕ) : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast label_pos (n / d) (T / d) q.2)
        (by exact_mod_cast (show 0 < T / d from lt_trans Nat.zero_lt_one (hM d q.1.property)))).2
        (by exact_mod_cast hy)
    obtain ⟨hLower, hUpper⟩ := hRange d q.1.property
    have hz := primeLogStatistic_le_log_smoothPart P T (T / d) (n / d + (q.2.val + 1))
      (by rw [← Nat.add_assoc]; exact Nat.zero_lt_succ _) (hP d q.1.property)
    have hB := logDeficit_bound hlogT hlogM
      (by simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hlogT).mp hLower)
      ((div_le_iff₀ hlogT).mp hUpper) ((le_div_iff₀ hlogT).mp hz) hlogy
    change max 0 (1 - Real.log (y : ℝ) / Real.log ((T / d : ℕ) : ℝ)) ≤
      1 + 4 * δ - 2 * primeLogStatistic P T (n / d + (q.2.val + 1))
    exact hB.trans_eq (by ring)

private theorem sum_quotient_incidences (T : ℕ) (D : Finset ℕ)
    (f : (d : ℕ) → Fin (T / d) → ℝ) :
    (∑ q : QuotientIncidence T D, f q.1 q.2) = ∑ d ∈ D, ∑ i : Fin (T / d), f d i := by
  rw [Fintype.sum_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach D (fun d : ℕ => ∑ i : Fin (T / d), f d i)

/-- The average deficit over the quotient intervals is bounded by the band width,
the first-moment error, and a Hölder expression in the parent moments.
The weights are the numbers of rows in the floor-length quotient intervals. -/
theorem weighted_meanLogDeficit_le {n T : ℕ} {D P : Finset ℕ}
    (hT : 1 < T) (hd : ∀ d ∈ D, 0 < d) (hdT : ∀ d ∈ D, d < T)
    (hM : ∀ d ∈ D, 1 < T / d) {δ η p : ℝ} (hδ : 0 ≤ δ) (hp : 2 < p)
    (hRange : ∀ d ∈ D, 1 / 2 ≤ quotientLogRatio T d ∧ quotientLogRatio T d ≤ 1 / 2 + 2 * δ)
    (hP : ∀ d ∈ D, ∀ s ∈ P, s.Prime ∧ s < T / d)
    (hFirst : ∀ d ∈ D, (1 / 2 - η) * ((T / d : ℕ) : ℝ) ≤
      ∑ i : Fin (T / d), primeLogStatistic P T (n / d + (i.val + 1)))
    (hMass : 0 < ∑ d ∈ D, ((T / d : ℕ) : ℝ)) :
    let H (r : Fin T) : ℝ := quotientHitCount n D r
    let Z (r : Fin T) := primeLogStatistic P T (n + (r.val + 1))
    (∑ d ∈ D, ((T / d : ℕ) : ℝ) * meanLogDeficit (n / d) (T / d)) /
      (∑ d ∈ D, ((T / d : ℕ) : ℝ)) ≤ 4 * δ + 2 * η +
      2 * ((∑ r : Fin T, (H r) ^ p) ^ (1 / p) *
        (∑ r : Fin T, (Z r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        ((exceptionalRows n T).card : ℝ) ^ (1 / 2 - 1 / p)) /
        (∑ d ∈ D, ((T / d : ℕ) : ℝ)) := by
  classical
  let mass : ℝ := ∑ d ∈ D, ((T / d : ℕ) : ℝ)
  let h (r : Fin T) : ℝ := quotientHitCount n D r
  let z (r : Fin T) := primeLogStatistic P T (n + (r.val + 1))
  let zq (d : ℕ) (i : Fin (T / d)) := primeLogStatistic P T (n / d + (i.val + 1))
  let F (d : ℕ) (i : Fin (T / d)) :=
    max 0 (1 - Real.log (label (n / d) (T / d) i : ℝ) / Real.log ((T / d : ℕ) : ℝ))
  let E := exceptionalRows n T
  let err := (∑ r : Fin T, (h r) ^ p) ^ (1 / p) *
    (∑ r : Fin T, (z r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (E.card : ℝ) ^ (1 / 2 - 1 / p)
  have hTotal : (∑ q : QuotientIncidence T D, (1 + 4 * δ : ℝ)) = (1 + 4 * δ) * mass := by
    rw [sum_quotient_incidences T D (fun _ _ => 1 + 4 * δ)]
    dsimp only [mass]
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hMean : (∑ d ∈ D, ((T / d : ℕ) : ℝ) * meanLogDeficit (n / d) (T / d)) =
      ∑ q : QuotientIncidence T D, F q.1 q.2 := by
    rw [sum_quotient_incidences]
    refine Finset.sum_congr rfl fun d hd' => ?_
    rw [meanLogDeficit, ite_eq_left (hM d hd')]
    exact mul_div_cancel₀ _ (by exact_mod_cast (show T / d ≠ 0 by have := hM d hd'; omega))
  have hLower : (1 / 2 - η) * mass ≤ ∑ q : QuotientIncidence T D, zq q.1 q.2 := by
    dsimp only [mass]
    rw [sum_quotient_incidences, Finset.mul_sum]
    exact Finset.sum_le_sum hFirst
  have hErr : (∑ q : QuotientIncidence T D, if quotientIncidenceRow n hd q ∈ E then zq q.1 q.2
      else 0) ≤ err :=
    (sum_primeLogStatistic_over_quotient_fibers_le n hd P E).trans
      (sum_exceptional_product_le Finset.univ E (Finset.subset_univ _) h z
        (fun _ _ => Nat.cast_nonneg _) (fun _ _ => primeLogStatistic_nonneg _ _ _) hp)
  have hRows := Finset.sum_le_sum (s := (Finset.univ : Finset (QuotientIncidence T D)))
    (fun q _ => quotientDeficit_le_statistic_bound (n := n) hT hd hdT hM hδ hRange hP q)
  change (∑ q : QuotientIncidence T D, F q.1 q.2) ≤ (∑ q : QuotientIncidence T D,
    (1 + 4 * δ - 2 * zq q.1 q.2 +
      2 * (if quotientIncidenceRow n hd q ∈ E then zq q.1 q.2 else 0))) at hRows
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hTotal] at hRows
  have hSum : (∑ q : QuotientIncidence T D, F q.1 q.2) ≤ (4 * δ + 2 * η) * mass + 2 * err :=
    by linarith only [hRows, hLower, hErr]
  change _ / mass ≤ 4 * δ + 2 * η + 2 * err / mass
  rw [hMean]
  exact (div_le_div_of_nonneg_right hSum hMass.le).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ _ hMass.ne'])

end

end Erdos461

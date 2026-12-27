module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Smooth components and exceptional positions for Erdős problem 461

The prime cutoff is strict. The finite counting results below support the exceptional positions
argument in `docs/461/gap-escape.md`, including the passage from small labels to high multiplicity.
-/

@[expose] public section

namespace Erdos461

/-- The product of the complete prime powers with prime base strictly less than `T`. -/
def smoothPart (T m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p < T), p ^ m.factorization p

/-- The smooth component at row `i`, where the interval starts at `n + 1`. -/
def label (n T : ℕ) (i : Fin T) : ℕ :=
  smoothPart T (n + (i.val + 1))

/-- The number of distinct smooth components in the interval. -/
def distinctCount (n T : ℕ) : ℕ :=
  (Finset.univ.image (label n T)).card

/-- The number of rows with the given smooth component. -/
def multiplicity (n T y : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin T)).filter (fun i => label n T i = y)).card

/-- The rows with smooth component larger than the interval length. -/
def exceptionalRows (n T : ℕ) : Finset (Fin T) :=
  Finset.univ.filter (fun i => T < label n T i)

theorem smoothPart_pos (T m : ℕ) : 0 < smoothPart T m := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

/-- The number of occurrences of a prime is retained exactly below the cutoff. -/
theorem smoothPart_factorization (T m p : ℕ) :
    (smoothPart T m).factorization p = if p < T then m.factorization p else 0 := by
  classical
  unfold smoothPart
  rw [Nat.factorization_prod_apply]
  · by_cases hp : p ∈ m.primeFactors.filter (fun q => q < T)
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
        simp [(Finset.mem_filter.mp hp).2]
      · intro q hq hqp
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
        simp [hqp]
      · exact fun h => False.elim (h hp)
    · rw [Finset.sum_eq_zero]
      · by_cases h : p < T
        · have hmem : p ∉ m.primeFactors := fun h' => hp (Finset.mem_filter.mpr ⟨h', h⟩)
          simp [h, Finsupp.notMem_support_iff.mp (show p ∉ m.factorization.support by
            rwa [Nat.support_factorization])]
        · simp [h]
      · intro q hq
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
        simp [hqp]
  · intro p hp
    exact pow_ne_zero _ (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne'

theorem smoothPart_dvd (T m : ℕ) : smoothPart T m ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.prod_factorization_pow_eq_self hm
    refine ⟨∏ p ∈ m.primeFactors.filter (fun p => ¬ p < T), p ^ m.factorization p, ?_⟩
    rw [smoothPart, Finset.prod_filter_mul_prod_filter_not, hprod]

/-- A positive, smooth divisor of a positive number divides its smooth component. -/
theorem dvd_smoothPart {T d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) (hdm : d ∣ m)
    (hT : ∀ p ∈ d.primeFactors, p < T) : d ∣ smoothPart T m := by
  apply (Nat.factorization_le_iff_dvd hd (smoothPart_pos T m).ne').mp
  intro p
  rw [smoothPart_factorization]
  by_cases hp : p < T
  · simpa [hp] using (Nat.factorization_le_iff_dvd hd hm).mpr hdm p
  · have hmem : p ∉ d.factorization.support := fun hh => hp (hT p hh)
    simp [hp, Finsupp.notMem_support_iff.mp hmem]

theorem label_pos (n T : ℕ) (i : Fin T) : 0 < label n T i :=
  smoothPart_pos T (n + (i.val + 1))

theorem label_dvd (n T : ℕ) (i : Fin T) : label n T i ∣ n + (i.val + 1) :=
  smoothPart_dvd T (n + (i.val + 1))

theorem dvd_label {n T d : ℕ} {i : Fin T} (hd : d ≠ 0)
    (hdi : d ∣ n + (i.val + 1)) (hT : ∀ p ∈ d.primeFactors, p < T) :
    d ∣ label n T i :=
  dvd_smoothPart hd (by omega) hdi hT

/-- Every common divisor of two labels divides the difference of the row indices. -/
theorem dvd_row_sub {n T d : ℕ} {i j : Fin T}
    (hi : d ∣ label n T i) (hj : d ∣ label n T j) : d ∣ j.val - i.val := by
  have h : n + (j.val + 1) - (n + (i.val + 1)) = j.val - i.val := by omega
  rw [← h]
  exact Nat.dvd_sub (hj.trans (label_dvd n T j)) (hi.trans (label_dvd n T i))

theorem label_injOn_exceptionalRows (n T : ℕ) :
    (exceptionalRows n T : Set (Fin T)).InjOn (label n T) := by
  intro i hi j hj heq
  have hTi : T < label n T i := (Finset.mem_filter.mp hi).2
  have hTj : T < label n T j := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have hdvd : label n T i ∣ j.val - i.val :=
      dvd_row_sub (i := i) (j := j) dvd_rfl (by rw [← heq])
    have hle := Nat.le_of_dvd (show 0 < j.val - i.val by omega) hdvd
    have := j.isLt
    omega
  · exact Fin.ext he
  · have hdvd : label n T j ∣ i.val - j.val :=
      dvd_row_sub (i := j) (j := i) dvd_rfl (by rw [heq])
    have hle := Nat.le_of_dvd (show 0 < i.val - j.val by omega) hdvd
    have := i.isLt
    omega

theorem card_exceptionalRows_le_distinctCount (n T : ℕ) :
    (exceptionalRows n T).card ≤ distinctCount n T := by
  exact Finset.card_le_card_of_injOn (label n T)
    (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (label_injOn_exceptionalRows n T)

/-- The exact count of multiples of `d` in the shifted interval. -/
theorem card_multiples_in_rows (n T d : ℕ) (hd : 0 < d) :
    ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ n + (i.val + 1))).card =
      (n + T) / d - n / d := by
  let s := (Finset.univ : Finset (Fin T)).filter (fun i => d ∣ n + (i.val + 1))
  let t := Finset.Ioc (n / d) ((n + T) / d)
  change s.card = _
  have hcards : s.card = t.card := by
    refine Finset.card_bij (fun i _ => (n + (i.val + 1)) / d) ?_ ?_ ?_
    · intro i hi
      have hhit := (Finset.mem_filter.mp hi).2
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right ?_⟩
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.div_mul_cancel hhit]
        omega
      · have := i.isLt
        omega
    · intro i hi j hj heq
      have hprod := congrArg (· * d) heq
      rw [Nat.div_mul_cancel (Finset.mem_filter.mp hi).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hj).2] at hprod
      exact Fin.ext (by omega)
    · intro q hq
      have hlow := (Nat.div_lt_iff_lt_mul hd).mp (Finset.mem_Ioc.mp hq).1
      have hupp := (Nat.le_div_iff_mul_le hd).mp (Finset.mem_Ioc.mp hq).2
      let i : Fin T := ⟨q * d - (n + 1), by omega⟩
      have heq : n + (i.val + 1) = q * d := by
        dsimp [i]
        omega
      have hit : d ∣ n + (i.val + 1) := ⟨q, by rw [heq, Nat.mul_comm]⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hit⟩, ?_⟩
      rw [heq, Nat.mul_div_cancel _ hd]
  simpa [t] using hcards

/-- The hit count of a positive smooth divisor is the same on the labels and on the
original interval. -/
theorem card_divisible_labels_eq (n T d : ℕ) (hd : 0 < d)
    (hT : ∀ p ∈ d.primeFactors, p < T) :
    ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ label n T i)).card =
      (n + T) / d - n / d := by
  have heq : (Finset.univ.filter (fun i : Fin T => d ∣ label n T i)) =
      (Finset.univ.filter (fun i : Fin T => d ∣ n + (i.val + 1))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.trans (label_dvd n T i), fun h => dvd_label hd.ne' h hT⟩
  rw [heq, card_multiples_in_rows n T d hd]

/-- Counting multiples bounds the number of rows whose label is divisible by `d`. -/
theorem card_divisible_labels_le (n T d : ℕ) (hd : 0 < d) :
    ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ label n T i)).card ≤ T / d + 1 := by
  calc
    _ ≤ ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ n + (i.val + 1))).card :=
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans (label_dvd n T i)⟩
    _ = (n + T) / d - n / d := card_multiples_in_rows n T d hd
    _ ≤ T / d + 1 := by
      apply Nat.sub_le_iff_le_add.mpr
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.add_div_le_div_add_div_add_one n T d

/-- When the divisor is at most the interval length, the hit count times the
divisor is at most twice the interval length. -/
theorem mul_card_divisible_labels_le (n T d : ℕ) (hd : 0 < d) (hdT : d ≤ T) :
    d * ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ label n T i)).card ≤ 2 * T := by
  calc
    _ ≤ d * (T / d + 1) := Nat.mul_le_mul_left d (card_divisible_labels_le n T d hd)
    _ = T / d * d + d := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (T / d)]
    _ ≤ 2 * T := by have := Nat.div_mul_le_self T d; omega

/-- Small labels with bounded multiplicity cover at most the product of the two bounds. -/
theorem card_small_labels_and_few_occurrences_le (n T B M : ℕ) :
    ((Finset.univ : Finset (Fin T)).filter
      (fun i => label n T i ≤ B ∧ multiplicity n T (label n T i) ≤ M)).card ≤ B * M := by
  let rows : Finset (Fin T) := Finset.univ.filter
    (fun i => label n T i ≤ B ∧ multiplicity n T (label n T i) ≤ M)
  have hmaps : (rows : Set (Fin T)).MapsTo (label n T) (Finset.Icc 1 B) := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨label_pos n T i, (Finset.mem_filter.mp hi).2.1⟩
  change rows.card ≤ B * M
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ y ∈ Finset.Icc 1 B, M := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hm : multiplicity n T y ≤ M
      · refine (Finset.card_le_card ?_).trans hm
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      · have hzero : rows.filter (fun i => label n T i = y) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hrows, rfl⟩ := Finset.mem_filter.mp hi
          exact hm (Finset.mem_filter.mp hrows).2.2
        simp [hzero]
    _ = B * M := by simp

end Erdos461

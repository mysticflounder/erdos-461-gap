module

public import Mathlib
public import Erdos461.Basic

/-!
# Divisibility moments for Erdős problem 461

The finite arithmetic comparisons in `docs/461/gap-escape-profile.md` §4,
using a starting point and an invertible step in each prime modulus.
Unnormalized counts have error at most one per joint inclusion test.
-/

public section

open Finset

namespace Erdos461.CRTTransfer

/-- The count in the ordinary interval differs from its length divided by the
modulus by at most one. -/
theorem abs_card_multiples_error_le (n N d : ℕ) (hd : 0 < d) :
    |(((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ n + (i.val + 1))).card : ℝ)
       - (N : ℝ) / d| ≤ 1 := by
  rw [Erdos461.card_multiples_in_rows n N d hd]
  have hle : n / d ≤ (n + N) / d := Nat.div_le_div_right (Nat.le_add_right n N)
  rw [Nat.cast_sub hle]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : ((n / d : ℕ) : ℝ) * d + (n % d : ℕ) = n := by
    exact_mod_cast Nat.div_add_mod' n d
  have hb : ((((n + N) / d) : ℕ) : ℝ) * d + ((n + N) % d : ℕ) = (n : ℝ) + N := by
    exact_mod_cast Nat.div_add_mod' (n + N) d
  have hdiff :
      ((((n + N) / d : ℕ) : ℝ) - ((n / d : ℕ) : ℝ) - (N : ℝ) / d) =
        ((n % d : ℕ) - (((n + N) % d : ℕ) : ℝ)) / d := by
    apply (eq_div_iff hd'.ne').mpr
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hd'.ne']
    linarith
  rw [hdiff, abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul, abs_le]
  have hm₁ : ((n % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt n hd
  have hm₂ : (((n + N) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (n + N) hd
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % d),
    Nat.cast_nonneg (α := ℝ) ((n + N) % d)]

private theorem exists_shift_zmod {d : ℕ} (hd : 0 < d) {a b : ZMod d} (unit : IsUnit b) :
    ∃ s : ℕ, s < d ∧ ∀ k : ℕ, a + b * (k : ZMod d) = 0 ↔ d ∣ s + k := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨u, hu⟩ := unit
  let s := (((u⁻¹ : (ZMod d)ˣ) : ZMod d) * a).val
  refine ⟨s, ZMod.val_lt _, fun k => ?_⟩
  have hs : (s : ZMod d) = (↑(u⁻¹) : ZMod d) * a := by
    simp [s, ZMod.natCast_val]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  rw [← hu, show a + ↑u * (k : ZMod d) =
      ↑u * ((s : ZMod d) + (k : ZMod d)) by rw [hs, mul_add, ← mul_assoc]; simp]
  constructor
  · intro h
    have hh := congrArg (fun x : ZMod d => (↑(u⁻¹) : ZMod d) * x) h
    simpa [← mul_assoc] using hh
  · intro h
    rw [h, mul_zero]

/-- Invertibility of the step puts the hits for a modulus in one residue class.
Selecting the shift in the ordinary interval via its nonnegative
representative lets the exact interval count apply. -/
theorem exists_shift_dvd_progression {a b d : ℕ} (hd : 0 < d) (hc : b.Coprime d) :
    ∃ s : ℕ, s < d ∧ ∀ k : ℕ, (d ∣ a + b * k) ↔ d ∣ s + k := by
  obtain ⟨s, hs, he⟩ := exists_shift_zmod (a := (a : ZMod d)) hd
    ((ZMod.isUnit_iff_coprime b d).mpr hc)
  exact ⟨s, hs, fun k => by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
    exact he k⟩

theorem abs_card_progression_error_le (a b N d : ℕ) (hd : 0 < d) (hc : b.Coprime d) :
    |(((Finset.univ : Finset (Fin N)).filter
       (fun i => d ∣ a + b * (i.val + 1))).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  obtain ⟨s, _, hs⟩ := exists_shift_dvd_progression hd hc
  have heq : ((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ a + b * (i.val + 1))) =
      ((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ s + (i.val + 1))) :=
    Finset.filter_congr fun i _ => hs (i.val + 1)
  rw [heq]
  exact abs_card_multiples_error_le s N d hd

/-- The interval count also works with a signed starting point or step.
The progression here starts at its zeroth term. -/
theorem abs_card_int_progression_error_le (a b : ℤ) (N d : ℕ)
    (hd : 0 < d) (hc : b.natAbs.Coprime d) :
    |(((Finset.univ : Finset (Fin N)).filter
       (fun i => (d : ℤ) ∣ a + b * (i.val : ℤ))).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have hu : IsUnit (b : ZMod d) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact hc
  obtain ⟨s, _, hs⟩ := exists_shift_zmod (a := ((a - b : ℤ) : ZMod d)) hd hu
  have he (i : Fin N) : (d : ℤ) ∣ a + b * (i.val : ℤ) ↔ d ∣ s + (i.val + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hs (i.val + 1)]
    push_cast
    ring_nf
  have heq : ((Finset.univ : Finset (Fin N)).filter (fun i => (d : ℤ) ∣ a + b * (i.val : ℤ))) =
      ((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ s + (i.val + 1))) :=
    Finset.filter_congr fun i _ => he i
  rw [heq]
  exact abs_card_multiples_error_le s N d hd

/-- Distinct prime hits combine into a single divisibility test for their
product. -/
theorem prime_prod_dvd_iff {s : Finset ℕ} {m : ℕ} (prime : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p) ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  refine ⟨fun h p hp => (Finset.dvd_prod_of_mem id hp).trans h, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p rest hpnot ih =>
    intro all
    rw [Finset.prod_insert hpnot]
    have hpPrime := prime p (Finset.mem_insert_self p rest)
    have restPrime q (hq : q ∈ rest) := prime q (Finset.mem_insert_of_mem hq)
    have hcr : p.Coprime (∏ q ∈ rest, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpPrime (restPrime q hq)).mpr (fun h => hpnot (h ▸ hq))
    exact hcr.mul_dvd_of_dvd_of_dvd (all p (Finset.mem_insert_self p rest))
      (ih restPrime (fun q hq => all q (Finset.mem_insert_of_mem hq)))

/-- Inclusion moment of the joint prime divisibility indicators. -/
noncomputable def inclusionMoment (a b N : ℕ) (s : Finset ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).filter
    (fun i => ∀ p ∈ s, p ∣ a + b * (i.val + 1))).card : ℝ) / N

/-- The matching inclusion moment for independent Bernoulli marks. -/
noncomputable def independentMoment (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, 1 / (p : ℝ)

private theorem abs_normalized_count_error_le (C N d : ℕ) (hN : 0 < N)
    (herr : |(C : ℝ) - (N : ℝ) / d| ≤ 1) :
    |(C : ℝ) / N - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ = |((C : ℝ) - (N : ℝ) / d) / N| := by
      rw [sub_div, div_right_comm (N : ℝ), div_self hN'.ne']
    _ = |(C : ℝ) - (N : ℝ) / d| / N := by rw [abs_div, abs_of_pos hN']
    _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right herr hN'.le

theorem abs_inclusionMoment_sub_le (a b N : ℕ) (s : Finset ℕ) (hN : 0 < N)
    (prime : ∀ p ∈ s, Nat.Prime p) (coprime : ∀ p ∈ s, b.Coprime p) :
    |inclusionMoment a b N s - independentMoment s| ≤ 1 / (N : ℝ) := by
  unfold inclusionMoment independentMoment
  let d := ∏ p ∈ s, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (prime p hp).pos
  have hc : b.Coprime d := Nat.Coprime.prod_right coprime
  let C := ((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ a + b * (i.val + 1))).card
  have heq : ((Finset.univ : Finset (Fin N)).filter
      (fun i => ∀ p ∈ s, p ∣ a + b * (i.val + 1))) =
      ((Finset.univ : Finset (Fin N)).filter (fun i => d ∣ a + b * (i.val + 1))) :=
    Finset.filter_congr fun _ _ => (prime_prod_dvd_iff prime).symm
  have hprod : (∏ p ∈ s, (p : ℝ)) = (d : ℝ) := (Nat.cast_prod id s).symm
  rw [heq, Finset.prod_div_distrib, Finset.prod_const_one, hprod]
  change |(C : ℝ) / N - 1 / (d : ℝ)| ≤ _
  exact abs_normalized_count_error_le C N d hN (abs_card_progression_error_le a b N d hd hc)

/-- Joint inclusion moments for a progression of integers, indexed from zero. -/
noncomputable def intInclusionMoment (a b : ℤ) (N : ℕ) (s : Finset ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).filter
    (fun i => ∀ p ∈ s, (p : ℤ) ∣ a + b * (i.val : ℤ))).card : ℝ) / N

theorem abs_intInclusionMoment_sub_le (a b : ℤ) (N : ℕ) (s : Finset ℕ) (hN : 0 < N)
    (prime : ∀ p ∈ s, Nat.Prime p) (coprime : ∀ p ∈ s, b.natAbs.Coprime p) :
    |intInclusionMoment a b N s - independentMoment s| ≤ 1 / (N : ℝ) := by
  unfold intInclusionMoment independentMoment
  let d := ∏ p ∈ s, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (prime p hp).pos
  have hc : b.natAbs.Coprime d := Nat.Coprime.prod_right coprime
  have dvdInt (q : ℕ) (z : ℤ) : (q : ℤ) ∣ z ↔ q ∣ z.natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (q : ℤ)) (b := z)).symm
  have heq : ((Finset.univ : Finset (Fin N)).filter
      (fun i => ∀ p ∈ s, (p : ℤ) ∣ a + b * (i.val : ℤ))) =
      ((Finset.univ : Finset (Fin N)).filter (fun i => (d : ℤ) ∣ a + b * (i.val : ℤ))) :=
    Finset.filter_congr fun i _ => by simp only [dvdInt, ← prime_prod_dvd_iff prime, d]
  have hprod : (∏ p ∈ s, (p : ℝ)) = (d : ℝ) := (Nat.cast_prod id s).symm
  rw [heq, Finset.prod_div_distrib, Finset.prod_const_one, hprod]
  exact abs_normalized_count_error_le _ N d hN (abs_card_int_progression_error_le a b N d hd hc)

/-- A finite weighted family of inclusion tests retains the rounding bound,
with the sum of absolute weights as its error constant. -/
theorem abs_sum_weighted_moments_sub_le (a b N : ℕ) (family : Finset (Finset ℕ))
    (weight : Finset ℕ → ℝ) (hN : 0 < N)
    (prime : ∀ s ∈ family, ∀ p ∈ s, Nat.Prime p)
    (coprime : ∀ s ∈ family, ∀ p ∈ s, b.Coprime p) :
    |(∑ s ∈ family, weight s * inclusionMoment a b N s) -
      (∑ s ∈ family, weight s * independentMoment s)| ≤
      (∑ s ∈ family, |weight s|) / (N : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ family, |weight s * inclusionMoment a b N s -
      weight s * independentMoment s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ family, |weight s| * |inclusionMoment a b N s - independentMoment s| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ ∑ s ∈ family, |weight s| * (1 / (N : ℝ)) := by
      exact Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (abs_inclusionMoment_sub_le a b N s hN
          (prime s hs) (coprime s hs)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; simp [div_eq_mul_inv]

/-- Expand the weight of an exact pattern in its inclusion moments. -/
theorem complement_prod_expansion {α : Type*} [DecidableEq α]
    (present absent : Finset α) (disjoint : Disjoint present absent) (w : α → ℝ) :
    (∏ p ∈ present, w p) * (∏ p ∈ absent, (1 - w p)) =
      ∑ t ∈ absent.powerset, (-1 : ℝ) ^ t.card * ∏ p ∈ present ∪ t, w p := by
  simp_rw [sub_eq_neg_add, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_union (disjoint.mono_right (Finset.mem_powerset.mp ht)), Finset.prod_neg]
  ring

private theorem prod_indicator {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∏ p ∈ s, if P p then (1 : ℝ) else 0) = if ∀ p ∈ s, P p then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun p hp => by simp [h p hp]
  · push Not at h
    obtain ⟨p, hp, hP⟩ := h
    exact Finset.prod_eq_zero hp (by simp [hP])

/-- Probability that all required primes divide the term of the progression
and none of the forbidden primes divide it. -/
noncomputable def exactPatternMass (a b N : ℕ) (present absent : Finset ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).filter (fun i =>
    (∀ p ∈ present, p ∣ a + b * (i.val + 1)) ∧
    (∀ p ∈ absent, ¬ p ∣ a + b * (i.val + 1)))).card : ℝ) / N

theorem exactPatternMass_eq_sum_moments (a b N : ℕ) (present absent : Finset ℕ)
    (disjoint : Disjoint present absent) :
    exactPatternMass a b N present absent =
      ∑ t ∈ absent.powerset, (-1 : ℝ) ^ t.card * inclusionMoment a b N (present ∪ t) := by
  let indicator (i : Fin N) (p : ℕ) : ℝ := if p ∣ a + b * (i.val + 1) then 1 else 0
  have incl (s : Finset ℕ) :
      inclusionMoment a b N s = (∑ i : Fin N, ∏ p ∈ s, indicator i p) / N := by
    simp only [inclusionMoment, indicator, prod_indicator, Finset.sum_boole]
  have row (i : Fin N) :
      ((∏ p ∈ present, indicator i p) * ∏ p ∈ absent, (1 - indicator i p)) =
      if (∀ p ∈ present, p ∣ a + b * (i.val + 1)) ∧
         (∀ p ∈ absent, ¬ p ∣ a + b * (i.val + 1)) then 1 else 0 := by
    have hnot (p : ℕ) :
        1 - indicator i p = if ¬p ∣ a + b * (i.val + 1) then 1 else 0 := by
      by_cases h : p ∣ a + b * (i.val + 1) <;> simp [indicator, h]
    simp_rw [hnot]
    dsimp [indicator]
    rw [prod_indicator, prod_indicator]
    split_ifs <;> simp_all
  calc
    _ = (∑ i : Fin N, ((∏ p ∈ present, indicator i p) *
        ∏ p ∈ absent, (1 - indicator i p))) / N := by
      simp only [exactPatternMass, row, Finset.sum_boole]
    _ = (∑ i : Fin N, ∑ t ∈ absent.powerset,
        (-1 : ℝ) ^ t.card * ∏ p ∈ present ∪ t, indicator i p) / N := by
      simp_rw [complement_prod_expansion present absent disjoint]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [← Finset.mul_sum, mul_div_assoc, ← incl]

/-- The exact pattern comparison for a finite set of required and forbidden
marks, with an explicit inclusion–exclusion error. -/
theorem abs_exactPatternMass_sub_independent_le (a b N : ℕ) (present absent : Finset ℕ)
    (hN : 0 < N) (disjoint : Disjoint present absent)
    (prime : ∀ p ∈ present ∪ absent, Nat.Prime p)
    (coprime : ∀ p ∈ present ∪ absent, b.Coprime p) :
    |exactPatternMass a b N present absent -
       ((∏ p ∈ present, 1 / (p : ℝ)) * ∏ p ∈ absent, (1 - 1 / (p : ℝ)))| ≤
      (2 : ℝ) ^ absent.card / (N : ℝ) := by
  rw [exactPatternMass_eq_sum_moments a b N present absent disjoint,
    complement_prod_expansion present absent disjoint, ← Finset.sum_sub_distrib]
  change |∑ t ∈ absent.powerset, ((-1 : ℝ) ^ t.card * inclusionMoment a b N (present ∪ t) -
    (-1 : ℝ) ^ t.card * independentMoment (present ∪ t))| ≤ _
  calc
    _ ≤ ∑ t ∈ absent.powerset,
        |(-1 : ℝ) ^ t.card * inclusionMoment a b N (present ∪ t) -
          (-1 : ℝ) ^ t.card * independentMoment (present ∪ t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ absent.powerset,
        |inclusionMoment a b N (present ∪ t) - independentMoment (present ∪ t)| := by
      simp_rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑ _ ∈ absent.powerset, 1 / (N : ℝ) := by
      refine Finset.sum_le_sum fun t ht => abs_inclusionMoment_sub_le a b N (present ∪ t) hN ?_ ?_
      · exact fun p hp => prime p (Finset.union_subset_union_right (Finset.mem_powerset.mp ht) hp)
      · exact fun p hp => coprime p (Finset.union_subset_union_right (Finset.mem_powerset.mp ht) hp)
    _ = _ := by simp [nsmul_eq_mul, Finset.card_powerset, div_eq_mul_inv]

/-- Comparing a shifted interval to the first `T` integers costs at most one
hit per candidate, including candidates that need not be squarefree. This is
the rounding step in `docs/461/gap-escape-sparse.md` §1. -/
theorem selected_divisor_counts (n T : ℕ) (candidates : Finset ℕ)
    (pos : ∀ d ∈ candidates, 0 < d)
    (smooth : ∀ d ∈ candidates, ∀ p ∈ d.primeFactors, p < T) :
    let base := ∑ i : Fin T, (candidates.filter (fun d => d ∣ i.val + 1)).card
    let shifted := ∑ i : Fin T, (candidates.filter (fun d => d ∣ label n T i)).card
    base ≤ shifted ∧ shifted ≤ base + candidates.card := by
  have counting (Y : Fin T → ℕ) :
      (∑ i : Fin T, (candidates.filter (fun d => d ∣ Y i)).card) =
        ∑ d ∈ candidates, ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ Y i)).card := by
    calc
      _ = ∑ i : Fin T, ∑ d ∈ candidates, if d ∣ Y i then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.natCast_card_filter _ _
      _ = ∑ d ∈ candidates, ∑ i : Fin T, if d ∣ Y i then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_boole _ _
  change (∑ i : Fin T, (candidates.filter (fun d => d ∣ i.val + 1)).card) ≤
      (∑ i : Fin T, (candidates.filter (fun d => d ∣ label n T i)).card) ∧
    (∑ i : Fin T, (candidates.filter (fun d => d ∣ label n T i)).card) ≤
      (∑ i : Fin T, (candidates.filter (fun d => d ∣ i.val + 1)).card) + candidates.card
  rw [counting (fun i => i.val + 1), counting (label n T)]
  have count (d : ℕ) (hd : d ∈ candidates) :
      ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ label n T i)).card =
      (n + T) / d - n / d := by
    have heq (i : Fin T) : d ∣ label n T i ↔ d ∣ n + (i.val + 1) :=
      ⟨fun h => h.trans (label_dvd n T i),
        fun h => dvd_label (pos d hd).ne' h (smooth d hd)⟩
    simp_rw [heq, card_multiples_in_rows n T d (pos d hd)]
  have baseCount (d : ℕ) (hd : d ∈ candidates) :
      ((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ i.val + 1)).card = T / d := by
    simpa using card_multiples_in_rows 0 T d (pos d hd)
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    rw [count d hd, baseCount d hd]
    have hc := Nat.div_add_div_le_add_div (x := n) (y := T) (z := d)
    omega
  · calc
      _ ≤ ∑ d ∈ candidates,
          (((Finset.univ : Finset (Fin T)).filter (fun i => d ∣ i.val + 1)).card + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [count d hd, baseCount d hd]
        apply Nat.sub_le_iff_le_add.mpr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          Nat.add_div_le_div_add_div_add_one n T d
      _ = _ := by simp [Finset.sum_add_distrib]

/-- The pointwise remainder in the truncated inclusion–exclusion calculation.
If `hits` lists the forbidden marks that are present, truncating at orders
strictly below `cap` costs at most the number of `cap`-element subsets of
`hits`. -/
theorem abs_truncated_absence_error_le {α : Type*} (hits : Finset α) (cap : ℕ)
    (hc : 0 < cap) :
    |(if hits.card = 0 then (1 : ℤ) else 0) -
      ∑ t ∈ hits.powerset.filter (fun t => t.card < cap), (-1 : ℤ) ^ t.card| ≤
      (hits.card.choose cap : ℤ) := by
  have hfiber :
      (∑ t ∈ hits.powerset.filter (fun t => t.card < cap), (-1 : ℤ) ^ t.card) =
        ∑ k ∈ Finset.range cap, (-1 : ℤ) ^ k * hits.card.choose k := by
    calc
      _ = ∑ k ∈ Finset.range cap,
          ∑ _ ∈ hits.powerset.filter (fun t => t.card = k), (-1 : ℤ) ^ k := by
        simp only [Finset.sum_fiberwise_eq_sum_filter', Finset.mem_range]
      _ = _ := by simp [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, mul_comm]
  rw [hfiber]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  generalize hits.card = n
  cases n with
  | zero =>
    have hsum : (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (0 : ℕ).choose j) = 1 := by
      calc
        _ = ∑ j ∈ Finset.range (k + 1), if j = 0 then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          cases j <;> simp
        _ = _ := by simp
    simp [hsum]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, zero_sub, abs_neg]
    rw [Int.alternating_sum_range_choose_eq_choose, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.choose_succ_succ]
    push_cast
    linarith [Int.natCast_nonneg (n.choose k.succ)]

/-- The pointwise truncated test for a pattern with both required and forbidden
marks. Only rows containing all required marks can contribute a remainder. -/
theorem abs_truncated_pattern_error_le {α : Type*} [DecidableEq α]
    (present absent hits : Finset α) (cap : ℕ) (hc : 0 < cap) :
    |(if present ⊆ hits ∧ (absent ∩ hits).card = 0 then (1 : ℝ) else 0) -
      ∑ t ∈ absent.powerset.filter (fun t => t.card < cap),
        (-1 : ℝ) ^ t.card * (if present ∪ t ⊆ hits then 1 else 0)| ≤
      if present ⊆ hits then ((absent ∩ hits).card.choose cap : ℝ) else 0 := by
  by_cases h : present ⊆ hits
  · simp only [Finset.union_subset_iff, h, true_and, ite_true, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    have he :
        (absent.powerset.filter (fun t => t.card < cap)).filter (fun t => t ⊆ hits) =
          (absent ∩ hits).powerset.filter (fun t => t.card < cap) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      tauto
    rw [he]
    exact_mod_cast abs_truncated_absence_error_le (absent ∩ hits) cap hc
  · simp [Finset.union_subset_iff, h]

/-- The rowwise truncation remainder sums with nonnegative weights. The bound
involves only joint hits of the required marks and `cap` forbidden marks. -/
theorem abs_weighted_truncated_pattern_error_le {α ι : Type*} [DecidableEq α]
    (present absent : Finset α) (records : Finset ι) (hits : ι → Finset α)
    (weight : ι → ℝ) (hw : ∀ i ∈ records, 0 ≤ weight i)
    (cap : ℕ) (hc : 0 < cap) :
    |(∑ i ∈ records, weight i *
        (if present ⊆ hits i ∧ (absent ∩ hits i).card = 0 then 1 else 0)) -
      ∑ t ∈ absent.powerset.filter (fun t => t.card < cap), (-1 : ℝ) ^ t.card *
        (∑ i ∈ records, weight i * (if present ∪ t ⊆ hits i then 1 else 0))| ≤
      ∑ i ∈ records, weight i *
        (if present ⊆ hits i then ((absent ∩ hits i).card.choose cap : ℝ) else 0) := by
  let terms := absent.powerset.filter (fun t => t.card < cap)
  let exactTerm (i : ι) : ℝ :=
    if present ⊆ hits i ∧ (absent ∩ hits i).card = 0 then 1 else 0
  let incl (i : ι) (t : Finset α) : ℝ := if present ∪ t ⊆ hits i then 1 else 0
  let trunc (i : ι) := ∑ t ∈ terms, (-1 : ℝ) ^ t.card * incl i t
  let error (i : ι) : ℝ :=
    if present ⊆ hits i then ((absent ∩ hits i).card.choose cap : ℝ) else 0
  change |(∑ i ∈ records, weight i * exactTerm i) -
    ∑ t ∈ terms, (-1 : ℝ) ^ t.card * (∑ i ∈ records, weight i * incl i t)| ≤ _
  have heq :
      (∑ t ∈ terms, (-1 : ℝ) ^ t.card * (∑ i ∈ records, weight i * incl i t)) =
      ∑ i ∈ records, weight i * trunc i := by
    simp only [trunc, Finset.mul_sum, Finset.sum_comm (s := terms) (t := records)]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  rw [heq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ records, |weight i * exactTerm i - weight i * trunc i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ records, weight i * |exactTerm i - trunc i| := by
      simp_rw [← mul_sub, abs_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ records, weight i * error i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (abs_truncated_pattern_error_le present absent (hits i) cap hc) (hw i hi)

end Erdos461.CRTTransfer

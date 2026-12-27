module

public import Erdos461.Incidences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# The selected divisor family for Erdős problem 461

This encodes the divisor selection rules in §1 of
`docs/461/gap-escape-transfer.md`. Membership in the set of good primes is
supplied as a relation on the upper part and the distinguished prime. The
construction here does not estimate or construct that set. The row class used
for exceptional positions is also supplied separately.
-/

open Finset
open scoped BigOperators

namespace Erdos461

structure TransferParams where
  lambda : ℝ
  a : ℝ
  tau : ℝ
  /-- Provided for the fixed interval and indexed by the upper part and distinguished prime. -/
  good : ℕ → ℕ → Prop

namespace TransferParams

@[expose] noncomputable def logLength (T : ℕ) : ℝ := Real.log T
@[expose] noncomputable def logLogLength (T : ℕ) : ℝ := Real.log (logLength T)
@[expose] noncomputable def windowScale (T : ℕ) : ℝ := logLogLength T ^ 2

@[expose] noncomputable def markSize (T b : ℕ) : ℝ := Real.log b / windowScale T

noncomputable def firstReserved (P : TransferParams) (T : ℕ) : ℕ :=
  ⌈(1 - P.tau / 2) * logLogLength T⌉₊

noncomputable def afterReserved (P : TransferParams) (T : ℕ) : ℕ :=
  ⌈(1 - P.tau / 4) * logLogLength T⌉₊

noncomputable def batchSize (P : TransferParams) (T : ℕ) : ℕ :=
  ⌊logLength T ^ (P.tau / 10)⌋₊

@[expose] def IsMark (T l : ℕ) : Prop :=
  l.Prime ∧ l < T ∧ 1 ≤ markSize T l

@[expose] def InShell (T r l : ℕ) : Prop :=
  Real.exp r ≤ markSize T l ∧ markSize T l < Real.exp (r + (1 : ℝ))

@[expose] def InDyadicBlock (v l : ℕ) : Prop :=
  2 ^ v < l ∧ l ≤ 2 * 2 ^ v

@[expose] def InDistinguishedP (P : TransferParams) (T p : ℕ) : Prop :=
  (T : ℝ) ^ ((1 / 3) * Real.exp (-P.lambda)) < p ∧
    (p : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ)

/-- This includes only complete dyadic blocks in the distinguished range. -/
@[expose] def InDistinguishedQ (P : TransferParams) (T q : ℕ) : Prop :=
  ∃ v : ℕ, (T : ℝ) ^ (P.a * Real.exp (-P.lambda)) ≤ ((2 : ℕ) ^ v : ℕ) ∧
    ((2 * (2 : ℕ) ^ v : ℕ) : ℝ) ≤ (T : ℝ) ^ P.a ∧ InDyadicBlock v q

/-- The primes of a shell and dyadic intersection, in increasing order. -/
noncomputable def primesOfIntersection (T r v : ℕ) : List ℕ := by
  classical
  exact ((range T).filter fun l => IsMark T l ∧ InShell T r l ∧ InDyadicBlock v l).sort

/-- A full batch is a consecutive block of length `batchSize` in the sorted list.
The endpoint check excludes the last incomplete batch. -/
def InFullBatch (P : TransferParams) (T r v l : ℕ) : Prop :=
  ∃ m : ℕ, (m + 1) * P.batchSize T ≤ (primesOfIntersection T r v).length ∧
    l ∈ ((primesOfIntersection T r v).drop (m * P.batchSize T)).take (P.batchSize T)

theorem batch_length_eq (P : TransferParams) (T r v m : ℕ)
    (full : (m + 1) * P.batchSize T ≤ (primesOfIntersection T r v).length) :
    (((primesOfIntersection T r v).drop (m * P.batchSize T)).take
      (P.batchSize T)).length = P.batchSize T := by
  rw [List.length_take, List.length_drop, min_eq_left]
  rw [Nat.add_mul, Nat.one_mul] at full
  omega

theorem inIntersection_of_inFullBatch {P : TransferParams} {T r v l : ℕ}
    (h : P.InFullBatch T r v l) : IsMark T l ∧ InShell T r l ∧ InDyadicBlock v l := by
  classical
  obtain ⟨_, _, hl⟩ := h
  have hm := List.mem_of_mem_drop (List.mem_of_mem_take hl)
  unfold primesOfIntersection at hm
  rw [Finset.mem_sort, Finset.mem_filter] at hm
  exact hm.2

theorem firstReserved_le_afterReserved (P : TransferParams) (T : ℕ)
    (hτ : 0 ≤ P.tau) (hW : 0 ≤ logLogLength T) :
    P.firstReserved T ≤ P.afterReserved T := by
  unfold firstReserved afterReserved
  apply Nat.ceil_le_ceil
  exact mul_le_mul_of_nonneg_right (by linarith) hW

@[expose] def undistinguished (h p q : ℕ) : Finset ℕ :=
  (h.primeFactors.erase p).erase q

@[expose] noncomputable def lowMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l => markSize T l < Real.exp (P.firstReserved T)

@[expose] noncomputable def highMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l => Real.exp (P.afterReserved T) ≤ markSize T l

@[expose] noncomputable def reservedMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l =>
    Real.exp (P.firstReserved T) ≤ markSize T l ∧ markSize T l < Real.exp (P.afterReserved T)

@[expose] noncomputable def highPart (P : TransferParams) (T h p q : ℕ) : ℕ :=
  ∏ l ∈ P.highMarks T h p q, l

/-- The enlarged incidence family in the underfill argument. -/
structure BaseSelected (P : TransferParams) (T h p q : ℕ) : Prop where
  squarefree : Squarefree h
  marks : ∀ l ∈ h.primeFactors, IsMark T l
  p_factor : p ∈ h.primeFactors
  q_factor : q ∈ h.primeFactors
  distinct : p ≠ q
  p_range : P.InDistinguishedP T p
  q_range : P.InDistinguishedQ T q

open scoped Classical in
/-- The incidence family used by the transfer estimate. Each reserved
intersection contributes at most one red mark, and every such mark lies
in a full batch of that intersection. -/
structure Selected (P : TransferParams) (T h p q : ℕ)
    : Prop extends P.BaseSelected T h p q where
  low_cap : ∀ r < P.firstReserved T,
    ((P.lowMarks T h p q).filter (InShell T r)).card ≤ ⌈windowScale T⌉₊
  reserved_count_lower : P.tau * logLogLength T / 10 ≤ (P.reservedMarks T h p q).card
  reserved_count_upper : ((P.reservedMarks T h p q).card : ℝ) ≤ logLogLength T
  reserved_batch : ∀ l ∈ P.reservedMarks T h p q,
    ∃ r v, P.firstReserved T ≤ r ∧ r < P.afterReserved T ∧
      InShell T r l ∧ InDyadicBlock v l ∧ P.InFullBatch T r v l
  reserved_unique : ∀ r v, ((P.reservedMarks T h p q).filter
    (fun l => InShell T r l ∧ InDyadicBlock v l)).card ≤ 1
  p_good : P.good (P.highPart T h p q) p

/-- The distinguished primes and paper's three parts multiply to the original
squarefree divisor. This uses only the prime factors and the ordered cutoffs. -/
theorem factor_into_parts {P : TransferParams} {T h p q : ℕ}
    (H : P.BaseSelected T h p q) (hcuts : P.firstReserved T ≤ P.afterReserved T) :
    h = p * q * P.highPart T h p q *
      (∏ l ∈ P.lowMarks T h p q, l) * ∏ l ∈ P.reservedMarks T h p q, l := by
  classical
  have hc : Real.exp (P.firstReserved T : ℝ) ≤ Real.exp (P.afterReserved T : ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hcuts)
  let s := undistinguished h p q
  have hq : q ∈ h.primeFactors.erase p := mem_erase.mpr ⟨H.distinct.symm, H.q_factor⟩
  have hmain : h = p * q * ∏ l ∈ s, l := by
    calc
      h = ∏ l ∈ h.primeFactors, l := (Nat.prod_primeFactors_of_squarefree H.squarefree).symm
      _ = p * (∏ l ∈ h.primeFactors.erase p, l) :=
        (mul_prod_erase _ _ H.p_factor).symm
      _ = p * q * ∏ l ∈ s, l := by
        rw [← mul_prod_erase _ _ hq, ← mul_assoc]
        rfl
  have hpart : (∏ l ∈ s, l) = (∏ l ∈ P.highMarks T h p q, l) *
      ∏ l ∈ s.filter (fun l => markSize T l < Real.exp (P.afterReserved T)), l := by
    simpa only [highMarks, not_le] using
      (prod_filter_mul_prod_filter_not s (fun l => Real.exp (P.afterReserved T) ≤ markSize T l)
        (fun l => l)).symm
  have hrest : (∏ l ∈ s.filter (fun l => markSize T l < Real.exp (P.afterReserved T)), l) =
      (∏ l ∈ P.lowMarks T h p q, l) * ∏ l ∈ P.reservedMarks T h p q, l := by
    let upper : Finset ℕ := s.filter (fun l => markSize T l < Real.exp (P.afterReserved T))
    have hlow : upper.filter (fun l => markSize T l < Real.exp (P.firstReserved T)) =
        P.lowMarks T h p q := by
      ext l
      simp only [upper, lowMarks, s, mem_filter]
      exact ⟨fun ⟨⟨hl, _⟩, ha⟩ => ⟨hl, ha⟩, fun ⟨hl, ha⟩ => ⟨⟨hl, ha.trans_le hc⟩, ha⟩⟩
    have hmid : upper.filter (fun l => ¬markSize T l < Real.exp (P.firstReserved T)) =
        P.reservedMarks T h p q := by
      ext l
      simp only [upper, reservedMarks, s, mem_filter, not_lt]
      exact ⟨fun ⟨⟨hl, hu⟩, hd⟩ => ⟨hl, hd, hu⟩, fun ⟨hl, hd, hu⟩ => ⟨⟨hl, hu⟩, hd⟩⟩
    exact (prod_filter_mul_prod_filter_not upper
      (fun l => markSize T l < Real.exp (P.firstReserved T)) (fun l => l)).symm.trans
      (by rw [hlow, hmid])
  nth_rw 1 [hmain]
  rw [hpart, hrest, highPart]
  ac_rfl

end TransferParams

/-- Enumerate divisor incidences over the actual smooth label of each row. -/
private def transferCandidates (n T : ℕ) : Finset (DivisorIncidence T) :=
  univ.biUnion fun i =>
    (label n T i).divisors.biUnion fun h =>
      (range T).biUnion fun p =>
        (range T).image fun q => ⟨i, h, p, q⟩

private theorem mem_transferCandidates {n T : ℕ} {j : DivisorIncidence T} :
    j ∈ transferCandidates n T ↔ j.divisor ∣ label n T j.row ∧ j.p < T ∧ j.q < T := by
  rcases j with ⟨i, h, p, q⟩
  simp only [transferCandidates, mem_biUnion, mem_univ, true_and, mem_range, mem_image,
    Nat.mem_divisors, DivisorIncidence.mk.injEq]
  constructor
  · rintro ⟨i', h', ⟨hd, _⟩, p', hp, q', hq, rfl, rfl, rfl, rfl⟩
    exact ⟨hd, hp, hq⟩
  · rintro ⟨hd, hp, hq⟩
    exact ⟨i, h, ⟨hd, (label_pos n T i).ne'⟩, p, hp, q, hq, rfl, rfl, rfl, rfl⟩

private noncomputable def transferFamilyFiltered (n T : ℕ)
    (keep : DivisorIncidence T → Prop) (classOf : DivisorIncidence T → ExceptionalClass) :
    DivisorFamily n T := by
  classical
  refine ⟨(transferCandidates n T).filter keep, ?_, ?_, classOf⟩
  · intro j hj
    exact Nat.pos_of_dvd_of_pos (mem_transferCandidates.mp (mem_filter.mp hj).1).1
      (label_pos n T j.row)
  · intro j hj
    exact (mem_transferCandidates.mp (mem_filter.mp hj).1).1

/-- The selected family counted on each actual interval. -/
noncomputable def transferDivisorFamily (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) : DivisorFamily n T :=
  transferFamilyFiltered n T (fun j => P.Selected T j.divisor j.p j.q) classOf

/-- The family after dropping the shell caps, reserved batches and test for
whether the distinguished prime is good for the upper part. -/
noncomputable def enlargedTransferDivisorFamily (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) : DivisorFamily n T :=
  transferFamilyFiltered n T (fun j => P.BaseSelected T j.divisor j.p j.q) classOf

theorem mem_transferDivisorFamily {P : TransferParams} {n T : ℕ}
    {classOf : DivisorIncidence T → ExceptionalClass} {j : DivisorIncidence T} :
    j ∈ (transferDivisorFamily P n T classOf).pool ↔
      j.divisor ∣ label n T j.row ∧ P.Selected T j.divisor j.p j.q := by
  classical
  change _ ∈ (transferCandidates n T).filter _ ↔ _
  rw [mem_filter, mem_transferCandidates]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · rintro ⟨hd, h⟩
    exact ⟨⟨hd, (h.marks _ h.p_factor).2.1, (h.marks _ h.q_factor).2.1⟩, h⟩

theorem mem_enlargedTransferDivisorFamily {P : TransferParams} {n T : ℕ}
    {classOf : DivisorIncidence T → ExceptionalClass} {j : DivisorIncidence T} :
    j ∈ (enlargedTransferDivisorFamily P n T classOf).pool ↔
      j.divisor ∣ label n T j.row ∧ P.BaseSelected T j.divisor j.p j.q := by
  classical
  change _ ∈ (transferCandidates n T).filter _ ↔ _
  rw [mem_filter, mem_transferCandidates]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · rintro ⟨hd, h⟩
    exact ⟨⟨hd, (h.marks _ h.p_factor).2.1, (h.marks _ h.q_factor).2.1⟩, h⟩

theorem transferDivisorFamily_subset_enlarged (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) :
    (transferDivisorFamily P n T classOf).pool ⊆
      (enlargedTransferDivisorFamily P n T classOf).pool := by
  intro j hj
  obtain ⟨hd, hs⟩ := mem_transferDivisorFamily.mp hj
  exact mem_enlargedTransferDivisorFamily.mpr ⟨hd, hs.toBaseSelected⟩

theorem transfer_coord_eq (T : ℕ) (j : DivisorIncidence T) :
    DivisorFamily.coord (TransferParams.windowScale T) j =
      TransferParams.markSize T j.divisor -
        TransferParams.logLength T / TransferParams.windowScale T := by
  simp only [DivisorFamily.coord, TransferParams.markSize, TransferParams.logLength, sub_div]


/-- Quantitative rounding bound (2) in the transfer argument. The retained
factor (d) here includes the first distinguished prime and both unchanged
parts. Every remaining factor and the second distinguished prime move by at
most a factor of two when replaced by their block's left endpoint. -/
theorem transfer_rounding_window {ι : Type*} (J : Finset ι) (a b : ι → ℝ)
    {A d q Q : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hQ : 0 < Q) (hq₁ : Q ≤ q) (hq₂ : q ≤ 2 * Q)
    (ha : ∀ j ∈ J, 0 < a j) (hab₁ : ∀ j ∈ J, a j ≤ b j)
    (hab₂ : ∀ j ∈ J, b j ≤ 2 * a j) :
    let rounding := (Real.log (d * q * ∏ j ∈ J, b j) -
      Real.log (d * Q * ∏ j ∈ J, a j)) / A
    0 ≤ rounding ∧ rounding ≤ ((J.card : ℝ) + 1) * Real.log 2 / A := by
  have bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
      0 ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ Real.log 2 := by
    refine ⟨sub_nonneg.mpr (Real.log_le_log hx hxy), ?_⟩
    have hh := Real.log_le_log (hx.trans_le hxy) hy
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne'] at hh
    linarith
  have hb j (hj : j ∈ J) := (ha j hj).trans_le (hab₁ j hj)
  have hPa : (∏ j ∈ J, a j) ≠ 0 := (Finset.prod_pos ha).ne'
  have hPb : (∏ j ∈ J, b j) ≠ 0 := (Finset.prod_pos hb).ne'
  have hq : 0 < q := hQ.trans_le hq₁
  have hformula :
      Real.log (d * q * ∏ j ∈ J, b j) - Real.log (d * Q * ∏ j ∈ J, a j) =
        (Real.log q - Real.log Q) + ∑ j ∈ J, (Real.log (b j) - Real.log (a j)) := by
    rw [Real.log_mul (mul_ne_zero hd.ne' hq.ne') hPb,
      Real.log_mul (mul_ne_zero hd.ne' hQ.ne') hPa,
      Real.log_mul hd.ne' hq.ne', Real.log_mul hd.ne' hQ.ne',
      Real.log_prod (fun j hj => (hb j hj).ne'), Real.log_prod (fun j hj => (ha j hj).ne'),
      sum_sub_distrib]
    ring
  dsimp only
  rw [hformula]
  have hsum₁ : 0 ≤ ∑ j ∈ J, (Real.log (b j) - Real.log (a j)) :=
    sum_nonneg fun j hj => (bounds (ha j hj) (hab₁ j hj) (hab₂ j hj)).1
  have hsum₂ : (∑ j ∈ J, (Real.log (b j) - Real.log (a j))) ≤ (J.card : ℝ) * Real.log 2 :=
    (sum_le_sum fun j hj => (bounds (ha j hj) (hab₁ j hj) (hab₂ j hj)).2).trans
      (by rw [sum_const, nsmul_eq_mul])
  refine ⟨div_nonneg (add_nonneg (bounds hQ hq₁ hq₂).1 hsum₁) hA.le, ?_⟩
  exact div_le_div_of_nonneg_right (by nlinarith [(bounds hQ hq₁ hq₂).2]) hA.le

end Erdos461

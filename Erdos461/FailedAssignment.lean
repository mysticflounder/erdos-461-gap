module

public import Erdos461.TransferFamily
public import Erdos461.Crowding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assignment to the largest failed crowding test

The test, its shell chain, and the row's available primes are the ones in
Appendix F of the Erdős 461 manuscript. The finite assignment permits all
lower red subsets of a fixed cardinality when the upper choices are fixed.
-/

open Finset
open scoped BigOperators

namespace Erdos461

@[expose] public section

/-- The parameters and finite mesh for the crowding tests. -/
structure CrowdingTest where
  eta : ℝ
  delta : ℝ
  m : ℕ
  start : ℕ
  mesh : Finset ℕ

namespace CrowdingTest

open TransferParams

/-- Actual marks on a fixed interval row, regardless of the chosen divisor. -/
noncomputable def actualMarks (n T : ℕ) (i : Fin T) : Finset ℕ := by
  classical
  exact (label n T i).primeFactors.filter (IsMark T)

noncomputable def above (T j : ℕ) (red : Finset ℕ) : Finset ℕ := by
  classical
  exact red.filter fun l => Real.exp (j : ℝ) ≤ markSize T l

noncomputable def below (T j : ℕ) (red : Finset ℕ) : Finset ℕ := by
  classical
  exact red.filter fun l => markSize T l < Real.exp (j : ℝ)

def weaklyDense (C : CrowdingTest) (n T : ℕ) (i : Fin T) (j : ℕ) : Prop :=
  (1 + C.delta / 2) * (j : ℝ) ≤ (below T j (actualMarks n T i)).card

def stronglyDense (C : CrowdingTest) (n T : ℕ) (i : Fin T) (j : ℕ) : Prop :=
  (1 + C.delta) * (j : ℝ) ≤ (below T j (actualMarks n T i)).card

/-- Zero-based bin index for a prime in shell r. Since r is natural, the
denominator of the width is exactly 2^(100*r). The final bin is implicitly
truncated by the shell condition in `active`. -/
noncomputable def shellBin (T r l : ℕ) : ℕ :=
  ⌊(markSize T l - Real.exp (r : ℝ)) * (2 : ℝ) ^ (100 * r)⌋₊

noncomputable def binMarks (n T : ℕ) (i : Fin T) (r l : ℕ) : Finset ℕ := by
  classical
  exact (actualMarks n T i).filter fun q => InShell T r q ∧ shellBin T r q = shellBin T r l

def active (n T : ℕ) (i : Fin T) (r l : ℕ) : Prop :=
  Real.exp (100 * (r : ℝ)) ≤ (binMarks n T i r l).card

def inTestRange (C : CrowdingTest) (j r : ℕ) : Prop :=
  (1 + C.eta) * (j : ℝ) ≤ r ∧ (r : ℝ) + 1 ≤ (1 + 2 * C.eta) * (j : ℝ)

/-- A failure offers an occupied shell chain and an inactive red mark in its
last shell. Density and activity refer to all actual marks at the row. -/
def failsAt (C : CrowdingTest) (n T : ℕ) (i : Fin T) (red : Finset ℕ) (j : ℕ) : Prop :=
  C.weaklyDense n T i j ∧
    ∃ chain : Fin (C.m + 1) → ℕ,
      (∀ k, C.inTestRange j (chain k)) ∧
      (∀ k : Fin C.m, chain k.castSucc + 3 ≤ chain k.succ) ∧
      (∀ k, ∃ l ∈ red, InShell T (chain k) l) ∧
      ∃ l ∈ red, InShell T (chain (Fin.last C.m)) l ∧
        ¬active n T i (chain (Fin.last C.m)) l

noncomputable def failedMesh (C : CrowdingTest) (n T : ℕ) (i : Fin T)
    (red : Finset ℕ) : Finset ℕ := by
  classical
  exact C.mesh.filter fun j => C.failsAt n T i red j

noncomputable def largestFailure (C : CrowdingTest) (n T : ℕ) (i : Fin T)
    (red : Finset ℕ) : WithBot ℕ :=
  (C.failedMesh n T i red).max

noncomputable def classOf (C : CrowdingTest) (n T : ℕ)
    (a : DivisorIncidence T) : ExceptionalClass := by
  classical
  exact if C.largestFailure n T a.row a.divisor.primeFactors ≠ ⊥ then .failed
    else if C.stronglyDense n T a.row C.start then .early else .late

theorem classOf_failed_iff (C : CrowdingTest) (n T : ℕ) (a : DivisorIncidence T) :
    C.classOf n T a = .failed ↔ C.largestFailure n T a.row a.divisor.primeFactors ≠ ⊥ := by
  classical
  by_cases h : C.largestFailure n T a.row a.divisor.primeFactors = ⊥
  · by_cases he : C.stronglyDense n T a.row C.start <;> simp [classOf, h, he]
  · simp [classOf, h]

theorem largestFailure_eq_iff (C : CrowdingTest) (n T : ℕ) (i : Fin T)
    (red : Finset ℕ) (j : ℕ) :
    C.largestFailure n T i red = (j : WithBot ℕ) ↔
      j ∈ C.mesh ∧ C.failsAt n T i red j ∧
        ∀ k ∈ C.mesh, j < k → ¬C.failsAt n T i red k := by
  classical
  unfold largestFailure
  constructor
  · intro hmax
    have hj : j ∈ C.failedMesh n T i red := mem_of_max hmax
    refine ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2, ?_⟩
    intro k hk hjk hf
    exact hjk.not_ge <| le_max_of_eq (mem_filter.mpr ⟨hk, hf⟩) hmax
  · rintro ⟨hj, hf, habove⟩
    have hm : j ∈ C.failedMesh n T i red := mem_filter.mpr ⟨hj, hf⟩
    refine le_antisymm (Finset.max_le fun k hk => ?_) (Finset.le_max hm)
    exact WithBot.coe_le_coe.mpr <| le_of_not_gt fun hjk =>
      habove k (mem_filter.mp hk).1 hjk (mem_filter.mp hk).2

theorem mark_above_of_inTestShell {C : CrowdingTest} {T j k r l : ℕ}
    (hη : 0 ≤ C.eta) (hjk : j ≤ k) (hr : C.inTestRange k r) (hl : InShell T r l) :
    Real.exp (j : ℝ) ≤ markSize T l := by
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hkr : (k : ℝ) ≤ r := by
    have hn := mul_nonneg hη (show (0 : ℝ) ≤ (k : ℝ) by positivity)
    linarith [hr.1]
  exact (Real.exp_le_exp.mpr (hj.trans hkr)).trans hl.1

/-- Tests at and above a mesh point see only red marks at or above that
point's cutoff. The actual prime set and the bin counts retain the same row. -/
theorem failsAt_congr_above (C : CrowdingTest) (n T : ℕ) (i : Fin T)
    (red red' : Finset ℕ) {j k : ℕ} (hη : 0 ≤ C.eta) (hjk : j ≤ k)
    (hred : above T j red = above T j red') :
    C.failsAt n T i red k ↔ C.failsAt n T i red' k := by
  classical
  have move {s s' : Finset ℕ} (he : above T j s = above T j s')
      (hf : C.failsAt n T i s k) : C.failsAt n T i s' k := by
    obtain ⟨hweak, chain, htest, hgap, hocc, z, hz, hzshell, hinactive⟩ := hf
    have transfer {r l : ℕ} (hr : C.inTestRange k r) (hl : InShell T r l) (hm : l ∈ s) :
        l ∈ s' := by
      have ha : l ∈ above T j s := mem_filter.mpr
        ⟨hm, mark_above_of_inTestShell hη hjk hr hl⟩
      rw [he] at ha
      exact (mem_filter.mp ha).1
    refine ⟨hweak, chain, htest, hgap, ?_, z, transfer (htest _) hzshell hz, hzshell, hinactive⟩
    intro k'
    obtain ⟨l, hl, hs⟩ := hocc k'
    exact ⟨l, transfer (htest _) hs hl, hs⟩
  exact ⟨move hred, move hred.symm⟩

/-- Lower choices may change which smaller mesh tests fail. They preserve the
assigned largest failure. -/
theorem largestFailure_congr_above (C : CrowdingTest) (n T : ℕ) (i : Fin T)
    (red red' : Finset ℕ) {j : ℕ} (hη : 0 ≤ C.eta)
    (hred : above T j red = above T j red') :
    C.largestFailure n T i red = (j : WithBot ℕ) ↔
      C.largestFailure n T i red' = (j : WithBot ℕ) := by
  simp only [largestFailure_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hj, hf, hh⟩
    exact ⟨hj, (C.failsAt_congr_above n T i red red' hη le_rfl hred).mp hf,
      fun k hk hjk hc => hh k hk hjk
        ((C.failsAt_congr_above n T i red red' hη hjk.le hred).mpr hc)⟩
  · rintro ⟨hj, hf, hh⟩
    exact ⟨hj, (C.failsAt_congr_above n T i red red' hη le_rfl hred).mpr hf,
      fun k hk hjk hc => hh k hk hjk
        ((C.failsAt_congr_above n T i red red' hη hjk.le hred).mp hc)⟩

/-- A signed sum over the failed incidences on exceptional rows is the sum
of the contributions with each specified largest failing mesh point.
The weight may be a function of the unrounded coordinate. -/
theorem sum_partition_failed (C : CrowdingTest) (n T : ℕ)
    (pool : Finset (DivisorIncidence T)) (f : DivisorIncidence T → ℝ) :
    (∑ a ∈ pool, if T < label n T a.row ∧ C.classOf n T a = .failed then f a else 0) =
      ∑ j ∈ C.mesh, ∑ a ∈ pool,
        if T < label n T a.row ∧
          C.largestFailure n T a.row a.divisor.primeFactors = (j : WithBot ℕ) then f a else 0 := by
  classical
  rw [sum_comm (s := C.mesh) (t := pool)]
  refine sum_congr rfl fun a _ => ?_
  simp only [classOf_failed_iff]
  by_cases he : T < label n T a.row
  · by_cases hf : C.largestFailure n T a.row a.divisor.primeFactors = ⊥
    · simp [he, hf]
    · have hn : (C.failedMesh n T a.row a.divisor.primeFactors).Nonempty :=
        ne_empty_iff_nonempty.mp fun h =>
          hf (Finset.max_eq_bot.mpr h)
      obtain ⟨j, hj⟩ := Finset.max_of_nonempty hn
      have hj' : C.largestFailure n T a.row a.divisor.primeFactors = (j : WithBot ℕ) := hj
      have hm := ((C.largestFailure_eq_iff n T a.row a.divisor.primeFactors j).mp hj').1
      simp only [he, hj', true_and]
      rw [Finset.sum_eq_single_of_mem j hm]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
  · simp [he]

/-- Replace the red factors below the assigned cutoff by a new lower set. -/
noncomputable def completeDivisor (T j h : ℕ) (R : Finset ℕ) : ℕ :=
  ∏ l ∈ above T j h.primeFactors ∪ R, l

noncomputable def completeIncidence {T : ℕ} (j : ℕ)
    (a : DivisorIncidence T) (R : Finset ℕ) : DivisorIncidence T :=
  {a with divisor := completeDivisor T j a.divisor R}

private theorem primeFactors_completeDivisor {T j h : ℕ} {R : Finset ℕ}
    (hR : ∀ l ∈ R, l.Prime) :
    (completeDivisor T j h R).primeFactors = above T j h.primeFactors ∪ R := by
  classical
  apply Nat.primeFactors_prod
  intro l hl
  rcases mem_union.mp hl with h | h
  · exact Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  · exact hR l h

theorem above_completeDivisor {T j h : ℕ} {R : Finset ℕ}
    (hR : ∀ l ∈ R, l.Prime ∧ markSize T l < Real.exp (j : ℝ)) :
    above T j (completeDivisor T j h R).primeFactors = above T j h.primeFactors := by
  classical
  rw [primeFactors_completeDivisor fun l hl => (hR l hl).1]
  ext l
  unfold above
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hl | hl, hp⟩
    · exact hl
    · exact ((hR l hl).2.not_ge hp).elim
  · intro hl
    exact ⟨Or.inl hl, hl.2⟩

theorem below_completeDivisor {T j h : ℕ} {R : Finset ℕ}
    (hR : ∀ l ∈ R, l.Prime ∧ markSize T l < Real.exp (j : ℝ)) :
    below T j (completeDivisor T j h R).primeFactors = R := by
  classical
  rw [primeFactors_completeDivisor fun l hl => (hR l hl).1]
  ext l
  unfold above below
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hl | hl, hp⟩
    · exact (hp.not_ge hl.2).elim
    · exact hl
  · intro hl
    exact ⟨Or.inr hl, (hR l hl).2⟩

/-- On the same row, every admissible lower set within the cap gives a
selected incidence, and the assignment to the largest failure stays fixed.
The numerical cutoffs keep both distinguished primes and the reserved
range above the changed factors. -/
theorem completeIncidence_mem_and_largestFailure (C : CrowdingTest)
    (P : TransferParams) (n T j : ℕ) (a : DivisorIncidence T) (R : Finset ℕ)
    (hη : 0 ≤ C.eta) (hcut : j ≤ P.firstReserved T)
    (hcut' : P.firstReserved T ≤ P.afterReserved T)
    (hp : Real.exp (j : ℝ) ≤ markSize T a.p)
    (hq : Real.exp (j : ℝ) ≤ markSize T a.q)
    (ha : a ∈ (transferDivisorFamily P n T (C.classOf n T)).pool)
    (hfail : C.largestFailure n T a.row a.divisor.primeFactors = (j : WithBot ℕ))
    (hR : R ⊆ below T j (actualMarks n T a.row))
    (hcard : R.card ≤ ⌈windowScale T⌉₊) :
    completeIncidence j a R ∈ (transferDivisorFamily P n T (C.classOf n T)).pool ∧
      C.largestFailure n T a.row (completeIncidence j a R).divisor.primeFactors =
        (j : WithBot ℕ) := by
  classical
  obtain ⟨hd, hs⟩ := mem_transferDivisorFamily.mp ha
  let d := completeDivisor T j a.divisor R
  let S := above T j a.divisor.primeFactors ∪ R
  have hmR {l : ℕ} (hl : l ∈ R) : l ∈ (label n T a.row).primeFactors ∧
      IsMark T l ∧ markSize T l < Real.exp (j : ℝ) := by
    have ht := hR hl
    change l ∈ ((label n T a.row).primeFactors.filter (IsMark T)).filter
      (fun p => markSize T p < Real.exp (j : ℝ)) at ht
    exact ⟨(mem_filter.mp (mem_filter.mp ht).1).1,
      (mem_filter.mp (mem_filter.mp ht).1).2, (mem_filter.mp ht).2⟩
  have hprimeR : ∀ l ∈ R, l.Prime ∧ markSize T l < Real.exp (j : ℝ) :=
    fun l hl => ⟨(hmR hl).2.1.1, (hmR hl).2.2⟩
  have hdFactors : d.primeFactors = S :=
    primeFactors_completeDivisor fun l hl => (hprimeR l hl).1
  have hSmark : ∀ l ∈ S, IsMark T l := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · exact hs.marks _ (mem_filter.mp hl).1
    · exact (hmR hl).2.1
  have hSsub : S ⊆ (label n T a.row).primeFactors := by
    intro l hl
    rcases mem_union.mp hl with hl | hl
    · exact Nat.primeFactors_mono hd (label_pos n T a.row).ne' (mem_filter.mp hl).1
    · exact (hmR hl).1
  have hsq : Squarefree d := by
    have hl : (∏ l ∈ d.primeFactors, l) = d := by rw [hdFactors]; rfl
    exact hl ▸ Nat.squarefree_prod_primeFactors d
  have hd' : d ∣ label n T a.row := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact (Nat.prod_primeFactors_dvd_iff (label_pos n T a.row).ne').mpr
      (hdFactors.symm ▸ hSsub)
  have heqAbove : above T j d.primeFactors = above T j a.divisor.primeFactors :=
    above_completeDivisor hprimeR
  have hdAbove {l : ℕ} (hl : Real.exp (j : ℝ) ≤ markSize T l) :
      l ∈ d.primeFactors ↔ l ∈ a.divisor.primeFactors := by
    have heq := Finset.ext_iff.mp heqAbove l
    simpa only [above, mem_filter, hl, and_true] using heq
  have hdBelow {l : ℕ} (hl : markSize T l < Real.exp (j : ℝ)) :
      l ∈ d.primeFactors ↔ l ∈ R := by
    have heq := Finset.ext_iff.mp (below_completeDivisor (h := a.divisor) hprimeR) l
    simpa only [below, mem_filter, hl, and_true] using heq
  have hle₁ : Real.exp (j : ℝ) ≤ Real.exp (P.firstReserved T : ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hcut)
  have hle₂ : Real.exp (j : ℝ) ≤ Real.exp (P.afterReserved T : ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hcut.trans hcut')
  have hh : P.highMarks T d a.p a.q = P.highMarks T a.divisor a.p a.q := by
    ext l
    simp only [highMarks, undistinguished, mem_filter, mem_erase]
    by_cases hl : Real.exp (P.afterReserved T : ℝ) ≤ markSize T l
    · simp only [hl, and_true, hdAbove (hle₂.trans hl)]
    · simp only [hl, and_false]
  have hr : P.reservedMarks T d a.p a.q = P.reservedMarks T a.divisor a.p a.q := by
    ext l
    simp only [reservedMarks, undistinguished, mem_filter, mem_erase]
    by_cases hl : Real.exp (P.firstReserved T : ℝ) ≤ markSize T l
    · simp only [hl, true_and, hdAbove (hle₁.trans hl)]
    · simp only [hl, false_and, and_false]
  have hcapped (r : ℕ) (hrr : r < P.firstReserved T) :
      ((P.lowMarks T d a.p a.q).filter (InShell T r)).card ≤ ⌈windowScale T⌉₊ := by
    by_cases hrj : r < j
    · refine (card_le_card ?_).trans hcard
      intro l hl
      have hlow : markSize T l < Real.exp (j : ℝ) :=
        (mem_filter.mp hl).2.2.trans_le (Real.exp_le_exp.mpr (by exact_mod_cast hrj))
      apply (hdBelow hlow).mp
      exact (mem_erase.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hl).1).1).2).2
    · have hi : (P.lowMarks T d a.p a.q).filter (InShell T r) =
          (P.lowMarks T a.divisor a.p a.q).filter (InShell T r) := by
        ext l
        simp only [lowMarks, undistinguished, mem_filter, mem_erase]
        by_cases hsh : InShell T r l
        · have hx : Real.exp (j : ℝ) ≤ markSize T l :=
            (Real.exp_le_exp.mpr (by exact_mod_cast le_of_not_gt hrj)).trans hsh.1
          simp only [hsh, and_true, hdAbove hx]
        · simp only [hsh, and_false]
      rw [hi]
      exact hs.low_cap r hrr
  have hbase : P.BaseSelected T d a.p a.q :=
    ⟨hsq, fun l hl => hSmark l (hdFactors ▸ hl), (hdAbove hp).mpr hs.p_factor,
      (hdAbove hq).mpr hs.q_factor, hs.distinct, hs.p_range, hs.q_range⟩
  have hselected : P.Selected T d a.p a.q := by
    refine ⟨hbase, hcapped, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr]; exact hs.reserved_count_lower
    · rw [hr]; exact hs.reserved_count_upper
    · rw [hr]; exact hs.reserved_batch
    · rw [hr]; exact hs.reserved_unique
    · unfold highPart
      rw [hh]
      exact hs.p_good
  change _ ∧ C.largestFailure n T a.row d.primeFactors = (j : WithBot ℕ)
  exact ⟨mem_transferDivisorFamily.mpr ⟨hd', hselected⟩,
    (C.largestFailure_congr_above n T a.row _ _ hη heqAbove).mpr hfail⟩

private theorem above_union_below (T j : ℕ) (s : Finset ℕ) :
    above T j s ∪ below T j s = s := by
  classical
  ext l
  by_cases h : Real.exp (j : ℝ) ≤ markSize T l
  · simp [above, below, h, not_lt_of_ge h]
  · simp [above, below, h, lt_of_not_ge h]

private theorem prime_lower_marks {n T j : ℕ} {i : Fin T} {R : Finset ℕ}
    (hR : R ⊆ below T j (actualMarks n T i)) :
    ∀ l ∈ R, l.Prime ∧ markSize T l < Real.exp (j : ℝ) := by
  classical
  intro l hl
  have hm := mem_filter.mp (hR hl)
  exact ⟨(mem_filter.mp hm.1).2.1, hm.2⟩

/-- The full selected block for fixed row, distinguished pair, upper part,
and number of lower factors is exactly the set of completions by actual
lower marks. Every member of the block retains the largest failure. -/
theorem completionBlock_eq_filter (C : CrowdingTest)
    (P : TransferParams) (n T j s : ℕ) (a : DivisorIncidence T)
    (hη : 0 ≤ C.eta) (hcut : j ≤ P.firstReserved T)
    (hcut' : P.firstReserved T ≤ P.afterReserved T)
    (hp : Real.exp (j : ℝ) ≤ markSize T a.p)
    (hq : Real.exp (j : ℝ) ≤ markSize T a.q)
    (ha : a ∈ (transferDivisorFamily P n T (C.classOf n T)).pool)
    (hfail : C.largestFailure n T a.row a.divisor.primeFactors = (j : WithBot ℕ))
    (hcard : s ≤ ⌈windowScale T⌉₊) :
    ((below T j (actualMarks n T a.row)).powersetCard s).image (completeIncidence j a) =
      (by
        classical
        exact (transferDivisorFamily P n T (C.classOf n T)).pool.filter fun b =>
          b.row = a.row ∧ b.p = a.p ∧ b.q = a.q ∧
            above T j b.divisor.primeFactors = above T j a.divisor.primeFactors ∧
            (below T j b.divisor.primeFactors).card = s) := by
  classical
  ext b
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨R, hRm, rfl⟩
    obtain ⟨hR, hs⟩ := mem_powersetCard.mp hRm
    have hprime := prime_lower_marks hR
    exact ⟨(C.completeIncidence_mem_and_largestFailure P n T j a R
      hη hcut hcut' hp hq ha hfail hR (hs ▸ hcard)).1, rfl, rfl, rfl,
        above_completeDivisor hprime,
        (congrArg card (below_completeDivisor hprime)).trans hs⟩
  · rintro ⟨hb, hrow, hp', hq', habove, hs⟩
    obtain ⟨hbd, hbs⟩ := mem_transferDivisorFamily.mp hb
    let R := below T j b.divisor.primeFactors
    have hsubset : R ⊆ below T j (actualMarks n T a.row) := by
      intro l hl
      obtain ⟨hfactor, hsmall⟩ := mem_filter.mp hl
      have hlabel := Nat.primeFactors_mono hbd (label_pos n T b.row).ne' hfactor
      rw [hrow] at hlabel
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hlabel, hbs.marks l hfactor⟩, hsmall⟩
    have hc : completeDivisor T j a.divisor R = b.divisor := by
      unfold completeDivisor
      rw [← habove]
      change (∏ l ∈ above T j b.divisor.primeFactors ∪ below T j b.divisor.primeFactors, l) = _
      rw [above_union_below, Nat.prod_primeFactors_of_squarefree hbs.squarefree]
    refine ⟨R, mem_powersetCard.mpr ⟨hsubset, hs⟩, ?_⟩
    cases a
    cases b
    simp only [completeIncidence, DivisorIncidence.mk.injEq]
    exact ⟨hrow.symm, hc, hp'.symm, hq'.symm⟩

/-- Enumeration by lower subsets has no repetitions. -/
theorem sum_completed_subsets {n T j s : ℕ} (a : DivisorIncidence T)
    (f : DivisorIncidence T → ℝ) :
    (∑ b ∈ ((below T j (actualMarks n T a.row)).powersetCard s).image (completeIncidence j a),
      f b) = ∑ R ∈ (below T j (actualMarks n T a.row)).powersetCard s,
      f (completeIncidence j a R) := by
  apply sum_image
  intro R hR S hS hEq
  have h := congrArg (fun b => below T j b.divisor.primeFactors) hEq
  change below T j (completeDivisor T j a.divisor R).primeFactors =
    below T j (completeDivisor T j a.divisor S).primeFactors at h
  rw [below_completeDivisor (prime_lower_marks (mem_powersetCard.mp hR).1),
    below_completeDivisor (prime_lower_marks (mem_powersetCard.mp hS).1)] at h
  exact h

/-- The unrounded coordinate of a completion is the additive mark sum
of its lower subset plus a shift fixed by the upper factors. -/
theorem coord_completeIncidence {n T j : ℕ} (a : DivisorIncidence T) (R : Finset ℕ)
    (hR : R ⊆ below T j (actualMarks n T a.row)) :
    DivisorFamily.coord (windowScale T) (completeIncidence j a R) =
      (∑ l ∈ R, markSize T l) +
        ((∑ l ∈ above T j a.divisor.primeFactors, markSize T l) - logLength T / windowScale T) := by
  classical
  have hprime := prime_lower_marks hR
  have hd : Disjoint (above T j a.divisor.primeFactors) R := by
    refine disjoint_left.mpr fun l hl hr => ?_
    exact (hprime l hr).2.not_ge (mem_filter.mp hl).2
  have hn : ∀ l ∈ above T j a.divisor.primeFactors ∪ R, (l : ℝ) ≠ 0 := by
    intro l hl
    have hp : l.Prime := by
      rcases mem_union.mp hl with hm | hm
      · exact Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
      · exact (hprime l hm).1
    exact_mod_cast hp.ne_zero
  simp only [DivisorFamily.coord, completeIncidence, completeDivisor, Nat.cast_prod]
  rw [Real.log_prod hn, sum_union hd]
  simp only [markSize, logLength, sum_div, sub_div, add_div]
  ring

/-- Weighted sum of incidences assigned to the specified mesh index. -/
noncomputable def assignedSum (C : CrowdingTest) (P : TransferParams)
    (n T j : ℕ) (weight : DivisorIncidence T → ℝ) : ℝ := by
  classical
  exact ∑ a ∈ (transferDivisorFamily P n T (C.classOf n T)).pool,
    if T < label n T a.row ∧
      C.largestFailure n T a.row a.divisor.primeFactors = (j : WithBot ℕ) then
      weight a else 0

/-- Signed contribution of incidences assigned to the specified mesh index. -/
noncomputable def failedMeshContribution (C : CrowdingTest) (P : TransferParams)
    (n T j : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  C.assignedSum P n T j fun a => ψ (DivisorFamily.coord (windowScale T) a) / T

/-- A uniform, exponentially decaying signed bound for the contribution at
each assigned mesh point makes the full failed-incidence sum tend to zero. -/
theorem sum_failed_tendsto_zero (C : ℕ → CrowdingTest) (P : TransferParams)
    (n T cutoff : ℕ → ℕ) (ψ : ℝ → ℝ) (degree : ℕ) {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c)
    (hcut : Filter.Tendsto cutoff Filter.atTop Filter.atTop)
    (hmesh : ∀ k j, j ∈ (C k).mesh → cutoff k ≤ j)
    (hbound : ∀ k j, j ∈ (C k).mesh →
      |(C k).failedMeshContribution P (n k) (T k) j ψ| ≤
        K * (j : ℝ) ^ degree * Real.exp (-c * j)) :
    Filter.Tendsto (fun k => ∑ a ∈ (transferDivisorFamily P (n k) (T k)
      ((C k).classOf (n k) (T k))).pool,
      if T k < label (n k) (T k) a.row ∧ (C k).classOf (n k) (T k) a = .failed then
        ψ (DivisorFamily.coord (windowScale (T k)) a) / T k else 0)
      Filter.atTop (nhds 0) := by
  classical
  convert crowding_mesh_sum_tendsto_zero (fun k => (C k).mesh) cutoff
    (fun k j => (C k).failedMeshContribution P (n k) (T k) j ψ)
    degree hK hc hcut hmesh hbound using 1
  funext k
  exact (C k).sum_partition_failed (n k) (T k) _ _

open Filter in
/-- A per-mesh estimate can be established after trimming the incidences at
their assigned mesh point. Only the total absolute change must tend to zero.
The transfer parameters, including the good-prime relation, may vary along
the sequence. -/
theorem sum_failed_tendsto_zero_of_trimmed (C : ℕ → CrowdingTest) (P : ℕ → TransferParams)
    (n T cutoff : ℕ → ℕ) (ψ : ℝ → ℝ) (trimmed : (k : ℕ) → ℕ → DivisorIncidence (T k) → ℝ)
    (degree : ℕ) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hcut : Tendsto cutoff atTop atTop)
    (hmesh : ∀ k j, j ∈ (C k).mesh → cutoff k ≤ j)
    (hbound : ∀ k j, j ∈ (C k).mesh →
      |(C k).assignedSum (P k) (n k) (T k) j (trimmed k j)| ≤
        K * (j : ℝ) ^ degree * Real.exp (-c * j))
    (hdiscard : Tendsto (fun k => ∑ j ∈ (C k).mesh,
      (C k).assignedSum (P k) (n k) (T k) j fun a =>
        |ψ (DivisorFamily.coord (windowScale (T k)) a) / T k - trimmed k j a|) atTop (nhds 0)) :
    Tendsto (fun k => ∑ a ∈ (transferDivisorFamily (P k) (n k) (T k)
      ((C k).classOf (n k) (T k))).pool,
      if T k < label (n k) (T k) a.row ∧ (C k).classOf (n k) (T k) a = .failed then
        ψ (DivisorFamily.coord (windowScale (T k)) a) / T k else 0) atTop (nhds 0) := by
  classical
  let error (k j : ℕ) (a : DivisorIncidence (T k)) : ℝ :=
    ψ (DivisorFamily.coord (windowScale (T k)) a) / T k - trimmed k j a
  have herror : Tendsto (fun k => ∑ j ∈ (C k).mesh,
      (C k).assignedSum (P k) (n k) (T k) j (error k j)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) hdiscard
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    unfold assignedSum
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ => ?_)
    by_cases h : T k < label (n k) (T k) a.row ∧
      (C k).largestFailure (n k) (T k) a.row a.divisor.primeFactors = (j : WithBot ℕ)
    <;> simp [h, error]
  have htrim := crowding_mesh_sum_tendsto_zero (fun k => (C k).mesh) cutoff
    (fun k j => (C k).assignedSum (P k) (n k) (T k) j (trimmed k j))
    degree hK hc hcut hmesh hbound
  have htotal := htrim.add herror
  rw [add_zero] at htotal
  convert htotal using 1
  funext k
  rw [(C k).sum_partition_failed (n k) (T k) _ _]
  simp only [← sum_add_distrib, assignedSum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  by_cases h : T k < label (n k) (T k) a.row ∧
    (C k).largestFailure (n k) (T k) a.row a.divisor.primeFactors = (j : WithBot ℕ)
  <;> simp [h, error]

end CrowdingTest

end

end Erdos461

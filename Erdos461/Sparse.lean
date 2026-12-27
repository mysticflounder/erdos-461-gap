import Mathlib

/-!
# Finite counts for sparse positions in Erdős problem 461

The weighted counts are from `docs/461/gap-escape-sparse.md` §3. The endpoint
and its reconstruction implement the pair count in §6 on the finite set of
actual prime marks. The prime reciprocal estimates and limits used in those
sections are separate obligations.
-/

open Finset

namespace Erdos461.Sparse

/-- Section 3 applies opposite positive weights to the same incidences.
Cauchy–Schwarz bounds the original mass by the geometric mean of these counts. -/
theorem sum_mass_le_sqrt_endpoints {ι : Type*} (s : Finset ι) (mass tilt : ι → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ mass i) (pos : ∀ i ∈ s, 0 < tilt i) :
    (∑ i ∈ s, mass i) ≤
      Real.sqrt ((∑ i ∈ s, mass i * tilt i) * (∑ i ∈ s, mass i / tilt i)) := by
  apply Real.le_sqrt_of_sq_le
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (nonneg i hi) (pos i hi).le)
    (fun i hi => div_nonneg (nonneg i hi) (pos i hi).le) ?_
  intro i hi
  field_simp [(pos i hi).ne']
  exact le_rfl

/-- Apply the two different reversal costs to the same bound for the unsigned
part. This permits a window saving on just the negative side of the count. -/
theorem sum_mass_of_endpoint_bounds {ι : Type*} (s : Finset ι) (mass tilt : ι → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ mass i) (pos : ∀ i ∈ s, 0 < tilt i)
    {common positive negative : ℝ} (hc : 0 ≤ common)
    (hp : (∑ i ∈ s, mass i * tilt i) ≤ common * positive)
    (hm : (∑ i ∈ s, mass i / tilt i) ≤ common * negative) :
    (∑ i ∈ s, mass i) ≤ common * Real.sqrt (positive * negative) := by
  calc
    _ ≤ Real.sqrt ((∑ i ∈ s, mass i * tilt i) * (∑ i ∈ s, mass i / tilt i)) :=
      sum_mass_le_sqrt_endpoints s mass tilt nonneg pos
    _ ≤ Real.sqrt ((common * positive) * (common * negative)) :=
      Real.sqrt_le_sqrt (mul_le_mul hp hm
        (Finset.sum_nonneg fun i hi => div_nonneg (nonneg i hi) (pos i hi).le)
        ((Finset.sum_nonneg fun i hi => mul_nonneg (nonneg i hi) (pos i hi).le).trans hp))
    _ = common * Real.sqrt (positive * negative) := by
      rw [show common * positive * (common * negative) =
        (common * common) * (positive * negative) by ring]
      rw [Real.sqrt_mul (mul_nonneg hc hc), Real.sqrt_mul_self hc]

/-- The retained ordered pair contributes at most twice the reciprocal cell weight,
including the probability of the uniformly chosen extra mark. -/
theorem duplicate_cell_factor_le (count weight : ℝ) (hc : 2 ≤ count) (hw : 0 < weight) :
    (count / weight) / (count - 1) ≤ 2 / weight := by
  have h : 0 < count - 1 := by linarith
  apply (div_le_iff₀ h).mpr
  apply (div_le_iff₀ hw).mpr
  calc
    count ≤ 2 * (count - 1) := by linarith
    _ = (2 / weight * (count - 1)) * weight := by field_simp [hw.ne']

/-- Summing over the actual marks in a missing cell restores its full weight. -/
theorem sum_missing_cell_factor {α : Type*} (actual : Finset α) (weight : ℝ)
    (h : actual.Nonempty) : (∑ _ ∈ actual, weight / (actual.card : ℝ)) = weight := by
  have hc : (actual.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]

/-- Both transformed divisors are below the threshold when the lower red product
accounts for the positive signed discrepancy. The errors bound the choices of
extra marks in their cells. -/
theorem underfill_of_small_discrepancy {threshold t lower delta error plus minus : ℝ}
    (hn : 0 ≤ delta) (hd : delta ≤ lower / 2) (ht : t + error < lower / 2)
    (hp : plus ≤ threshold + t - lower + delta + error)
    (hm : minus ≤ threshold + t - lower - delta + error) :
    plus < threshold ∧ minus < threshold := by
  constructor <;> linarith

/-- If a compensator is designated, it is removed from the positive endpoint
alone. The negative endpoint's discrepancy already decreases its size. -/
theorem underfill_of_compensator {threshold t lower delta error compensator plus minus : ℝ}
    (hn : 0 ≤ delta) (hd : delta ≤ compensator / 2)
    (ht : t + error < lower)
    (hp : plus ≤ threshold + t - lower + delta - compensator + error)
    (hm : minus ≤ threshold + t - lower - delta + error) :
    plus < threshold ∧ minus < threshold := by
  constructor <;> linarith

section Pair

variable {α : Type*} [DecidableEq α]

/-- The endpoint in §6. Keep both tagged differences, retain the common high
marks except the compensator, and complement the untagged low marks in the row. -/
noncomputable def pairEndpoint (size : α → ℝ) (cutoff : ℝ)
    (actual shared left right : Finset α) (compensator : α) : Finset α := by
  classical
  exact (left ∪ right) ∪ ((shared.erase compensator).filter (fun p => cutoff ≤ size p)) ∪
    ((actual \ (shared ∪ left ∪ right)).filter (fun p => size p < cutoff))

/-- The common portion recovered from an endpoint and the two tagged differences.
Only the deleted compensator is missing. -/
noncomputable def recoverShared (size : α → ℝ) (cutoff : ℝ)
    (actual endpoint left right : Finset α) : Finset α := by
  classical
  exact ((endpoint \ (left ∪ right)).filter (fun p => cutoff ≤ size p)) ∪
    ((actual \ endpoint).filter (fun p => size p < cutoff))

theorem recover_pairEndpoint (size : α → ℝ) (cutoff : ℝ)
    {actual shared left right : Finset α} {z : α}
    (hs : shared ⊆ actual) (hl : Disjoint shared left) (hr : Disjoint shared right)
    (hz : cutoff ≤ size z) :
    recoverShared size cutoff actual (pairEndpoint size cutoff actual shared left right z)
      left right = shared.erase z := by
  classical
  ext p
  have not_left : p ∈ shared → p ∉ left := fun hs' hl' =>
    Finset.disjoint_left.mp hl hs' hl'
  have not_right : p ∈ shared → p ∉ right := fun hs' hr' =>
    Finset.disjoint_left.mp hr hs' hr'
  by_cases hsize : cutoff ≤ size p
  · simp only [recoverShared, pairEndpoint, mem_union, mem_filter, mem_sdiff, mem_erase,
      hsize, not_lt.mpr hsize, and_true, and_false, or_false]
    tauto
  · have hlo : size p < cutoff := lt_of_not_ge hsize
    have hne : p ≠ z := fun he => hsize (he ▸ hz)
    simp only [recoverShared, pairEndpoint, mem_union, mem_filter, mem_sdiff, mem_erase,
      hsize, hlo, and_false, or_false, and_true, false_or]
    exact ⟨by tauto, fun h => by
      have hpa : p ∈ actual := hs h.2
      have hpl := not_left h.2
      have hpr := not_right h.2
      tauto⟩

/-- Additive size of the paired endpoint. In addition to the two tagged parts
and common factors, the only change is the low complement and the deletion of
the compensating mark. -/
theorem sum_pairEndpoint (size : α → ℝ) (cutoff : ℝ)
    {actual shared left right : Finset α} {z : α}
    (hpl : Disjoint shared left) (hpr : Disjoint shared right) (hpq : Disjoint left right)
    (hz : z ∈ shared) (hzhi : cutoff ≤ size z) :
    (∑ p ∈ pairEndpoint size cutoff actual shared left right z, size p) =
      (∑ p ∈ shared, size p) + (∑ p ∈ left, size p) + (∑ p ∈ right, size p) +
      (∑ p ∈ (actual \ (shared ∪ left ∪ right)).filter (fun p => size p < cutoff), size p) -
      (∑ p ∈ shared.filter (fun p => size p < cutoff), size p) - size z := by
  classical
  let high := (shared.erase z).filter (fun p => cutoff ≤ size p)
  let low := shared.filter (fun p => size p < cutoff)
  let fresh := (actual \ (shared ∪ left ∪ right)).filter (fun p => size p < cutoff)
  have highShare : high ⊆ shared := fun _ hp =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have highLow : Disjoint high low := Finset.disjoint_left.mpr fun _ pHi pLo =>
    (not_lt.mpr (Finset.mem_filter.mp pHi).2) (Finset.mem_filter.mp pLo).2
  have partition : high ∪ low = shared.erase z := by
    ext p
    by_cases h : cutoff ≤ size p
    · simp [high, low, h, not_lt.mpr h]
    · have hlo := lt_of_not_ge h
      have hz' : p ≠ z := fun he => h (he ▸ hzhi)
      simp [high, low, h, hlo, hz']
  have keep : Disjoint (left ∪ right) high := by
    apply Finset.disjoint_left.mpr
    intro p hp hi
    rcases Finset.mem_union.mp hp with hl | hr
    · exact Finset.disjoint_left.mp hpl (highShare hi) hl
    · exact Finset.disjoint_left.mp hpr (highShare hi) hr
  have freshDisjoint : Disjoint ((left ∪ right) ∪ high) fresh := by
    apply Finset.disjoint_left.mpr
    intro p hp hf
    have hf' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).2
    simp only [Finset.mem_union, not_or] at hf' hp
    rcases hp with (hl | hr) | hhi
    · exact hf'.1.2 hl
    · exact hf'.2 hr
    · exact hf'.1.1 (highShare hhi)
  have hsum := Finset.sum_union (f := size) highLow
  rw [partition] at hsum
  have hs := Finset.sum_erase_add shared size hz
  change (∑ p ∈ (left ∪ right) ∪ high ∪ fresh, size p) =
    (∑ p ∈ shared, size p) + (∑ p ∈ left, size p) + (∑ p ∈ right, size p) +
      (∑ p ∈ fresh, size p) - (∑ p ∈ low, size p) - size z
  rw [Finset.sum_union freshDisjoint, Finset.sum_union keep, Finset.sum_union hpq]
  linarith

/-- The tagged pair endpoint is in the underfill interval used in (11), given
the size bounds for the compensator and the changed sets of low marks. -/
theorem pairEndpoint_in_window (size : α → ℝ) (cutoff threshold scale width : ℝ)
    {actual shared left right : Finset α} {z : α}
    (nonneg : ∀ p, 0 ≤ size p)
    (hpl : Disjoint shared left) (hpr : Disjoint shared right) (hpq : Disjoint left right)
    (hz : z ∈ shared) (hzhi : cutoff ≤ size z) (hwidth : scale ≤ width)
    (hsource : (∑ p ∈ shared ∪ left, size p) ∈ Set.Icc (threshold - scale) (threshold + scale))
    (hright : (∑ p ∈ right, size p) ≤ 2 * scale)
    (hnew : (∑ p ∈ (actual \ (shared ∪ left ∪ right)).filter (fun p => size p < cutoff), size p)
      ≤ scale)
    (hold : (∑ p ∈ shared.filter (fun p => size p < cutoff), size p) ≤ scale)
    (hcomp : size z ∈ Set.Icc (5 * scale) width) :
    (∑ p ∈ pairEndpoint size cutoff actual shared left right z, size p) ∈
      Set.Icc (threshold - 3 * width) threshold := by
  classical
  rw [Finset.sum_union hpl] at hsource
  rw [sum_pairEndpoint size cutoff hpl hpr hpq hz hzhi]
  have hright₀ : 0 ≤ ∑ p ∈ right, size p := Finset.sum_nonneg fun p _ => nonneg p
  have hnew₀ : 0 ≤ ∑ p ∈ (actual \ (shared ∪ left ∪ right)).filter
      (fun p => size p < cutoff), size p := Finset.sum_nonneg fun p _ => nonneg p
  have hold₀ : 0 ≤ ∑ p ∈ shared.filter (fun p => size p < cutoff), size p :=
    Finset.sum_nonneg fun p _ => nonneg p
  exact ⟨by linarith [hsource.1, hcomp.2], by linarith [hsource.2, hcomp.1]⟩

/-- Once the row and tagged endpoint are fixed, possible common parts paired with
their deleted mark inject into the actual marks in one translated size window. -/
theorem card_compensated_fiber_le (size : α → ℝ) (cutoff lo hi : ℝ)
    (actual endpoint left right : Finset α) (sources : Finset (Finset α × α))
    (valid : ∀ a ∈ sources,
      a.1 ⊆ actual ∧ Disjoint a.1 left ∧ Disjoint a.1 right ∧ a.2 ∈ a.1 ∧
      cutoff ≤ size a.2 ∧ pairEndpoint size cutoff actual a.1 left right a.2 = endpoint ∧
      lo ≤ (∑ p ∈ a.1, size p) + (∑ p ∈ left, size p) ∧
      (∑ p ∈ a.1, size p) + (∑ p ∈ left, size p) ≤ hi) :
    let offset := (∑ p ∈ recoverShared size cutoff actual endpoint left right, size p) +
      (∑ p ∈ left, size p)
    sources.card ≤ (actual.filter (fun p => lo - offset ≤ size p ∧ size p ≤ hi - offset)).card := by
  classical
  let offset := (∑ p ∈ recoverShared size cutoff actual endpoint left right, size p) +
    (∑ p ∈ left, size p)
  change sources.card ≤ (actual.filter (fun p => lo - offset ≤ size p ∧ size p ≤ hi - offset)).card
  have recover : ∀ a ∈ sources, recoverShared size cutoff actual endpoint left right =
      a.1.erase a.2 := by
    intro a ha
    obtain ⟨hs, hl, hr, _, hz, he, _, _⟩ := valid a ha
    rw [← he]
    exact recover_pairEndpoint size cutoff hs hl hr hz
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨hs, _, _, hin, _, _, hlo, hhi⟩ := valid a ha
    refine ⟨hs hin, ?_, ?_⟩
    all_goals
      dsimp [offset]
      rw [recover a ha]
      have hsum := Finset.sum_erase_add a.1 size hin
      linarith
  · intro a ha b hb hab
    have ha' := recover a ha
    have hb' := recover b hb
    have haz := (valid a ha).2.2.2.1
    have hbz := (valid b hb).2.2.2.1
    apply Prod.ext _ hab
    calc
      a.1 = insert a.2 (a.1.erase a.2) := (Finset.insert_erase haz).symm
      _ = insert b.2 (b.1.erase b.2) := by rw [← ha', hb', hab]
      _ = b.1 := Finset.insert_erase hbz

omit [DecidableEq α] in
/-- When all remaining divisors in a row have the same high marks, their low
marks give an injection into the subsets of the actual low marks. -/
theorem card_of_agreement_above (size : α → ℝ) (cutoff : ℝ)
    (actual high : Finset α) (sources : Finset (Finset α))
    (valid : ∀ s ∈ sources, s ⊆ actual ∧ s.filter (fun p => cutoff ≤ size p) = high) :
    sources.card ≤ 2 ^ (actual.filter (fun p => size p < cutoff)).card := by
  classical
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun s => s.filter (fun p => size p < cutoff))
  · intro s hs
    change s.filter (fun p => size p < cutoff) ∈ (actual.filter (fun p => size p < cutoff)).powerset
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨hps, hlo⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(valid s hs).1 hps, hlo⟩
  · intro s hs t ht he
    ext p
    by_cases hlo : size p < cutoff
    · simpa only [Finset.mem_filter, hlo, and_true] using
        (Finset.ext_iff.mp he p)
    · have hhi := le_of_not_gt hlo
      have he' := (valid s hs).2.trans (valid t ht).2.symm
      simpa only [Finset.mem_filter, hhi, and_true] using
        (Finset.ext_iff.mp he' p)

end Pair

end Erdos461.Sparse

module

public import Erdos461.Basic

/-!
# Restriction to quotient intervals for Erdős problem 461

Multiples of a positive divisor in the original interval define a full quotient
interval. Its length may exceed the floor of the length divided by the divisor
by one. The normalization argument uses the initial interval of the floor length.
This is the finite restriction step in Appendix B of the #461 manuscript
(§§ “Selecting quotient intervals” and “Transfer along the minimal rough divisors”
in paper/normalization.tex).
-/

@[expose] public section

namespace Erdos461.NormalizationRestriction

/-- The number of terms in the full quotient interval. -/
def quotientLength (n T d : ℕ) : ℕ :=
  (n + T) / d - n / d

theorem quotientLength_eq_or_succ (n T d : ℕ) (hd : 0 < d) :
    quotientLength n T d = T / d ∨ quotientLength n T d = T / d + 1 := by
  unfold quotientLength
  by_cases h : n % d + T % d < d
  · left
    rw [Nat.add_div_eq_of_add_mod_lt h, Nat.add_sub_cancel_left]
  · right
    rw [Nat.add_div_eq_of_le_mod_add_mod (by omega : d ≤ n % d + T % d) hd,
      Nat.add_assoc, Nat.add_sub_cancel_left]

theorem div_le_quotientLength (n T d : ℕ) (hd : 0 < d) : T / d ≤ quotientLength n T d := by
  rcases quotientLength_eq_or_succ n T d hd with h | h <;> omega

theorem quotientLength_le (n T d : ℕ) (hd : 0 < d) : quotientLength n T d ≤ T := by
  unfold quotientLength
  rw [← card_multiples_in_rows n T d hd]
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin T)))
    (p := fun i => d ∣ n + (i.val + 1))

private theorem quotient_value_bounds (n T d : ℕ) (hd : 0 < d)
    (i : Fin (quotientLength n T d)) :
    n < (n / d + (i.val + 1)) * d ∧ (n / d + (i.val + 1)) * d ≤ n + T := by
  have hi := i.isLt
  unfold quotientLength at hi
  constructor
  · apply (Nat.div_lt_iff_lt_mul hd).mp
    omega
  · apply (Nat.le_div_iff_mul_le hd).mp
    omega

/-- The parent row obtained by multiplying the quotient value by the divisor. -/
def quotientRow (n T d : ℕ) (hd : 0 < d) (i : Fin (quotientLength n T d)) : Fin T :=
  ⟨(n / d + (i.val + 1)) * d - (n + 1), by
    obtain ⟨hlo, hhi⟩ := quotient_value_bounds n T d hd i
    omega⟩

@[simp] theorem quotientRow_value (n T d : ℕ) (hd : 0 < d)
    (i : Fin (quotientLength n T d)) :
    n + ((quotientRow n T d hd i).val + 1) = (n / d + (i.val + 1)) * d := by
  have h := (quotient_value_bounds n T d hd i).1
  simp only [quotientRow]
  omega

theorem quotientRow_injective (n T d : ℕ) (hd : 0 < d) :
    Function.Injective (quotientRow n T d hd) := by
  intro i j hij
  have heq := congrArg (fun r : Fin T => n + (r.val + 1)) hij
  rw [quotientRow_value, quotientRow_value] at heq
  have h := Nat.eq_of_mul_eq_mul_right hd heq
  exact Fin.ext (by omega)

theorem mem_range_quotientRow_iff (n T d : ℕ) (hd : 0 < d) (r : Fin T) :
    r ∈ Set.range (quotientRow n T d hd) ↔ d ∣ n + (r.val + 1) := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [quotientRow_value]
    exact dvd_mul_left d _
  · intro h
    let v := (n + (r.val + 1)) / d
    have hv : v * d = n + (r.val + 1) := Nat.div_mul_cancel h
    have hlow : n / d < v := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have hhigh : v ≤ (n + T) / d := (Nat.le_div_iff_mul_le hd).mpr (by
      have := r.isLt
      omega)
    let i : Fin (quotientLength n T d) :=
      ⟨v - (n / d + 1), by unfold quotientLength; omega⟩
    refine ⟨i, Fin.ext ?_⟩
    have hi : n / d + (i.val + 1) = v := by dsimp [i]; omega
    have hv' := quotientRow_value n T d hd i
    rw [hi, hv] at hv'
    omega

theorem smoothPart_mul_of_lt {T d v : ℕ} (hd : d ≠ 0) (hdT : d < T) (hv : v ≠ 0) :
    smoothPart T (v * d) = d * smoothPart T v := by
  apply Nat.eq_of_factorization_eq (smoothPart_pos T (v * d)).ne'
    (mul_ne_zero hd (smoothPart_pos T v).ne')
  intro p
  rw [smoothPart_factorization, Nat.factorization_mul hv hd,
    Nat.factorization_mul hd (smoothPart_pos T v).ne', add_apply, add_apply,
    smoothPart_factorization]
  by_cases hp : p < T
  · simp [hp, add_comm]
  · have hpd : p ∉ d.factorization.support := by
      rw [Nat.support_factorization]
      exact fun h => hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
        (Nat.dvd_of_mem_primeFactors h)).trans_lt hdT)
    simp [hp, Finsupp.notMem_support_iff.mp hpd]

theorem smoothPart_smoothPart {M T v : ℕ} (hMT : M ≤ T) :
    smoothPart M (smoothPart T v) = smoothPart M v := by
  apply Nat.eq_of_factorization_eq (smoothPart_pos _ _).ne' (smoothPart_pos _ _).ne'
  intro p
  simp only [smoothPart_factorization]
  by_cases hp : p < M
  · simp [hp, hp.trans_le hMT]
  · simp [hp]

theorem smoothPart_cutoff_dvd {M T v : ℕ} (hMT : M ≤ T) :
    smoothPart M v ∣ smoothPart T v := by
  rw [← smoothPart_smoothPart (v := v) hMT]
  exact smoothPart_dvd _ _

/-- Lowering the cutoff above the value of the original smooth part retains
every prime power. -/
theorem smoothPart_eq_of_lt_cutoff {M T v : ℕ} (hMT : M ≤ T)
    (hsmall : smoothPart T v < M) : smoothPart M v = smoothPart T v := by
  rw [← smoothPart_smoothPart (v := v) hMT]
  have hv := (smoothPart_pos T v).ne'
  exact Nat.dvd_antisymm (smoothPart_dvd _ _)
    (dvd_smoothPart hv hv dvd_rfl fun _ hp => (Nat.le_of_mem_primeFactors hp).trans_lt hsmall)

theorem label_quotientRow_eq {n T d : ℕ} (hd : 0 < d) (hdT : d < T)
    (i : Fin (quotientLength n T d)) :
    label n T (quotientRow n T d hd i) = d * smoothPart T (n / d + (i.val + 1)) := by
  have hv : n / d + (i.val + 1) ≠ 0 := by
    rw [← Nat.add_assoc]
    exact Nat.succ_ne_zero _
  rw [label, quotientRow_value, smoothPart_mul_of_lt hd.ne' hdT hv]

/-- On a parent row of label at most the parent length, all quotient prime
powers are retained at the strict cutoff one above the floor length. -/
theorem label_quotientRow_eq_succ_of_le {n T d : ℕ} (hd : 1 < d) (hdT : d < T)
    (i : Fin (quotientLength n T d)) (hi : label n T (quotientRow n T d (by omega) i) ≤ T) :
    label n T (quotientRow n T d (by omega) i) =
      d * smoothPart (T / d + 1) (n / d + (i.val + 1)) := by
  have hd' : 0 < d := by omega
  rw [label_quotientRow_eq hd' hdT] at hi ⊢
  have hsmall := (Nat.le_div_iff_mul_le hd').mpr (by simpa [Nat.mul_comm] using hi)
  have hcut := Nat.div_lt_self (show 0 < T by omega) hd
  rw [smoothPart_eq_of_lt_cutoff hcut (Nat.lt_succ_of_le hsmall)]

theorem mul_label_dvd_parent {n T d M : ℕ} (hd : 0 < d) (hdT : d < T)
    (hM : M ≤ quotientLength n T d) (i : Fin M) :
    d * label (n / d) M i ∣ label n T (quotientRow n T d hd (Fin.castLE hM i)) := by
  rw [label_quotientRow_eq hd hdT]
  exact mul_dvd_mul_left d (smoothPart_cutoff_dvd (hM.trans (quotientLength_le _ _ _ hd)))

/-- A quotient label is recovered from its parent label by removing the divisor
and keeping exactly the prime powers below the quotient cutoff. -/
theorem recover_quotient_label {n T d M : ℕ} (hd : 0 < d) (hdT : d < T)
    (hM : M ≤ quotientLength n T d) (i : Fin M) :
    smoothPart M (label n T (quotientRow n T d hd (Fin.castLE hM i)) / d) =
      label (n / d) M i := by
  rw [label_quotientRow_eq hd hdT, Nat.mul_comm d, Nat.mul_div_cancel _ hd]
  exact smoothPart_smoothPart (hM.trans (quotientLength_le _ _ _ hd))

/-- Distinct quotient labels are bounded by the distinct parent labels on the
corresponding initial segment of the progression. -/
theorem distinctCount_prefix_le_image {n T d M : ℕ} (hd : 0 < d) (hdT : d < T)
    (hM : M ≤ quotientLength n T d) :
    distinctCount (n / d) M ≤
      (Finset.univ.image (fun i : Fin M => label n T (quotientRow n T d hd (Fin.castLE hM i)))).card := by
  let parentLabel (i : Fin M) := label n T (quotientRow n T d hd (Fin.castLE hM i))
  let recover (y : ℕ) := smoothPart M (y / d)
  have hrecovery : label (n / d) M = recover ∘ parentLabel :=
    funext fun i => (recover_quotient_label hd hdT hM i).symm
  rw [distinctCount, hrecovery, ← Finset.image_image]
  exact Finset.card_image_le

/-- The quotient interval of floor length has at most the number of distinct
parent labels on multiples of the divisor. -/
theorem distinctCount_restrict_le {n T d : ℕ} (hd : 0 < d) (hdT : d < T) :
    distinctCount (n / d) (T / d) ≤
      (((Finset.univ : Finset (Fin T)).filter (fun r => d ∣ n + (r.val + 1))).image
        (label n T)).card := by
  let hM := div_le_quotientLength n T d hd
  refine (distinctCount_prefix_le_image hd hdT hM).trans (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  let r := quotientRow n T d hd (Fin.castLE hM i)
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, (mem_range_quotientRow_iff n T d hd r).mp ⟨_, rfl⟩⟩)

end Erdos461.NormalizationRestriction

module

public import Mathlib

public section

/-!
# Finite counting in the exceptional-position argument for Erdős Problem 461

These lemmas formalize the deficient-index and optional-prime-choice steps in
`docs/461/gap-escape-crowding.md`, §§2–3, including the bound that keeps the
auxiliary progression long. The probabilistic profile bound and the harmonic
sums used in that argument are separate inputs.
-/

open scoped BigOperators
open Finset

namespace Erdos461

/-- With no deficient index, the product of the available choices grows at
least as fast as `(G/2)^(2^l-1)`. The last count can be the count of inactive
actual marks, since it does not occur in any product. -/
theorem exists_deficient_index (m : ℕ) (G : ℝ) (N u : ℕ → ℝ)
    (hG : 2 ≤ G) (hu : ∀ k < m, u k ≤ G / 2)
    (hterminal : N m ≤ 2 * (G / 2) ^ (2 ^ m : ℕ)) :
    ∃ l ≤ m, N l ≤ G * ∏ k ∈ range l, (1 + N k - u k) := by
  classical
  let B (l : ℕ) := ∏ k ∈ range l, (1 + N k - u k)
  by_contra! h
  have hlarge : ∀ l ≤ m, (G / 2) ^ (2 ^ l - 1 : ℕ) ≤ B l := by
    intro l
    induction l with
    | zero => simp [B]
    | succ l ih =>
      intro hl
      have hlm : l ≤ m := by omega
      have hG' : 1 ≤ G / 2 := by linarith
      have hB : (G / 2) ^ (2 ^ l - 1 : ℕ) ≤ B l := ih hlm
      have hB1 : 1 ≤ B l :=
        (one_le_pow₀ hG').trans hB
      have hn : G * B l < N l := h l hlm
      have hGN : G ≤ G * B l := le_mul_of_one_le_right (by linarith) hB1
      have hfactor : G / 2 * B l ≤ 1 + N l - u l := by
        linarith [hu l (by omega)]
      have he : (2 ^ (l + 1) - 1 : ℕ) =
          (2 ^ l - 1) + (1 + (2 ^ l - 1)) := by
        rw [pow_succ]
        have hp : 0 < (2 : ℕ) ^ l := by positivity
        omega
      unfold B
      rw [he, pow_add, pow_add, pow_one, prod_range_succ]
      gcongr
      exact (mul_le_mul_of_nonneg_left hB (by linarith)).trans hfactor
  have he : (2 ^ m : ℕ) = 1 + (2 ^ m - 1) := by
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hmul : 2 * (G / 2) ^ (2 ^ m : ℕ) ≤ G * B m := by
    calc
      2 * (G / 2) ^ (2 ^ m : ℕ) = G * (G / 2) ^ (2 ^ m - 1 : ℕ) := by
        conv_lhs => rw [he, pow_add, pow_one]
        ring
      _ ≤ G * B m := by gcongr; exact hlarge m le_rfl
  exact (not_lt_of_ge (hterminal.trans hmul)) (h m le_rfl)

/-- The least deficient index may be fixed before counting possible choices. -/
theorem exists_first_deficient_index (m : ℕ) (G : ℝ) (N u : ℕ → ℝ)
    (hG : 2 ≤ G) (hu : ∀ k < m, u k ≤ G / 2)
    (hterminal : N m ≤ 2 * (G / 2) ^ (2 ^ m : ℕ)) :
    ∃ l ≤ m, N l ≤ G * (∏ k ∈ range l, (1 + N k - u k)) ∧
      ∀ k < l, G * (∏ j ∈ range k, (1 + N j - u j)) < N k := by
  classical
  let H := exists_deficient_index m G N u hG hu hterminal
  refine ⟨Nat.find H, (Nat.find_spec H).1, (Nat.find_spec H).2, ?_⟩
  intro k hk
  have hfind : Nat.find H ≤ m := (Nat.find_spec H).1
  exact lt_of_not_ge fun hd =>
    Nat.find_min H hk ⟨hk.le.trans hfind, hd⟩

/-- The finite set of products formed by choosing one eligible prime or the
empty choice in each of the earlier shells. The number `1` records an empty
choice. -/
def shellSwapProducts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset fun j => insert 1 (S j)).image fun c => ∏ j, c j

/-- The optional choices give distinct integers by primality and disjointness
of the shells. -/
theorem card_shellSwapProducts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (hprime : ∀ j p, p ∈ S j → p.Prime)
    (hdisj : ∀ j k p, p ∈ S j → p ∈ S k → j = k) :
    (shellSwapProducts S).card = ∏ j, (1 + (S j).card) := by
  classical
  have hone : ∀ j, 1 ∉ S j := fun j hj => (hprime j 1 hj).ne_one rfl
  have recover {a b : ι → ℕ}
      (ha : ∀ j, a j ∈ insert 1 (S j)) (hb : ∀ j, b j ∈ insert 1 (S j))
      (hp : (∏ j, a j) = ∏ j, b j) {j : ι} (hj : a j ∈ S j) : a j = b j := by
    have haj := hprime j (a j) hj
    by_contra hne
    have hcoprime : Nat.Coprime (a j) (∏ k, b k) :=
      Nat.coprime_fintype_prod_right_iff.mpr fun k => by
        rcases mem_insert.mp (hb k) with h | h
        · simp [h]
        · refine haj.coprime_iff_not_dvd.mpr fun hdiv => ?_
          have he : a j = b k := (hprime k (b k) h).eq_one_or_self_of_dvd _ hdiv
            |>.resolve_left haj.ne_one
          have hjk : j = k := hdisj j k (a j) hj (he ▸ h)
          exact hne (hjk ▸ he)
    have hd : a j ∣ (∏ k, a k) := Finset.dvd_prod_of_mem a (mem_univ j)
    exact (haj.coprime_iff_not_dvd.mp hcoprime) (hp ▸ hd)
  have hi : Set.InjOn (fun c : ι → ℕ => ∏ j, c j)
      (Fintype.piFinset fun j => insert 1 (S j) : Finset (ι → ℕ)) := by
    intro a ha b hb hp
    have ha' := Fintype.mem_piFinset.mp ha
    have hb' := Fintype.mem_piFinset.mp hb
    funext j
    rcases mem_insert.mp (ha' j) with h | h
    · rcases mem_insert.mp (hb' j) with hb1 | hbP
      · exact h.trans hb1.symm
      · exact (recover hb' ha' hp.symm hbP).symm
    · exact recover ha' hb' hp h
  unfold shellSwapProducts
  rw [Finset.card_image_iff.mpr hi, Fintype.card_piFinset]
  simp [card_insert_of_notMem, hone, Nat.add_comm]

/-- Every product of optional choices is coprime to the retained divisor (b)
when the eligible primes were chosen outside it. -/
theorem coprime_of_mem_shellSwapProducts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset ℕ} {a b : ℕ} (ha : a ∈ shellSwapProducts S)
    (hb : ∀ j p, p ∈ S j → Nat.Coprime b p) :
    Nat.Coprime b a := by
  obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro j
  rcases mem_insert.mp (Fintype.mem_piFinset.mp hc j) with h | h
  · simp [h]
  · exact hb j _ h

/-- If shells are at least three apart, the sum of one chosen log-size from
each earlier shell is less than half the bottom of the current shell. -/
theorem shellSwap_log_sum_lt (l : ℕ) (r x : ℕ → ℝ)
    (hgap : ∀ j < l, r j + 3 ≤ r (j + 1))
    (hx : ∀ j < l, x j ≤ Real.exp (r j + 1)) :
    (∑ j ∈ range l, x j) < Real.exp (r l) / 2 := by
  induction l with
  | zero => simpa using (Real.exp_pos (r 0))
  | succ l ih =>
    have hh : ∀ j < l, j < l + 1 := fun _ h => h.trans l.lt_succ_self
    have hs := ih (fun j hj => hgap j (hh j hj)) (fun j hj => hx j (hh j hj))
    rw [sum_range_succ]
    calc
      (∑ j ∈ range l, x j) + x l < Real.exp (r l) / 2 + Real.exp (r l + 1) :=
        add_lt_add_of_lt_of_le hs (hx l l.lt_succ_self)
      _ ≤ Real.exp (r l + 3) / 2 := by
        rw [Real.exp_add, Real.exp_add]
        have he : 2 < Real.exp (1 : ℝ) := by
          simpa using Real.exp_one_gt_two
        have hpos := Real.exp_pos (r l)
        have h3 : Real.exp (3 : ℝ) = Real.exp (1 : ℝ) ^ 3 := by
          rw [← Real.exp_natCast_mul]
          norm_num
        rw [h3]
        have hsq : 4 ≤ Real.exp (1 : ℝ) ^ 2 := by nlinarith
        have hcube : 1 + 2 * Real.exp (1 : ℝ) ≤ Real.exp (1 : ℝ) ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (Real.exp_pos 1).le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hcube) hpos.le]
      _ ≤ Real.exp (r (l + 1)) / 2 := by
        gcongr
        exact hgap l l.lt_succ_self

/-- After cancellation within each possible choice of the removed prime,
replace the count of those choices by the product count of auxiliary
progressions. This is display (4) of the crowding proof. -/
theorem shell_cancellation_bound (choices : Finset ℕ) (f : ℕ → ℝ)
    {G P : ℝ} (hP : 0 ≤ P) {B : Finset ℕ}
    (hcard : (choices.card : ℝ) ≤ G * B.card)
    (hcancel : ∀ z ∈ choices, |f z| ≤ P) :
    |∑ z ∈ choices, f z| ≤ G * ∑ _ ∈ B, P := by
  calc
    |∑ z ∈ choices, f z| ≤ ∑ z ∈ choices, |f z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ choices, P := sum_le_sum hcancel
    _ = (choices.card : ℝ) * P := by simp
    _ ≤ G * ∑ _ ∈ B, P := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard hP

/-- Sum the local cancellation bound over rows and then over auxiliary
divisors. The only analytic input here is the upper bound for the sum of
`P` on each progression of multiples of `b * a`, as in display (5). -/
theorem shell_cancellation_sum_le {ι : Type*} (I : Finset ι)
    (X : ι → ℕ) (choices swaps : ι → Finset ℕ) (A : Finset ℕ)
    (P : ι → ℝ) (f : ι → ℕ → ℝ) (b : ℕ) {G C : ℝ} (hG : 0 ≤ G)
    (hP : ∀ i ∈ I, 0 ≤ P i)
    (hcard : ∀ i ∈ I, ((choices i).card : ℝ) ≤ G * (swaps i).card)
    (hcancel : ∀ i ∈ I, ∀ z ∈ choices i, |f i z| ≤ P i)
    (hsubset : ∀ i ∈ I, swaps i ⊆ A)
    (hdiv : ∀ i ∈ I, ∀ a ∈ swaps i, b * a ∣ X i)
    (hprog : ∀ a ∈ A, (∑ i ∈ I.filter (fun i => b * a ∣ X i), P i) ≤
      C / ((b : ℝ) * a)) :
    |∑ i ∈ I, ∑ z ∈ choices i, f i z| ≤
      (G * (C / (b : ℝ))) * ∑ a ∈ A, (a : ℝ)⁻¹ := by
  classical
  have hswap i (hi : i ∈ I) :
      ∑ _ ∈ swaps i, P i = ∑ a ∈ A, if a ∈ swaps i then P i else 0 := by
    rw [← sum_filter]
    have heq : A.filter (fun a => a ∈ swaps i) = swaps i := by
      ext a
      simp only [mem_filter]
      exact ⟨And.right, fun ha => ⟨hsubset i hi ha, ha⟩⟩
    rw [heq]
  calc
    |∑ i ∈ I, ∑ z ∈ choices i, f i z| ≤ ∑ i ∈ I, |∑ z ∈ choices i, f i z| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, G * ∑ _ ∈ swaps i, P i := by
      exact sum_le_sum fun i hi =>
        shell_cancellation_bound (choices i) (f i) (hP i hi) (hcard i hi) (hcancel i hi)
    _ = ∑ i ∈ I, G * ∑ a ∈ A, if a ∈ swaps i then P i else 0 :=
      sum_congr rfl fun i hi => by rw [hswap i hi]
    _ = G * ∑ a ∈ A, ∑ i ∈ I, if a ∈ swaps i then P i else 0 := by
      rw [← mul_sum]
      congr 1
      exact sum_comm
    _ ≤ G * ∑ a ∈ A, C / ((b : ℝ) * a) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) hG
      refine le_trans ?_ (hprog a ha)
      rw [sum_filter]
      refine sum_le_sum fun i hi => ?_
      by_cases h : a ∈ swaps i
      · simp [h, hdiv i hi a h]
      · by_cases h' : b * a ∣ X i
        · simp [h, h', hP i hi]
        · simp [h, h']
    _ = (G * (C / (b : ℝ))) * ∑ a ∈ A, (a : ℝ)⁻¹ := by
      simp [mul_sum, div_eq_mul_inv, mul_assoc, mul_comm]

/-- Density persists along the mesh after strong onset. The feedback
hypothesis says that a weakly dense mesh point has generated many new actual
marks by the time the scale index has grown by a factor (1+2eta).
The feedback comes from the typical occupied shells and absence of failure
at the starting point. -/
theorem weakly_dense_from_onset (scale actual : ℕ → ℝ) (onset : ℕ)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hsmall : (1 + δ / 2) * (1 + 2 * η) ≤ 1 + δ)
    (hscale_pos : ∀ k, 0 < scale k)
    (hscale : Monotone scale) (hactual : Monotone actual)
    (hmesh : ∀ k, scale (k+1) ≤ (1 + η / 50) * scale k)
    (honset : (1 + δ) * scale onset ≤ actual onset)
    (hfeedback : ∀ j k, (1 + δ / 2) * scale j ≤ actual j →
      (1 + 2 * η) * scale j ≤ scale k → Real.exp (100 * scale j) ≤ actual k)
    (hexp : ∀ j, onset ≤ j →
      (1 + δ / 2) * ((1 + 3 * η) * scale j) ≤ Real.exp (100 * scale j)) :
    ∀ k, onset ≤ k → (1 + δ / 2) * scale k ≤ actual k := by
  have hδ0 : 0 ≤ 1 + δ / 2 := by linarith
  have hstep : (1 + 2 * η) * (1 + η / 50) ≤ 1 + 3 * η := by
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases nearly : scale k < (1 + 2 * η) * scale onset
    · calc
        (1 + δ / 2) * scale k ≤ (1 + δ / 2) * ((1 + 2 * η) * scale onset) :=
          mul_le_mul_of_nonneg_left nearly.le hδ0
        _ ≤ (1 + δ) * scale onset := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsmall (hscale_pos onset).le
        _ ≤ actual k := honset.trans (hactual hk)
    · have htarget : (1 + 2 * η) * scale onset ≤ scale k := le_of_not_gt nearly
      have hEx : ∃ l, scale k < (1 + 2 * η) * scale l :=
        ⟨k, by nlinarith [mul_pos hη (hscale_pos k)]⟩
      classical
      let p := Nat.find hEx
      have hp_spec : scale k < (1 + 2 * η) * scale p := Nat.find_spec hEx
      have hp_le : p ≤ k := Nat.find_min' hEx (by nlinarith [mul_pos hη (hscale_pos k)])
      have hp_after : onset < p := by
        by_contra! h
        have hm := mul_le_mul_of_nonneg_left (hscale h) (show 0 ≤ 1+2*η by linarith)
        linarith
      let j := p - 1
      have hj : onset ≤ j := by dsimp [j]; omega
      have hjp : j + 1 = p := by dsimp [j]; omega
      have hjlt : j < k := by omega
      have hj_spec : (1 + 2 * η) * scale j ≤ scale k :=
        le_of_not_gt (Nat.find_min hEx (show j < p by omega))
      have hjweak := ih j hjlt hj
      have hnear : scale k ≤ (1+3*η) * scale j := by
        calc
          scale k ≤ (1 + 2 * η) * scale p := hp_spec.le
          _ ≤ (1 + 2 * η) * ((1 + η / 50) * scale j) := by
            rw [← hjp]
            exact mul_le_mul_of_nonneg_left (hmesh j) (by linarith)
          _ ≤ (1 + 3 * η) * scale j := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hstep (hscale_pos j).le
      exact (mul_le_mul_of_nonneg_left hnear hδ0).trans
        ((hexp j hj).trans (hfeedback j k hjweak hj_spec))


open Filter Topology

/-- The per-mesh bound from the crowding proof is summable. Consequently the
sum over any finite collection of mesh indices above a cutoff tending to
infinity tends to zero. The coefficient and decay rate may depend on the
fixed test function and parameters. -/
theorem crowding_mesh_sum_tendsto_zero
    (mesh : ℕ → Finset ℕ) (cutoff : ℕ → ℕ) (mass : ℕ → ℕ → ℝ)
    (degree : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hcut : Tendsto cutoff atTop atTop)
    (hmesh : ∀ n j, j ∈ mesh n → cutoff n ≤ j)
    (hbound : ∀ n j, j ∈ mesh n →
      |mass n j| ≤ C * (j : ℝ) ^ degree * Real.exp (-c * j)) :
    Tendsto (fun n => ∑ j ∈ mesh n, mass n j) atTop (𝓝 0) := by
  let w (j : ℕ) : ℝ := C * ((j : ℝ) ^ degree * Real.exp (-c) ^ j)
  have hw : Summable w :=
    (summable_pow_mul_geometric_of_norm_lt_one degree
      (by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)))).mul_left C
  have hw₀ (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have htail : Tendsto (fun n => (∑' j, w j) - ∑ j ∈ range (cutoff n), w j)
      atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := ∑' j, w j)).sub
      (hw.hasSum.tendsto_sum_nat.comp hcut)
    simpa [Function.comp_def] using hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun n => abs_nonneg _) _ htail
  intro n
  have hd : Disjoint (mesh n) (range (cutoff n)) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    exact (not_lt_of_ge (hmesh n j hj)) (mem_range.mp hj')
  calc
    |∑ j ∈ mesh n, mass n j| ≤ ∑ j ∈ mesh n, |mass n j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ mesh n, w j := by
      refine sum_le_sum fun j hj => ?_
      simpa [w, ← neg_mul, Real.exp_mul_natCast, mul_assoc] using hbound n j hj
    _ ≤ (∑' j, w j) - ∑ j ∈ range (cutoff n), w j := by
      have hsum := hw.sum_le_tsum ((mesh n) ∪ range (cutoff n)) (fun j _ => hw₀ j)
      rw [sum_union hd] at hsum
      linarith

end Erdos461

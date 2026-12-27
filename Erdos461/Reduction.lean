module

public import Erdos461.CapturePrimeBounds
public import Erdos461.CapturePrimeRanges
public import Erdos461.PrimeHitMoments
public import Erdos461.SmoothProfiles

/-!
# Gap escape for the selected divisor family

The finite capture estimate and the profile exhaustion argument apply to the
same selected family. The remaining asymptotic estimates are explicit.
-/

open Filter Set
open scoped Topology

namespace Erdos461

@[expose] public section

/-- Mass of ordinary incidences omitted by the divisor selection. -/
noncomputable def discardedCaptureMass (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (M : ℝ) : ℝ :=
  let F := transferDivisorFamily P n T classOf
  let E := enlargedTransferDivisorFamily P n T classOf
  E.mass (gapScale T) (Icc (-M) 0) (fun j => ¬E.exceptional j ∧ j ∉ F.pool)

noncomputable def captureLoss (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (M R : ℝ) : ℝ :=
  discardedCaptureMass P n T classOf M +
    rowProbability T (fun i => label n T i ≤ T ∧
      R * gapScale T < Real.log (smallPart (gapScale T) (label n T i))) +
    rowProbability T (missesPrimes n T (P.captureP T)) +
    rowProbability T (missesPrimes n T (P.captureQ T))

/-- Capture loss from the divisor selection and the two distinguished prime
sets. The small-part contribution is bounded separately. -/
noncomputable def remainingCaptureLoss (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (M : ℝ) : ℝ :=
  discardedCaptureMass P n T classOf M +
    rowProbability T (missesPrimes n T (P.captureP T)) +
    rowProbability T (missesPrimes n T (P.captureQ T))

/-- Under the selected profile estimates and an arbitrarily small capture
loss, the normalized sequence has gaps escaping the scale `gapScale T`. -/
theorem gapEscapes_of_transfer_and_capture {n T : ℕ → ℕ} (hN : Normalized n T)
    (inputs : ∀ K ε : ℝ, 0 < K → 0 < ε →
      ∃ (P : ℕ → TransferParams) (classOf : ∀ k, DivisorIncidence (T k) → ExceptionalClass)
        (C c R : ℝ), 0 ≤ C ∧ 0 < c ∧ 0 < R ∧
        ProfileEstimates (fun k => transferDivisorFamily (P k) (n k) (T k) (classOf k))
          (fun k => gapScale (T k)) C c ∧
        (∀ᶠ k in atTop, (P k).a < (1 / 3) * Real.exp (-(P k).lambda)) ∧
        ∀ᶠ k in atTop, captureLoss (P k) (n k) (T k) (classOf k) (K + R) R ≤ ε) :
    GapEscapes n T := by
  have hA := (gapScale_tendsto_atTop hN.1).eventually (eventually_gt_atTop (0 : ℝ))
  apply gapEscapes_of_divisor_estimates hA
  intro K ε hK hε
  obtain ⟨P, cl, C, c, R, hC, hc, hR, hp, hrange, hloss⟩ :=
    inputs K (ε / 2) hK (by positivity)
  refine ⟨_, C, c, K + R, hC, hc, by positivity, hp, ?_⟩
  have hT := hN.1.eventually (eventually_gt_atTop (1 : ℕ))
  have he := (exceptional_probability_tendsto_zero hN.2.1).eventually_lt_const
    (show 0 < ε / 4 by positivity)
  have hs := (ordinary_largeSquare_probability_tendsto_zero (n := n) hN.1).eventually_lt_const
    (show 0 < ε / 4 by positivity)
  filter_upwards [hA, hT, hrange, hloss, he, hs] with k ha ht hr hl hk hsq
  have h := (P k).selected_small_gap_probability_le (n k) (T k) (cl k) ht hr ha K R
  dsimp [captureLoss, discardedCaptureMass] at hl
  unfold ordinaryProfile
  linarith

/-- The small prime powers contribute arbitrarily little after choosing a
fixed large cutoff multiple. Transfer and the remaining capture estimate
must therefore be supplied on each fixed window. -/
theorem gapEscapes_of_transfer_and_remaining_capture {n T : ℕ → ℕ} (hN : Normalized n T)
    (inputs : ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ (P : ℕ → TransferParams) (classOf : ∀ k, DivisorIncidence (T k) → ExceptionalClass)
        (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
        ProfileEstimates (fun k => transferDivisorFamily (P k) (n k) (T k) (classOf k))
          (fun k => gapScale (T k)) C c ∧
        (∀ᶠ k in atTop, (P k).a < (1 / 3) * Real.exp (-(P k).lambda)) ∧
        ∀ᶠ k in atTop, remainingCaptureLoss (P k) (n k) (T k) (classOf k) M ≤ ε) :
    GapEscapes n T := by
  apply gapEscapes_of_transfer_and_capture hN
  intro K ε hK hε
  let R := 10 / ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbound : 5 / R = ε / 2 := by dsimp [R]; field_simp; norm_num
  obtain ⟨P, cl, C, c, hC, hc, hProfile, hRange, hLoss⟩ :=
    inputs (K + R) (ε / 2) (add_pos hK hR) (by positivity)
  refine ⟨P, cl, C, c, R, hC, hc, hR, hProfile, hRange, ?_⟩
  filter_upwards [hLoss, eventually_ordinary_smallPart_probability_le (n := n) hN.1 hR]
    with j hl hs
  rw [hRbound] at hs
  dsimp only [remainingCaptureLoss] at hl
  dsimp only [captureLoss]
  linarith

private theorem missesPrimes_le_of_mass_lower_bound (n T : ℕ) (S : Finset ℕ)
    (hT : 0 < T) (hS : ∀ p ∈ S, p.Prime ∧ p < T)
    {B : ℝ} (hB : 1 ≤ B) (hMass : B ≤ ∑ p ∈ S, 1 / (p : ℝ))
    (hSize : (S.card : ℝ) ^ 2 / T ≤ 1) :
    rowProbability T (missesPrimes n T S) ≤ 4 / B := by
  let μ := ∑ p ∈ S, 1 / (p : ℝ)
  have hμ : 0 < μ := by linarith
  have h := missesPrimes_probability_le_reciprocal_mass n T S hT hS hμ
  change _ ≤ (μ + 3 * (S.card : ℝ) ^ 2 / T) / μ ^ 2 at h
  calc
    _ ≤ (μ + 3 * (S.card : ℝ) ^ 2 / T) / μ ^ 2 := h
    _ ≤ (4 * μ) / μ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg μ)
      rw [mul_div_assoc]
      linarith
    _ = 4 / μ := by field_simp
    _ ≤ 4 / B := div_le_div_of_nonneg_left (by positivity) (by linarith) hMass

/-- Capture from the profile and discarded mass, with explicit cardinality
and reciprocal mass estimates for the distinguished sets. -/
theorem gapEscapes_of_transfer_and_discarded_mass {n T : ℕ → ℕ} (hN : Normalized n T)
    (inputs : ∀ M ε B : ℝ, 0 < M → 0 < ε → 1 ≤ B →
      ∃ (P : ℕ → TransferParams) (classOf : ∀ k, DivisorIncidence (T k) → ExceptionalClass)
        (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
        ProfileEstimates (fun k => transferDivisorFamily (P k) (n k) (T k) (classOf k))
          (fun k => gapScale (T k)) C c ∧
        (∀ᶠ k in atTop, (P k).a < (1 / 3) * Real.exp (-(P k).lambda)) ∧
        (∀ᶠ k in atTop, discardedCaptureMass (P k) (n k) (T k) (classOf k) M ≤ ε) ∧
        ∀ᶠ k in atTop, ∀ S ∈ ({(P k).captureP (T k), (P k).captureQ (T k)} :
          Finset (Finset ℕ)),
          (∀ p ∈ S, p.Prime ∧ p < T k) ∧ B ≤ ∑ p ∈ S, 1 / (p : ℝ) ∧
          (S.card : ℝ) ^ 2 / T k ≤ 1) :
    GapEscapes n T := by
  apply gapEscapes_of_transfer_and_remaining_capture hN
  intro M ε hM hε
  let B := max 1 (16 / ε)
  have hB : 1 ≤ B := le_max_left _ _
  have he : 4 / B ≤ ε / 4 := by
    have hpos : 0 < 16 / ε := by positivity
    calc
      4 / B ≤ 4 / (16 / ε) := div_le_div_of_nonneg_left (by positivity) hpos (le_max_right _ _)
      _ = ε / 4 := by field_simp; ring
  obtain ⟨P, cl, C, c, hC, hc, hProfile, hRange, hGuard, hSets⟩ :=
    inputs M (ε / 2) B hM (by positivity) hB
  refine ⟨P, cl, C, c, hC, hc, hProfile, hRange, ?_⟩
  filter_upwards [hN.1.eventually_gt_atTop 0, hGuard, hSets] with j hj hg hs
  dsimp only [remainingCaptureLoss]
  have hP := hs ((P j).captureP (T j)) (Finset.mem_insert_self _ _)
  have hQ := hs ((P j).captureQ (T j)) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hp := missesPrimes_le_of_mass_lower_bound (n j) (T j) _ hj hP.1 hB hP.2.1 hP.2.2
  have hq := missesPrimes_le_of_mass_lower_bound (n j) (T j) _ hj hQ.1 hB hQ.2.1 hQ.2.2
  linarith

/-- The size and reciprocal mass of the actual distinguished prime sets
discharge the prime-hit requirements. The profile and omitted incidence
estimates for the selected family remain as hypotheses. -/
theorem gapEscapes_of_selected_profile_and_discarded_mass {n T : ℕ → ℕ}
    (hN : Normalized n T)
    (inputs : ∀ M ε mass : ℝ, 0 < M → 0 < ε → 4 ≤ mass →
      ∃ (a τ : ℝ) (good : ℕ → ℕ → ℕ → Prop)
        (classOf : ∀ k, DivisorIncidence (T k) → ExceptionalClass) (C c : ℝ),
        0 < a ∧ a < (1 / 3) * Real.exp (-mass) ∧ 0 ≤ C ∧ 0 < c ∧
        let P (k : ℕ) : TransferParams := ⟨mass, a, τ, good k⟩
        ProfileEstimates (fun k => transferDivisorFamily (P k) (n k) (T k) (classOf k))
          (fun k => gapScale (T k)) C c ∧
        ∀ᶠ k in atTop, discardedCaptureMass (P k) (n k) (T k) (classOf k) M ≤ ε) :
    GapEscapes n T := by
  classical
  apply gapEscapes_of_transfer_and_discarded_mass hN
  intro M ε B hM hε hB
  let mass := B + 4
  have hMass : 4 ≤ mass := by dsimp [mass]; linarith
  have hMassPos : 0 < mass := by linarith
  have hBelowMass : B < mass := by dsimp [mass]; linarith
  obtain ⟨a, τ, good, cl, C, c, ha, haMass, hC, hc, hProfile, hGuard⟩ :=
    inputs M ε mass hM hε hMass
  let P (k : ℕ) : TransferParams := ⟨mass, a, τ, good k⟩
  let D := P 0
  have ha₁ : a ≤ 1 / 3 := haMass.le.trans (mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (by linarith)))
  have haD : D.a < 1 := ha₁.trans_lt (by norm_num)
  refine ⟨P, cl, C, c, hC, hc, hProfile, Eventually.of_forall (fun _ => haMass), hGuard, ?_⟩
  have hp := (D.tendsto_captureP_reciprocal_mass hMassPos).comp hN.1
  have hq := (D.tendsto_captureQ_reciprocal_mass ha haD hMassPos).comp hN.1
  have hp' := (D.tendsto_captureP_card_sq_div).comp hN.1
  have hq' := (D.tendsto_captureQ_card_sq_div ha₁).comp hN.1
  filter_upwards [(tendsto_order.mp hp).1 B hBelowMass, (tendsto_order.mp hq).1 B hBelowMass,
    hp'.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    hq'.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with j hpm hqm hps hqs
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS
  · rw [TransferParams.captureP_congr (D := P j) (E := D) (T j) rfl]
    refine ⟨fun p hp => ⟨D.captureP_prime hp, ?_⟩, ?_, hps.le⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    · simpa only [one_div, Function.comp_apply] using hpm.le
  · obtain rfl := Finset.mem_singleton.mp hS
    rw [TransferParams.captureQ_congr (D := P j) (E := D) (T j) rfl rfl]
    refine ⟨fun p hp => ⟨D.captureQ_prime hp, ?_⟩, ?_, hqs.le⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    · simpa only [one_div, Function.comp_apply] using hqm.le

end

end Erdos461

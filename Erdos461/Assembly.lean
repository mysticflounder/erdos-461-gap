module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exhaustion of the divisor incidence profile

The limit argument in §3 of docs/461/gap-escape.md. The transfer,
subsequence extraction, sparse estimate and shift estimate enter as explicit
hypotheses on interval masses.
-/

open Filter Set
open scoped Topology

namespace Erdos461

public section

/-- Combine the transfer and shift bounds to show that ordinary rows have
vanishing mass in every fixed window below zero, including its endpoints. -/
theorem ordinary_mass_tendsto_zero
    (all failed early late ordinary : ℕ → Set ℝ → ℝ)
    (C c : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hallOpen : ∀ a b : ℝ, a < b → b < c →
      Tendsto (fun n => all n (Ioo a b)) atTop (𝓝 (C * (b - a))))
    (hallClosed : ∀ a b : ℝ, a < b → b < c →
      Tendsto (fun n => all n (Icc a b)) atTop (𝓝 (C * (b - a))))
    (hfailed : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧ ∃ β : ℝ, β ∈ Icc 0 C ∧
        ∀ a b : ℝ, a < b → b < c →
          Tendsto (fun n => failed (σ (ρ n)) (Ioo a b)) atTop (𝓝 (β * (b - a))))
    (hlate : ∀ a b : ℝ, a < b → b < c →
      Tendsto (fun n => late n (Ioo a b)) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, ∀ (a b : ℝ), 0 < a → a < b → b < c →
      all n (Ioo a b) = failed n (Ioo a b) + early n (Ioo a b) + late n (Ioo a b))
    (hshift : ∀ (σ : ℕ → ℕ) (θ : ℝ), Tendsto σ atTop atTop →
      (∀ a b : ℝ, 0 < a → a < b → b < c →
        Tendsto (fun n => early (σ n) (Ioo a b)) atTop (𝓝 (θ * (b - a)))) →
      ∀ a b : ℝ, a < b → b < 0 → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n in atTop, θ * (b - a) - δ < early (σ n) (Ioo a b))
    (hneg : ∀ n (a b : ℝ), a < b → b < 0 →
      ordinary n (Ioo a b) + failed n (Ioo a b) + early n (Ioo a b) ≤ all n (Ioo a b))
    (hcover : ∀ n (M u : ℝ), 0 < u → u < M →
      ordinary n (Icc (-M) 0) ≤ ordinary n (Ioo (-M - 1) (-u)) + all n (Icc (-u) 0))
    (hnonneg : ∀ n S, 0 ≤ ordinary n S) (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n => ordinary n (Icc (-M) 0)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto (fun σ hσ => ?_)
  obtain ⟨ρ, hρ, β, _, hβ⟩ := hfailed σ hσ
  let f := σ ∘ ρ
  have hf : Tendsto f atTop atTop := hσ.comp hρ
  have hH : ∀ a b : ℝ, 0 < a → a < b → b < c →
      Tendsto (fun n => early (f n) (Ioo a b)) atTop (𝓝 ((C - β) * (b - a))) := by
    intro a b ha hab hb
    have h₁ := (hallOpen a b hab hb).comp hf
    have h₂ := hβ a b hab hb
    have h₃ := (hlate a b hab hb).comp hf
    have heq : ∀ᶠ n in atTop, early (f n) (Ioo a b) =
        ((fun k => all k (Ioo a b)) ∘ f) n - failed (σ (ρ n)) (Ioo a b) -
          ((fun k => late k (Ioo a b)) ∘ f) n := by
      filter_upwards [hf.eventually hpos] with n hn
      change early (f n) (Ioo a b) =
        all (f n) (Ioo a b) - failed (f n) (Ioo a b) - late (f n) (Ioo a b)
      linarith [hn a b ha hab hb]
    have hlim : (C - β) * (b - a) = C * (b - a) - β * (b - a) - 0 := by ring
    rw [hlim]
    apply ((h₁.sub h₂).sub h₃).congr'
    filter_upwards [heq] with n hn using hn.symm
  have hO : ∀ a b : ℝ, a < b → b < 0 →
      Tendsto (fun n => ordinary (f n) (Ioo a b)) atTop (𝓝 0) := by
    intro a b hab hb
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro δ hδ
      exact Eventually.of_forall (fun n => hδ.trans_le (hnonneg (f n) _))
    · intro δ hδ
      have hm := ((hallOpen a b hab (hb.trans hc)).comp hf).sub (hβ a b hab (hb.trans hc))
      have hm' : Tendsto (fun n => all (f n) (Ioo a b) - failed (f n) (Ioo a b))
          atTop (𝓝 ((C - β) * (b - a))) := by
        convert hm using 1
        · rfl
        · ring_nf
      filter_upwards [hm'.eventually_lt_const (show (C - β) * (b - a) <
        (C - β) * (b - a) + δ / 2 by linarith),
        hshift f (C - β) hf hH a b hab hb (δ / 2) (by positivity)] with n hn hn'
      linarith [hneg (f n) a b hab hb]
  refine ⟨ρ, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro δ hδ
    exact Eventually.of_forall (fun n => hδ.trans_le (hnonneg (f n) _))
  · intro δ hδ
    let u := min (M / 2) (δ / (4 * (C + 1)))
    have hu : 0 < u := lt_min (by positivity) (by positivity)
    have huM : u < M := lt_of_le_of_lt (min_le_left ..) (by linarith)
    have huC : C * u < δ / 2 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (M / 2) (δ / (4 * (C + 1))))
        (show 0 ≤ 4 * (C + 1) by positivity)
      have hden : 4 * (C + 1) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hden] at h
      nlinarith
    have hsmall := (hallClosed (-u) 0 (by linarith) hc).comp hf
    have hsmall' : Tendsto (fun n => all (f n) (Icc (-u) 0)) atTop (𝓝 (C * u)) := by
      simpa [Function.comp_def] using hsmall
    filter_upwards [(hO (-M - 1) (-u) (by linarith) (by linarith)).eventually_lt_const
      (show 0 < δ / 2 by positivity), hsmall'.eventually_lt_const huC] with n hn hn'
    exact lt_of_le_of_lt (hcover (f n) M u hu huM) (by linarith)

end

end Erdos461

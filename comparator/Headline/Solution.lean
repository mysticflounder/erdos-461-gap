/-
Copyright (c) 2026 Adam McKenna. Released under the Apache License 2.0; see the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib
import Erdos461

/-!
# Erdős problem 461: comparator solution module

This file repeats the definitions and statements of `Challenge.lean` word for word and proves the
statements from the project theorems `Erdos461.gapEscapes_of_selected_profile_and_discarded_mass`,
`Erdos461.multiplicity_tends_to_one_of_gapEscapes` and `Erdos461.exists_quotients_with_gap_limits`.

Most definitions here unfold to the project's, so the project theorems apply by unfolding
definitions. The structures `DivisorIncidence`, `ExceptionalClass`, `DivisorFamily` and
`TransferParams` are new types, so the section `Transport` maps them to the project types and
shows that masses, profiles, the selected families and the discarded mass agree.
-/

namespace Headline

/-! ## Smooth components (`Erdos461/Basic.lean`) -/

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

theorem smoothPart_pos (T m : ℕ) : 0 < smoothPart T m := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

theorem label_pos (n T : ℕ) (i : Fin T) : 0 < label n T i :=
  smoothPart_pos T (n + (i.val + 1))

/-! ## Row probabilities, gaps and normalized sequences (`Erdos461/Multiplicity.lean`) -/

section Multiplicity

open Filter
open scoped Topology

/-- Uniform row probability, with value zero when there are no rows. -/
noncomputable def rowProbability (T : ℕ) (P : Fin T → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (T : ℝ)

/-- The scaled gap uses the square of the second iterated logarithm. -/
noncomputable def gapScale (T : ℕ) : ℝ :=
  (Real.log (Real.log (T : ℝ))) ^ 2

/-- The logarithmic gap for a smooth component, allowing negative values. -/
noncomputable def logGap (n T : ℕ) (i : Fin T) : ℝ :=
  Real.log ((T : ℝ) / (label n T i : ℝ))

/-- The sequence hypotheses in Theorem 1 of docs/461/gap-escape.md. -/
def Normalized (n T : ℕ → ℕ) : Prop :=
  Tendsto T atTop atTop ∧
  Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / (T j : ℝ)) atTop (𝓝 0) ∧
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => rowProbability (T j) (fun i =>
      ε ≤ |Real.log (label (n j) (T j) i : ℝ) / Real.log (T j : ℝ) - 1|))
      atTop (𝓝 0)

/-- The conclusion in Theorem 1 of docs/461/gap-escape.md. -/
def GapEscapes (n T : ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 < K →
    Tendsto (fun j => rowProbability (T j) (fun i =>
      logGap (n j) (T j) i ≤ K * gapScale (T j))) atTop (𝓝 0)

end Multiplicity

/-! ## The normalized gap statement (`Erdos461/GapEscape.lean`) -/

section GapEscape

open Filter Set
open scoped Topology

/-- The sequence-level statement of Theorem 1 of docs/461/gap-escape.md. -/
def NormalizedGapStatement : Prop :=
  ∀ n T : ℕ → ℕ, Normalized n T → GapEscapes n T

end GapEscape

/-! ## Weighted quotient estimates (`Erdos461/NormalizationSelection.lean`) -/

section NormalizationSelection

open Filter
open scoped BigOperators Topology

/-- The mean positive deficit of the logarithmic size of a label, set to zero at lengths at most one. -/
noncomputable def meanLogDeficit (n T : ℕ) : ℝ :=
  if 1 < T then
    (∑ i : Fin T, max 0 (1 - Real.log (label n T i : ℝ) / Real.log (T : ℝ))) / T
  else 0

/-- The two quantities minimized in the selection of quotient intervals. -/
noncomputable def quotientSelectionCost (n T : ℕ) : ℝ :=
  (distinctCount n T : ℝ) / T + meanLogDeficit n T

/-- The logarithmic size of the quotient length relative to the original length. -/
noncomputable def quotientLogRatio (T d : ℕ) : ℝ :=
  Real.log ((T / d : ℕ) : ℝ) / Real.log (T : ℝ)

/-- A squarefree integer used to take a quotient, with its length in the required range. -/
def QuotientScaleWithin (T d : ℕ) (ε : ℝ) : Prop :=
  0 < d ∧ Squarefree d ∧ 2 ≤ T / d ∧ |quotientLogRatio T d - 1 / 2| ≤ ε

/-- The finite estimate for a family of quotients, weighting each window by its number of rows. -/
def HasWeightedQuotients (n T : ℕ) (ε : ℝ) : Prop :=
  ∃ D : Finset ℕ, (∀ d ∈ D, QuotientScaleWithin T d ε) ∧
    0 < (∑ d ∈ D, ((T / d : ℕ) : ℝ)) ∧
    (∑ d ∈ D, ((T / d : ℕ) : ℝ) * quotientSelectionCost (n / d) (T / d)) ≤
      ε * (∑ d ∈ D, ((T / d : ℕ) : ℝ))

end NormalizationSelection

/-! ## Divisor incidences and profile estimates (`Erdos461/Incidences.lean`) -/

section Incidences

open Filter Set
open scoped Topology

structure DivisorIncidence (T : ℕ) where
  row : Fin T
  divisor : ℕ
  p : ℕ
  q : ℕ
  deriving DecidableEq

inductive ExceptionalClass where
  | failed
  | early
  | late
  deriving DecidableEq

structure DivisorFamily (n T : ℕ) where
  pool : Finset (DivisorIncidence T)
  pos : ∀ j ∈ pool, 0 < j.divisor
  dvd : ∀ j ∈ pool, j.divisor ∣ label n T j.row
  classOf : DivisorIncidence T → ExceptionalClass

namespace DivisorFamily

variable {n T : ℕ} (F : DivisorFamily n T)

noncomputable def coord (A : ℝ) (j : DivisorIncidence T) : ℝ :=
  (Real.log (j.divisor : ℝ) - Real.log (T : ℝ)) / A

noncomputable def mass (A : ℝ) (S : Set ℝ) (P : DivisorIncidence T → Prop) : ℝ := by
  classical
  exact (∑ j ∈ F.pool, if coord A j ∈ S ∧ P j then (1 : ℝ) / T else 0)

def exceptional (_F : DivisorFamily n T) (j : DivisorIncidence T) : Prop :=
  T < label n T j.row

end DivisorFamily

variable {n T : ℕ → ℕ} (family : ∀ k, DivisorFamily (n k) (T k)) (A : ℕ → ℝ)

noncomputable def totalProfile (k : ℕ) (S : Set ℝ) : ℝ :=
  (family k).mass (A k) S (fun _ => True)

noncomputable def classProfile (cl : ExceptionalClass) (k : ℕ) (S : Set ℝ) : ℝ :=
  (family k).mass (A k) S (fun j => (family k).exceptional j ∧ (family k).classOf j = cl)

/-- Interval-mass estimates needed in §3 of docs/461/gap-escape.md. In the paper
these are supplied by transfer, signed cancellation, sparse counting and shifts. -/
structure ProfileEstimates (C c : ℝ) : Prop where
  totalOpen : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => totalProfile family A k (Ioo a b)) atTop (𝓝 (C * (b - a)))
  totalClosed : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => totalProfile family A k (Icc a b)) atTop (𝓝 (C * (b - a)))
  failedSubsequence : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
    ∃ ρ : ℕ → ℕ, Tendsto ρ atTop atTop ∧ ∃ β : ℝ, β ∈ Icc 0 C ∧
      ∀ a b : ℝ, a < b → b < c →
        Tendsto (fun k => classProfile family A .failed (σ (ρ k)) (Ioo a b))
          atTop (𝓝 (β * (b - a)))
  late : ∀ a b : ℝ, a < b → b < c →
    Tendsto (fun k => classProfile family A .late k (Ioo a b)) atTop (𝓝 0)
  shift : ∀ (σ : ℕ → ℕ) (θ : ℝ), Tendsto σ atTop atTop →
    (∀ a b : ℝ, 0 < a → a < b → b < c →
      Tendsto (fun k => classProfile family A .early (σ k) (Ioo a b))
        atTop (𝓝 (θ * (b - a)))) →
    ∀ a b : ℝ, a < b → b < 0 → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k in atTop, θ * (b - a) - δ < classProfile family A .early (σ k) (Ioo a b)

end Incidences

/-! ## The selected divisor family (`Erdos461/TransferFamily.lean`) -/

section TransferFamily

open Finset
open scoped BigOperators

structure TransferParams where
  lambda : ℝ
  a : ℝ
  tau : ℝ
  /-- Provided for the fixed interval and indexed by the upper part and distinguished prime. -/
  good : ℕ → ℕ → Prop

namespace TransferParams

noncomputable def logLength (T : ℕ) : ℝ := Real.log T
noncomputable def logLogLength (T : ℕ) : ℝ := Real.log (logLength T)
noncomputable def windowScale (T : ℕ) : ℝ := logLogLength T ^ 2

noncomputable def markSize (T b : ℕ) : ℝ := Real.log b / windowScale T

noncomputable def firstReserved (P : TransferParams) (T : ℕ) : ℕ :=
  ⌈(1 - P.tau / 2) * logLogLength T⌉₊

noncomputable def afterReserved (P : TransferParams) (T : ℕ) : ℕ :=
  ⌈(1 - P.tau / 4) * logLogLength T⌉₊

noncomputable def batchSize (P : TransferParams) (T : ℕ) : ℕ :=
  ⌊logLength T ^ (P.tau / 10)⌋₊

def IsMark (T l : ℕ) : Prop :=
  l.Prime ∧ l < T ∧ 1 ≤ markSize T l

def InShell (T r l : ℕ) : Prop :=
  Real.exp r ≤ markSize T l ∧ markSize T l < Real.exp (r + (1 : ℝ))

def InDyadicBlock (v l : ℕ) : Prop :=
  2 ^ v < l ∧ l ≤ 2 * 2 ^ v

def InDistinguishedP (P : TransferParams) (T p : ℕ) : Prop :=
  (T : ℝ) ^ ((1 / 3) * Real.exp (-P.lambda)) < p ∧
    (p : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ)

/-- This includes only complete dyadic blocks in the distinguished range. -/
def InDistinguishedQ (P : TransferParams) (T q : ℕ) : Prop :=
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

def undistinguished (h p q : ℕ) : Finset ℕ :=
  (h.primeFactors.erase p).erase q

noncomputable def lowMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l => markSize T l < Real.exp (P.firstReserved T)

noncomputable def highMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l => Real.exp (P.afterReserved T) ≤ markSize T l

noncomputable def reservedMarks (P : TransferParams) (T h p q : ℕ) : Finset ℕ := by
  classical
  exact (undistinguished h p q).filter fun l =>
    Real.exp (P.firstReserved T) ≤ markSize T l ∧ markSize T l < Real.exp (P.afterReserved T)

noncomputable def highPart (P : TransferParams) (T h p q : ℕ) : ℕ :=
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

end TransferParams

/-- Enumerate divisor incidences over the actual smooth label of each row. -/
def transferCandidates (n T : ℕ) : Finset (DivisorIncidence T) :=
  univ.biUnion fun i =>
    (label n T i).divisors.biUnion fun h =>
      (range T).biUnion fun p =>
        (range T).image fun q => ⟨i, h, p, q⟩

theorem mem_transferCandidates {n T : ℕ} {j : DivisorIncidence T} :
    j ∈ transferCandidates n T ↔ j.divisor ∣ label n T j.row ∧ j.p < T ∧ j.q < T := by
  rcases j with ⟨i, h, p, q⟩
  simp only [transferCandidates, mem_biUnion, mem_univ, true_and, mem_range, mem_image,
    Nat.mem_divisors, DivisorIncidence.mk.injEq]
  constructor
  · rintro ⟨i', h', ⟨hd, _⟩, p', hp, q', hq, rfl, rfl, rfl, rfl⟩
    exact ⟨hd, hp, hq⟩
  · rintro ⟨hd, hp, hq⟩
    exact ⟨i, h, ⟨hd, (label_pos n T i).ne'⟩, p, hp, q, hq, rfl, rfl, rfl, rfl⟩

noncomputable def transferFamilyFiltered (n T : ℕ)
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

end TransferFamily

/-! ## Discarded incidences (`Erdos461/Reduction.lean`) -/

section Reduction

open Filter Set
open scoped Topology

/-- Mass of ordinary incidences omitted by the divisor selection. -/
noncomputable def discardedCaptureMass (P : TransferParams) (n T : ℕ)
    (classOf : DivisorIncidence T → ExceptionalClass) (M : ℝ) : ℝ :=
  let F := transferDivisorFamily P n T classOf
  let E := enlargedTransferDivisorFamily P n T classOf
  E.mass (gapScale T) (Icc (-M) 0) (fun j => ¬E.exceptional j ∧ j ∉ F.pool)

end Reduction

/-! ## Transport to the project types -/

section Transport

open Filter Set Finset
open scoped Topology

/-- An incidence, as an incidence of the project. -/
def DivisorIncidence.toE {T : ℕ} (j : DivisorIncidence T) : Erdos461.DivisorIncidence T :=
  ⟨j.row, j.divisor, j.p, j.q⟩

/-- A project incidence, as an incidence of this file. -/
def DivisorIncidence.ofE {T : ℕ} (j : Erdos461.DivisorIncidence T) : DivisorIncidence T :=
  ⟨j.row, j.divisor, j.p, j.q⟩

/-- Incidences of this file and of the project correspond. -/
def incidenceEquiv (T : ℕ) : DivisorIncidence T ≃ Erdos461.DivisorIncidence T where
  toFun := DivisorIncidence.toE
  invFun := DivisorIncidence.ofE
  left_inv _ := rfl
  right_inv _ := rfl

/-- An exceptional class, as a class of the project. -/
def ExceptionalClass.toE : ExceptionalClass → Erdos461.ExceptionalClass
  | .failed => .failed
  | .early => .early
  | .late => .late

theorem ExceptionalClass.toE_injective : Function.Injective ExceptionalClass.toE := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Transfer parameters, as parameters of the project. -/
def TransferParams.toE (P : TransferParams) : Erdos461.TransferParams :=
  ⟨P.lambda, P.a, P.tau, P.good⟩

/-- A divisor family, as a family of the project. -/
def DivisorFamily.toE {n T : ℕ} (F : DivisorFamily n T) : Erdos461.DivisorFamily n T where
  pool := F.pool.map (incidenceEquiv T).toEmbedding
  pos := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact F.pos i hi
  dvd := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact F.dvd i hi
  classOf j := (F.classOf (DivisorIncidence.ofE j)).toE

theorem DivisorFamily.mem_toE_pool {n T : ℕ} (F : DivisorFamily n T) (j : DivisorIncidence T) :
    j.toE ∈ F.toE.pool ↔ j ∈ F.pool :=
  Finset.mem_map' (incidenceEquiv T).toEmbedding

theorem DivisorFamily.mass_toE {n T : ℕ} (F : DivisorFamily n T) (A : ℝ) (S : Set ℝ)
    (P : Erdos461.DivisorIncidence T → Prop) :
    F.toE.mass A S P = F.mass A S (fun j => P j.toE) := by
  classical
  unfold Erdos461.DivisorFamily.mass DivisorFamily.mass
  change ∑ j ∈ F.pool.map (incidenceEquiv T).toEmbedding, _ = _
  rw [Finset.sum_map]
  rfl

theorem DivisorFamily.mass_congr {n T : ℕ} (F : DivisorFamily n T) (A : ℝ) (S : Set ℝ)
    {P Q : DivisorIncidence T → Prop} (h : ∀ j ∈ F.pool, (P j ↔ Q j)) :
    F.mass A S P = F.mass A S Q := by
  classical
  unfold DivisorFamily.mass
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [h j hj]

theorem family_ext {n T : ℕ} {F G : Erdos461.DivisorFamily n T} (hp : F.pool = G.pool)
    (hc : F.classOf = G.classOf) : F = G := by
  cases F
  cases G
  cases hp
  cases hc
  rfl

section Profiles

variable {n T : ℕ → ℕ} (family : ∀ k, DivisorFamily (n k) (T k)) (A : ℕ → ℝ)

theorem totalProfile_toE (k : ℕ) (S : Set ℝ) :
    Erdos461.totalProfile (fun k => (family k).toE) A k S = totalProfile family A k S :=
  DivisorFamily.mass_toE (family k) (A k) S _

theorem classProfile_toE (cl : ExceptionalClass) (k : ℕ) (S : Set ℝ) :
    Erdos461.classProfile (fun k => (family k).toE) A cl.toE k S =
      classProfile family A cl k S := by
  refine (DivisorFamily.mass_toE (family k) (A k) S _).trans ?_
  apply DivisorFamily.mass_congr
  intro j _
  exact and_congr Iff.rfl ExceptionalClass.toE_injective.eq_iff

variable {family A}

theorem ProfileEstimates.toE {C c : ℝ} (h : ProfileEstimates family A C c) :
    Erdos461.ProfileEstimates (fun k => (family k).toE) A C c := by
  have ht : ∀ k S, Erdos461.totalProfile (fun k => (family k).toE) A k S =
      totalProfile family A k S := totalProfile_toE family A
  have hf : ∀ k S, Erdos461.classProfile (fun k => (family k).toE) A .failed k S =
      classProfile family A .failed k S := classProfile_toE family A .failed
  have he : ∀ k S, Erdos461.classProfile (fun k => (family k).toE) A .early k S =
      classProfile family A .early k S := classProfile_toE family A .early
  have hl : ∀ k S, Erdos461.classProfile (fun k => (family k).toE) A .late k S =
      classProfile family A .late k S := classProfile_toE family A .late
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hbc
    simp only [ht]
    exact h.totalOpen a b hab hbc
  · intro a b hab hbc
    simp only [ht]
    exact h.totalClosed a b hab hbc
  · intro σ hσ
    obtain ⟨ρ, hρ, β, hβ, hlim⟩ := h.failedSubsequence σ hσ
    refine ⟨ρ, hρ, β, hβ, fun a b hab hbc => ?_⟩
    simp only [hf]
    exact hlim a b hab hbc
  · intro a b hab hbc
    simp only [hl]
    exact h.late a b hab hbc
  · intro σ θ hσ hlim a b hab hb δ hδ
    simp only [he] at hlim ⊢
    exact h.shift σ θ hσ hlim a b hab hb δ hδ

end Profiles

theorem TransferParams.baseSelected_toE {P : TransferParams} {T h p q : ℕ} :
    P.BaseSelected T h p q ↔ P.toE.BaseSelected T h p q :=
  ⟨fun H => ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7⟩, fun H => ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7⟩⟩

theorem TransferParams.selected_toE {P : TransferParams} {T h p q : ℕ} :
    P.Selected T h p q ↔ P.toE.Selected T h p q :=
  ⟨fun H => ⟨baseSelected_toE.mp H.toBaseSelected, H.low_cap, H.reserved_count_lower,
      H.reserved_count_upper, H.reserved_batch, H.reserved_unique, H.p_good⟩,
    fun H => ⟨baseSelected_toE.mpr H.toBaseSelected, H.low_cap, H.reserved_count_lower,
      H.reserved_count_upper, H.reserved_batch, H.reserved_unique, H.p_good⟩⟩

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

theorem transferDivisorFamily_toE (P : TransferParams) (n T : ℕ)
    (cl : DivisorIncidence T → ExceptionalClass) :
    (transferDivisorFamily P n T cl).toE =
      Erdos461.transferDivisorFamily P.toE n T (fun j => (cl (DivisorIncidence.ofE j)).toE) := by
  refine family_ext ?_ rfl
  ext j
  rw [Erdos461.mem_transferDivisorFamily]
  change j ∈ (transferDivisorFamily P n T cl).pool.map (incidenceEquiv T).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, mem_transferDivisorFamily]
  exact and_congr Iff.rfl TransferParams.selected_toE

theorem enlargedTransferDivisorFamily_toE (P : TransferParams) (n T : ℕ)
    (cl : DivisorIncidence T → ExceptionalClass) :
    (enlargedTransferDivisorFamily P n T cl).toE =
      Erdos461.enlargedTransferDivisorFamily P.toE n T
        (fun j => (cl (DivisorIncidence.ofE j)).toE) := by
  refine family_ext ?_ rfl
  ext j
  rw [Erdos461.mem_enlargedTransferDivisorFamily]
  change j ∈ (enlargedTransferDivisorFamily P n T cl).pool.map (incidenceEquiv T).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, mem_enlargedTransferDivisorFamily]
  exact and_congr Iff.rfl TransferParams.baseSelected_toE

theorem discardedCaptureMass_toE (P : TransferParams) (n T : ℕ)
    (cl : DivisorIncidence T → ExceptionalClass) (M : ℝ) :
    Erdos461.discardedCaptureMass P.toE n T (fun j => (cl (DivisorIncidence.ofE j)).toE) M =
      discardedCaptureMass P n T cl M := by
  simp only [Erdos461.discardedCaptureMass, discardedCaptureMass]
  rw [← transferDivisorFamily_toE, ← enlargedTransferDivisorFamily_toE,
    DivisorFamily.mass_toE]
  apply DivisorFamily.mass_congr
  intro j _
  exact and_congr Iff.rfl (not_congr (DivisorFamily.mem_toE_pool _ j))

end Transport

/-! ## Headline theorems -/

section Theorems

open Filter Set
open scoped Topology

/-- **Normalized gap, conditional on the profile and discarded-mass estimates**
(`Erdos461.gapEscapes_of_selected_profile_and_discarded_mass`, `Erdos461/Reduction.lean`).
If the lengths tend to infinity, the distinct count is `o(T)` and `log X_I / log T → 1` in
probability (`Normalized`), and if for every window `M`, tolerance `ε` and mass parameter the
selected divisor family satisfies the interval-mass estimates `ProfileEstimates` and its
discarded ordinary incidence mass in `[-M, 0]` is eventually at most `ε`, then for every
`K > 0` the probability that `log (T / X_I) ≤ K (log log T)²` tends to zero (`GapEscapes`).
The two estimates on the selected family are hypotheses, not proved here. -/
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
  refine Erdos461.gapEscapes_of_selected_profile_and_discarded_mass (n := n) (T := T) hN ?_
  intro M ε mass hM hε hmass
  obtain ⟨a, τ, good, cl, C, c, ha, haM, hC, hc, hP, hD⟩ := inputs M ε mass hM hε hmass
  refine ⟨a, τ, good, fun k j => (cl k (DivisorIncidence.ofE j)).toE, C, c, ha, haM, hC, hc,
    ?_, ?_⟩
  · have h := ProfileEstimates.toE hP
    simp only [transferDivisorFamily_toE] at h
    exact h
  · filter_upwards [hD] with k hk
    rw [← discardedCaptureMass_toE] at hk
    exact hk

/-- **Multiplicity** (`Erdos461.multiplicity_tends_to_one_of_gapEscapes`,
`Erdos461/Multiplicity.lean`; Corollary 2 of the manuscript). If the lengths tend to infinity
and the gap conclusion `GapEscapes` holds, then for every `K > 0` the probability that the label
at a uniform row occurs more than `exp (K (log log T)²)` times tends to one. -/
theorem multiplicity_tends_to_one_of_gapEscapes {n T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hGap : GapEscapes n T)
    (K : ℝ) (hK : 0 < K) :
    Tendsto (fun j => rowProbability (T j) (fun i =>
      Real.exp (K * gapScale (T j)) < (multiplicity (n j) (T j) (label (n j) (T j) i) : ℝ)))
      atTop (𝓝 1) :=
  Erdos461.multiplicity_tends_to_one_of_gapEscapes hT hGap K hK

/-- **Quotient selection** (`Erdos461.exists_quotients_with_gap_limits`,
`Erdos461/QuotientGap.lean`; Corollary 3 of the manuscript). If the distinct count is `o(T)`,
if the finite weighted quotient estimate `HasWeightedQuotients` holds eventually for every
`ε > 0`, and if the normalized gap statement `NormalizedGapStatement` holds, then there are
squarefree `d` such that the quotient intervals of length `T / d` have
`log (T / d) / log T → 1/2`, distinct count `o(T / d)`, logarithmic gap `o(log (T / d))` in
probability, and gaps that escape every fixed multiple of `(log log (T / d))²`. -/
theorem exists_quotients_with_gap_limits {n T : ℕ → ℕ}
    (hT : ∀ᶠ j in atTop, 0 < T j)
    (hDistinct : Tendsto (fun j => (distinctCount (n j) (T j) : ℝ) / T j) atTop (𝓝 0))
    (hFamilies : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, HasWeightedQuotients (n j) (T j) ε)
    (hGap : NormalizedGapStatement) :
    ∃ d : ℕ → ℕ, (∀ᶠ j in atTop, 0 < d j ∧ Squarefree (d j)) ∧
      Tendsto (fun j => quotientLogRatio (T j) (d j)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun j => (distinctCount (n j / d j) (T j / d j) : ℝ) /
        ((T j / d j : ℕ) : ℝ)) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        rowProbability (T j / d j) (fun i =>
          ε * Real.log ((T j / d j : ℕ) : ℝ) ≤ |logGap (n j / d j) (T j / d j) i|))
        atTop (𝓝 0)) ∧
      GapEscapes (fun j => n j / d j) (fun j => T j / d j) :=
  Erdos461.exists_quotients_with_gap_limits hT hDistinct hFamilies hGap

end Theorems

end Headline

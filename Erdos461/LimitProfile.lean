module

public import Mathlib

/-!
# The contribution with vanishing moments

This formalizes the constant-profile argument in the proof of Proposition 3 in
`docs/461/gap-escape.md`. The inputs are test-function limits and moment cancellation.
-/

open Filter Function MeasureTheory Polynomial Set
open scoped Topology ContDiff

namespace Erdos461

public section

/-- Smooth real tests with compact support contained in the open half-line ending at `c`. -/
def SmoothTest (c : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Iio c}
  zero_mem' := by
    exact ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
    have hs : support (f + g) ⊆ support f ∪ support g := by
      intro x hx
      by_contra hn
      have h := not_or.mp hn
      simp only [notMem_support] at h
      exact hx (show f x + g x = 0 by simp [h.1, h.2])
    exact (closure_mono hs).trans (by
      rw [closure_union]
      exact union_subset hf.2.2 hg.2.2)
  smul_mem' := by
    intro a f hf
    refine ⟨hf.1.const_smul a, hf.2.1.smul_left, ?_⟩
    exact Set.Subset.trans
      (tsupport_smul_subset_right (fun _ : ℝ ↦ a) f) hf.2.2

instance (c : ℝ) : CoeFun (SmoothTest c) (fun _ ↦ ℝ → ℝ) := ⟨fun f ↦ f.val⟩

private theorem testIntegrable {c : ℝ} (f : SmoothTest c) (P : ℝ[X]) :
    Integrable (fun x ↦ f x * P.eval x) :=
  (f.property.1.continuous.mul P.continuous).integrable_of_hasCompactSupport f.property.2.1.mul_right

/-- Integration against a polynomial on the space of smooth compactly supported tests. -/
noncomputable def polynomialIntegral (c : ℝ) (P : ℝ[X]) : SmoothTest c →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * P.eval x
  map_add' f g := by
    change (∫ x, (f x + g x) * P.eval x) = _
    simp_rw [add_mul]
    exact integral_add (testIntegrable f P) (testIntegrable g P)
  map_smul' a f := by
    change (∫ x, (a * f x) * P.eval x) = _
    simp_rw [mul_assoc]
    exact integral_const_mul a _

/-- Lebesgue integration on the test space. -/
noncomputable def testIntegral (c : ℝ) : SmoothTest c →ₗ[ℝ] ℝ := polynomialIntegral c 1

/-- The moments of orders strictly below `m`. -/
noncomputable def testMoments (c : ℝ) (m : ℕ) : SmoothTest c →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i ↦ polynomialIntegral c (X ^ (i : ℕ))

private theorem polynomial_of_moments {c : ℝ} {m : ℕ} (F : SmoothTest c →ₗ[ℝ] ℝ)
    (hF : ∀ f, testMoments c m f = 0 → F f = 0) :
    ∃ P : ℝ[X], F = polynomialIntegral c P := by
  have hker :
      (⨅ i : Fin m, LinearMap.ker (polynomialIntegral c (X ^ (i : ℕ)))) ≤ LinearMap.ker F := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    apply hF
    ext i
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf i)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem_span_of_iInf_ker_le_ker hker)
  let P : ℝ[X] := ∑ i : Fin m, Polynomial.C (a i) * X ^ (i : ℕ)
  refine ⟨P, ?_⟩
  ext f
  classical
  have h := DFunLike.congr_fun ha f
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [P, polynomialIntegral, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  · intro i _
    have hi := (testIntegrable f (X ^ (i : ℕ))).const_mul (a i)
    convert hi using 1
    ext x
    simp [mul_left_comm]

/-- A negative value on the open half-line can be detected by a nonnegative smooth test. -/
private theorem polynomial_nonnegative_of_tests {c : ℝ} {P : ℝ[X]}
    (h : ∀ f : SmoothTest c, (∀ x, 0 ≤ f x) → 0 ≤ polynomialIntegral c P f) :
    ∀ x < c, 0 ≤ P.eval x := by
  intro x hxc
  by_contra! hx
  let U := (Iio c) ∩ P.eval ⁻¹' Iio (0 : ℝ)
  have hopen : IsOpen U := isOpen_Iio.inter (isOpen_Iio.preimage P.continuous)
  have hxU : x ∈ U := ⟨hxc, hx⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hopen x hxU
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsub : tsupport (b : ℝ → ℝ) ⊆ U :=
    b.tsupport_eq ▸ (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrU
  let f : SmoothTest c := ⟨b, b.contDiff, b.hasCompactSupport, fun y hy ↦ (hsub hy).1⟩
  have hnonneg : 0 ≤ (fun y ↦ -(f y * P.eval y)) := by
    intro y
    by_cases hy : f y = 0
    · simp [hy]
    · have hy' : y ∈ tsupport (b : ℝ → ℝ) := subset_closure hy
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos b.nonneg (hsub hy').2.le)
  have hb : b x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hne : -(f x * P.eval x) ≠ 0 := by
    change -(b x * P.eval x) ≠ 0
    simp [hb, hx.ne]
  have hp : 0 < ∫ y, -(f y * P.eval y) :=
    (b.continuous.mul P.continuous).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (b.hasCompactSupport.mul_right.neg) hnonneg hne
  rw [integral_neg] at hp
  exact (not_lt_of_ge (h f fun _ ↦ b.nonneg)) (neg_pos.mp hp)

private theorem polynomial_constant_of_bounds {c C : ℝ} {P : ℝ[X]}
    (h : ∀ x < c, P.eval x ∈ Icc 0 C) : P = Polynomial.C (P.coeff 0) := by
  by_contra hP
  have hd : 0 < P.degree := lt_of_not_ge (fun n ↦ hP (eq_C_of_degree_le_zero n))
  have hz : Tendsto (fun x : ℝ ↦ ‖x‖) atBot atTop := by
    apply tendsto_neg_atBot_atTop.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonpos hx]
  have huge : ∀ᶠ x : ℝ in atBot, C < ‖P.eval x‖ :=
    (tendsto_atTop.1 (P.tendsto_norm_atTop hd hz) (C + 1)).mono fun _ h ↦ by linarith
  obtain ⟨x, hxc, hx⟩ := ((eventually_lt_atBot c).and huge).exists
  rw [Real.norm_eq_abs, abs_of_nonneg (h x hxc).1] at hx
  exact (not_lt_of_ge (h x hxc).2) hx

/-- A dominated functional annihilating all zero-moment tests has constant density. -/
theorem constant_profile_of_vanishing_moments {c C : ℝ} {m : ℕ}
    (F : SmoothTest c →ₗ[ℝ] ℝ)
    (hF : ∀ f, testMoments c m f = 0 → F f = 0)
    (hbound : ∀ f : SmoothTest c, (∀ x, 0 ≤ f x) → F f ∈ Icc 0 (C * testIntegral c f)) :
    ∃ β ∈ Icc 0 C, ∀ f, F f = β * testIntegral c f := by
  obtain ⟨P, rfl⟩ := polynomial_of_moments F hF
  have hlower : ∀ x < c, 0 ≤ P.eval x :=
    polynomial_nonnegative_of_tests fun f hf ↦ (hbound f hf).1
  have hupper : ∀ x < c, 0 ≤ (Polynomial.C C - P).eval x := by
    apply polynomial_nonnegative_of_tests
    intro f hf
    have heq : polynomialIntegral c (Polynomial.C C - P) f =
        C * testIntegral c f - polynomialIntegral c P f := by
      change (∫ x, f x * (Polynomial.C C - P).eval x) =
        C * (∫ x, f x * (1 : ℝ[X]).eval x) - (∫ x, f x * P.eval x)
      simp_rw [eval_sub, eval_C, mul_sub]
      have hp : Integrable (fun x ↦ f x * C) :=
        (f.property.1.continuous.mul continuous_const).integrable_of_hasCompactSupport
          f.property.2.1.mul_right
      rw [integral_sub hp (testIntegrable f P)]
      simp_rw [eval_one, mul_one, mul_comm _ C, integral_const_mul]
    rw [heq]
    exact sub_nonneg.mpr (hbound f hf).2
  have hP : ∀ x < c, P.eval x ∈ Icc 0 C := fun x hx ↦
    ⟨hlower x hx, sub_nonneg.mp (by simpa only [eval_sub, eval_C] using hupper x hx)⟩
  have heq := polynomial_constant_of_bounds hP
  let β := P.coeff 0
  refine ⟨β, ?_, ?_⟩
  · have hb := hP (c - 1) (by linarith)
    change P = Polynomial.C β at heq
    rw [heq, eval_C] at hb
    exact hb
  · intro f
    change P = Polynomial.C β at heq
    rw [heq]
    change (∫ x, f x * (Polynomial.C β).eval x) = β * (∫ x, f x * (1 : ℝ[X]).eval x)
    simp_rw [eval_C, eval_one, mul_one, mul_comm _ β, integral_const_mul]

/-- Finite-dimensional extraction followed by constancy of the limiting profile.
The boundedness assumption is on the value at each fixed test. -/
theorem exists_constant_profile_subsequence {c C : ℝ} {m : ℕ}
    (F G : ℕ → SmoothTest c →ₗ[ℝ] ℝ)
    (hF : ∀ f, testMoments c m f = 0 → Tendsto (fun n ↦ F n f) atTop (𝓝 0))
    (hG : ∀ f, Tendsto (fun n ↦ G n f) atTop (𝓝 (C * testIntegral c f)))
    (hbound : ∀ n (f : SmoothTest c), (∀ x, 0 ≤ f x) → F n f ∈ Icc 0 (G n f))
    (hbounded : ∀ f, Bornology.IsBounded (range fun n ↦ F n f)) :
    ∃ β ∈ Icc 0 C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f, Tendsto (fun n ↦ F (φ n) f) atTop (𝓝 (β * testIntegral c f)) := by
  classical
  let M := testMoments c m
  obtain ⟨R, hR⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  obtain ⟨R', hR'⟩ := R.exists_extend
  have hretract (f : SmoothTest c) : M (R' (M f)) = M f := by
    have he := LinearMap.congr_fun hR' (M.rangeRestrict f)
    change R' (M f) = R (M.rangeRestrict f) at he
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hR (M.rangeRestrict f))
  let e (i : Fin m) := R' (Pi.single i 1)
  let x (n : ℕ) (i : Fin m) := F n (e i)
  have hb : Bornology.IsBounded (Set.pi univ (fun i ↦ range (fun n ↦ x n i))) :=
    Bornology.IsBounded.pi (fun i ↦ hbounded (e i))
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hb fun n i _ ↦
    mem_range_self (f := fun k ↦ x k i) n
  let L : SmoothTest c →ₗ[ℝ] ℝ := ∑ i : Fin m, a i • polynomialIntegral c (X ^ (i : ℕ))
  have representation (f : SmoothTest c) :
      R' (M f) = ∑ i : Fin m, (M f i) • e i := by
    have heq : M f = ∑ i : Fin m, (M f i) • Pi.single i (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_lhs => rw [heq]
    rw [map_sum]
    simp only [map_smul, e]
  have hLn (f : SmoothTest c) : Tendsto (fun n ↦ F (φ n) f) atTop (𝓝 (L f)) := by
    have hrem : testMoments c m (f - R' (M f)) = 0 := by
      change M (f - R' (M f)) = 0
      rw [map_sub, hretract, sub_self]
    have hzero := (hF _ hrem).comp hφ.tendsto_atTop
    have hx (i : Fin m) :
        Tendsto (fun n ↦ F (φ n) (e i)) atTop (𝓝 (a i)) :=
      tendsto_pi_nhds.mp hlim i
    have hsum : Tendsto (fun n ↦ ∑ i : Fin m, (M f i) * F (φ n) (e i))
        atTop (𝓝 (∑ i : Fin m, (M f i) * a i)) :=
      tendsto_finsetSum _ fun i _ ↦ (hx i).const_mul _
    have hadd := hzero.add hsum
    convert hadd using 1
    · ext n
      simp only [comp_apply, map_sub]
      rw [representation f, map_sum]
      simp only [map_smul, smul_eq_mul]
      ring
    · simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
  have hL (f : SmoothTest c) (hf : testMoments c m f = 0) : L f = 0 :=
    tendsto_nhds_unique (hLn f) ((hF f hf).comp hφ.tendsto_atTop)
  have hLb (f : SmoothTest c) (hf : ∀ x, 0 ≤ f x) :
      L f ∈ Icc 0 (C * testIntegral c f) :=
    ⟨ge_of_tendsto' (hLn f) fun n ↦ (hbound (φ n) f hf).1,
     le_of_tendsto_of_tendsto' (hLn f) ((hG f).comp hφ.tendsto_atTop)
        fun n ↦ (hbound (φ n) f hf).2⟩
  obtain ⟨β, hβ, hβ'⟩ := constant_profile_of_vanishing_moments L hL hLb
  exact ⟨β, hβ, φ, hφ, fun f ↦ hβ' f ▸ hLn f⟩

private theorem bump_le_ballIndicator {a : ℝ} (b : ContDiffBump a) :
    (b : ℝ → ℝ) ≤ (Metric.ball a b.rOut).indicator (1 : ℝ → ℝ) := by
  intro x
  by_cases h : x ∈ Metric.ball a b.rOut
  · simpa [indicator_of_mem h] using b.le_one (x := x)
  · rw [indicator_of_notMem h, b.zero_of_le_dist (not_lt.mp h)]

private theorem closedBallIndicator_le_bump {a : ℝ} (b : ContDiffBump a) :
    (Metric.closedBall a b.rIn).indicator (1 : ℝ → ℝ) ≤ (b : ℝ → ℝ) := by
  intro x
  by_cases h : x ∈ Metric.closedBall a b.rIn
  · rw [indicator_of_mem h, b.one_of_mem_closedBall h]
    rfl
  · simpa [indicator_of_notMem h] using b.nonneg (x := x)

private theorem measure_sandwich {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {d a b : ℝ} (q : ContDiffBump d) (ha : d - q.rOut = a) (hb : d + q.rOut = b)
    {B : Set ℝ} (hBm : MeasurableSet B) (hB : Ioo a b ⊆ B) (hB' : μ B ≠ ⊤) :
    (∫ x, q x ∂μ) ≤ μ.real B := by
  have hball : Metric.ball d q.rOut = Ioo a b := by
    ext x
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← integral_indicator_one hBm]
  have hi := (integrableOn_const (C := (1 : ℝ)) hB').integrable_indicator hBm
  refine integral_mono (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport) hi ?_
  refine le_trans (bump_le_ballIndicator q) ?_
  rw [hball]
  intro x
  exact indicator_le_indicator_of_subset hB (fun _ ↦ zero_le_one) x

private theorem measure_sandwich' {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {d a b : ℝ} (q : ContDiffBump d) (ha : d - q.rIn = a) (hb : d + q.rIn = b)
    {B : Set ℝ} (hBm : MeasurableSet B) (hB : B ⊆ Icc a b) (hB' : μ B ≠ ⊤) :
    μ.real B ≤ ∫ x, q x ∂μ := by
  have hball : Metric.closedBall d q.rIn = Icc a b := by
    ext x
    simp only [Metric.mem_closedBall, Real.dist_eq, abs_le, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← integral_indicator_one hBm]
  have hi := (integrableOn_const (C := (1 : ℝ)) hB').integrable_indicator hBm
  refine integral_mono hi (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport) ?_
  refine le_trans ?_ (closedBallIndicator_le_bump q)
  rw [hball]
  intro x
  exact indicator_le_indicator_of_subset hB (fun _ ↦ zero_le_one) x

private theorem measurableSet_real_bounded {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Icc a b) : μ s ≠ ⊤ :=
  ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono hs)

/-- Smooth test convergence to constant density gives convergence on open, closed,
or half-open intervals with endpoints strictly below the cutoff. -/
theorem tendsto_interval_mass_of_smooth_tests {c β a b : ℝ} (μ : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasureOnCompacts (μ n)]
    (hβ : 0 ≤ β) (hab : a < b) (hbc : b < c)
    (hμ : ∀ f : SmoothTest c, Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop
      (𝓝 (β * testIntegral c f)))
    {B : Set ℝ} (hBm : MeasurableSet B) (hB : Ioo a b ⊆ B) (hB' : B ⊆ Icc a b) :
    Tendsto (fun n ↦ (μ n).real B) atTop (𝓝 (β * (b - a))) := by
  let d := (a + b) / 2
  let r := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let ε (t : ℝ) := min (r / 2) (min ((c - b) / 2) (t / (4 * (β + 1))))
  have hε (t : ℝ) (ht : 0 < t) :
      0 < ε t ∧ ε t < r ∧ b + ε t < c ∧ 2 * β * ε t < t := by
    have hdiv : 0 < 4 * (β + 1) := by positivity
    have hεpos : 0 < ε t := by
      exact lt_min (by linarith) (lt_min (by linarith) (div_pos ht hdiv))
    have he1 : ε t ≤ r / 2 := min_le_left _ _
    have he2 : ε t ≤ (c - b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : ε t ≤ t / (4 * (β + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have he := (le_div_iff₀ hdiv).mp he3
    exact ⟨hεpos, by linarith, by linarith, by nlinarith⟩
  have supported (q : ContDiffBump d) (hq : d + q.rOut < c) :
      tsupport (q : ℝ → ℝ) ⊆ Iio c := by
    rw [q.tsupport_eq]
    intro x hx
    have hx' := (abs_le.mp (by simpa only [Metric.mem_closedBall, Real.dist_eq] using hx)).2
    exact show x < c by linarith
  have hvol (l u : ℝ) (hlu : l ≤ u) (S : Set ℝ) (hS : S = Icc l u ∨ S = Ioo l u) :
      volume.real S = u - l := by
    rcases hS with (rfl | rfl) <;>
      simp [Measure.real, Real.volume_Icc, Real.volume_Ioo, sub_nonneg.mpr hlu]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro L hL
    let t := β * (b - a) - L
    obtain ⟨hep, her, hec, heβ⟩ := hε t (sub_pos.mpr hL)
    let q : ContDiffBump d := ⟨r - ε t, r, sub_pos.mpr her, by linarith⟩
    let f : SmoothTest c := ⟨q, q.contDiff, q.hasCompactSupport,
      supported q (by change d + r < c; dsimp [d, r]; linarith)⟩
    have hint : (b - a) - 2 * ε t ≤ testIntegral c f := by
      change _ ≤ ∫ x, f x * (1 : ℝ[X]).eval x
      simp only [eval_one, mul_one]
      have hvol' := hvol (a + ε t) (b - ε t) (by dsimp [r] at her; linarith)
        (Icc (a + ε t) (b - ε t)) (Or.inl rfl)
      have hq := measure_sandwich' (μ := volume) q (a := a + ε t) (b := b - ε t)
        (by change d - (r - ε t) = _; dsimp [d, r]; ring)
        (by change d + (r - ε t) = _; dsimp [d, r]; ring)
        measurableSet_Icc Subset.rfl isCompact_Icc.measure_lt_top.ne
      rw [hvol'] at hq
      change _ ≤ ∫ x, q x
      linarith
    have hstrict : L < β * testIntegral c f := by
      have := mul_le_mul_of_nonneg_left hint hβ
      dsimp [t] at heβ
      nlinarith
    filter_upwards [((tendsto_order.1 (hμ f)).1 L hstrict)] with n hn
    exact hn.trans_le (measure_sandwich q (a := a) (b := b)
      (by change d - r = _; dsimp [d, r]; ring)
      (by change d + r = _; dsimp [d, r]; ring) hBm hB (measurableSet_real_bounded hB'))
  · intro L hL
    let t := L - β * (b - a)
    obtain ⟨hep, her, hec, heβ⟩ := hε t (sub_pos.mpr hL)
    let q : ContDiffBump d := ⟨r, r + ε t, hr, by linarith⟩
    let f : SmoothTest c := ⟨q, q.contDiff, q.hasCompactSupport,
      supported q (by change d + (r + ε t) < c; dsimp [d, r]; linarith)⟩
    have hint : testIntegral c f ≤ (b - a) + 2 * ε t := by
      change (∫ x, f x * (1 : ℝ[X]).eval x) ≤ _
      simp only [eval_one, mul_one]
      have hvol' := hvol (a - ε t) (b + ε t) (by linarith)
        (Ioo (a - ε t) (b + ε t)) (Or.inr rfl)
      have hq := measure_sandwich (μ := volume) q (a := a - ε t) (b := b + ε t)
        (by change d - (r + ε t) = _; dsimp [d, r]; ring)
        (by change d + (r + ε t) = _; dsimp [d, r]; ring)
        measurableSet_Ioo Subset.rfl (measurableSet_real_bounded Ioo_subset_Icc_self)
      rw [hvol'] at hq
      change (∫ x, q x) ≤ _
      linarith
    have hstrict : β * testIntegral c f < L := by
      have := mul_le_mul_of_nonneg_left hint hβ
      dsimp [t] at heβ
      nlinarith
    filter_upwards [((tendsto_order.1 (hμ f)).2 L hstrict)] with n hn
    exact (measure_sandwich' q (a := a) (b := b)
      (by change d - r = _; dsimp [d, r]; ring)
      (by change d + r = _; dsimp [d, r]; ring) hBm hB' (measurableSet_real_bounded hB')).trans_lt hn

private theorem testIntegrableFor {c : ℝ} (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (f : SmoothTest c) : Integrable f μ :=
  f.property.1.continuous.integrable_of_hasCompactSupport f.property.2.1

/-- Integration with respect to a measure finite on compact sets, restricted to smooth tests. -/
noncomputable def measureTestIntegral (c : ℝ) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    SmoothTest c →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (testIntegrableFor μ f) (testIntegrableFor μ g)
  map_smul' a f := integral_smul a (f : ℝ → ℝ)

private theorem test_majorant {c : ℝ} (f : SmoothTest c) :
    ∃ g : SmoothTest c, ∀ x, ‖f x‖ ≤ g x := by
  have hc := f.property.2.1
  by_cases h : (tsupport (f : ℝ → ℝ)).Nonempty
  · obtain ⟨a, ha⟩ := hc.exists_isLeast h
    obtain ⟨b, hb⟩ := hc.exists_isGreatest h
    obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn h f.property.1.continuous.norm.continuousOn
    have hbc : b < c := f.property.2.2 hb.1
    have hab : a ≤ b := ha.2 hb.1
    let d := (a + b) / 2
    let r := (b - a) / 2
    let ε := (c - b) / 4
    let q : ContDiffBump d := ⟨r + ε, r + 2 * ε, by dsimp [r, ε]; linarith,
      by dsimp [ε]; linarith⟩
    have hq : tsupport (q : ℝ → ℝ) ⊆ Iio c := by
      rw [q.tsupport_eq]
      intro x hx
      have hx' : |x - d| ≤ r + 2 * ε := hx
      have hx'' := (abs_le.mp hx').2
      exact show x < c by dsimp [d, r, ε] at hx''; linarith
    let w : SmoothTest c := ⟨q, q.contDiff, q.hasCompactSupport, hq⟩
    refine ⟨‖f z‖ • w, ?_⟩
    intro x
    change ‖f x‖ ≤ ‖f z‖ * q x
    by_cases hx : x ∈ tsupport (f : ℝ → ℝ)
    · have hqx : q x = 1 := by
        apply q.one_of_mem_closedBall
        change |x - d| ≤ r + ε
        apply abs_le.mpr
        have hax := ha.2 hx
        have hxb := hb.2 hx
        dsimp [d, r, ε]
        constructor <;> linarith
      rw [hqx, mul_one]
      exact hmax hx
    · have hxf : f x = 0 := by
        by_contra! hx'
        exact hx (subset_closure (show x ∈ support (f : ℝ → ℝ) from hx'))
      rw [hxf, norm_zero]
      exact mul_nonneg (norm_nonneg _) q.nonneg
  · refine ⟨0, ?_⟩
    intro x
    have hx : f x = 0 := by
      by_contra! hx
      exact h ⟨x, subset_closure (show x ∈ support (f : ℝ → ℝ) from hx)⟩
    rw [hx, norm_zero]
    rfl

/-- The subsequence conclusion for positive measures. The total measure dominates the
submeasure whose low moments cancel, so separate boundedness assumptions are unnecessary. -/
theorem exists_constant_measure_profile_subsequence {c C : ℝ} {m : ℕ}
    (F G : ℕ → Measure ℝ) [∀ n, IsFiniteMeasureOnCompacts (F n)]
    [∀ n, IsFiniteMeasureOnCompacts (G n)]
    (hle : ∀ n, F n ≤ G n)
    (hF : ∀ f, testMoments c m f = 0 → Tendsto (fun n ↦ ∫ x, f x ∂(F n)) atTop (𝓝 0))
    (hG : ∀ f, Tendsto (fun n ↦ ∫ x, f x ∂(G n)) atTop (𝓝 (C * testIntegral c f))) :
    ∃ β ∈ Icc 0 C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : SmoothTest c, Tendsto (fun n ↦ ∫ x, f x ∂(F (φ n))) atTop
        (𝓝 (β * testIntegral c f)) := by
  refine exists_constant_profile_subsequence (fun n ↦ measureTestIntegral c (F n))
    (fun n ↦ measureTestIntegral c (G n)) hF hG ?_ ?_
  · intro n f hf
    exact ⟨integral_nonneg hf, integral_mono_measure (hle n)
      (Eventually.of_forall hf) (testIntegrableFor (G n) f)⟩
  · intro f
    obtain ⟨g, hg⟩ := test_majorant f
    obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hG g))
    refine isBounded_iff_forall_norm_le.mpr ⟨D, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖∫ x, f x ∂(F n)‖ ≤ D
    calc
      _ ≤ ∫ x, ‖f x‖ ∂(F n) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, g x ∂(F n) := integral_mono (testIntegrableFor (F n) f).norm
        (testIntegrableFor (F n) g) hg
      _ ≤ ∫ x, g x ∂(G n) := integral_mono_measure (hle n)
        (Eventually.of_forall fun x ↦ (norm_nonneg (f x)).trans (hg x))
        (testIntegrableFor (G n) g)
      _ ≤ ‖∫ x, g x ∂(G n)‖ := le_abs_self _
      _ ≤ D := hD _ (mem_range_self n)

/-- Every subsequence contains a further subsequence on which every bounded interval
strictly below the cutoff has the same constant density. -/
theorem exists_constant_interval_subsubsequence {c C : ℝ} {m : ℕ}
    (F G : ℕ → Measure ℝ) [∀ n, IsFiniteMeasureOnCompacts (F n)]
    [∀ n, IsFiniteMeasureOnCompacts (G n)]
    (hle : ∀ n, F n ≤ G n)
    (hF : ∀ f, testMoments c m f = 0 → Tendsto (fun n ↦ ∫ x, f x ∂(F n)) atTop (𝓝 0))
    (hG : ∀ f, Tendsto (fun n ↦ ∫ x, f x ∂(G n)) atTop (𝓝 (C * testIntegral c f)))
    (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    ∃ β ∈ Icc 0 C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a b : ℝ, a < b → b < c → ∀ B : Set ℝ, MeasurableSet B → Ioo a b ⊆ B → B ⊆ Icc a b →
        Tendsto (fun n ↦ (F (ψ (φ n))).real B) atTop (𝓝 (β * (b - a))) := by
  obtain ⟨β, hβ, φ, hφ, hlim⟩ := exists_constant_measure_profile_subsequence
    (fun n ↦ F (ψ n)) (fun n ↦ G (ψ n)) (fun n ↦ hle (ψ n))
    (fun f h ↦ (hF f h).comp hψ)
    (fun f ↦ (hG f).comp hψ)
  refine ⟨β, hβ, φ, hφ, ?_⟩
  intro a b hab hbc B hBm hB hB'
  exact tendsto_interval_mass_of_smooth_tests (fun n ↦ F (ψ (φ n))) hβ.1 hab hbc hlim hBm hB hB'

end

end Erdos461

import OMAStatements.S_mo_150004

-- Problem: Correspondence between viscosity supersolution and supermartingale
-- Upstream: formal-conjectures statements/mo-150004.lean:0 (declaration OMA.S_mo_150004.main)
-- Credit: @dr-jun (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo150004

open Filter MeasureTheory OMA.S_mo_150004
open scoped ENNReal NNReal Topology

/-! ## Section 1: Smooth cutoffs and cubic barrier functions -/

/-- A `C²` compactly supported function that equals `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
noncomputable def smoothCutoff (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) : ℝ → ℝ :=
  let bump : ContDiffBump ((a + b) / 2) :=
    { rIn := (b - a) / 2 + δ / 2
      rOut := (b - a) / 2 + δ
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  bump

lemma smoothCutoff_contDiff (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) :
    ContDiff ℝ 2 (smoothCutoff a b δ hab hδ) := by
  exact ContDiffBump.contDiff _ (n := (2 : ℕ))

lemma smoothCutoff_hasCompactSupport (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) :
    HasCompactSupport (smoothCutoff a b δ hab hδ) := by
  exact ContDiffBump.hasCompactSupport _

lemma smoothCutoff_eq_one_on_nhds {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hx : x ∈ Set.Ioo (a - δ / 2) (b + δ / 2)) :
    smoothCutoff a b δ hab hδ x = 1 := by
  unfold smoothCutoff
  apply ContDiffBump.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma smoothCutoff_eq_zero_of_outside {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hx : x ≤ a - δ ∨ b + δ ≤ x) :
    smoothCutoff a b δ hab hδ x = 0 := by
  unfold smoothCutoff
  apply ContDiffBump.zero_of_le_dist
  simp only [Real.dist_eq, le_abs]
  rcases hx with h | h
  · right; linarith
  · left; linarith

/-- Modify a function `φ` that is `C²` on `(a - δ, b + δ)` into a global `C²_c` function
agreeing with `φ` on `(a - δ/2, b + δ/2)`. -/
noncomputable def localizeC2 (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => smoothCutoff a b δ hab hδ x * φ x

lemma localizeC2_hasCompactSupport (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ) :
    HasCompactSupport (localizeC2 a b δ hab hδ φ) :=
  (smoothCutoff_hasCompactSupport a b δ hab hδ).mul_right

lemma localizeC2_eq_on {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ)
    (hx : x ∈ Set.Icc a b) :
    localizeC2 a b δ hab hδ φ x = φ x := by
  have h1 : smoothCutoff a b δ hab hδ x = 1 :=
    smoothCutoff_eq_one_on_nhds hab hδ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [localizeC2, h1]

lemma localizeC2_eventuallyEq {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ)
    (hx : x ∈ Set.Icc a b) :
    localizeC2 a b δ hab hδ φ =ᶠ[𝓝 x] φ := by
  have hmem : Set.Ioo (a - δ / 2) (b + δ / 2) ∈ 𝓝 x :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  filter_upwards [hmem] with y hy
  simp [localizeC2, smoothCutoff_eq_one_on_nhds hab hδ hy]

lemma localizeC2_deriv_eq {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ)
    (hx : x ∈ Set.Icc a b) :
    deriv (localizeC2 a b δ hab hδ φ) x = deriv φ x :=
  (localizeC2_eventuallyEq hab hδ φ hx).deriv_eq

lemma localizeC2_deriv2_eq {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (φ : ℝ → ℝ)
    (hx : x ∈ Set.Icc a b) :
    deriv (deriv (localizeC2 a b δ hab hδ φ)) x = deriv (deriv φ) x := by
  have hmem : Set.Ioo (a - δ / 2) (b + δ / 2) ∈ 𝓝 x :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdeq : deriv (localizeC2 a b δ hab hδ φ) =ᶠ[𝓝 x] deriv φ := by
    filter_upwards [hmem] with y hy
    have hmemy : Set.Ioo (a - δ / 2) (b + δ / 2) ∈ 𝓝 y :=
      IsOpen.mem_nhds isOpen_Ioo hy
    have h' : localizeC2 a b δ hab hδ φ =ᶠ[𝓝 y] φ := by
      filter_upwards [hmemy] with z hz
      simp [localizeC2, smoothCutoff_eq_one_on_nhds hab hδ hz]
    exact h'.deriv_eq
  exact hdeq.deriv_eq

lemma localizeC2_generator_eq {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (b_f σ_f φ : ℝ → ℝ)
    (hx : x ∈ Set.Icc a b) :
    generator b_f σ_f (localizeC2 a b δ hab hδ φ) x = generator b_f σ_f φ x := by
  simp only [generator, localizeC2_deriv_eq hab hδ φ hx, localizeC2_deriv2_eq hab hδ φ hx]

lemma localizeC2_contDiff {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {φ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hsub : Set.Icc (a - δ) (b + δ) ⊆ s) (hφ : ContDiffOn ℝ 2 φ s) :
    ContDiff ℝ 2 (localizeC2 a b δ hab hδ φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ s
  · have hbump : ContDiffAt ℝ 2 (smoothCutoff a b δ hab hδ) x :=
      (smoothCutoff_contDiff a b δ hab hδ).contDiffAt
    have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hs.mem_nhds hx)
    exact hbump.mul hφx
  · have houtside : x < a - δ ∨ b + δ < x := by
      by_contra h
      push Not at h
      exact hx (hsub ⟨h.1, h.2⟩)
    have hzero : localizeC2 a b δ hab hδ φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      rcases houtside with h | h
      · filter_upwards [Iio_mem_nhds h] with y hy
        simp [localizeC2, smoothCutoff_eq_zero_of_outside hab hδ (Or.inl hy.le)]
      · filter_upwards [Ioi_mem_nhds h] with y hy
        simp [localizeC2, smoothCutoff_eq_zero_of_outside hab hδ (Or.inr hy.le)]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- Convenience version when `φ` is globally `C²`. -/
lemma localizeC2_contDiff_global {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (localizeC2 a b δ hab hδ φ) :=
  (smoothCutoff_contDiff a b δ hab hδ).mul hφ

/-- `posPartCube x = (max 0 x)^3`, which is `C²` on `ℝ`. -/
noncomputable def posPartCube (x : ℝ) : ℝ := if x ≤ 0 then 0 else x ^ 3

lemma posPartCube_nonneg (x : ℝ) : 0 ≤ posPartCube x := by
  unfold posPartCube; split_ifs with h
  · exact le_rfl
  · exact pow_nonneg (by linarith) 3

lemma posPartCube_eq_zero_iff (x : ℝ) : posPartCube x = 0 ↔ x ≤ 0 := by
  unfold posPartCube; split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro h0
      have hx : 0 < x := by linarith
      exact ((pow_pos hx 3).ne' h0).elim
    · intro hx; exact (h hx).elim

lemma posPartCube_hasDerivAt (x : ℝ) :
    HasDerivAt posPartCube (if x ≤ 0 then 0 else 3 * x ^ 2) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmem : Set.Iio 0 ∈ 𝓝 x := Iio_mem_nhds hx
    have heq : posPartCube =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with y hy
      rw [posPartCube, if_pos (Set.mem_Iio.mp hy).le]
    simpa [hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [if_pos le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbd : ∀ h : ℝ, ‖posPartCube h‖ ≤ |h| ^ 3 := by
      intro h; unfold posPartCube; split_ifs with hh
      · rw [norm_zero]; exact pow_nonneg (abs_nonneg h) 3
      · have hp : 0 < h := by linarith
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hp 3), abs_of_pos hp]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < Real.sqrt c by positivity)] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, posPartCube, le_refl, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero]
    calc ‖if h ≤ 0 then (0 : ℝ) else h ^ 3‖ = ‖posPartCube h‖ := rfl
      _ ≤ |h| ^ 3 := hbd h
      _ = |h| ^ 2 * |h| := by ring
      _ ≤ c * |h| := by
        have hsq : |h| ^ 2 ≤ c := by
          have := sq_le_sq' (by linarith [abs_nonneg h]) hh.le
          simpa [Real.sq_sqrt hc.le] using this
        exact mul_le_mul_of_nonneg_right hsq (abs_nonneg h)
  · have hmem : Set.Ioi 0 ∈ 𝓝 x := Ioi_mem_nhds hx
    have heq : posPartCube =ᶠ[𝓝 x] fun y : ℝ => y ^ 3 := by
      filter_upwards [hmem] with y hy
      rw [posPartCube, if_neg (not_le.mpr (Set.mem_Ioi.mp hy))]
    have hd : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    simpa [not_le.mpr hx] using hd.congr_of_eventuallyEq heq

lemma posPartCube_deriv (x : ℝ) :
    deriv posPartCube x = if x ≤ 0 then 0 else 3 * x ^ 2 :=
  (posPartCube_hasDerivAt x).deriv

lemma posPartCube_deriv_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv posPartCube) (if x ≤ 0 then 0 else 6 * x) x := by
  have heq_fn : deriv posPartCube = fun y => if y ≤ 0 then (0 : ℝ) else 3 * y ^ 2 :=
    funext posPartCube_deriv
  rw [heq_fn]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmem : Set.Iio 0 ∈ 𝓝 x := Iio_mem_nhds hx
    have heq : (fun y : ℝ => if y ≤ 0 then (0 : ℝ) else 3 * y ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with y hy
      rw [if_pos (Set.mem_Iio.mp hy).le]
    simpa [hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [if_pos le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 3 by positivity)] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, le_refl, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero]
    split_ifs with hh0
    · rw [norm_zero]; exact mul_nonneg hc.le (abs_nonneg h)
    · have hpos : 0 < h := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by nlinarith : 0 < 3 * h ^ 2)]
      rw [abs_of_pos hpos] at hh
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith
  · have hmem : Set.Ioi 0 ∈ 𝓝 x := Ioi_mem_nhds hx
    have heq : (fun y : ℝ => if y ≤ 0 then (0 : ℝ) else 3 * y ^ 2) =ᶠ[𝓝 x] fun y : ℝ => 3 * y ^ 2 := by
      filter_upwards [hmem] with y hy
      rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hy))]
    have hd : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
      have h1 := (hasDerivAt_pow 2 x).const_mul 3
      exact h1.congr_deriv (by norm_num; ring)
    simpa [not_le.mpr hx] using hd.congr_of_eventuallyEq heq

lemma posPartCube_deriv2 (x : ℝ) :
    deriv (deriv posPartCube) x = if x ≤ 0 then 0 else 6 * x :=
  (posPartCube_deriv_hasDerivAt x).deriv

lemma posPartCube_contDiff : ContDiff ℝ 2 posPartCube := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (posPartCube_hasDerivAt x).differentiableAt, ?_, ?_⟩
  · simp
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (posPartCube_deriv_hasDerivAt x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [contDiff_zero]
      have : deriv (deriv posPartCube) = fun x => if x ≤ 0 then 0 else 6 * x :=
        funext posPartCube_deriv2
      rw [this]
      refine continuous_iff_continuousAt.mpr fun x => ?_
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact (if_pos (Set.mem_Iio.mp hy).le).symm
      · rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / 6, by positivity, fun y hy => ?_⟩
        rw [Real.dist_eq, sub_zero] at hy
        simp only [le_refl, ↓reduceIte, Real.dist_eq, sub_zero]
        split_ifs with h0
        · simpa using hε
        · rw [abs_of_pos (by linarith)]; rw [abs_of_pos (by linarith)] at hy; linarith
      · refine (((continuous_const (y := (6 : ℝ))).mul continuous_id).continuousAt).congr ?_
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (if_neg (not_le.mpr (Set.mem_Ioi.mp hy))).symm

/-! ## Section 2: Stopping times, measurability, optional stopping, and barriers -/

abbrev stopVal {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) (τ ω)).untopD t

lemma stopVal_le_left {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stopVal τ t ω ≤ t := by
  unfold stopVal
  cases h : min (t : WithTop ℝ≥0) (τ ω) with
  | top => simp
  | coe u =>
    simp only [WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp (h ▸ min_le_left _ _)

lemma stopVal_coe_eq_min {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    (stopVal τ t ω : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ ω) := by
  unfold stopVal
  cases h : min (t : WithTop ℝ≥0) (τ ω) with
  | top =>
    have := h ▸ min_le_left (t : WithTop ℝ≥0) (τ ω)
    exact (not_le_of_gt (WithTop.coe_lt_top t) this).elim
  | coe u => rfl

lemma stopVal_mono_time {Ω : Type*} (τ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stopVal τ s ω ≤ stopVal τ t ω := by
  rw [← WithTop.coe_le_coe, stopVal_coe_eq_min, stopVal_coe_eq_min]
  exact min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl

lemma stopVal_eq_self_of_le {Ω : Type*} (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : stopVal τ t ω = t := by
  have := stopVal_coe_eq_min τ t ω
  rw [min_eq_left h] at this
  exact WithTop.coe_injective this

lemma stopVal_eq_untop_of_le {Ω : Type*} (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω}
    (h : τ ω ≤ (t : WithTop ℝ≥0)) : (stopVal τ t ω : WithTop ℝ≥0) = τ ω := by
  rw [stopVal_coe_eq_min, min_eq_right h]

lemma stoppedProcess_eq_stopVal {Ω β : Type*} (Y : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess Y τ t ω = Y (stopVal τ t ω) ω := by
  simp only [stoppedProcess, stopVal]
  cases h : min (t : WithTop ℝ≥0) (τ ω) with
  | top =>
    have := h ▸ min_le_left (t : WithTop ℝ≥0) (τ ω)
    exact (not_le_of_gt (WithTop.coe_lt_top t) this).elim
  | coe u =>
    simp only [WithTop.untopD_coe]

/-- Every function vanishing outside a `μ`-null set is `StronglyMeasurable[F t]`
when `F 0` contains all null sets. -/
lemma stronglyMeasurable_of_null_support {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {t : ℝ≥0} {N : Set Ω} (hN : μ N = 0) {f : Ω → ℝ} (hf : ∀ ω, ω ∉ N → f ω = 0) :
    StronglyMeasurable[F t] f := by
  have hm : Measurable[F t] f := fun s _ => by
    classical
    have h1 : f ⁻¹' s = (f ⁻¹' s ∩ N) ∪ (if (0 : ℝ) ∈ s then Nᶜ else ∅) := by
      ext ω; by_cases hω : ω ∈ N
      · simp [hω]
      · simp [hω, hf ω hω]
    rw [h1]
    refine MeasurableSet.union ?_ ?_
    · exact F.mono bot_le _ (hcomplete _ (measure_mono_null Set.inter_subset_right hN))
    · split_ifs
      · exact (F.mono bot_le _ (hcomplete N hN)).compl
      · exact @MeasurableSet.empty _ (F t)
  exact hm.stronglyMeasurable

/-- Given a null set `N`, measurability in `F t` is preserved under a.e. equality
when `F 0` contains all null sets. -/
lemma stronglyMeasurable_of_ae_eq_complete {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {t : ℝ≥0} {f g : Ω → ℝ} (hg : StronglyMeasurable[F t] g) (heq : f =ᵐ[μ] g) :
    StronglyMeasurable[F t] f := by
  have hsub : f = fun ω => g ω + (f ω - g ω) := by ext ω; ring
  rw [hsub]
  refine hg.add (stronglyMeasurable_of_null_support hcomplete (ae_iff.mp heq) ?_)
  intro ω hω
  have : f ω = g ω := by simpa using hω
  linarith

/-- Grid point `k * T / K` for `k ≤ K`, `K ≥ 1`. -/
noncomputable def gridPt (T : ℝ≥0) (K k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / (K : ℝ≥0)

lemma gridPt_mono (T : ℝ≥0) (K : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt T K i ≤ gridPt T K j := by
  unfold gridPt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) bot_le) bot_le

lemma gridPt_zero (T : ℝ≥0) (K : ℕ) : gridPt T K 0 = 0 := by simp [gridPt]

lemma gridPt_self (T : ℝ≥0) {K : ℕ} (hK : 0 < K) : gridPt T K K = T := by
  unfold gridPt
  have hK' : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp

lemma gridPt_step (T : ℝ≥0) (K : ℕ) (k : ℕ) :
    gridPt T K (k + 1) = gridPt T K k + T / (K : ℝ≥0) := by
  unfold gridPt
  push_cast
  ring

/-- Upper dyadic/uniform grid approximation of a stopping time `σ` capped at `T`. -/
noncomputable def approxStop {Ω : Type*} (T : ℝ≥0) (K : ℕ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  open Classical in
  if h : ∃ k : ℕ, k ≤ K ∧ σ ω ≤ (gridPt T K k : WithTop ℝ≥0) then
    gridPt T K (Nat.find h)
  else T

lemma approxStop_le_T {Ω : Type*} (T : ℝ≥0) {K : ℕ} (hK : 0 < K) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    approxStop T K σ ω ≤ T := by
  classical
  unfold approxStop
  split_ifs with h
  · calc gridPt T K (Nat.find h) ≤ gridPt T K K := gridPt_mono T K (Nat.find_spec h).1
      _ = T := gridPt_self T hK
  · exact le_rfl

lemma approxStop_eq_gridPt {Ω : Type*} (T : ℝ≥0) {K : ℕ} (hK : 0 < K)
    (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    ∃ k : ℕ, k ≤ K ∧ approxStop T K σ ω = gridPt T K k := by
  classical
  unfold approxStop
  split_ifs with h
  · exact ⟨Nat.find h, (Nat.find_spec h).1, rfl⟩
  · exact ⟨K, le_rfl, (gridPt_self T hK).symm⟩

lemma le_approxStop_of_le_T {Ω : Type*} (T : ℝ≥0) {K : ℕ} (σ : Ω → WithTop ℝ≥0) {ω : Ω}
    (hT : σ ω ≤ (T : WithTop ℝ≥0)) :
    σ ω ≤ (approxStop T K σ ω : WithTop ℝ≥0) := by
  classical
  unfold approxStop
  split_ifs with h
  · exact (Nat.find_spec h).2
  · exact hT

lemma approxStop_le_add_step {Ω : Type*} (T : ℝ≥0) {K : ℕ} (hK : 0 < K)
    (σ : Ω → WithTop ℝ≥0) {ω : Ω} (hT : σ ω ≤ (T : WithTop ℝ≥0)) :
    (approxStop T K σ ω : ℝ) ≤ (((σ ω).untopD T : ℝ≥0) : ℝ) + (T : ℝ) / (K : ℝ) := by
  classical
  have hex : ∃ k : ℕ, k ≤ K ∧ σ ω ≤ (gridPt T K k : WithTop ℝ≥0) :=
    ⟨K, le_rfl, by simpa [gridPt_self T hK] using hT⟩
  unfold approxStop
  rw [dif_pos hex]
  cases hk : Nat.find hex with
  | zero =>
    rw [gridPt_zero]
    simp only [NNReal.coe_zero]
    positivity
  | succ j =>
    have hlt_find : j < Nat.find hex := by omega
    have hnot : ¬ (j ≤ K ∧ σ ω ≤ (gridPt T K j : WithTop ℝ≥0)) :=
      Nat.find_min hex hlt_find
    have hspec := Nat.find_spec hex
    have hgt : (gridPt T K j : WithTop ℝ≥0) < σ ω := by
      have hjK : j ≤ K := by omega
      exact lt_of_not_ge fun hle => hnot ⟨hjK, hle⟩
    have hge_real : (gridPt T K j : ℝ) ≤ (((σ ω).untopD T : ℝ≥0) : ℝ) := by
      cases hs : σ ω with
      | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hs ▸ hT)).elim
      | coe u =>
        rw [hs] at hgt
        simp only [WithTop.untopD_coe]
        exact_mod_cast (WithTop.coe_lt_coe.mp hgt).le
    rw [gridPt_step T K j]
    push_cast
    linarith

lemma approxStop_mono {Ω : Type*} (T : ℝ≥0) {K : ℕ} (hK : 0 < K)
    {σ ρ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω ≤ ρ ω) :
    approxStop T K σ ω ≤ approxStop T K ρ ω := by
  classical
  unfold approxStop
  split_ifs with hσ hρ hρ
  · apply gridPt_mono T K
    exact Nat.find_min' hσ ⟨(Nat.find_spec hρ).1, h.trans (Nat.find_spec hρ).2⟩
  · calc gridPt T K (Nat.find hσ) ≤ gridPt T K K := gridPt_mono T K (Nat.find_spec hσ).1
      _ = T := gridPt_self T hK
  · exfalso; exact hσ ⟨Nat.find hρ, (Nat.find_spec hρ).1, h.trans (Nat.find_spec hρ).2⟩
  · exact le_rfl

lemma approxStop_le_gridPt_iff {Ω : Type*} {T : ℝ≥0} (hTpos : 0 < T) {K : ℕ} (hK : 0 < K)
    (σ : Ω → WithTop ℝ≥0) {j : ℕ} (hj : j < K) (ω : Ω) :
    approxStop T K σ ω ≤ gridPt T K j ↔ σ ω ≤ (gridPt T K j : WithTop ℝ≥0) := by
  classical
  have hstrict : ∀ a b : ℕ, gridPt T K a ≤ gridPt T K b ↔ a ≤ b := fun a b => by
    unfold gridPt
    have hK' : (0 : ℝ≥0) < K := Nat.cast_pos.mpr hK
    constructor
    · intro hle
      have h1 : (a : ℝ≥0) * T ≤ (b : ℝ≥0) * T := (div_le_div_iff_of_pos_right hK').mp hle
      have h2 : (a : ℝ≥0) ≤ (b : ℝ≥0) := le_of_mul_le_mul_right h1 hTpos
      exact_mod_cast h2
    · intro hab
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) bot_le) hK'.le
  unfold approxStop
  split_ifs with h
  · rw [hstrict]
    constructor
    · intro hle
      exact (Nat.find_spec h).2.trans (WithTop.coe_le_coe.mpr ((hstrict _ _).mpr hle))
    · intro hle
      exact Nat.find_min' h ⟨hj.le, hle⟩
  · constructor
    · intro hle
      have hle' : gridPt T K K ≤ gridPt T K j := by rwa [gridPt_self T hK]
      rw [hstrict] at hle'; omega
    · intro hle
      exact (h ⟨j, hj.le, hle⟩).elim

lemma approxStop_tendsto {Ω : Type*} (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) {ω : Ω}
    (hT : σ ω ≤ (T : WithTop ℝ≥0)) :
    Tendsto (fun n : ℕ => approxStop T (n + 1) σ ω) atTop (𝓝 ((σ ω).untopD T)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ (approxStop T (n + 1) σ ω : ℝ) := by
    have := le_approxStop_of_le_T T (K := n + 1) σ hT
    cases hs : σ ω with
    | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hs ▸ hT)).elim
    | coe u =>
      rw [hs] at this
      simp only [WithTop.untopD_coe]
      exact_mod_cast WithTop.coe_le_coe.mp this
  have h2 := approxStop_le_add_step T (Nat.succ_pos n) σ hT
  have hdiv : (T : ℝ) / ((n + 1 : ℕ) : ℝ) < ε := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have hN' : (T : ℝ) < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hN
    have hn' : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 1)
    nlinarith
  change dist (approxStop T (n + 1) σ ω) ((σ ω).untopD T) < ε
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

lemma stronglyMeasurable_approxStop_eval {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) {K : ℕ} (hK : 0 < K) :
    StronglyMeasurable[F t] (fun ω => X (approxStop t K τ ω) ω) := by
  by_cases ht0 : t = 0
  · subst ht0
    have : (fun ω => X (approxStop 0 K τ ω) ω) = X 0 := by
      ext ω; obtain ⟨k, _, hk⟩ := approxStop_eq_gridPt 0 hK τ ω; simp [hk, gridPt]
    rw [this]
    exact (hX 0).stronglyMeasurable
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have hEq : (fun ω => X (approxStop t K τ ω) ω) =
        ∑ k ∈ Finset.range (K + 1),
          ({ω | approxStop t K τ ω = gridPt t K k}).indicator (X (gridPt t K k)) := by
      ext ω
      rw [Finset.sum_apply]
      obtain ⟨k0, hk0, heq⟩ := approxStop_eq_gridPt t hK τ ω
      rw [Finset.sum_eq_single k0]
      · simp [Set.indicator_of_mem, heq]
      · intro k hk hne
        rw [Set.indicator_of_notMem]
        intro hmem
        have : gridPt t K k = gridPt t K k0 := (Set.mem_ofPred_eq.mp hmem).symm.trans heq
        have hK' : (0 : ℝ≥0) < K := Nat.cast_pos.mpr hK
        have hmul : (k : ℝ≥0) * t = (k0 : ℝ≥0) * t := by
          unfold gridPt at this; exact (div_left_inj' hK'.ne').mp this
        have hk_eq : (k : ℝ≥0) = (k0 : ℝ≥0) := mul_right_cancel₀ htpos.ne' hmul
        exact hne (by exact_mod_cast hk_eq)
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hEq]
    refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hgk_le : gridPt t K k ≤ t := by
      calc gridPt t K k ≤ gridPt t K K := gridPt_mono t K hk_le
        _ = t := gridPt_self t hK
    have hstrict : ∀ a b : ℕ, gridPt t K a ≤ gridPt t K b ↔ a ≤ b := fun a b => by
      unfold gridPt
      have hK' : (0 : ℝ≥0) < K := Nat.cast_pos.mpr hK
      constructor
      · intro hle
        exact_mod_cast le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right hK').mp hle) htpos
      · intro hab
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) bot_le) hK'.le
    have hmeas_set : MeasurableSet[F t] {ω | approxStop t K τ ω = gridPt t K k} := by
      have hset_eq : {ω | approxStop t K τ ω = gridPt t K k} =
          {ω | approxStop t K τ ω ≤ gridPt t K k} \
            if k = 0 then ∅ else {ω | approxStop t K τ ω ≤ gridPt t K (k - 1)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        obtain ⟨j, _, heq⟩ := approxStop_eq_gridPt t hK τ ω
        rw [heq]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, Set.mem_empty_iff_false, not_false_eq_true, and_true]
          constructor
          · intro h0; exact h0.le
          · intro hle; exact le_antisymm hle (by simp [gridPt])
        · simp only [hk0, ↓reduceIte, Set.mem_ofPred_eq, heq, hstrict]
          constructor
          · intro h0
            have h1 := (hstrict j k).mp h0.le
            have h2 := (hstrict k j).mp h0.ge
            omega
          · intro ⟨h1, h2⟩
            have hj_eq : j = k := by omega
            subst hj_eq; rfl
      rw [hset_eq]
      have hle_meas : MeasurableSet[F t] {ω | approxStop t K τ ω ≤ gridPt t K k} := by
        by_cases hlt : k < K
        · rw [show {ω | approxStop t K τ ω ≤ gridPt t K k} =
              {ω | τ ω ≤ (gridPt t K k : WithTop ℝ≥0)} from
            Set.ext fun ω => approxStop_le_gridPt_iff htpos hK τ hlt ω]
          exact F.mono hgk_le _ (hτ (gridPt t K k))
        · have hkK : k = K := by omega
          rw [hkK, gridPt_self t hK, show {ω | approxStop t K τ ω ≤ t} = Set.univ from
            Set.eq_univ_of_forall fun ω => approxStop_le_T t hK τ ω]
          exact MeasurableSet.univ
      refine hle_meas.diff ?_
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hlt' : k - 1 < K := by omega
        rw [show {ω | approxStop t K τ ω ≤ gridPt t K (k - 1)} =
            {ω | τ ω ≤ (gridPt t K (k - 1) : WithTop ℝ≥0)} from
          Set.ext fun ω => approxStop_le_gridPt_iff htpos hK τ hlt' ω]
        have hgk'_le : gridPt t K (k - 1) ≤ t := by
          calc gridPt t K (k - 1) ≤ gridPt t K K := gridPt_mono t K hlt'.le
            _ = t := gridPt_self t hK
        exact F.mono hgk'_le _ (hτ (gridPt t K (k - 1)))
    exact ((hX (gridPt t K k)).mono (F.mono hgk_le) le_rfl).stronglyMeasurable.indicator hmeas_set

lemma stronglyMeasurable_stopped_X {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) :
    StronglyMeasurable[F t] (fun ω => X (stopVal τ t ω) ω) := by
  let g : ℕ → Ω → ℝ := fun n ω => X (approxStop t (n + 1) τ ω) ω
  have hgm : ∀ n, StronglyMeasurable[F t] (g n) :=
    fun n => stronglyMeasurable_approxStop_eval hX hτ t (Nat.succ_pos n)
  let E : Set Ω := {ω | Tendsto (fun n => g n ω) atTop (𝓝 (X (stopVal τ t ω) ω))}
  have hE_ae : ∀ᵐ ω ∂μ, ω ∈ E := by
    filter_upwards [hcont] with ω hω
    change Tendsto (fun n => X (approxStop t (n + 1) τ ω) ω) atTop (𝓝 (X (stopVal τ t ω) ω))
    have htend : Tendsto (fun n => approxStop t (n + 1) τ ω) atTop (𝓝 (stopVal τ t ω)) := by
      by_cases ht0 : t = 0
      · subst ht0
        have h0 : ∀ n, approxStop 0 (n + 1) τ ω = 0 := by
          intro n; obtain ⟨k, _, hk⟩ := approxStop_eq_gridPt 0 (Nat.succ_pos n) τ ω; simp [hk, gridPt]
        simp [h0, stopVal]
      · by_cases hle : τ ω ≤ (t : WithTop ℝ≥0)
        · have hmin : stopVal τ t ω = (τ ω).untopD t := by
            unfold stopVal; rw [min_eq_right hle]
          rw [hmin]; exact approxStop_tendsto t τ hle
        · have hgt : (t : WithTop ℝ≥0) < τ ω := lt_of_not_ge hle
          have hconst : ∀ n, approxStop t (n + 1) τ ω = t := by
            intro n
            classical
            unfold approxStop
            split_ifs with hex
            · obtain ⟨k, hk, hτk⟩ := hex
              have h1 : (t : WithTop ℝ≥0) < (gridPt t (n + 1) k : WithTop ℝ≥0) := hgt.trans_le hτk
              have h2 : gridPt t (n + 1) k ≤ t :=
                (gridPt_mono t (n + 1) hk).trans_eq (gridPt_self t (Nat.succ_pos n))
              exact (not_le_of_gt h1 (WithTop.coe_le_coe.mpr h2)).elim
            · rfl
          have hmin : stopVal τ t ω = t := stopVal_eq_self_of_le τ hgt.le
          rw [hmin]; simp [hconst]
    exact (hω.tendsto _).comp htend
  have hE_compl_null : μ Eᶜ = 0 := ae_iff.mp hE_ae
  have hE_meas : MeasurableSet[F t] E := by
    have h1 : MeasurableSet[F t] Eᶜ := F.mono (bot_le : (0 : ℝ≥0) ≤ t) Eᶜ (hcomplete Eᶜ hE_compl_null)
    simpa only [compl_compl] using h1.compl
  have hEq : (fun ω => X (stopVal τ t ω) ω) =
      fun ω => E.indicator (fun ω => X (stopVal τ t ω) ω) ω +
        Eᶜ.indicator (fun ω => X (stopVal τ t ω) ω) ω := by
    ext ω; by_cases h : ω ∈ E <;> simp [h]
  rw [hEq]
  refine StronglyMeasurable.add ?_ ?_
  · refine stronglyMeasurable_of_tendsto atTop (fun n => (hgm n).indicator hE_meas)
      (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases h : ω ∈ E
    · simpa [Set.indicator_of_mem h] using (show Tendsto (fun n => g n ω) atTop (𝓝 (X (stopVal τ t ω) ω)) from h)
    · simp [Set.indicator_of_notMem h]
  · exact stronglyMeasurable_of_null_support hcomplete hE_compl_null fun ω hω =>
      Set.indicator_of_notMem (by simpa using hω) _

/-! ## Section 2b: Optional stopping and generator inequalities -/

/-- Bounded-on-`[0, T]` continuous martingale optional stopping on an event `A ∈ F_σ`. -/
lemma optional_stopping_setIntegral {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (_hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω))
    {T : ℝ≥0} {B : ℝ} (hbnd : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ, |M t ω| ≤ B)
    {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hρ : IsStoppingTime F ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0))
    {A : Set Ω} (hA : ∀ u : ℝ≥0, MeasurableSet[F u] (A ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)})) :
    ∫ ω in A, M ((ρ ω).untopD T) ω ∂μ = ∫ ω in A, M ((σ ω).untopD T) ω ∂μ := by
  have hσT : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0) := fun ω => (hσρ ω).trans (hρT ω)
  have hA_meas : MeasurableSet A := by
    have : A = A ∩ {ω | σ ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω; exact ⟨fun h => ⟨h, hσT ω⟩, fun h => h.1⟩
    rw [this]
    exact F.le T _ (hA T)
  have hB_nn : 0 ≤ B := by
    have h0 := hbnd 0 bot_le
    obtain ⟨ω, hω⟩ := h0.exists
    exact (abs_nonneg _).trans hω
  -- Step 1: exact equality for the uniform grid approximations `approxStop T (n + 1)`
  have hgrid : ∀ n : ℕ,
      ∫ ω in A, M (approxStop T (n + 1) ρ ω) ω ∂μ =
        ∫ ω in A, M (approxStop T (n + 1) σ ω) ω ∂μ := by
    intro n
    set K := n + 1
    have hK : 0 < K := Nat.succ_pos n
    by_cases hT0 : T = 0
    · subst hT0
      have h1 : ∀ ω, approxStop 0 K ρ ω = 0 := fun ω => by
        obtain ⟨k, _, hk⟩ := approxStop_eq_gridPt 0 hK ρ ω; simp [hk, gridPt]
      have h2 : ∀ ω, approxStop 0 K σ ω = 0 := fun ω => by
        obtain ⟨k, _, hk⟩ := approxStop_eq_gridPt 0 hK σ ω; simp [hk, gridPt]
      simp [h1, h2]
    · have hTpos : 0 < T := pos_iff_ne_zero.mpr hT0
      have hstrict : ∀ a b : ℕ, gridPt T K a ≤ gridPt T K b ↔ a ≤ b := fun a b => by
        unfold gridPt
        have hK' : (0 : ℝ≥0) < K := Nat.cast_pos.mpr hK
        exact ⟨fun hle => by exact_mod_cast le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right hK').mp hle) hTpos,
               fun hab => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) bot_le) hK'.le⟩
      have htele : ∀ ω, M (approxStop T K ρ ω) ω - M (approxStop T K σ ω) ω =
          ∑ j ∈ Finset.range K,
            ({ω | approxStop T K σ ω ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω}).indicator
              (fun ω => M (gridPt T K (j + 1)) ω - M (gridPt T K j) ω) ω := by
        intro ω
        obtain ⟨k1, hk1, heq1⟩ := approxStop_eq_gridPt T hK σ ω
        obtain ⟨k2, hk2, heq2⟩ := approxStop_eq_gridPt T hK ρ ω
        have hk12 : k1 ≤ k2 := (hstrict k1 k2).mp (by rw [← heq1, ← heq2]; exact approxStop_mono T hK (hσρ ω))
        rw [heq1, heq2]
        have hsum : ∀ j ∈ Finset.range K,
            ({ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'}).indicator
              (fun ω' => M (gridPt T K (j + 1)) ω' - M (gridPt T K j) ω') ω =
            if k1 ≤ j ∧ j < k2 then M (gridPt T K (j + 1)) ω - M (gridPt T K j) ω else 0 := by
          intro j _
          have hcond : (approxStop T K σ ω ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω) ↔
              (k1 ≤ j ∧ j < k2) := by
            rw [heq1, heq2, hstrict, lt_iff_not_ge, hstrict, not_le]
          by_cases hc : k1 ≤ j ∧ j < k2
          · have hmem : ω ∈ {ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'} :=
              hcond.mpr hc
            rw [Set.indicator_of_mem hmem, if_pos hc]
          · have hnot : ω ∉ {ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'} :=
              mt hcond.mp hc
            rw [Set.indicator_of_notMem hnot, if_neg hc]
        rw [Finset.sum_congr rfl hsum]
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range K).filter (fun j => k1 ≤ j ∧ j < k2) = Finset.Ico k1 k2 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt]
        have htel : ∀ a b : ℕ, a ≤ b →
            ∑ j ∈ Finset.Ico a b, (M (gridPt T K (j + 1)) ω - M (gridPt T K j) ω) =
              M (gridPt T K b) ω - M (gridPt T K a) ω := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ b hab ih =>
            rw [Finset.sum_Ico_succ_top hab, ih]; ring
        exact (htel k1 k2 hk12).symm
      have hint_term : ∀ j ∈ Finset.range K,
          Integrable (fun ω =>
            ({ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'}).indicator
              (fun ω' => M (gridPt T K (j + 1)) ω' - M (gridPt T K j) ω') ω) (μ.restrict A) := by
        intro j hj
        have hj' : j < K := Finset.mem_range.mp hj
        have hset_m : MeasurableSet[F (gridPt T K j)]
            {ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'} := by
          have : {ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'} =
              {ω' | σ ω' ≤ (gridPt T K j : WithTop ℝ≥0)} \
                {ω' | ρ ω' ≤ (gridPt T K j : WithTop ℝ≥0)} := by
            ext ω'; simp [approxStop_le_gridPt_iff hTpos hK σ hj',
              approxStop_le_gridPt_iff hTpos hK ρ hj', lt_iff_not_ge]
          rw [this]
          exact (hσ (gridPt T K j)).diff (hρ (gridPt T K j))
        refine ((((hM.integrable (gridPt T K (j + 1))).sub (hM.integrable (gridPt T K j))).indicator
          (F.le _ _ hset_m)).mono_measure Measure.restrict_le_self)
      have hint_rho : Integrable (fun ω => M (approxStop T K ρ ω) ω) (μ.restrict A) := by
        refine Integrable.mono' (integrable_const B) ?_ ?_
        · have hsm := stronglyMeasurable_approxStop_eval (fun u => (hM.1 u).measurable) hρ T hK
          exact hsm.mono (F.le T) |>.aestronglyMeasurable
        · filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun k : Fin (K + 1) =>
            hbnd (gridPt T K k.val) ((gridPt_mono T K (Nat.lt_succ_iff.mp k.isLt)).trans_eq (gridPt_self T hK)))]
            with ω hω
          obtain ⟨k, hk, heq⟩ := approxStop_eq_gridPt T hK ρ ω
          rw [heq, Real.norm_eq_abs]
          exact hω ⟨k, Nat.lt_succ_of_le hk⟩
      have hint_sigma : Integrable (fun ω => M (approxStop T K σ ω) ω) (μ.restrict A) := by
        refine Integrable.mono' (integrable_const B) ?_ ?_
        · have hsm := stronglyMeasurable_approxStop_eval (fun u => (hM.1 u).measurable) hσ T hK
          exact hsm.mono (F.le T) |>.aestronglyMeasurable
        · filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr fun k : Fin (K + 1) =>
            hbnd (gridPt T K k.val) ((gridPt_mono T K (Nat.lt_succ_iff.mp k.isLt)).trans_eq (gridPt_self T hK)))]
            with ω hω
          obtain ⟨k, hk, heq⟩ := approxStop_eq_gridPt T hK σ ω
          rw [heq, Real.norm_eq_abs]
          exact hω ⟨k, Nat.lt_succ_of_le hk⟩
      have hdiff0 : ∫ ω in A, (M (approxStop T K ρ ω) ω - M (approxStop T K σ ω) ω) ∂μ = 0 := by
        rw [show (fun ω => M (approxStop T K ρ ω) ω - M (approxStop T K σ ω) ω) =
            fun ω => ∑ j ∈ Finset.range K,
              ({ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'}).indicator
                (fun ω' => M (gridPt T K (j + 1)) ω' - M (gridPt T K j) ω') ω from funext htele]
        rw [integral_finsetSum _ hint_term]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' : j < K := Finset.mem_range.mp hj
        let E_j : Set Ω := {ω' | approxStop T K σ ω' ≤ gridPt T K j ∧ gridPt T K j < approxStop T K ρ ω'}
        have hAE_eq : A ∩ E_j =
            (A ∩ {ω' | σ ω' ≤ (gridPt T K j : WithTop ℝ≥0)}) \
              {ω' | ρ ω' ≤ (gridPt T K j : WithTop ℝ≥0)} := by
          ext ω'; simp [E_j, approxStop_le_gridPt_iff hTpos hK σ hj',
            approxStop_le_gridPt_iff hTpos hK ρ hj', lt_iff_not_ge, and_assoc]
        have hAE_meas : MeasurableSet[F (gridPt T K j)] (A ∩ E_j) := by
          rw [hAE_eq]
          exact (hA (gridPt T K j)).diff (hρ (gridPt T K j))
        have hEj_meas : MeasurableSet E_j := by
          have h1 : E_j = {ω' | σ ω' ≤ (gridPt T K j : WithTop ℝ≥0)} \
              {ω' | ρ ω' ≤ (gridPt T K j : WithTop ℝ≥0)} := by
            ext ω'; simp [E_j, approxStop_le_gridPt_iff hTpos hK σ hj',
              approxStop_le_gridPt_iff hTpos hK ρ hj', lt_iff_not_ge]
          rw [h1]
          exact F.le _ _ ((hσ (gridPt T K j)).diff (hρ (gridPt T K j)))
        rw [setIntegral_indicator hEj_meas,
            integral_sub ((hM.integrable _).mono_measure Measure.restrict_le_self)
                         ((hM.integrable _).mono_measure Measure.restrict_le_self)]
        have hle_j : gridPt T K j ≤ gridPt T K (j + 1) := gridPt_mono T K (Nat.le_succ j)
        have heq_m := hM.setIntegral_eq hle_j hAE_meas
        linarith
      rw [integral_sub hint_rho hint_sigma] at hdiff0
      linarith
  -- Step 2: dominated convergence as `n → ∞`
  have hall_bnd : ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ T → |M (q : ℝ).toNNReal ω| ≤ B :=
    ae_all_iff.mpr fun q => by
      by_cases hq : (q : ℝ).toNNReal ≤ T
      · filter_upwards [hbnd (q : ℝ).toNNReal hq] with ω hω _; exact hω
      · exact ae_of_all _ fun _ h => (hq h).elim
  have hbnd_cont : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ B := by
    filter_upwards [hcont, hall_bnd, hbnd T le_rfl] with ω hω hq hTω t ht
    by_cases htT : t = T
    · rwa [htT]
    · have ht_lt : t < T := lt_of_le_of_ne ht htT
      have hsub : ∀ ε > 0, |M t ω| < B + ε := by
        intro ε hε
        have hopen : ∀ᶠ s in 𝓝 t, |M s ω - M t ω| < ε := by
          have := (hω.continuousAt (x := t)).tendsto
          rw [Metric.tendsto_nhds] at this
          simpa [Real.dist_eq] using this ε hε
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hopen
        set hi := min (T : ℝ) ((t : ℝ) + δ / 2)
        have hlt_hi : (t : ℝ) < hi := lt_min (by exact_mod_cast ht_lt) (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_hi
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by linarith [t.coe_nonneg]
        have hq_coe : ((q : ℝ).toNNReal : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nn
        have hq_leT : (q : ℝ).toNNReal ≤ T := by
          exact_mod_cast (hq_coe.trans_le (hq2.le.trans (min_le_left _ _)))
        have hdist : dist (q : ℝ).toNNReal t < δ := by
          rw [NNReal.dist_eq, hq_coe, abs_of_nonneg (by linarith)]
          linarith [hq2.trans_le (min_le_right _ _)]
        have hdiff := hδp hdist
        have hqb := hq q hq_leT
        calc |M t ω| = |M (q : ℝ).toNNReal ω - (M (q : ℝ).toNNReal ω - M t ω)| := by congr 1; ring
          _ ≤ |M (q : ℝ).toNNReal ω| + |M (q : ℝ).toNNReal ω - M t ω| := abs_sub _ _
          _ < B + ε := by linarith
      by_contra hgt
      push Not at hgt
      have hlt' := hsub ((|M t ω| - B) / 2) (by linarith)
      linarith
  have htend_int : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
      (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)),
      Tendsto (fun n : ℕ => ∫ ω in A, M (approxStop T (n + 1) τ ω) ω ∂μ) atTop
        (𝓝 (∫ ω in A, M ((τ ω).untopD T) ω ∂μ)) := by
    intro τ hτ hτT
    refine tendsto_integral_of_dominated_convergence (fun _ => B) ?_ (integrable_const B) ?_ ?_
    · intro n
      exact (stronglyMeasurable_approxStop_eval (fun u => (hM.1 u).measurable) hτ T (Nat.succ_pos n)).mono
        (F.le T) |>.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_of_ae hbnd_cont] with ω hω
      rw [Real.norm_eq_abs]
      exact hω _ (approxStop_le_T T (Nat.succ_pos n) τ ω)
    · filter_upwards [ae_restrict_of_ae hcont] with ω hω
      exact (hω.tendsto _).comp (approxStop_tendsto T τ (hτT ω))
  have h1 := htend_int ρ hρ hρT
  have h2 := htend_int σ hσ hσT
  have h2' : Tendsto (fun n : ℕ => ∫ ω in A, M (approxStop T (n + 1) ρ ω) ω ∂μ) atTop
      (𝓝 (∫ ω in A, M ((σ ω).untopD T) ω ∂μ)) := by
    simpa only [hgrid] using h2
  exact tendsto_nhds_unique h1 h2'

/-- Exact generator stopped identity: for `φ ∈ C²_c`, stopping times `σ ≤ ρ ≤ T`, and `A ∈ F_σ`,
`∫_A φ(X_ρ) - ∫_A φ(X_σ) = ∫_A (∫_σ^ρ generator b σ_c φ (X s))`. -/
lemma generator_stopped_integral_eq {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hσc : Continuous σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    {T : ℝ≥0} {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hρ : IsStoppingTime F ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0))
    {A : Set Ω} (hA : ∀ u : ℝ≥0, MeasurableSet[F u] (A ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)})) :
    ∫ ω in A, φ (X ((ρ ω).untopD T) ω) ∂μ - ∫ ω in A, φ (X ((σ ω).untopD T) ω) ∂μ =
      ∫ ω in A, (∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) ∂μ := by
  have hσT : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0) := fun ω => (hσρ ω).trans (hρT ω)
  have hA_meas : MeasurableSet A := by
    have : A = A ∩ {ω | σ ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω; exact ⟨fun h => ⟨h, hσT ω⟩, fun h => h.1⟩
    rw [this]; exact F.le T _ (hA T)
  have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω) := by
    filter_upwards [hX.2.1] with ω hω; exact hω.2
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    have hφ2 : ContDiff ℝ (1 + 1) φ := by
      rwa [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact (contDiff_succ_iff_deriv.mp hφ2).2.2.continuous_deriv (by norm_num)
  have hgen_cont : Continuous (generator b σ_c φ) := by
    unfold generator
    exact (hb.mul hφ'_cont).add (((hσc.pow 2).div_const 2).mul hφ''_cont)
  have hgen_supp : HasCompactSupport (generator b σ_c φ) :=
    (hsupp.deriv.mul_left).add (hsupp.deriv.deriv.mul_left)
  obtain ⟨B1, hB1⟩ := hφ_cont.bounded_above_of_compact_support hsupp
  obtain ⟨B2, hB2⟩ := hgen_cont.bounded_above_of_compact_support hgen_supp
  have hB2_nn : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    φ (X t ω) - φ x₀ - ∫ s in (0 : ℝ)..(t : ℝ), generator b σ_c φ (X s.toNNReal ω)
  have hM : Martingale M F μ := hX.2.2 φ hφ hsupp
  have hM_cont : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω) := by
    filter_upwards [hcont_X] with ω hω
    have h1 : Continuous (fun t : ℝ≥0 => φ (X t ω) - φ x₀) := (hφ_cont.comp hω).sub continuous_const
    have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
      hgen_cont.comp (hω.comp continuous_real_toNNReal)
    have h2 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, generator b σ_c φ (X s.toNNReal ω)) :=
      intervalIntegral.continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0
    exact h1.sub (h2.comp NNReal.continuous_coe)
  have hM_bnd_all : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ 2 * B1 + (T : ℝ) * B2 := by
    filter_upwards [hcont_X] with ω hω t ht
    have h1 : |φ (X t ω)| ≤ B1 := by simpa [Real.norm_eq_abs] using hB1 (X t ω)
    have h2 : |φ x₀| ≤ B1 := by simpa [Real.norm_eq_abs] using hB1 x₀
    have h3 : |∫ s in (0 : ℝ)..(t : ℝ), generator b σ_c φ (X s.toNNReal ω)| ≤ (T : ℝ) * B2 := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) (a := (0 : ℝ)) (b := (t : ℝ))
        (C := B2) (fun s _ => hB2 (X s.toNNReal ω))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hi
      have hmul := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (T : ℝ) by exact_mod_cast ht) hB2_nn
      linarith
    change |φ (X t ω) - φ x₀ - _| ≤ _
    linarith [abs_sub (φ (X t ω) - φ x₀) (∫ s in (0 : ℝ)..(t : ℝ), generator b σ_c φ (X s.toNNReal ω)),
              abs_sub (φ (X t ω)) (φ x₀)]
  have hM_bnd : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂μ, |M t ω| ≤ 2 * B1 + (T : ℝ) * B2 :=
    fun t ht => by filter_upwards [hM_bnd_all] with ω hω; exact hω t ht
  have hopt := optional_stopping_setIntegral hcomplete hM hM_cont hM_bnd hσ hρ hσρ hρT hA
  have hX_meas : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      AEStronglyMeasurable (fun ω => X ((τ ω).untopD T) ω) (μ.restrict A) := fun τ hτ hτT => by
    have heq : (fun ω => X ((τ ω).untopD T) ω) = fun ω => X (stopVal τ T ω) ω := by
      ext ω; congr 1; unfold stopVal; rw [min_eq_right (hτT ω)]
    rw [heq]
    exact ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ T).mono (F.le T)).aestronglyMeasurable
  have hint_φ : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      Integrable (fun ω => φ (X ((τ ω).untopD T) ω)) (μ.restrict A) := fun τ hτ hτT =>
    Integrable.mono' (integrable_const B1)
      (hφ_cont.comp_aestronglyMeasurable (hX_meas τ hτ hτT)) (ae_of_all _ fun _ => hB1 _)
  have hint_M : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      Integrable (fun ω => M ((τ ω).untopD T) ω) (μ.restrict A) := fun τ hτ hτT => by
    have hsm : AEStronglyMeasurable (fun ω => M ((τ ω).untopD T) ω) (μ.restrict A) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n ω => M (approxStop T (n + 1) τ ω) ω)
        (fun n => ((stronglyMeasurable_approxStop_eval (fun u => (hM.1 u).measurable) hτ T (Nat.succ_pos n)).mono
          (F.le T)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae hM_cont] with ω hω
      exact (hω.tendsto _).comp (approxStop_tendsto T τ (hτT ω))
    refine Integrable.mono' (integrable_const (2 * B1 + (T : ℝ) * B2)) hsm ?_
    filter_upwards [ae_restrict_of_ae hM_bnd_all] with ω hω
    rw [Real.norm_eq_abs]
    have hleT : (τ ω).untopD T ≤ T := by
      cases hs : τ ω with
      | top => simp
      | coe u => exact WithTop.coe_le_coe.mp (hs ▸ hτT ω)
    exact hω _ hleT
  have hint_I : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      Integrable (fun ω => ∫ s in (0 : ℝ)..(((τ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) := fun τ hτ hτT => by
    have heq : (fun ω => ∫ s in (0 : ℝ)..(((τ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) =
        fun ω => φ (X ((τ ω).untopD T) ω) - φ x₀ - M ((τ ω).untopD T) ω := by
      ext ω; simp [M]
    rw [heq]
    exact ((hint_φ τ hτ hτT).sub (integrable_const _)).sub (hint_M τ hτ hτT)
  have hdiff_eq : (fun ω => M ((ρ ω).untopD T) ω - M ((σ ω).untopD T) ω) =
      fun ω => (φ (X ((ρ ω).untopD T) ω) - φ (X ((σ ω).untopD T) ω)) -
        ((∫ s in (0 : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) -
          (∫ s in (0 : ℝ)..(((σ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω))) := by
    ext ω; simp [M]; ring
  have h0 : ∫ ω in A, (M ((ρ ω).untopD T) ω - M ((σ ω).untopD T) ω) ∂μ = 0 := by
    rw [integral_sub (hint_M ρ hρ hρT) (hint_M σ hσ hσT), hopt, sub_self]
  have h0' : ∫ ω in A, (φ (X ((ρ ω).untopD T) ω) - φ (X ((σ ω).untopD T) ω)) ∂μ -
      ∫ ω in A, ((∫ s in (0 : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) -
        ∫ s in (0 : ℝ)..(((σ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) ∂μ = 0 := by
    have hf1 : Integrable (fun ω => φ (X ((ρ ω).untopD T) ω) - φ (X ((σ ω).untopD T) ω)) (μ.restrict A) :=
      (hint_φ ρ hρ hρT).sub (hint_φ σ hσ hσT)
    have hf2 : Integrable (fun ω =>
        (∫ s in (0 : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) -
        ∫ s in (0 : ℝ)..(((σ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) :=
      (hint_I ρ hρ hρT).sub (hint_I σ hσ hσT)
    rw [← integral_sub hf1 hf2, ← hdiff_eq, h0]
  rw [integral_sub (hint_φ ρ hρ hρT) (hint_φ σ hσ hσT)] at h0'
  have hsub_ae : (fun ω => (∫ s in (0 : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) -
      ∫ s in (0 : ℝ)..(((σ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) =ᵐ[μ.restrict A]
      fun ω => ∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω) := by
    filter_upwards [ae_restrict_of_ae hcont_X] with ω hω
    have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
      hgen_cont.comp (hω.comp continuous_real_toNNReal)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) (0 : ℝ) (((σ ω).untopD T : ℝ≥0) : ℝ))
      (hgc.intervalIntegrable (μ := volume) (((σ ω).untopD T : ℝ≥0) : ℝ) (((ρ ω).untopD T : ℝ≥0) : ℝ))
    linarith
  rw [← integral_congr_ae hsub_ae]
  linarith

/-- Generator stopped inequality: for `φ ∈ C²_c`, stopping times `σ ≤ ρ ≤ T`, and `A ∈ F_σ`,
if `generator b σ_c φ (X u ω) ≤ C` for `u ∈ [σ ω, ρ ω]` a.e. on `A`, then
`∫_A φ(X_ρ) ≤ ∫_A φ(X_σ) + C * ∫_A (ρ - σ)`. -/
lemma generator_stopped_le {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hσc : Continuous σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    {T : ℝ≥0} {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hρ : IsStoppingTime F ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0))
    {A : Set Ω} (hA : ∀ u : ℝ≥0, MeasurableSet[F u] (A ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)}))
    {C : ℝ}
    (hgen : ∀ᵐ ω ∂μ, ω ∈ A → ∀ u : ℝ,
      (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ u → u ≤ (((ρ ω).untopD T : ℝ≥0) : ℝ) →
        generator b σ_c φ (X u.toNNReal ω) ≤ C) :
    ∫ ω in A, φ (X ((ρ ω).untopD T) ω) ∂μ ≤
      ∫ ω in A, φ (X ((σ ω).untopD T) ω) ∂μ +
        C * ∫ ω in A, ((((ρ ω).untopD T : ℝ≥0) : ℝ) - (((σ ω).untopD T : ℝ≥0) : ℝ)) ∂μ := by
  have hσT : ∀ ω, σ ω ≤ (T : WithTop ℝ≥0) := fun ω => (hσρ ω).trans (hρT ω)
  have hA_meas : MeasurableSet A := by
    have : A = A ∩ {ω | σ ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω; exact ⟨fun h => ⟨h, hσT ω⟩, fun h => h.1⟩
    rw [this]; exact F.le T _ (hA T)
  have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω) := by
    filter_upwards [hX.2.1] with ω hω; exact hω.2
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    have hφ2 : ContDiff ℝ (1 + 1) φ := by
      rwa [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
    exact (contDiff_succ_iff_deriv.mp hφ2).2.2.continuous_deriv (by norm_num)
  have hgen_cont : Continuous (generator b σ_c φ) := by
    unfold generator
    exact (hb.mul hφ'_cont).add (((hσc.pow 2).div_const 2).mul hφ''_cont)
  have hgen_supp : HasCompactSupport (generator b σ_c φ) :=
    (hsupp.deriv.mul_left).add (hsupp.deriv.deriv.mul_left)
  obtain ⟨B1, hB1⟩ := hφ_cont.bounded_above_of_compact_support hsupp
  obtain ⟨B2, hB2⟩ := hgen_cont.bounded_above_of_compact_support hgen_supp
  have heq := generator_stopped_integral_eq hcomplete hb hσc hX hφ hsupp hσ hρ hσρ hρT hA
  have hτ_meas : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      AEStronglyMeasurable (fun ω => (((τ ω).untopD T : ℝ≥0) : ℝ)) (μ.restrict A) := fun τ hτ hτT => by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω => ((approxStop T (n + 1) τ ω : ℝ≥0) : ℝ))
      (fun n => ((stronglyMeasurable_approxStop_eval (X := fun t _ => (t : ℝ))
        (fun _ => measurable_const) hτ T (Nat.succ_pos n)).mono (F.le T)).aestronglyMeasurable)
      (ae_of_all _ fun ω => (NNReal.continuous_coe.tendsto _).comp (approxStop_tendsto T τ (hτT ω)))
  have hint_t : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
      (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
      Integrable (fun ω => (((τ ω).untopD T : ℝ≥0) : ℝ)) (μ.restrict A) := fun τ hτ hτT =>
    Integrable.mono' (integrable_const (T : ℝ)) (hτ_meas τ hτ hτT)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        have : (τ ω).untopD T ≤ T := by
          cases hs : τ ω with
          | top => simp
          | coe u => exact WithTop.coe_le_coe.mp (hs ▸ hτT ω)
        exact_mod_cast this)
  have hint_I : Integrable (fun ω =>
      ∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) := by
    have hsm : AEStronglyMeasurable (fun ω =>
        ∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
          generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) := by
      have hX_m : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
          (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
          AEStronglyMeasurable (fun ω => X ((τ ω).untopD T) ω) (μ.restrict A) := fun τ hτ hτT => by
        have h1 : (fun ω => X ((τ ω).untopD T) ω) = fun ω => X (stopVal τ T ω) ω := by
          ext ω; congr 1; unfold stopVal; rw [min_eq_right (hτT ω)]
        rw [h1]
        exact ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ T).mono (F.le T)).aestronglyMeasurable
      have hM_s : Martingale (fun t ω => φ (X t ω) - φ x₀ -
          ∫ s in (0 : ℝ)..(t : ℝ), generator b σ_c φ (X s.toNNReal ω)) F μ :=
        hX.2.2 φ hφ hsupp
      have hI_m : ∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime F τ →
          (∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) →
          AEStronglyMeasurable (fun ω => ∫ s in (0 : ℝ)..(((τ ω).untopD T : ℝ≥0) : ℝ),
            generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) := fun τ hτ hτT => by
        have hMm : AEStronglyMeasurable (fun ω => φ (X ((τ ω).untopD T) ω) - φ x₀ -
            ∫ s in (0 : ℝ)..(((τ ω).untopD T : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) (μ.restrict A) := by
          refine aestronglyMeasurable_of_tendsto_ae atTop
            (fun n => ((stronglyMeasurable_approxStop_eval (fun u => (hM_s.1 u).measurable)
              hτ T (Nat.succ_pos n)).mono (F.le T)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_of_ae hcont_X] with ω hω
          have h1 : Continuous (fun t : ℝ≥0 => φ (X t ω) - φ x₀) := (hφ_cont.comp hω).sub continuous_const
          have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
            hgen_cont.comp (hω.comp continuous_real_toNNReal)
          have h2 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, generator b σ_c φ (X s.toNNReal ω)) :=
            intervalIntegral.continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0
          exact ((h1.sub (h2.comp NNReal.continuous_coe)).tendsto _).comp (approxStop_tendsto T τ (hτT ω))
        have hsub1 : AEStronglyMeasurable (fun ω => φ (X ((τ ω).untopD T) ω) - φ x₀) (μ.restrict A) :=
          (hφ_cont.comp_aestronglyMeasurable (hX_m τ hτ hτT)).sub (aestronglyMeasurable_const (b := φ x₀))
        exact (hsub1.sub hMm).congr (ae_of_all _ fun ω => by dsimp; ring)
      refine ((hI_m ρ hρ hρT).sub (hI_m σ hσ hσT)).congr ?_
      filter_upwards [ae_restrict_of_ae hcont_X] with ω hω
      have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
        hgen_cont.comp (hω.comp continuous_real_toNNReal)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable (μ := volume) (0 : ℝ) (((σ ω).untopD T : ℝ≥0) : ℝ))
        (hgc.intervalIntegrable (μ := volume) (((σ ω).untopD T : ℝ≥0) : ℝ) (((ρ ω).untopD T : ℝ≥0) : ℝ))
      dsimp only [Pi.sub_apply]
      linarith
    refine Integrable.mono' (integrable_const ((T : ℝ) * B2)) hsm ?_
    filter_upwards [ae_restrict_of_ae hcont_X] with ω hω
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => generator b σ_c φ (X s.toNNReal ω))
      (a := (((σ ω).untopD T : ℝ≥0) : ℝ)) (b := (((ρ ω).untopD T : ℝ≥0) : ℝ))
      (C := B2) (fun s _ => hB2 _)
    have hle_sr : (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ (((ρ ω).untopD T : ℝ≥0) : ℝ) := by
      cases hs : σ ω with
      | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hs ▸ hσT ω)).elim
      | coe u =>
        cases hr : ρ ω with
        | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hr ▸ hρT ω)).elim
        | coe v =>
          simp only [WithTop.untopD_coe]
          exact_mod_cast WithTop.coe_le_coe.mp (by rw [← hs, ← hr]; exact hσρ ω)
    have hρ_leT : (((ρ ω).untopD T : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
      cases hr : ρ ω with
      | top => simp
      | coe v => exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ hρT ω)
    have hB2_nn : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
    rw [abs_of_nonneg (sub_nonneg.mpr hle_sr)] at hi
    linarith [mul_le_mul_of_nonneg_left (show (((ρ ω).untopD T : ℝ≥0) : ℝ) - (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ (T : ℝ)
      by linarith [NNReal.coe_nonneg ((σ ω).untopD T)]) hB2_nn]
  have hI_le : ∫ ω in A, (∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
        generator b σ_c φ (X s.toNNReal ω)) ∂μ ≤
      ∫ ω in A, C * ((((ρ ω).untopD T : ℝ≥0) : ℝ) - (((σ ω).untopD T : ℝ≥0) : ℝ)) ∂μ := by
    refine integral_mono_ae hint_I (((hint_t ρ hρ hρT).sub (hint_t σ hσ hσT)).const_mul C) ?_
    filter_upwards [ae_restrict_of_ae hcont_X, ae_restrict_of_ae hgen, ae_restrict_mem hA_meas]
      with ω hω hgenω hωA
    have hle_sr : (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ (((ρ ω).untopD T : ℝ≥0) : ℝ) := by
      cases hs : σ ω with
      | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hs ▸ hσT ω)).elim
      | coe u =>
        cases hr : ρ ω with
        | top => exact (not_le_of_gt (WithTop.coe_lt_top T) (hr ▸ hρT ω)).elim
        | coe v =>
          simp only [WithTop.untopD_coe]
          exact_mod_cast WithTop.coe_le_coe.mp (by rw [← hs, ← hr]; exact hσρ ω)
    have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
      hgen_cont.comp (hω.comp continuous_real_toNNReal)
    calc ∫ s in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ),
          generator b σ_c φ (X s.toNNReal ω)
        ≤ ∫ _ in (((σ ω).untopD T : ℝ≥0) : ℝ)..(((ρ ω).untopD T : ℝ≥0) : ℝ), C :=
          intervalIntegral.integral_mono_on hle_sr (hgc.intervalIntegrable _ _)
            intervalIntegrable_const (fun s hs => hgenω hωA s hs.1 hs.2)
      _ = C * ((((ρ ω).untopD T : ℝ≥0) : ℝ) - (((σ ω).untopD T : ℝ≥0) : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [integral_const_mul] at hI_le
  linarith

/-! ## Section 3: Hitting times, Grönwall, equilibrium traps, and one-way barriers -/

/-- Equality version of `generator_stopped_le` when `generator = 0` along the path. -/
lemma generator_stopped_eq {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hσc : Continuous σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    {T : ℝ≥0} {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hρ : IsStoppingTime F ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ (T : WithTop ℝ≥0))
    {A : Set Ω} (hA : ∀ u : ℝ≥0, MeasurableSet[F u] (A ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)}))
    (hgen : ∀ᵐ ω ∂μ, ω ∈ A → ∀ u : ℝ,
      (((σ ω).untopD T : ℝ≥0) : ℝ) ≤ u → u ≤ (((ρ ω).untopD T : ℝ≥0) : ℝ) →
        generator b σ_c φ (X u.toNNReal ω) = 0) :
    ∫ ω in A, φ (X ((ρ ω).untopD T) ω) ∂μ = ∫ ω in A, φ (X ((σ ω).untopD T) ω) ∂μ := by
  have h1 := generator_stopped_le hcomplete hb hσc hX hφ hsupp hσ hρ hσρ hρT hA (C := 0)
    (by filter_upwards [hgen] with ω hω hωA u h1 h2; linarith [hω hωA u h1 h2])
  have hneg_gen : ∀ x, generator b σ_c (fun y => -φ y) x = -generator b σ_c φ x := by
    intro x
    have hd1 : deriv (fun y => -φ y) = fun y => -deriv φ y := funext fun y => deriv.neg
    have hd2 : deriv (deriv (fun y => -φ y)) x = -deriv (deriv φ) x := by
      rw [hd1]; exact deriv.neg
    unfold generator
    rw [hd2, congrFun hd1 x]
    ring
  have h2 := generator_stopped_le hcomplete hb hσc hX hφ.neg hsupp.neg hσ hρ hσρ hρT hA (C := 0)
    (by filter_upwards [hgen] with ω hω hωA u h1 h2; rw [hneg_gen]; linarith [hω hωA u h1 h2])
  simp only [zero_mul, add_zero] at h1 h2
  simp only [integral_neg] at h2
  linarith

/-- First hitting time of a closed nonempty set `S ⊆ ℝ` at or after a stopping time `σ`,
forced to `0` on the null set `N`. -/
noncomputable def hitClosedAfter {Ω : Type*} (N : Set Ω) (X : ℝ≥0 → Ω → ℝ)
    (σ : Ω → WithTop ℝ≥0) (S : Set ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  open Classical in
  if ω ∈ N then 0
  else sInf {t : WithTop ℝ≥0 | σ ω ≤ t ∧ ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ X u ω ∈ S}

lemma le_hitClosedAfter {Ω : Type*} {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {S : Set ℝ} {ω : Ω} (hω : ω ∉ N) :
    σ ω ≤ hitClosedAfter N X σ S ω := by
  classical
  simp only [hitClosedAfter, if_neg hω]
  exact le_sInf fun _ ht => ht.1

lemma hitClosedAfter_mem_of_le {Ω : Type*} {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {S : Set ℝ} (hS : IsClosed S) {ω : Ω} (hω : ω ∉ N)
    (hcont : Continuous (fun t => X t ω))
    {t : ℝ≥0} (hle : hitClosedAfter N X σ S ω ≤ (t : WithTop ℝ≥0)) :
    X ((hitClosedAfter N X σ S ω).untopD t) ω ∈ S := by
  classical
  simp only [hitClosedAfter, if_neg hω] at hle ⊢
  set E : Set (WithTop ℝ≥0) :=
    {r | σ ω ≤ r ∧ ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = r ∧ X u ω ∈ S}
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hle
    exact not_le_of_gt (WithTop.coe_lt_top t) hle
  set r0 := sInf E
  have hr0_le : r0 ≤ (t : WithTop ℝ≥0) := hle
  have hu0 : ((r0.untopD t : ℝ≥0) : WithTop ℝ≥0) = r0 := by
    have : ∀ r : WithTop ℝ≥0, r ≤ (t : WithTop ℝ≥0) → ((r.untopD t : ℝ≥0) : WithTop ℝ≥0) = r := by
      intro r hr; cases r with
      | top => exact (not_le_of_gt (WithTop.coe_lt_top t) hr).elim
      | coe u => rfl
    exact this r0 hr0_le
  -- Show for every m : ℕ there is u_m ∈ E with r0 ≤ u_m < r0 + 1/(m+1)
  have hseq : ∀ m : ℕ, ∃ u : ℝ≥0, r0 ≤ (u : WithTop ℝ≥0) ∧
      (u : ℝ) < ((r0.untopD t : ℝ≥0) : ℝ) + 1 / (m + 1 : ℝ) ∧ X u ω ∈ S := by
    intro m
    set eps : ℝ≥0 := ⟨1 / (m + 1 : ℝ), by positivity⟩
    have hlt : r0 < ((r0.untopD t + eps : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← hu0, WithTop.coe_lt_coe]
      exact lt_add_of_pos_right _ (by
        change (0 : ℝ) < (eps : ℝ)
        change (0 : ℝ) < 1 / (m + 1 : ℝ)
        positivity)
    obtain ⟨w, hwE, hwlt⟩ := exists_lt_of_csInf_lt hE_ne hlt
    obtain ⟨hσw, u, rfl, huS⟩ := hwE
    refine ⟨u, csInf_le (OrderBot.bddBelow E) ⟨hσw, u, rfl, huS⟩, ?_, huS⟩
    have hult : u < r0.untopD t + eps := WithTop.coe_lt_coe.mp hwlt
    have hult' : (u : ℝ) < ((r0.untopD t : ℝ≥0) : ℝ) + (eps : ℝ) := by
      have : (u : ℝ) < ((r0.untopD t + eps : ℝ≥0) : ℝ) := by exact_mod_cast hult
      simpa [NNReal.coe_add] using this
    exact hult'
  choose u hu_ge hu_lt hu_mem using hseq
  have htend : Tendsto u atTop (𝓝 (r0.untopD t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun m hm => ?_⟩
    have h1 : ((r0.untopD t : ℝ≥0) : ℝ) ≤ (u m : ℝ) := by
      have := hu_ge m; rw [← hu0] at this; exact_mod_cast WithTop.coe_le_coe.mp this
    have h2 : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      have hM' : 1 < (M : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hM
      have hm' : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ m + 1)
      nlinarith
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [hu_lt m]
  exact hS.mem_of_tendsto ((hcont.tendsto _).comp htend) (Eventually.of_forall hu_mem)

lemma hitClosedAfter_le_of_mem {Ω : Type*} {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {S : Set ℝ} {ω : Ω} (hω : ω ∉ N)
    {u : ℝ≥0} (hσu : σ ω ≤ (u : WithTop ℝ≥0)) (huS : X u ω ∈ S) :
    hitClosedAfter N X σ S ω ≤ (u : WithTop ℝ≥0) := by
  classical
  simp only [hitClosedAfter, if_neg hω]
  exact sInf_le ⟨hσu, u, rfl, huS⟩

lemma hitClosedAfter_not_mem_of_lt {Ω : Type*} {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    {σ : Ω → WithTop ℝ≥0} {S : Set ℝ} {ω : Ω} (hω : ω ∉ N)
    {u : ℝ≥0} (hσu : σ ω ≤ (u : WithTop ℝ≥0)) (hlt : (u : WithTop ℝ≥0) < hitClosedAfter N X σ S ω) :
    X u ω ∉ S := fun huS =>
  not_le_of_gt hlt (hitClosedAfter_le_of_mem hω hσu huS)

lemma hitClosedAfter_isStoppingTime {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {N : Set Ω} (hN_null : μ N = 0)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    (hcont : ∀ ω, ω ∉ N → Continuous (fun t => X t ω))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    {S : Set ℝ} (hS_closed : IsClosed S) (hS_ne : S.Nonempty) :
    IsStoppingTime F (hitClosedAfter N X σ S) := by
  intro t
  have hN_m : MeasurableSet[F t] N := F.mono (bot_le : (0 : ℝ≥0) ≤ t) N (hcomplete N hN_null)
  have hset : {ω | hitClosedAfter N X σ S ω ≤ (t : WithTop ℝ≥0)} =
      N ∪ (Nᶜ ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} ∩
        ({ω | X t ω ∈ S} ∪
          ⋂ k : ℕ, ⋃ q : ℚ,
            {ω | (q : ℝ).toNNReal ≤ t} ∩
            {ω | σ ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)} ∩
            {ω | Metric.infDist (X (q : ℝ).toNNReal ω) S < 1 / (k + 1 : ℝ)})) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iInter, Set.mem_iUnion]
    by_cases hω : ω ∈ N
    · simp only [hω, true_or, iff_true]
      simp only [hitClosedAfter, if_pos hω]
      exact bot_le
    · simp only [hω, not_false_eq_true, false_or, true_and]
      constructor
      · intro hle
        have hσt : σ ω ≤ (t : WithTop ℝ≥0) := (le_hitClosedAfter hω).trans hle
        refine ⟨hσt, ?_⟩
        set u := (hitClosedAfter N X σ S ω).untopD t
        have hu_mem : X u ω ∈ S := hitClosedAfter_mem_of_le hS_closed hω (hcont ω hω) hle
        have hu_coe : (u : WithTop ℝ≥0) = hitClosedAfter N X σ S ω := by
          have haux : ∀ r : WithTop ℝ≥0, r ≤ (t : WithTop ℝ≥0) → ((r.untopD t : ℝ≥0) : WithTop ℝ≥0) = r := by
            intro r hr; cases r with
            | top => exact (not_le_of_gt (WithTop.coe_lt_top t) hr).elim
            | coe v => rfl
          exact haux _ hle
        have hu_le : u ≤ t := WithTop.coe_le_coe.mp (hu_coe.trans_le hle)
        have hσu : σ ω ≤ (u : WithTop ℝ≥0) := by rw [hu_coe]; exact le_hitClosedAfter hω
        rcases eq_or_lt_of_le hu_le with heq | hult
        · left; rwa [heq] at hu_mem
        · right; intro k
          have hdist_cont : Continuous (fun s : ℝ≥0 => Metric.infDist (X s ω) S) :=
            (Metric.continuous_infDist_pt S).comp (hcont ω hω)
          have h0 : Metric.infDist (X u ω) S = 0 :=
            (hS_closed.mem_iff_infDist_zero hS_ne).mp hu_mem
          have hnhds : ∀ᶠ s in 𝓝 u, Metric.infDist (X s ω) S < 1 / (k + 1 : ℝ) := by
            have := hdist_cont.continuousAt (x := u) |>.tendsto
            rw [h0] at this
            exact this (Iio_mem_nhds (by positivity))
          obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hnhds
          set hi := min (t : ℝ) ((u : ℝ) + δ / 2)
          have hlt_hi : (u : ℝ) < hi := lt_min (by exact_mod_cast hult) (by linarith)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_hi
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by linarith [u.coe_nonneg]
          have hq_coe : ((q : ℝ).toNNReal : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nn
          have hq_le : (q : ℝ).toNNReal ≤ t := by
            exact_mod_cast (hq_coe.trans_le (hq2.le.trans (min_le_left _ _)))
          have hu_le_q : u ≤ (q : ℝ).toNNReal := by exact_mod_cast (hq_coe.symm ▸ hq1.le)
          have hdist : dist (q : ℝ).toNNReal u < δ := by
            rw [NNReal.dist_eq, hq_coe, abs_of_nonneg (by linarith)]
            linarith [hq2.trans_le (min_le_right _ _)]
          exact ⟨q, ⟨hq_le, hσu.trans (WithTop.coe_le_coe.mpr hu_le_q)⟩, hδp hdist⟩
      · rintro ⟨hσt, hXt | hall⟩
        · exact hitClosedAfter_le_of_mem hω hσt hXt
        · have hall' : ∀ k : ℕ, ∃ q : ℚ, (q : ℝ).toNNReal ≤ t ∧
              σ ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0) ∧
              Metric.infDist (X (q : ℝ).toNNReal ω) S < 1 / (k + 1 : ℝ) := by
            intro k; obtain ⟨q, ⟨h1, h2⟩, h3⟩ := hall k; exact ⟨q, h1, h2, h3⟩
          choose q hq_le hσq hq_d using hall'
          have hcp : IsCompact (Set.Icc (0 : ℝ≥0) t) := isCompact_Icc
          have hseq_nn : ∀ k, (q k : ℝ).toNNReal ∈ Set.Icc (0 : ℝ≥0) t := fun k => ⟨bot_le, hq_le k⟩
          obtain ⟨u, hu_mem, φ, hφ_mono, hφ_tend⟩ := hcp.tendsto_subseq hseq_nn
          have hdist_cont : Continuous (fun s : ℝ≥0 => Metric.infDist (X s ω) S) :=
            (Metric.continuous_infDist_pt S).comp (hcont ω hω)
          have hdist_tend := (hdist_cont.tendsto u).comp hφ_tend
          have hdist_zero : Metric.infDist (X u ω) S = 0 := by
            refine le_antisymm ?_ Metric.infDist_nonneg
            have hbound : ∀ k, Metric.infDist (X ((q (φ k) : ℝ).toNNReal) ω) S ≤ 1 / (φ k + 1 : ℝ) :=
              fun k => (hq_d (φ k)).le
            have hrhs : Tendsto (fun k => (1 : ℝ) / (φ k + 1 : ℝ)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
            exact le_of_tendsto_of_tendsto hdist_tend hrhs (Eventually.of_forall hbound)
          have huS : X u ω ∈ S := (hS_closed.mem_iff_infDist_zero hS_ne).mpr hdist_zero
          have hσu : σ ω ≤ (u : WithTop ℝ≥0) := by
            cases hs : σ ω with
            | top => exact (not_le_of_gt (WithTop.coe_lt_top t) (hs ▸ hσt)).elim
            | coe s =>
              refine WithTop.coe_le_coe.mpr (ge_of_tendsto hφ_tend (Eventually.of_forall fun k => ?_))
              exact WithTop.coe_le_coe.mp (hs ▸ hσq (φ k))
          exact (hitClosedAfter_le_of_mem hω hσu huS).trans (WithTop.coe_le_coe.mpr hu_mem.2)
  rw [hset]
  refine hN_m.union ((hN_m.compl.inter (hσ t)).inter ?_)
  refine ((hS_closed.measurableSet.preimage (hX t))).union ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
  by_cases hqt : (q : ℝ).toNNReal ≤ t
  · have h1 : MeasurableSet[F t] {ω | (q : ℝ).toNNReal ≤ t} := MeasurableSet.const _
    have h2 : MeasurableSet[F t] {ω | σ ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)} :=
      F.mono hqt _ (hσ (q : ℝ).toNNReal)
    have h3 : MeasurableSet[F t] {ω | Metric.infDist (X (q : ℝ).toNNReal ω) S < 1 / (k + 1 : ℝ)} :=
      isOpen_Iio.measurableSet.preimage
        ((Metric.continuous_infDist_pt S).measurable.comp ((hX (q : ℝ).toNNReal).mono (F.mono hqt) le_rfl))
    exact (h1.inter h2).inter h3
  · rw [show {ω : Ω | (q : ℝ).toNNReal ≤ t} = ∅ from Set.eq_empty_of_forall_notMem fun _ => hqt]
    simp

/-- Elementary Grönwall uniqueness: if `0 ≤ f ≤ B` on `[0, T]` and `f t ≤ C ∫_0^t f`
for all `t ∈ [0, T]`, then `f t = 0` on `[0, T]`. -/
lemma gronwall_zero {f : ℝ → ℝ} {T B C : ℝ} (_hT : 0 ≤ T) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (hf_le : ∀ t ∈ Set.Icc 0 T, f t ≤ B)
    (hf_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable f volume 0 t)
    (hineq : ∀ t ∈ Set.Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s) :
    ∀ t ∈ Set.Icc 0 T, f t = 0 := by
  have hiter : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T, f t ≤ B * (C * t) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hf_le t ht
    | succ k ih =>
      intro t ht
      have hmono : ∫ s in (0 : ℝ)..t, f s ≤
          ∫ s in (0 : ℝ)..t, B * (C * s) ^ k / (k.factorial : ℝ) :=
        intervalIntegral.integral_mono_on ht.1 (hf_int t ht)
          (((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).intervalIntegrable 0 t)
          (fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩)
      have heval : ∫ s in (0 : ℝ)..t, B * (C * s) ^ k / (k.factorial : ℝ) =
          B * C ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hrew : (fun s : ℝ => B * (C * s) ^ k / (k.factorial : ℝ)) =
            fun s : ℝ => (B * C ^ k / (k.factorial : ℝ)) * s ^ k := by
          ext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
            sub_zero, Nat.factorial_succ]
        push_cast; field_simp
      calc f t ≤ C * ∫ s in (0 : ℝ)..t, f s := hineq t ht
        _ ≤ C * (B * C ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            rw [← heval]; exact mul_le_mul_of_nonneg_left hmono hC
        _ = B * (C * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [mul_pow]; ring
  intro t ht
  refine le_antisymm ?_ (hf_nn t ht)
  have htend : Tendsto (fun k : ℕ => B * (C * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero
    have h1 := h0.const_mul B
    simpa [mul_div_assoc] using h1
  exact ge_of_tendsto htend (Eventually.of_forall fun k => hiter k t ht)

/-- If `b x₀ = 0` and `σ x₀ = 0`, then `X t = x₀` for all `t ≥ 0` a.s. -/
lemma equilibrium_stay {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hb0 : b x₀ = 0) (hσ0 : σ_c x₀ = 0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, X t ω = x₀ := by
  let N := {ω | ¬ (X 0 ω = x₀ ∧ Continuous (fun t => X t ω))}
  have hN_null : μ N = 0 := ae_iff.mp hX.2.1
  have hstay_R : ∀ (R : ℕ) (T : ℕ),
      let τ := hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (R + 1 : ℝ) ∨ x₀ + (R + 1 : ℝ) ≤ y}
      ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X (stopVal τ t ω) ω = x₀ := by
    intro R T
    set r : ℝ := (R + 1 : ℝ)
    have hr : 0 < r := by positivity
    set S : Set ℝ := {y | y ≤ x₀ - r ∨ x₀ + r ≤ y}
    have hS_closed : IsClosed S := isClosed_Iic.union isClosed_Ici
    have hS_ne : S.Nonempty := ⟨x₀ + r, Or.inr le_rfl⟩
    set τ := hitClosedAfter N X (fun _ => 0) S
    have hτ : IsStoppingTime F τ :=
      hitClosedAfter_isStoppingTime hcomplete hN_null hX.1
        (fun ω hω => (by simpa [N] using hω : X 0 ω = x₀ ∧ Continuous (fun t => X t ω)).2)
        (isStoppingTime_const F 0) hS_closed hS_ne
    let φ := localizeC2 (x₀ - r) (x₀ + r) 1 (by linarith) one_pos (fun y => (y - x₀) ^ 2)
    have hφ : ContDiff ℝ 2 φ :=
      localizeC2_contDiff_global (by linarith) one_pos ((contDiff_id.sub contDiff_const).pow 2)
    have hsupp : HasCompactSupport φ :=
      localizeC2_hasCompactSupport (x₀ - r) (x₀ + r) 1 (by linarith) one_pos _
    set C : ℝ := 2 * (Kb : ℝ) + (Kσ : ℝ) ^ 2
    have hC : 0 ≤ C := by positivity
    have hgen_bd : ∀ y ∈ Set.Icc (x₀ - r) (x₀ + r), generator b σ_c φ y ≤ C * φ y := by
      intro y hy
      change generator b σ_c (localizeC2 (x₀ - r) (x₀ + r) 1 _ one_pos (fun z => (z - x₀) ^ 2)) y ≤ _
      rw [localizeC2_generator_eq (by linarith) one_pos b σ_c _ hy,
          show φ y = (y - x₀) ^ 2 from localizeC2_eq_on (by linarith) one_pos _ hy]
      have hd1 : deriv (fun z : ℝ => (z - x₀) ^ 2) y = 2 * (y - x₀) := by
        have h := ((hasDerivAt_id y).sub_const x₀).pow 2
        exact h.congr_deriv (by norm_num) |>.deriv
      have hd2 : deriv (deriv (fun z : ℝ => (z - x₀) ^ 2)) y = 2 := by
        have heq : deriv (fun z : ℝ => (z - x₀) ^ 2) = fun z => 2 * (z - x₀) := funext fun z =>
          (((hasDerivAt_id z).sub_const x₀).pow 2).congr_deriv (by norm_num) |>.deriv
        rw [heq]
        exact (((hasDerivAt_id y).sub_const x₀).const_mul 2).congr_deriv (by norm_num) |>.deriv
      unfold generator; rw [hd1, hd2]
      have hbd_b : |b y| ≤ (Kb : ℝ) * |y - x₀| := by
        simpa [hb0, Real.dist_eq] using hb.dist_le_mul y x₀
      have hbd_s : |σ_c y| ≤ (Kσ : ℝ) * |y - x₀| := by
        simpa [hσ0, Real.dist_eq] using hσc.dist_le_mul y x₀
      have h1 : b y * (2 * (y - x₀)) ≤ 2 * (Kb : ℝ) * (y - x₀) ^ 2 := by
        have hle := le_abs_self (b y * (2 * (y - x₀)))
        have habs : |b y * (2 * (y - x₀))| ≤ 2 * (Kb : ℝ) * (y - x₀) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc |b y| * (2 * |y - x₀|) ≤ ((Kb : ℝ) * |y - x₀|) * (2 * |y - x₀|) :=
                mul_le_mul_of_nonneg_right hbd_b (by positivity)
            _ = 2 * (Kb : ℝ) * |y - x₀| ^ 2 := by ring
            _ = 2 * (Kb : ℝ) * (y - x₀) ^ 2 := by rw [sq_abs]
        exact hle.trans habs
      have h2 : σ_c y ^ 2 ≤ (Kσ : ℝ) ^ 2 * (y - x₀) ^ 2 := by
        calc σ_c y ^ 2 = |σ_c y| ^ 2 := (sq_abs _).symm
          _ ≤ ((Kσ : ℝ) * |y - x₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd_s 2
          _ = (Kσ : ℝ) ^ 2 * (y - x₀) ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith
    -- Define f(t) = ∫ (X_{t ∧ τ} - x₀)^2 dμ for t ∈ [0, T]
    let f : ℝ → ℝ := fun t => ∫ ω, (X (stopVal τ t.toNNReal ω) ω - x₀) ^ 2 ∂μ
    have hX_in : ∀ ω, ω ∉ N → ∀ t : ℝ≥0, X (stopVal τ t ω) ω ∈ Set.Icc (x₀ - r) (x₀ + r) := by
      intro ω hω t
      have ⟨h0, hcont⟩ := not_not.mp hω
      have h0_not : x₀ ∉ S := fun h => by rcases h with h | h <;> linarith
      set u := stopVal τ t ω
      by_cases hlt : (u : WithTop ℝ≥0) < τ ω
      · have hnot : X u ω ∉ S := hitClosedAfter_not_mem_of_lt hω bot_le hlt
        simp only [S, Set.mem_ofPred_eq, not_or, not_le] at hnot
        exact ⟨hnot.1.le, hnot.2.le⟩
      · have heq : (u : WithTop ℝ≥0) = τ ω :=
          le_antisymm (stopVal_coe_eq_min τ t ω ▸ min_le_right _ _) (le_of_not_gt hlt)
        have hτle : τ ω ≤ (u : WithTop ℝ≥0) := heq.symm.le
        have huS : X u ω ∈ S := by
          have hm := hitClosedAfter_mem_of_le hS_closed hω hcont hτle
          have hun : (τ ω).untopD u = u := by rw [← heq]; rfl
          rwa [hun] at hm
        have h0_lt : (0 : WithTop ℝ≥0) < τ ω := by
          by_contra hle; push Not at hle
          have h0S : X 0 ω ∈ S := by
            have hm := hitClosedAfter_mem_of_le hS_closed hω hcont hle
            have hun : (τ ω).untopD 0 = 0 := by
              rw [le_antisymm hle bot_le]; rfl
            rwa [hun] at hm
          rw [h0] at h0S; exact h0_not h0S
        by_contra hout
        have hside : X u ω < x₀ - r ∨ x₀ + r < X u ω := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hout; exact hout
        have hu_pos : 0 < u := WithTop.coe_pos.mp (h0_lt.trans_le heq.symm.le)
        have hnhds : ∀ᶠ s in 𝓝 u, X s ω < x₀ - r ∨ x₀ + r < X s ω := by
          rcases hside with h | h
          · filter_upwards [(hcont.tendsto u) (Iio_mem_nhds h)] with s hs; exact Or.inl hs
          · filter_upwards [(hcont.tendsto u) (Ioi_mem_nhds h)] with s hs; exact Or.inr hs
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hnhds
        set v : ℝ≥0 := ⟨max 0 ((u : ℝ) - δ / 2), le_max_left _ _⟩
        have hv_lt : v < u := by
          change (v : ℝ) < (u : ℝ)
          exact max_lt (by exact_mod_cast hu_pos) (by linarith)
        have hv_dist : dist v u < δ := by
          have hvlt_r : (v : ℝ) < (u : ℝ) := by exact_mod_cast hv_lt
          rw [NNReal.dist_eq, abs_of_neg (by linarith)]
          have hvge : (u : ℝ) - δ / 2 ≤ (v : ℝ) := le_max_right _ _
          linarith
        have hvS : X v ω ∈ S := by
          rcases hδp hv_dist with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        exact hitClosedAfter_not_mem_of_lt hω bot_le (heq ▸ WithTop.coe_lt_coe.mpr hv_lt) hvS
    have hM_int : ∀ t : ℝ≥0, t ≤ T →
        f t ≤ C * ∫ s in (0 : ℝ)..(t : ℝ), f s := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero]
        have : f 0 = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hX.2.1] with ω ⟨h0, _⟩
          have hsv : stopVal τ 0 ω = 0 := le_antisymm (stopVal_le_left τ 0 ω) bot_le
          simp [hsv, h0]
        rw [this]
      · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
        let ρ : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (τ ω)
        have hρ : IsStoppingTime F ρ := IsStoppingTime.min (isStoppingTime_const F t) hτ
        have hρT : ∀ ω, ρ ω ≤ (t : WithTop ℝ≥0) := fun ω => min_le_left _ _
        have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun s => X s ω) := by
          filter_upwards [hX.2.1] with ω hω; exact hω.2
        have hstop_cont : ∀ ω, ω ∉ N → Continuous (fun s : ℝ => X (stopVal τ s.toNNReal ω) ω) := by
          intro ω hω
          have hcont := (not_not.mp hω).2
          have : Continuous (fun s : ℝ => stopVal τ s.toNNReal ω) := by
            cases hτw : τ ω with
            | top =>
              have heq : (fun s : ℝ => stopVal τ s.toNNReal ω) = Real.toNNReal := by
                ext s; simp only [stopVal, hτw, min_top_right, WithTop.untopD_coe]
              rw [heq]; exact continuous_real_toNNReal
            | coe u =>
              have heq : (fun s : ℝ => stopVal τ s.toNNReal ω) = fun s : ℝ => min s.toNNReal u := by
                ext s; unfold stopVal; rw [hτw]; rw [show min (s.toNNReal : WithTop ℝ≥0) (u : WithTop ℝ≥0) =
                  ((min s.toNNReal u : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopD_coe]
              rw [heq]; exact continuous_real_toNNReal.min continuous_const
          exact hcont.comp this
        have heq := generator_stopped_integral_eq hcomplete hb.continuous hσc.continuous hX hφ hsupp
          (isStoppingTime_const F 0) hρ (fun _ => bot_le) hρT
          (A := Set.univ) (fun _ => by simp)
        simp only [Measure.restrict_univ, WithTop.untopD_coe] at heq
        have hφ0 : ∫ ω, φ (X 0 ω) ∂μ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hX.2.1] with ω ⟨h0, _⟩
          change φ (X 0 ω) = 0
          rw [h0, show φ x₀ = (x₀ - x₀) ^ 2 from
            localizeC2_eq_on (by linarith) one_pos _ ⟨by linarith, by linarith⟩]; ring
        have hφ_rho : ∫ ω, φ (X ((ρ ω).untopD t) ω) ∂μ = f t := by
          refine integral_congr_ae ?_
          filter_upwards [hX.2.1] with ω hω
          have hωN : ω ∉ N := by simp [N, hω]
          have hun : (ρ ω).untopD t = stopVal τ t ω := rfl
          rw [hun]
          change φ (X (stopVal τ t ω) ω) = (X (stopVal τ (t : ℝ).toNNReal ω) ω - x₀) ^ 2
          rw [Real.toNNReal_coe]
          exact localizeC2_eq_on (by linarith) one_pos (fun y => (y - x₀) ^ 2) (hX_in ω hωN t)
        rw [hφ_rho, hφ0, sub_zero] at heq
        have hjoint : AEStronglyMeasurable
            (Function.uncurry fun (ω : Ω) (s : ℝ) => C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2)
            (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))) := by
          let g : ℕ → Ω × ℝ → ℝ := fun n p =>
            ∑ k ∈ Finset.range (n + 1),
              (Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ)).indicator
                (fun _ => C * (X (stopVal τ (gridPt t (n + 1) (k + 1)) p.1) p.1 - x₀) ^ 2) p.2
          have hgm : ∀ n, AEStronglyMeasurable (g n)
              (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))) := fun n => by
            have hsum_fn : g n = ∑ k ∈ Finset.range (n + 1), fun p : Ω × ℝ =>
                (Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                  ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ)).indicator
                  (fun _ => C * (X (stopVal τ (gridPt t (n + 1) (k + 1)) p.1) p.1 - x₀) ^ 2) p.2 := by
              ext p; simp [g]
            rw [hsum_fn]
            refine Finset.aestronglyMeasurable_sum _ fun k _ => ?_
            have h1 : StronglyMeasurable[m]
                (fun ω => C * (X (stopVal τ (gridPt t (n + 1) (k + 1)) ω) ω - x₀) ^ 2) :=
              stronglyMeasurable_const.mul
                ((((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ
                  (gridPt t (n + 1) (k + 1))).mono (F.le _)).sub stronglyMeasurable_const).pow 2)
            have h2 : Measurable (fun s : ℝ =>
                (Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                  ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ)).indicator (fun _ => (1 : ℝ)) s) :=
              measurable_const.indicator measurableSet_Ioc
            have heq_p : (fun p : Ω × ℝ =>
                (Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                  ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ)).indicator
                  (fun _ => C * (X (stopVal τ (gridPt t (n + 1) (k + 1)) p.1) p.1 - x₀) ^ 2) p.2) =
                fun p : Ω × ℝ =>
                  (C * (X (stopVal τ (gridPt t (n + 1) (k + 1)) p.1) p.1 - x₀) ^ 2) *
                  (Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                    ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ)).indicator (fun _ => (1 : ℝ)) p.2 := by
              ext ⟨ω, s⟩
              by_cases hs : s ∈ Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                  ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ) <;> simp [hs]
            rw [heq_p]
            exact ((h1.comp_measurable measurable_fst).mul
              (h2.comp measurable_snd).stronglyMeasurable).aestronglyMeasurable
          refine aestronglyMeasurable_of_tendsto_ae atTop hgm ?_
          have hgood : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))),
              p.1 ∉ N ∧ p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) := by
            have h1 : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))), p.1 ∉ N :=
              Measure.quasiMeasurePreserving_fst.ae (by filter_upwards [hX.2.1] with ω hω; exact not_not.mpr hω)
            have h2 : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))),
                p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) :=
              Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
                (ae_restrict_mem measurableSet_Ioc)
            exact h1.and h2
          filter_upwards [hgood] with ⟨ω, s⟩ ⟨hωN, hs⟩
          have hcont_s : Continuous (fun s : ℝ => C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2) :=
            continuous_const.mul (((hstop_cont ω hωN).sub continuous_const).pow 2)
          -- For each n, let k_n = ceil(s * (n+1) / t) - 1 so gridPt k_n < s ≤ gridPt (k_n + 1)
          have hpt : ∀ n : ℕ, ∃ k : ℕ, k < n + 1 ∧
              s ∈ Set.Ioc ((gridPt t (n + 1) k : ℝ≥0) : ℝ)
                ((gridPt t (n + 1) (k + 1) : ℝ≥0) : ℝ) := by
            intro n
            have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
            have hdiv : 0 < s * ((n + 1 : ℕ) : ℝ) / (t : ℝ) := by
              exact div_pos (mul_pos hs.1 (by positivity)) htR
            have hle_n : s * ((n + 1 : ℕ) : ℝ) / (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ htR]
              nlinarith [hs.2]
            set c := Nat.ceil (s * ((n + 1 : ℕ) : ℝ) / (t : ℝ))
            have hc_pos : 0 < c := Nat.ceil_pos.mpr hdiv
            have hc_le : c ≤ n + 1 := Nat.ceil_le.mpr hle_n
            refine ⟨c - 1, by omega, ?_, ?_⟩
            · have hlt_c : ((c - 1 : ℕ) : ℝ) < s * ((n + 1 : ℕ) : ℝ) / (t : ℝ) :=
                Nat.lt_ceil.mp (show c - 1 < c by omega)
              have hlt' : ((c - 1 : ℕ) : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) < s := by
                rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
                rwa [lt_div_iff₀ htR] at hlt_c
              rw [show ((gridPt t (n + 1) (c - 1) : ℝ≥0) : ℝ) = ((c - 1 : ℕ) : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) by
                unfold gridPt
                rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast]]
              exact hlt'
            · have hle_c : s * ((n + 1 : ℕ) : ℝ) / (t : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
              have hc_eq : c - 1 + 1 = c := by omega
              rw [hc_eq]
              have hle' : s ≤ (c : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
                rwa [div_le_iff₀ htR] at hle_c
              rw [show ((gridPt t (n + 1) c : ℝ≥0) : ℝ) = (c : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) by
                simp [gridPt, Nat.cast_add_one]]
              exact hle'
          choose kn hkn_lt hkn_mem using hpt
          have hgeq : ∀ n : ℕ, g n (ω, s) =
              C * (X (stopVal τ (gridPt t (n + 1) (kn n + 1)) ω) ω - x₀) ^ 2 := by
            intro n
            change ∑ k ∈ Finset.range (n + 1), _ = _
            rw [Finset.sum_eq_single (kn n)]
            · simp [Set.indicator_of_mem (hkn_mem n)]
            · intro k _ hne
              rw [Set.indicator_of_notMem]
              intro hk_mem
              have hdisj : ∀ a b : ℕ, a < b →
                  ((gridPt t (n + 1) (a + 1) : ℝ≥0) : ℝ) ≤ ((gridPt t (n + 1) b : ℝ≥0) : ℝ) := by
                intro a b hab
                exact_mod_cast gridPt_mono t (n + 1) (by omega)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · linarith [hk_mem.2, (hkn_mem n).1, hdisj k (kn n) hlt]
              · linarith [hk_mem.1, (hkn_mem n).2, hdisj (kn n) k hgt]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (hkn_lt n))).elim
          have htend_g : Tendsto (fun n => ((gridPt t (n + 1) (kn n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 s) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨M, hM⟩ := exists_nat_gt ((t : ℝ) / ε)
            refine ⟨M, fun n hn => ?_⟩
            have h1 : s ≤ ((gridPt t (n + 1) (kn n + 1) : ℝ≥0) : ℝ) := (hkn_mem n).2
            have h2 : ((gridPt t (n + 1) (kn n + 1) : ℝ≥0) : ℝ) =
                ((gridPt t (n + 1) (kn n) : ℝ≥0) : ℝ) + (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              rw [gridPt_step t (n + 1) (kn n)]; push_cast; rfl
            have h3 : (t : ℝ) / ((n + 1 : ℕ) : ℝ) < ε := by
              rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
              have hM' : (t : ℝ) < (M : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hM
              have hn' : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ n + 1)
              nlinarith
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [(hkn_mem n).1]
          have hlim := (hcont_s.tendsto s).comp htend_g
          refine hlim.congr fun n => ?_
          rw [hgeq n]
          have hcoe : (((gridPt t (n + 1) (kn n + 1) : ℝ≥0) : ℝ)).toNNReal =
              gridPt t (n + 1) (kn n + 1) := Real.toNNReal_coe
          simp [hcoe]
        have hint_prod : Integrable
            (Function.uncurry fun (ω : Ω) (s : ℝ) => C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2)
            (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))) := by
          refine Integrable.mono' (integrable_const (C * r ^ 2)) hjoint ?_
          have h1 : ∀ᵐ p ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))), p.1 ∉ N :=
            Measure.quasiMeasurePreserving_fst.ae (by filter_upwards [hX.2.1] with ω hω; exact not_not.mpr hω)
          filter_upwards [h1] with ⟨ω, s⟩ hωN
          change ‖C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2‖ ≤ C * r ^ 2
          have hmem := hX_in ω hωN s.toNNReal
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hsq : (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 ≤ r ^ 2 := by nlinarith [hmem.1, hmem.2]
          exact mul_le_mul_of_nonneg_left hsq hC
        have hI_le : ∫ ω, (∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ),
              generator b σ_c φ (X s.toNNReal ω)) ∂μ ≤
            ∫ ω, (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2) ∂μ := by
          refine integral_mono_ae ?_ hint_prod.integral_prod_left ?_
          · have hφ_c := hφ.continuous
            have hφ2 : ContDiff ℝ (1 + 1) φ := by rwa [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
            have hgc_c : Continuous (generator b σ_c φ) :=
              (hb.continuous.mul (hφ.continuous_deriv (by norm_num))).add
                (((hσc.continuous.pow 2).div_const 2).mul
                  ((contDiff_succ_iff_deriv.mp hφ2).2.2.continuous_deriv (by norm_num)))
            have hgs : HasCompactSupport (generator b σ_c φ) :=
              (hsupp.deriv.mul_left).add (hsupp.deriv.deriv.mul_left)
            obtain ⟨B2, hB2⟩ := hgc_c.bounded_above_of_compact_support hgs
            have hM_s := hX.2.2 φ hφ hsupp
            have hsm_I : AEStronglyMeasurable (fun ω =>
                ∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) μ := by
              have hXm : AEStronglyMeasurable (fun ω => X (stopVal τ t ω) ω) μ :=
                ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ t).mono (F.le t)).aestronglyMeasurable
              have hMm : AEStronglyMeasurable (fun ω => φ (X ((ρ ω).untopD t) ω) - φ x₀ -
                  ∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω)) μ := by
                refine aestronglyMeasurable_of_tendsto_ae atTop
                  (fun n => ((stronglyMeasurable_approxStop_eval (fun u => (hM_s.1 u).measurable)
                    hρ t (Nat.succ_pos n)).mono (F.le t)).aestronglyMeasurable) ?_
                filter_upwards [hcont_X] with ω hω
                have h1 : Continuous (fun u : ℝ≥0 => φ (X u ω) - φ x₀) := (hφ_c.comp hω).sub continuous_const
                have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
                  hgc_c.comp (hω.comp continuous_real_toNNReal)
                have h2 : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, generator b σ_c φ (X s.toNNReal ω)) :=
                  intervalIntegral.continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0
                exact ((h1.sub (h2.comp NNReal.continuous_coe)).tendsto _).comp (approxStop_tendsto t ρ (hρT ω))
              exact (((hφ_c.comp_aestronglyMeasurable hXm).sub
                (aestronglyMeasurable_const (b := φ x₀))).sub hMm).congr
                (ae_of_all _ fun ω => by
                  have hρs : (ρ ω).untopD t = stopVal τ t ω := rfl
                  dsimp only [Pi.sub_apply]
                  rw [hρs]; ring)
            refine Integrable.mono' (integrable_const ((t : ℝ) * B2)) hsm_I (ae_of_all _ fun ω => ?_)
            have hi := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) (a := (0 : ℝ))
              (b := (((ρ ω).untopD t : ℝ≥0) : ℝ)) (C := B2) (fun _ _ => hB2 _)
            have hle_t : (((ρ ω).untopD t : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast stopVal_le_left τ t ω
            have hB2_nn : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
            rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hi
            linarith [mul_le_mul_of_nonneg_left hle_t hB2_nn]
          · filter_upwards [hX.2.1] with ω hω
            have hωN : ω ∉ N := by simp [N, hω]
            have hle_t : (((ρ ω).untopD t : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast stopVal_le_left τ t ω
            have hφ2 : ContDiff ℝ (1 + 1) φ := by rwa [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
            have hgc : Continuous (fun s : ℝ => generator b σ_c φ (X s.toNNReal ω)) :=
              ((hb.continuous.mul (hφ.continuous_deriv (by norm_num))).add
                (((hσc.continuous.pow 2).div_const 2).mul
                  ((contDiff_succ_iff_deriv.mp hφ2).2.2.continuous_deriv (by norm_num)))).comp
                (hω.2.comp continuous_real_toNNReal)
            have hfc : Continuous (fun s : ℝ => C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2) :=
              continuous_const.mul (((hstop_cont ω hωN).sub continuous_const).pow 2)
            rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
            have h1 : ∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ), generator b σ_c φ (X s.toNNReal ω) ≤
                ∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ), C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 := by
              refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
                (hgc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _) fun s hs => ?_
              have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
                have h1' : s.toNNReal ≤ (ρ ω).untopD t :=
                  Real.toNNReal_le_iff_le_coe.mpr hs.2
                exact (WithTop.coe_le_coe.mpr h1').trans (stopVal_coe_eq_min τ t ω ▸ min_le_right _ _)
              rw [stopVal_eq_self_of_le τ hs_le]
              have hmem := hX_in ω hωN s.toNNReal
              rw [stopVal_eq_self_of_le τ hs_le] at hmem
              have := hgen_bd (X s.toNNReal ω) hmem
              rwa [show φ (X s.toNNReal ω) = (X s.toNNReal ω - x₀) ^ 2 from
                localizeC2_eq_on (by linarith) one_pos _ hmem] at this
            have h2 : ∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ), C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 ≤
                ∫ s in (0 : ℝ)..(t : ℝ), C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 := by
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                (hfc.intervalIntegrable (μ := volume) 0 (((ρ ω).untopD t : ℝ≥0) : ℝ))
                (hfc.intervalIntegrable (μ := volume) (((ρ ω).untopD t : ℝ≥0) : ℝ) (t : ℝ))
              have hnn : 0 ≤ ∫ s in (((ρ ω).untopD t : ℝ≥0) : ℝ)..(t : ℝ),
                  C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 :=
                intervalIntegral.integral_nonneg hle_t (fun _ _ => by positivity)
              linarith
            exact h1.trans h2
        rw [heq]
        calc ∫ ω, (∫ s in (0 : ℝ)..(((ρ ω).untopD t : ℝ≥0) : ℝ),
              generator b σ_c φ (X s.toNNReal ω)) ∂μ
            ≤ ∫ ω, (∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
              C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2) ∂μ := hI_le
          _ = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
              (∫ ω, C * (X (stopVal τ s.toNNReal ω) ω - x₀) ^ 2 ∂μ) :=
            integral_integral_swap hint_prod
          _ = C * ∫ s in (0 : ℝ)..(t : ℝ), f s := by
            rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
            exact integral_const_mul C _
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (T : ℝ)) := by
      have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun s => X s ω) := by
        filter_upwards [hX.2.1] with ω hω; exact hω.2
      refine continuousOn_of_dominated (bound := fun _ => r ^ 2) ?_ ?_ (integrable_const _) ?_
      · intro s _
        exact ((((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ s.toNNReal).mono
          (F.le _)).sub stronglyMeasurable_const).pow 2).aestronglyMeasurable
      · intro s _
        filter_upwards [hX.2.1] with ω hω
        have hmem := hX_in ω (by simp [N, hω]) s.toNNReal
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hmem.1, hmem.2]
      · filter_upwards [hX.2.1] with ω hω
        have hsc : Continuous (fun s : ℝ => stopVal τ s.toNNReal ω) := by
          cases hτw : τ ω with
          | top =>
            have : (fun s : ℝ => stopVal τ s.toNNReal ω) = Real.toNNReal := by
              ext s; simp only [stopVal, hτw, min_top_right, WithTop.untopD_coe]
            rw [this]; exact continuous_real_toNNReal
          | coe u =>
            have : (fun s : ℝ => stopVal τ s.toNNReal ω) = fun s : ℝ => min s.toNNReal u := by
              ext s; unfold stopVal; rw [hτw]; rw [show min (s.toNNReal : WithTop ℝ≥0) (u : WithTop ℝ≥0) =
                ((min s.toNNReal u : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopD_coe]
            rw [this]; exact continuous_real_toNNReal.min continuous_const
        exact (((hω.2.comp hsc).sub continuous_const).pow 2).continuousOn
    have hf_zero : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), f s = 0 :=
      gronwall_zero (NNReal.coe_nonneg T) hC (sq_nonneg r)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (fun s _ => by
          refine (integral_mono_ae ?_ (integrable_const (r ^ 2)) ?_).trans_eq (by simp)
          · have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun u => X u ω) := by
              filter_upwards [hX.2.1] with ω hω; exact hω.2
            refine Integrable.mono' (integrable_const (r ^ 2))
              ((((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ s.toNNReal).mono
                (F.le _)).sub stronglyMeasurable_const).pow 2).aestronglyMeasurable ?_
            filter_upwards [hX.2.1] with ω hω
            have hmem := hX_in ω (by simp [N, hω]) s.toNNReal
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [hmem.1, hmem.2]
          · filter_upwards [hX.2.1] with ω hω
            have hmem := hX_in ω (by simp [N, hω]) s.toNNReal
            nlinarith [hmem.1, hmem.2])
        (fun s hs => hf_cont.mono (Set.Icc_subset_Icc_right hs.2) |>.intervalIntegrable_of_Icc hs.1)
        (fun s hs => by
          have := hM_int s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
          simpa [Real.coe_toNNReal s hs.1] using this)
    have hq_zero : ∀ᵐ ω ∂μ, ∀ q : ℚ, q ∈ Set.Icc (0 : ℚ) (T : ℚ) →
        X (stopVal τ (q : ℝ).toNNReal ω) ω = x₀ := by
      refine ae_all_iff.mpr fun q => ?_
      by_cases hq : q ∈ Set.Icc (0 : ℚ) (T : ℚ)
      · have hqR : (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
        have h0 := hf_zero (q : ℝ) hqR
        have hint : Integrable (fun ω => (X (stopVal τ (q : ℝ).toNNReal ω) ω - x₀) ^ 2) μ := by
          have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun u => X u ω) := by
            filter_upwards [hX.2.1] with ω hω; exact hω.2
          refine Integrable.mono' (integrable_const (r ^ 2))
            ((((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ (q : ℝ).toNNReal).mono
              (F.le _)).sub stronglyMeasurable_const).pow 2).aestronglyMeasurable ?_
          filter_upwards [hX.2.1] with ω hω
          have hmem := hX_in ω (by simp [N, hω]) (q : ℝ).toNNReal
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hmem.1, hmem.2]
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
        filter_upwards [hae0] with ω hω _
        have hsq0 : (X (stopVal τ (q : ℝ).toNNReal ω) ω - x₀) ^ 2 = 0 := hω
        linarith [sq_eq_zero_iff.mp hsq0]
      · exact ae_of_all _ fun _ h => (hq h).elim
    filter_upwards [hq_zero, hX.2.1] with ω hω ⟨h0, hcont⟩ t ht
    by_cases ht0 : t = 0
    · subst ht0; have : stopVal τ 0 ω = 0 := le_antisymm (stopVal_le_left τ 0 ω) bot_le; simp [this, h0]
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      have hsc : Continuous (fun s : ℝ => stopVal τ s.toNNReal ω) := by
        cases hτw : τ ω with
        | top =>
          have : (fun s : ℝ => stopVal τ s.toNNReal ω) = Real.toNNReal := by
            ext s; simp only [stopVal, hτw, min_top_right, WithTop.untopD_coe]
          rw [this]; exact continuous_real_toNNReal
        | coe u =>
          have : (fun s : ℝ => stopVal τ s.toNNReal ω) = fun s : ℝ => min s.toNNReal u := by
            ext s; unfold stopVal; rw [hτw]; rw [show min (s.toNNReal : WithTop ℝ≥0) (u : WithTop ℝ≥0) =
              ((min s.toNNReal u : ℝ≥0) : WithTop ℝ≥0) from rfl, WithTop.untopD_coe]
          rw [this]; exact continuous_real_toNNReal.min continuous_const
      have hscX : Continuous (fun s : ℝ => X (stopVal τ s.toNNReal ω) ω) := hcont.comp hsc
      have hseq : ∀ n : ℕ, ∃ q : ℚ, q ∈ Set.Icc (0 : ℚ) (T : ℚ) ∧
          (t : ℝ) - (t : ℝ) / (n + 1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) := by
        intro n
        have hlt : (t : ℝ) - (t : ℝ) / (n + 1 : ℝ) < (t : ℝ) := by
          have : 0 < (t : ℝ) / (n + 1 : ℝ) := div_pos (by exact_mod_cast htpos) (by positivity)
          linarith
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := by
          have : (t : ℝ) / (n + 1 : ℝ) ≤ (t : ℝ) :=
            div_le_self (NNReal.coe_nonneg t) (by exact_mod_cast Nat.succ_pos n)
          linarith
        have hqT : (q : ℝ) ≤ (T : ℝ) := hq2.le.trans (by exact_mod_cast ht)
        exact ⟨q, ⟨by exact_mod_cast hq0, by exact_mod_cast hqT⟩, hq1.le, hq2.le⟩
      choose q hq_mem hq_lo hq_hi using hseq
      have htend_q : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hq_lo hq_hi
        have h0' : Tendsto (fun n : ℕ => (t : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (t : ℝ)
        simpa using tendsto_const_nhds.sub h0'
      have hlim := (hscX.tendsto (t : ℝ)).comp htend_q
      have hlim' : Tendsto (fun _ : ℕ => x₀) atTop (𝓝 (X (stopVal τ (t : ℝ).toNNReal ω) ω)) := by
        refine hlim.congr fun n => ?_
        exact hω (q n) (hq_mem n)
      have heq_t : X (stopVal τ t ω) ω = X (stopVal τ (t : ℝ).toNNReal ω) ω := by
        rw [Real.toNNReal_coe]
      rw [heq_t]
      exact tendsto_nhds_unique hlim' tendsto_const_nhds
  -- Combine over R, T : ℕ
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr fun T => hstay_R R T, hX.2.1]
    with ω hω ⟨h0, hcont⟩ t
  have hcp : IsCompact (Set.Icc (0 : ℝ≥0) t) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcp.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_gt (M + |x₀|)
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  have hT' : t ≤ (T : ℝ≥0) := by exact_mod_cast hT
  have hge_τ : (t : WithTop ℝ≥0) ≤
      hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (R + 1 : ℝ) ∨ x₀ + (R + 1 : ℝ) ≤ y} ω := by
    by_contra hlt
    push Not at hlt
    set τR := hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (R + 1 : ℝ) ∨ x₀ + (R + 1 : ℝ) ≤ y}
    have hmem := hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici)
      (by simp [N, h0, hcont]) hcont hlt.le
    set u := (τR ω).untopD t
    have hu_le : u ≤ t := by
      have haux : ∀ r : WithTop ℝ≥0, r ≤ (t : WithTop ℝ≥0) → r.untopD t ≤ t := by
        intro r hr; cases r with
        | top => exact (not_le_of_gt (WithTop.coe_lt_top t) hr).elim
        | coe v => exact WithTop.coe_le_coe.mp hr
      exact haux _ hlt.le
    have hbd := hM u ⟨bot_le, hu_le⟩
    rw [Real.norm_eq_abs] at hbd
    have hR' : M + |x₀| < (R : ℝ) := hR
    rcases hmem with h | h
    · have h' : X u ω ≤ x₀ - ((R : ℝ) + 1) := h
      linarith [abs_le.mp hbd, le_abs_self x₀]
    · have h' : x₀ + ((R : ℝ) + 1) ≤ X u ω := h
      linarith [abs_le.mp hbd, neg_le_abs x₀]
  have := hω R T t hT'
  rwa [stopVal_eq_self_of_le _ hge_τ] at this

/-! ## Section 3b: Reflection symmetry, non-hitting equilibria, and one-way barriers -/

/-- Reflection preserves the generator: `L'(y ↦ φ(-y))(y) = L(φ)(-y)`. -/
lemma generator_reflect (b σ_c φ : ℝ → ℝ) (y : ℝ) :
    generator (fun z => -b (-z)) (fun z => σ_c (-z)) (fun z => φ (-z)) y =
      generator b σ_c φ (-y) := by
  have hd1 : deriv (fun z => φ (-z)) = fun z => -deriv φ (-z) := by
    ext z
    exact (deriv_comp_neg φ z)
  have hd2 : deriv (deriv (fun z => φ (-z))) y = deriv (deriv φ) (-y) := by
    rw [hd1]
    have h1 : deriv (fun z => -deriv φ (-z)) y = -(deriv (fun z => deriv φ (-z)) y) := deriv.neg
    rw [h1, deriv_comp_neg (deriv φ) y, neg_neg]
  unfold generator
  rw [hd2, congrFun hd1 y]
  ring

/-- Reflection preserves `IsDiffusion`. -/
lemma isDiffusion_reflect {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsDiffusion μ F b σ_c x₀ X) :
    IsDiffusion μ F (fun z => -b (-z)) (fun z => σ_c (-z)) (-x₀) (fun t ω => -X t ω) := by
  refine ⟨fun t => (hX.1 t).neg, ?_, ?_⟩
  · filter_upwards [hX.2.1] with ω ⟨h0, hcont⟩
    exact ⟨by simp [h0], hcont.neg⟩
  · intro φ hφ hsupp
    let ψ : ℝ → ℝ := fun z => φ (-z)
    have hψ : ContDiff ℝ 2 ψ := hφ.comp contDiff_neg
    have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph (Homeomorph.neg ℝ)
    have hM := hX.2.2 ψ hψ hψ_supp
    have heq : (fun t ω => φ (-X t ω) - φ (-x₀) -
          ∫ s in (0 : ℝ)..(t : ℝ), generator (fun z => -b (-z)) (fun z => σ_c (-z)) φ (-X s.toNNReal ω)) =
        (fun t ω => ψ (X t ω) - ψ x₀ -
          ∫ s in (0 : ℝ)..(t : ℝ), generator b σ_c ψ (X s.toNNReal ω)) := by
      ext t ω
      have hgen_eq : ∀ z, generator (fun w => -b (-w)) (fun w => σ_c (-w)) φ (-z) =
          generator b σ_c ψ z := fun z => by
        have := generator_reflect b σ_c ψ (-z)
        simp only [neg_neg] at this
        have hψn : (fun w => ψ (-w)) = φ := by ext w; simp [ψ]
        rw [hψn] at this
        exact this
      simp only [ψ, hgen_eq]
    rw [heq]
    exact hM

/-- Reflection preserves `IsViscositySupersolution`. -/
lemma isViscositySupersolution_reflect {b σ_c v : ℝ → ℝ}
    (hv : IsViscositySupersolution b σ_c v) :
    IsViscositySupersolution (fun z => -b (-z)) (fun z => σ_c (-z)) (fun z => v (-z)) := by
  refine ⟨hv.1.comp continuous_neg, ?_⟩
  intro x φ hφ hval hmin
  let ψ : ℝ → ℝ := fun z => φ (-z)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp contDiff_neg
  have hψval : ψ (-x) = v (-x) := by simp [ψ, hval]
  have hψmin : IsLocalMin (fun y => v y - ψ y) (-x) := by
    rw [IsLocalMin, IsMinFilter] at hmin ⊢
    have hmap : Tendsto (fun y : ℝ => -y) (𝓝 (-x)) (𝓝 x) := by
      simpa using continuous_neg.tendsto (-x)
    filter_upwards [hmap.eventually hmin] with y hy
    simpa [ψ] using hy
  have hle := hv.2 (-x) ψ hψ hψval hψmin
  have heq : generator (fun z => -b (-z)) (fun z => σ_c (-z)) φ x =
      generator b σ_c ψ (-x) := by
    have := generator_reflect b σ_c ψ x
    have hψn : (fun w => ψ (-w)) = φ := by ext w; simp [ψ]
    rw [hψn] at this
    exact this
  rwa [heq]

/-- A 1D Lipschitz diffusion starting at `x₀ < R` cannot hit an equilibrium point `R`
(`b R = 0`, `σ_c R = 0`) before hitting a fixed lower level `a < x₀`. -/
lemma non_hitting_equilibrium_right {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ a R : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hbR : b R = 0) (hσR : σ_c R = 0)
    (ha : a < x₀) (hR : x₀ < R) :
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun t => X t ω))}
    let τa := hitClosedAfter N X (fun _ => 0) {y | y ≤ a}
    let τR := hitClosedAfter N X (fun _ => 0) {y | R ≤ y}
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, τR ω ≤ (t : WithTop ℝ≥0) → τa ω < τR ω := by
  intro N τa τR
  have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
  have hcont_N : ∀ ω, ω ∉ N → Continuous (fun t => X t ω) := fun ω hω => (not_not.mp hω).2
  have hτa : IsStoppingTime F τa :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
      isClosed_Iic ⟨a, show a ≤ a from le_rfl⟩
  have hτR : IsStoppingTime F τR :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
      isClosed_Ici ⟨R, show R ≤ R from le_rfl⟩
  have hmain_T : ∀ T : ℕ, ∀ᵐ ω ∂μ, τR ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) → τa ω < τR ω := by
    intro T
    let Tnn : ℝ≥0 := T
    let E : Set Ω := Nᶜ ∩ {ω | τR ω ≤ (Tnn : WithTop ℝ≥0) ∧ τR ω ≤ τa ω}
    have hE_null : μ E = 0 := by
      let C : ℝ := (Kb : ℝ) + (Kσ : ℝ) ^ 2 / 2
      have hC_nn : 0 ≤ C := by positivity
      have hbound_n : ∀ n : ℕ,
          μ.real E * Real.log ((R - a) / ((R - x₀) / (n + 2 : ℝ))) ≤
            Real.log ((R - a) / (R - x₀)) + C * (T : ℝ) := by
        intro n
        set ε : ℝ := (R - x₀) / (n + 2 : ℝ)
        have hε_pos : 0 < ε := by positivity
        have hε_lt : ε < R - x₀ := div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hab : a ≤ R - ε := by linarith
        have hδ : 0 < ε / 2 := by positivity
        let φ₀ : ℝ → ℝ := fun y => Real.log ((R - a) / (R - y))
        let φ : ℝ → ℝ := localizeC2 a (R - ε) (ε / 2) hab hδ φ₀
        have hφ₀_cd : ContDiffOn ℝ 2 φ₀ (Set.Iio R) := by
          intro y hy
          have hpos : 0 < R - y := sub_pos.mpr hy
          have hdiv_pos : 0 < (R - a) / (R - y) := div_pos (by linarith) hpos
          have h1 : ContDiffAt ℝ 2 (fun z => (R - a) / (R - z)) y :=
            contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hpos.ne'
          exact (h1.log hdiv_pos.ne').contDiffWithinAt
        have hφ : ContDiff ℝ 2 φ :=
          localizeC2_contDiff hab hδ isOpen_Iio (fun y hy => by
            show y < R; linarith [hy.2]) hφ₀_cd
        have hsupp : HasCompactSupport φ := localizeC2_hasCompactSupport a (R - ε) (ε / 2) hab hδ φ₀
        have hφ₀_nn : ∀ y ∈ Set.Icc a (R - ε), 0 ≤ φ₀ y := fun y hy => by
          apply Real.log_nonneg
          rw [one_le_div (by linarith [hy.2])]
          linarith [hy.1]
        have hgen_le : ∀ y ∈ Set.Icc a (R - ε), generator b σ_c φ y ≤ C := by
          intro y hy
          rw [localizeC2_generator_eq hab hδ b σ_c φ₀ hy]
          have hRy : 0 < R - y := by linarith [hy.2]
          have hRa : 0 < R - a := by linarith
          have hd1_all : ∀ z < R, HasDerivAt φ₀ (1 / (R - z)) z := fun z hz => by
            have hRz : 0 < R - z := sub_pos.mpr hz
            have hlin : HasDerivAt (fun w : ℝ => R - w) (-1) z := by
              have h := (hasDerivAt_const z R).sub (hasDerivAt_id z)
              rwa [zero_sub] at h
            have hdiv : HasDerivAt (fun w : ℝ => (R - a) / (R - w))
                ((0 * (R - z) - (R - a) * (-1)) / (R - z) ^ 2) z :=
              (hasDerivAt_const z (R - a)).div hlin hRz.ne'
            have hlog := hdiv.log (div_pos hRa hRz).ne'
            refine hlog.congr_deriv ?_
            field_simp [hRa.ne', hRz.ne']; ring
          have hd1_eq : deriv φ₀ =ᶠ[𝓝 y] fun z => 1 / (R - z) := by
            filter_upwards [Iio_mem_nhds (by linarith [hy.2] : y < R)] with z hz
            exact (hd1_all z hz).deriv
          have hd2 : HasDerivAt (fun z : ℝ => 1 / (R - z)) (1 / (R - y) ^ 2) y := by
            have hlin : HasDerivAt (fun w : ℝ => R - w) (-1) y := by
              have h := (hasDerivAt_const y R).sub (hasDerivAt_id y)
              rwa [zero_sub] at h
            refine ((hasDerivAt_const y (1 : ℝ)).div hlin hRy.ne').congr_deriv ?_
            field_simp [hRy.ne']; ring
          have hb_bd : |b y| ≤ (Kb : ℝ) * (R - y) := by
            have := hb.dist_le_mul y R
            rw [Real.dist_eq, Real.dist_eq, hbR, sub_zero, abs_of_neg (sub_neg.mpr (by linarith [hy.2]))] at this
            simpa [neg_sub] using this
          have hσ_bd : |σ_c y| ≤ (Kσ : ℝ) * (R - y) := by
            have := hσc.dist_le_mul y R
            rw [Real.dist_eq, Real.dist_eq, hσR, sub_zero, abs_of_neg (sub_neg.mpr (by linarith [hy.2]))] at this
            simpa [neg_sub] using this
          have h1 : b y / (R - y) ≤ (Kb : ℝ) := by
            rw [div_le_iff₀ hRy]
            exact (le_abs_self _).trans hb_bd
          have h2 : (σ_c y) ^ 2 / (2 * (R - y) ^ 2) ≤ (Kσ : ℝ) ^ 2 / 2 := by
            have hsq : (σ_c y) ^ 2 ≤ ((Kσ : ℝ) * (R - y)) ^ 2 := by
              rw [← sq_abs (σ_c y)]; exact pow_le_pow_left₀ (abs_nonneg _) hσ_bd 2
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          unfold generator
          rw [(hd1_all y (by linarith [hy.2])).deriv, hd1_eq.deriv_eq, hd2.deriv]
          have : b y * (1 / (R - y)) + (σ_c y) ^ 2 / 2 * (1 / (R - y) ^ 2) =
              b y / (R - y) + (σ_c y) ^ 2 / (2 * (R - y) ^ 2) := by
            field_simp [hRy.ne']
          rw [this]
          exact add_le_add h1 h2
        let Sε : Set ℝ := {y | y ≤ a ∨ R - ε ≤ y}
        have hSε_cl : IsClosed Sε := isClosed_Iic.union isClosed_Ici
        have hSε_ne : Sε.Nonempty := ⟨a, Or.inl le_rfl⟩
        let τε := hitClosedAfter N X (fun _ => 0) Sε
        have hτε : IsStoppingTime F τε :=
          hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
            hSε_cl hSε_ne
        let ρ : Ω → WithTop ℝ≥0 := fun ω => min (Tnn : WithTop ℝ≥0) (τε ω)
        have hρ : IsStoppingTime F ρ := IsStoppingTime.min (isStoppingTime_const F Tnn) hτε
        have hρT : ∀ ω, ρ ω ≤ (Tnn : WithTop ℝ≥0) := fun _ => min_le_left _ _
        have hX_in : ∀ ω, ω ∉ N → ∀ u : ℝ≥0, u ≤ (ρ ω).untopD Tnn → X u ω ∈ Set.Icc a (R - ε) := by
          intro ω hωN u hu
          obtain ⟨h0, hcont⟩ := not_not.mp hωN
          have hu_le_τε : (u : WithTop ℝ≥0) ≤ τε ω := by
            have h1 : (WithTop.some ((ρ ω).untopD Tnn) : WithTop ℝ≥0) = ρ ω := by
              have haux : ∀ r : WithTop ℝ≥0, r ≤ (Tnn : WithTop ℝ≥0) → (WithTop.some (r.untopD Tnn) : WithTop ℝ≥0) = r := by
                intro r hr; cases r with
                | top => exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hr).elim
                | coe v => rfl
              exact haux (ρ ω) (hρT ω)
            exact (WithTop.coe_le_coe.mpr hu).trans (h1.trans_le (min_le_right _ _))
          constructor
          · by_contra hlt
            push Not at hlt
            have h0ge : a ≤ X 0 ω := by rw [h0]; exact ha.le
            have hIVT : ∃ s ∈ Set.Icc (0 : ℝ≥0) u, X s ω = a :=
              intermediate_value_Icc' (f := fun s => X s ω) bot_le hcont.continuousOn ⟨hlt.le, h0ge⟩
            obtain ⟨s, ⟨_, hsu⟩, hsa⟩ := hIVT
            have hτε_s : τε ω ≤ (s : WithTop ℝ≥0) :=
              hitClosedAfter_le_of_mem hωN bot_le (Or.inl hsa.le)
            rcases eq_or_lt_of_le (hτε_s.trans (WithTop.coe_le_coe.mpr hsu)) with heq | hlt'
            · have hsu' : s = u := le_antisymm hsu (WithTop.coe_le_coe.mp (heq.symm.trans_le hτε_s))
              rw [hsu'] at hsa; linarith
            · exact not_le_of_gt hlt' hu_le_τε
          · by_contra hgt
            push Not at hgt
            have h0le : X 0 ω ≤ R - ε := by rw [h0]; linarith
            have hIVT : ∃ s ∈ Set.Icc (0 : ℝ≥0) u, X s ω = R - ε :=
              intermediate_value_Icc (f := fun s => X s ω) bot_le hcont.continuousOn ⟨h0le, hgt.le⟩
            obtain ⟨s, ⟨_, hsu⟩, hsR⟩ := hIVT
            have hτε_s : τε ω ≤ (s : WithTop ℝ≥0) :=
              hitClosedAfter_le_of_mem hωN bot_le (Or.inr hsR.ge)
            rcases eq_or_lt_of_le (hτε_s.trans (WithTop.coe_le_coe.mpr hsu)) with heq | hlt'
            · have hsu' : s = u := le_antisymm hsu (WithTop.coe_le_coe.mp (heq.symm.trans_le hτε_s))
              rw [hsu'] at hsR; linarith
            · exact not_le_of_gt hlt' hu_le_τε
        have hstep := generator_stopped_le hcomplete hb.continuous hσc.continuous hX hφ hsupp
          (isStoppingTime_const F 0) hρ (fun _ => bot_le) hρT
          (A := Set.univ) (fun _ => by simp) (C := C) ?_
        · simp only [Measure.restrict_univ, WithTop.untopD_coe] at hstep
          have hφ0 : ∫ ω, φ (X 0 ω) ∂μ = φ₀ x₀ := by
            have hae : (fun ω => φ (X 0 ω)) =ᵐ[μ] fun _ => φ₀ x₀ := by
              filter_upwards [hX.2.1] with ω ⟨h0, _⟩
              change φ (X 0 ω) = φ₀ x₀
              rw [h0]; exact localizeC2_eq_on hab hδ φ₀ ⟨ha.le, by linarith⟩
            rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
          have hT_bd : ∫ ω, ((((ρ ω).untopD Tnn : ℝ≥0) : ℝ) - (((0 : Ω → ℝ≥0) ω : ℝ≥0) : ℝ)) ∂μ ≤ (Tnn : ℝ) := by
            have h1 : ∀ ω, (((ρ ω).untopD Tnn : ℝ≥0) : ℝ) ≤ (Tnn : ℝ) := fun ω => by
              have hρt := hρT ω
              cases hρw : ρ ω with
              | top => rw [hρw] at hρt; exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hρt).elim
              | coe v =>
                rw [hρw] at hρt; simp only [WithTop.untopD_coe]
                exact_mod_cast WithTop.coe_le_coe.mp hρt
            have hint : Integrable (fun ω => (((ρ ω).untopD Tnn : ℝ≥0) : ℝ)) μ := by
              refine Integrable.mono' (integrable_const (Tnn : ℝ)) ?_ (ae_of_all _ fun ω => by
                rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact h1 ω)
              have hmeas_ρ : Measurable (fun ω => (((ρ ω).untopD Tnn : ℝ≥0) : ℝ)) := by
                apply measurable_of_Iic
                intro c
                by_cases hc : c < 0
                · convert MeasurableSet.empty
                  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
                  exact not_le_of_gt (hc.trans_le (NNReal.coe_nonneg _))
                · push Not at hc
                  have heq_set : (fun ω => (((ρ ω).untopD Tnn : ℝ≥0) : ℝ)) ⁻¹' Set.Iic c =
                      {ω | ρ ω ≤ (c.toNNReal : WithTop ℝ≥0)} := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
                    have hρt := hρT ω
                    cases hρw : ρ ω with
                    | top => rw [hρw] at hρt; exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hρt).elim
                    | coe v =>
                      simp only [WithTop.untopD_coe, WithTop.coe_le_coe]
                      exact (Real.le_toNNReal_iff_coe_le hc).symm
                  rw [heq_set]
                  exact F.le c.toNNReal _ (hρ c.toNNReal)
              exact hmeas_ρ.aestronglyMeasurable
            calc ∫ ω, ((((ρ ω).untopD Tnn : ℝ≥0) : ℝ) - (((0 : Ω → ℝ≥0) ω : ℝ≥0) : ℝ)) ∂μ
                = ∫ ω, (((ρ ω).untopD Tnn : ℝ≥0) : ℝ) ∂μ := by simp
              _ ≤ ∫ _, (Tnn : ℝ) ∂μ := integral_mono hint (integrable_const _) h1
              _ = (Tnn : ℝ) := by simp
          have hE_meas : MeasurableSet E := by
            have hN_m : MeasurableSet N := F.le 0 N (hcomplete N hN_null)
            have h1 : MeasurableSet {ω | τR ω ≤ (Tnn : WithTop ℝ≥0)} := F.le Tnn _ (hτR Tnn)
            have h2 : E = Nᶜ ∩ {ω | τR ω ≤ (Tnn : WithTop ℝ≥0)} ∩
                ⋂ q : ℚ, {ω | τa ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)}ᶜ ∪
                  {ω | τR ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)} := by
              ext ω; simp only [E, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
                Set.mem_iInter, Set.mem_union]
              constructor
              · rintro ⟨hωN, hRT, hle⟩
                refine ⟨⟨hωN, hRT⟩, fun q => ?_⟩
                by_cases haq : τa ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0)
                · exact Or.inr (hle.trans haq)
                · exact Or.inl haq
              · rintro ⟨⟨hωN, hRT⟩, hq⟩
                refine ⟨hωN, hRT, ?_⟩
                by_contra hlt
                push Not at hlt
                cases ha_w : τa ω with
                | top => rw [ha_w] at hlt; exact not_top_lt hlt
                | coe u =>
                  cases hR_w : τR ω with
                  | top => rw [hR_w] at hRT; exact not_le_of_gt (WithTop.coe_lt_top Tnn) hRT
                  | coe v =>
                    rw [ha_w, hR_w, WithTop.coe_lt_coe] at hlt
                    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (v : ℝ) from hlt)
                    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := u.coe_nonneg.trans hq1.le
                    have haq : τa ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0) := by
                      rw [ha_w, WithTop.coe_le_coe]
                      exact (Real.le_toNNReal_iff_coe_le hq_nn).mpr hq1.le
                    rcases hq q with hna | hRq
                    · exact hna haq
                    · rw [hR_w, WithTop.coe_le_coe] at hRq
                      have : (v : ℝ) ≤ (q : ℝ) := by
                        simpa [Real.toNNReal_of_nonneg hq_nn] using (NNReal.coe_le_coe.mpr hRq)
                      linarith
            rw [h2]
            refine (hN_m.compl.inter h1).inter (MeasurableSet.iInter fun q => ?_)
            exact (F.le _ _ (hτa _)).compl.union (F.le _ _ (hτR _))
          have hlow : μ.real E * Real.log ((R - a) / ε) ≤ ∫ ω, φ (X ((ρ ω).untopD Tnn) ω) ∂μ := by
            have hφ_int : Integrable (fun ω => φ (X ((ρ ω).untopD Tnn) ω)) μ := by
              obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hφ.continuous
              refine Integrable.mono' (integrable_const B) ?_ (ae_of_all _ fun ω => hB _)
              have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω) := by
                filter_upwards [hX.2.1] with ω hω; exact hω.2
              have h1 : (fun ω => X ((ρ ω).untopD Tnn) ω) = fun ω => X (stopVal τε Tnn ω) ω := rfl
              change AEStronglyMeasurable (φ ∘ fun ω => X ((ρ ω).untopD Tnn) ω) μ
              rw [h1]
              exact hφ.continuous.comp_aestronglyMeasurable
                ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτε Tnn).mono (F.le Tnn)).aestronglyMeasurable
            calc μ.real E * Real.log ((R - a) / ε)
                = ∫ ω, E.indicator (fun _ => Real.log ((R - a) / ε)) ω ∂μ := by
                  rw [integral_indicator_const _ hE_meas, smul_eq_mul]
              _ ≤ ∫ ω, φ (X ((ρ ω).untopD Tnn) ω) ∂μ := by
                  refine integral_mono_ae ((integrable_const _).indicator hE_meas) hφ_int ?_
                  filter_upwards [hX.2.1] with ω hω
                  have hωN : ω ∉ N := not_not.mpr hω
                  have hmem := hX_in ω hωN ((ρ ω).untopD Tnn) le_rfl
                  have hφ_eq : φ (X ((ρ ω).untopD Tnn) ω) = φ₀ (X ((ρ ω).untopD Tnn) ω) :=
                    localizeC2_eq_on hab hδ φ₀ hmem
                  rw [hφ_eq]
                  by_cases hωE : ω ∈ E
                  · rw [Set.indicator_of_mem hωE]
                    obtain ⟨_, hRT, hRa⟩ := hωE
                    have hτε_le : τε ω ≤ τR ω := by
                      have hRmem := hitClosedAfter_mem_of_le isClosed_Ici hωN hω.2 hRT
                      have hRcoe : (((τR ω).untopD Tnn : ℝ≥0) : WithTop ℝ≥0) = τR ω := by
                        cases h : τR ω with
                        | top => rw [h] at hRT; exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hRT).elim
                        | coe v => rfl
                      rw [← hRcoe]
                      exact hitClosedAfter_le_of_mem hωN bot_le (Or.inr (by linarith [show R ≤ X ((τR ω).untopD Tnn) ω from hRmem]))
                    have hρ_eq : ρ ω = τε ω := min_eq_right (hτε_le.trans hRT)
                    have hτε_T : τε ω ≤ (Tnn : WithTop ℝ≥0) := hτε_le.trans hRT
                    have hhit := hitClosedAfter_mem_of_le hSε_cl hωN hω.2 hτε_T
                    have hun_eq : (ρ ω).untopD Tnn = (τε ω).untopD Tnn := by rw [hρ_eq]
                    rw [hun_eq]
                    rcases hhit with hla | hgeR
                    · have hτa_le : τa ω ≤ τε ω := by
                        have hcoe : (((τε ω).untopD Tnn : ℝ≥0) : WithTop ℝ≥0) = τε ω := by
                          cases h : τε ω with
                          | top => rw [h] at hτε_T; exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hτε_T).elim
                          | coe v => rfl
                        rw [← hcoe]
                        exact hitClosedAfter_le_of_mem hωN bot_le hla
                      have hτeq : τa ω = τR ω := le_antisymm (hτa_le.trans hτε_le) hRa
                      have hmem_a : X ((τa ω).untopD Tnn) ω ≤ a :=
                        hitClosedAfter_mem_of_le isClosed_Iic hωN hω.2 (hτeq.trans_le hRT)
                      have hmem_R : R ≤ X ((τR ω).untopD Tnn) ω :=
                        hitClosedAfter_mem_of_le isClosed_Ici hωN hω.2 hRT
                      rw [hτeq] at hmem_a
                      linarith
                    · have hXeq : X ((τε ω).untopD Tnn) ω = R - ε := le_antisymm (hun_eq ▸ hmem.2) hgeR
                      rw [hXeq]; simp [φ₀]
                  · rw [Set.indicator_of_notMem hωE]
                    exact hφ₀_nn _ hmem
          have hstep' : ∫ ω, φ (X ((ρ ω).untopD Tnn) ω) ∂μ ≤ φ₀ x₀ + C * (Tnn : ℝ) := by
            rw [hφ0] at hstep
            have hstep1 : ∫ ω, φ (X ((ρ ω).untopD Tnn) ω) ∂μ ≤
                φ₀ x₀ + C * ∫ ω, ((((ρ ω).untopD Tnn : ℝ≥0) : ℝ) - (((0 : Ω → ℝ≥0) ω : ℝ≥0) : ℝ)) ∂μ := by
              simpa only [Pi.zero_apply, NNReal.coe_zero] using hstep
            linarith [mul_le_mul_of_nonneg_left hT_bd hC_nn]
          exact hlow.trans hstep'
        · filter_upwards [hX.2.1] with ω hω _ u hu1 hu2
          have hωN : ω ∉ N := not_not.mpr hω
          have hle_u : u.toNNReal ≤ (ρ ω).untopD Tnn :=
            Real.toNNReal_le_iff_le_coe.mpr hu2
          exact hgen_le _ (hX_in ω hωN u.toNNReal hle_u)
      have hμ_zero : μ.real E = 0 := by
        by_contra hne
        have hpos : 0 < μ.real E := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        set K0 : ℝ := Real.log ((R - a) / (R - x₀)) + C * (T : ℝ)
        obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (K0 / μ.real E))
        have h1 := hbound_n n
        have h2 : Real.log ((R - a) / ((R - x₀) / (n + 2 : ℝ))) ≤ K0 / μ.real E := by
          rw [le_div_iff₀ hpos]; linarith
        have h3 : (R - a) / ((R - x₀) / (n + 2 : ℝ)) = ((R - a) / (R - x₀)) * (n + 2 : ℝ) := by
          field_simp
        have h4 : (n + 2 : ℝ) ≤ ((R - a) / (R - x₀)) * (n + 2 : ℝ) := by
          have : 1 ≤ (R - a) / (R - x₀) := by rw [one_le_div (by linarith)]; linarith
          nlinarith
        have h5 : Real.exp (K0 / μ.real E) < ((R - a) / (R - x₀)) * (n + 2 : ℝ) := by linarith
        have h6 : K0 / μ.real E < Real.log (((R - a) / (R - x₀)) * (n + 2 : ℝ)) := by
          rw [← Real.log_exp (K0 / μ.real E)]
          exact Real.log_lt_log (Real.exp_pos _) h5
        rw [h3] at h2
        linarith
      exact (ENNReal.toReal_eq_zero_iff (μ E)).mp hμ_zero |>.resolve_right (measure_ne_top μ E)
    have hE_ae : ∀ᵐ ω ∂μ, ω ∉ E := by
      rw [ae_iff]
      have : {a | ¬a ∉ E} = E := by ext ω; simp
      rwa [this]
    filter_upwards [hE_ae, hX.2.1] with ω hωE hω hRT
    by_contra hge
    push Not at hge
    exact hωE ⟨not_not.mpr hω, hRT, hge⟩
  filter_upwards [ae_all_iff.mpr hmain_T] with ω hω t hRT
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  exact hω T (hRT.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hT)))

/-- Left version of `non_hitting_equilibrium_right` via reflection. -/
lemma non_hitting_equilibrium_left {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {L x₀ c : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hbL : b L = 0) (hσL : σ_c L = 0)
    (hL : L < x₀) (hc : x₀ < c) :
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun t => X t ω))}
    let τc := hitClosedAfter N X (fun _ => 0) {y | c ≤ y}
    let τL := hitClosedAfter N X (fun _ => 0) {y | y ≤ L}
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, τL ω ≤ (t : WithTop ℝ≥0) → τc ω < τL ω := by
  have hb' : LipschitzWith Kb (fun z => -b (-z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq, neg_sub_neg] using hb.dist_le_mul (-x) (-y)
  have hσ' : LipschitzWith Kσ (fun z => σ_c (-z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq, neg_sub_neg] using hσc.dist_le_mul (-x) (-y)
  have hres := non_hitting_equilibrium_right hcomplete hb' hσ' (isDiffusion_reflect hX)
    (a := -c) (R := -L) (by simp [hbL]) (by simp [hσL]) (by linarith) (by linarith)
  intro N τc τL
  have hN_eq : {ω | ¬(-X 0 ω = -x₀ ∧ Continuous (fun t => -X t ω))} = N := by
    ext ω; simp only [N, Set.mem_ofPred_eq, neg_inj]
    constructor
    · rintro h ⟨h1, h2⟩; exact h ⟨h1, h2.neg⟩
    · rintro h ⟨h1, h2⟩; exact h ⟨h1, by convert h2.neg using 1; ext t; exact (neg_neg _).symm⟩
  have hτc_eq : hitClosedAfter N (fun t ω => -X t ω) (fun _ => 0) {y | y ≤ -c} = τc := by
    ext ω; simp only [τc, hitClosedAfter]
    by_cases hω : ω ∈ N <;> simp [hω]
  have hτL_eq : hitClosedAfter N (fun t ω => -X t ω) (fun _ => 0) {y | -L ≤ y} = τL := by
    ext ω; simp only [τL, hitClosedAfter]
    by_cases hω : ω ∈ N <;> simp [hω]
  dsimp only at hres
  rw [hN_eq, hτc_eq, hτL_eq] at hres
  exact hres

/-- Single-point left one-way barrier: at `l` with `σ_c l = 0` and `b l > 0`,
a.s. once `X` reaches `[l, ∞)`, it never goes strictly below `l`. -/
lemma one_way_barrier_left_pt {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ l : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hσl : σ_c l = 0) (hbl : 0 < b l) :
    ∀ᵐ ω ∂μ, ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → l ≤ X u₁ ω → l ≤ X u₂ ω := by
  let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun t => X t ω))}
  have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
  have hcont_N : ∀ ω, ω ∉ N → Continuous (fun t => X t ω) := fun ω hω => (not_not.mp hω).2
  set δ : ℝ := min (b l / (2 * (Kb : ℝ) + 1)) (b l / (2 * (Kσ : ℝ) ^ 2 + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let σl : Ω → WithTop ℝ≥0 := hitClosedAfter N X (fun _ => 0) {y | l ≤ y}
  have hσl_st : IsStoppingTime F σl :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
      isClosed_Ici ⟨l, show l ≤ l from le_rfl⟩
  have hMT : ∀ (T M : ℕ), max l x₀ < (M : ℝ) →
      ∀ (q : ℚ≥0), (q : ℝ) ≤ (T : ℝ) →
      let ρ := hitClosedAfter N X σl {y | y ≤ l - δ ∨ (M : ℝ) ≤ y}
      ∀ᵐ ω ∂μ, σl ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0) →
        l ≤ X ((min ((q : ℝ).toNNReal : WithTop ℝ≥0) (ρ ω)).untopD (q : ℝ).toNNReal) ω := by
    intro T M hM q _ ρ
    set t : ℝ≥0 := (q : ℝ).toNNReal
    have hlM : l - δ ≤ (M : ℝ) := by linarith [le_max_left l x₀]
    let φ₀ : ℝ → ℝ := fun y => posPartCube (l - y)
    let φ : ℝ → ℝ := localizeC2 (l - δ) (M : ℝ) 1 hlM one_pos φ₀
    have hφ₀_cd : ContDiff ℝ 2 φ₀ := posPartCube_contDiff.comp (contDiff_const.sub contDiff_id)
    have hφ : ContDiff ℝ 2 φ :=
      localizeC2_contDiff hlM one_pos isOpen_univ (Set.subset_univ _) hφ₀_cd.contDiffOn
    have hsupp : HasCompactSupport φ := localizeC2_hasCompactSupport (l - δ) (M : ℝ) 1 hlM one_pos φ₀
    have hgen_le : ∀ y ∈ Set.Icc (l - δ) (M : ℝ), generator b σ_c φ y ≤ 0 := by
      intro y hy
      rw [localizeC2_generator_eq hlM one_pos b σ_c φ₀ hy]
      have hd1_all : ∀ z : ℝ, deriv φ₀ z = -deriv posPartCube (l - z) := fun z => by
        have hlin : HasDerivAt (fun w : ℝ => l - w) (-1) z := by
          have h := (hasDerivAt_const z l).sub (hasDerivAt_id z)
          rwa [zero_sub] at h
        have h : HasDerivAt φ₀ ((if l - z ≤ 0 then 0 else 3 * (l - z) ^ 2) * (-1)) z :=
          (posPartCube_hasDerivAt (l - z)).comp z hlin
        rw [h.deriv, (posPartCube_hasDerivAt (l - z)).deriv]
        ring
      have hd1_eq : deriv φ₀ = fun z => -deriv posPartCube (l - z) := funext hd1_all
      have hd2 : deriv (deriv φ₀) y = deriv (deriv posPartCube) (l - y) := by
        rw [hd1_eq]
        have h1 : deriv (fun z => -deriv posPartCube (l - z)) y =
            -(deriv (fun z => deriv posPartCube (l - z)) y) := deriv.neg
        have hlin : HasDerivAt (fun w : ℝ => l - w) (-1) y := by
          have h := (hasDerivAt_const y l).sub (hasDerivAt_id y)
          rwa [zero_sub] at h
        have h2 : HasDerivAt (fun z => deriv posPartCube (l - z))
            ((if l - y ≤ 0 then 0 else 6 * (l - y)) * (-1)) y :=
          (posPartCube_deriv_hasDerivAt (l - y)).comp y hlin
        rw [h1, h2.deriv, (posPartCube_deriv_hasDerivAt (l - y)).deriv]
        ring
      unfold generator
      rw [hd1_all y, hd2, posPartCube_deriv, posPartCube_deriv2]
      by_cases hly : l - y ≤ 0
      · simp [hly]
      · push Not at hly
        simp only [if_neg (not_le_of_gt hly)]
        have hδ1 : δ ≤ b l / (2 * (Kb : ℝ) + 1) := min_le_left _ _
        have hδ2 : δ ≤ b l / (2 * (Kσ : ℝ) ^ 2 + 1) := min_le_right _ _
        have hly_le : l - y ≤ δ := by linarith [hy.1]
        have hby : b l / 2 ≤ b y := by
          have hb_d : |b y - b l| ≤ (Kb : ℝ) * (l - y) := by
            have := hb.dist_le_mul y l
            rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : y - l < 0)] at this
            linarith
          have hKb_d : (Kb : ℝ) * δ ≤ b l / 2 := by
            have h1 := mul_le_mul_of_nonneg_left hδ1 (NNReal.coe_nonneg Kb)
            have h2 : (Kb : ℝ) * (b l / (2 * (Kb : ℝ) + 1)) ≤ b l / 2 := by
              have hd_pos : 0 < 2 * (Kb : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
              nlinarith
            exact h1.trans h2
          linarith [(abs_le.mp hb_d).1, mul_le_mul_of_nonneg_left hly_le (NNReal.coe_nonneg Kb)]
        have hσ_sq : (σ_c y) ^ 2 ≤ (Kσ : ℝ) ^ 2 * (l - y) ^ 2 := by
          have hσ_d : |σ_c y| ≤ (Kσ : ℝ) * (l - y) := by
            have := hσc.dist_le_mul y l
            rw [Real.dist_eq, Real.dist_eq, hσl, sub_zero, abs_of_neg (by linarith : y - l < 0)] at this
            linarith
          rw [← sq_abs (σ_c y)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hσ_d 2).trans_eq (by ring)
        have hKσ_d : (Kσ : ℝ) ^ 2 * (l - y) ≤ b l / 2 := by
          have h1 : (Kσ : ℝ) ^ 2 * (l - y) ≤ (Kσ : ℝ) ^ 2 * δ :=
            mul_le_mul_of_nonneg_left hly_le (by positivity)
          have h2 : (Kσ : ℝ) ^ 2 * δ ≤ (Kσ : ℝ) ^ 2 * (b l / (2 * (Kσ : ℝ) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
          have h3 : (Kσ : ℝ) ^ 2 * (b l / (2 * (Kσ : ℝ) ^ 2 + 1)) ≤ b l / 2 := by
            have hd_pos : 0 < 2 * (Kσ : ℝ) ^ 2 + 1 := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith
          exact (h1.trans h2).trans h3
        nlinarith [sq_nonneg (l - y)]
    have hρ_st : IsStoppingTime F ρ :=
      hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N hσl_st
        (isClosed_Iic.union isClosed_Ici) ⟨l - δ, Or.inl le_rfl⟩
    let σt : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (σl ω)
    let ρt : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (ρ ω)
    have hσt_st : IsStoppingTime F σt := IsStoppingTime.min (isStoppingTime_const F t) hσl_st
    have hρt_st : IsStoppingTime F ρt := IsStoppingTime.min (isStoppingTime_const F t) hρ_st
    have hσρ : ∀ ω, σt ω ≤ ρt ω := fun ω => by
      by_cases hω : ω ∈ N
      · simp [σt, ρt, σl, ρ, hitClosedAfter, if_pos hω]
      · exact min_le_min_left _ (le_hitClosedAfter hω)
    have hρt_T : ∀ ω, ρt ω ≤ (t : WithTop ℝ≥0) := fun _ => min_le_left _ _
    let A : Set Ω := {ω | σl ω ≤ (t : WithTop ℝ≥0)}
    have hA : ∀ u : ℝ≥0, MeasurableSet[F u] (A ∩ {ω | σt ω ≤ (u : WithTop ℝ≥0)}) := fun u => by
      have heq : A ∩ {ω | σt ω ≤ (u : WithTop ℝ≥0)} =
          {ω | σl ω ≤ ((min t u : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω; simp only [A, σt, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          rw [min_eq_right h1] at h2
          exact WithTop.coe_min t u ▸ le_min h1 h2
        · intro h
          rw [WithTop.coe_min] at h
          have h1 : σl ω ≤ (t : WithTop ℝ≥0) := h.trans (min_le_left _ _)
          exact ⟨h1, by rw [min_eq_right h1]; exact h.trans (min_le_right _ _)⟩
      rw [heq]
      exact F.mono (min_le_right t u) _ (hσl_st (min t u))
    have hX_σ : ∀ ω, ω ∉ N → ω ∈ A → X ((σt ω).untopD t) ω ∈ Set.Icc l (max l x₀) := by
      intro ω hωN hωA
      obtain ⟨h0, hcont⟩ := not_not.mp hωN
      have hσ_eq : σt ω = σl ω := min_eq_right hωA
      have hun_eq : (σt ω).untopD t = (σl ω).untopD t := by rw [hσ_eq]
      rw [hun_eq]
      have hge : l ≤ X ((σl ω).untopD t) ω := hitClosedAfter_mem_of_le isClosed_Ici hωN hcont hωA
      refine ⟨hge, ?_⟩
      by_cases hu0 : (σl ω).untopD t = 0
      · rw [hu0, h0]; exact le_max_right l x₀
      · have hx₀_lt : x₀ < l := by
          by_contra hle
          push Not at hle
          have hσ0 : σl ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
            hitClosedAfter_le_of_mem hωN bot_le (by rw [h0]; exact hle)
          have hcoe : (((σl ω).untopD t : ℝ≥0) : WithTop ℝ≥0) = σl ω := by
            cases h : σl ω with
            | top => exact (not_le_of_gt (WithTop.coe_lt_top t) (h ▸ hωA)).elim
            | coe v => rfl
          exact hu0 (le_antisymm (WithTop.coe_le_coe.mp (hcoe.trans_le hσ0)) bot_le)
        by_contra hgt
        push Not at hgt
        have hle0 : X 0 ω ≤ l := by rw [h0]; exact hx₀_lt.le
        have hIVT : ∃ s ∈ Set.Icc (0 : ℝ≥0) ((σl ω).untopD t), X s ω = l :=
          intermediate_value_Icc (f := fun s => X s ω) bot_le hcont.continuousOn ⟨hle0, hge⟩
        obtain ⟨s, ⟨_, hsu⟩, hsl⟩ := hIVT
        have hle_s : σl ω ≤ (s : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le hsl.ge
        have hcoe : (((σl ω).untopD t : ℝ≥0) : WithTop ℝ≥0) = σl ω := by
          cases h : σl ω with
          | top => exact (not_le_of_gt (WithTop.coe_lt_top t) (h ▸ hωA)).elim
          | coe v => rfl
        have hsu' : s = (σl ω).untopD t :=
          le_antisymm hsu (WithTop.coe_le_coe.mp (by rw [hcoe]; exact hle_s))
        rw [hsu'] at hsl; linarith [le_max_left l x₀]
    have hX_in : ∀ ω, ω ∉ N → ω ∈ A → ∀ u : ℝ≥0,
        (σt ω).untopD t ≤ u → u ≤ (ρt ω).untopD t → X u ω ∈ Set.Icc (l - δ) (M : ℝ) := by
      intro ω hωN hωA u hu1 hu2
      obtain ⟨_, hcont⟩ := not_not.mp hωN
      have hstart := hX_σ ω hωN hωA
      have hρ_coe : (((ρt ω).untopD t : ℝ≥0) : WithTop ℝ≥0) = ρt ω := by
        cases h : ρt ω with
        | top => exact (not_le_of_gt (WithTop.coe_lt_top t) (h ▸ hρt_T ω)).elim
        | coe v => rfl
      have hσ_coe : (((σt ω).untopD t : ℝ≥0) : WithTop ℝ≥0) = σt ω := by
        cases h : σt ω with
        | top => exact (not_le_of_gt (WithTop.coe_lt_top t) (h ▸ (hσρ ω).trans (hρt_T ω))).elim
        | coe v => rfl
      have hσu : σl ω ≤ (u : WithTop ℝ≥0) := by
        have := (WithTop.coe_le_coe.mpr hu1)
        rw [hσ_coe] at this; exact (min_eq_right hωA).symm.trans_le this
      have hu_ρ : (u : WithTop ℝ≥0) ≤ ρ ω := by
        have := WithTop.coe_le_coe.mpr hu2
        rw [hρ_coe] at this; exact this.trans (min_le_right _ _)
      constructor
      · by_contra hlt
        push Not at hlt
        have hIVT : ∃ s ∈ Set.Icc ((σt ω).untopD t) u, X s ω = l - δ :=
          intermediate_value_Icc' hu1 hcont.continuousOn ⟨hlt.le, by linarith [hstart.1]⟩
        obtain ⟨s, ⟨hs1, hs2⟩, hsd⟩ := hIVT
        have hsσ : σl ω ≤ (s : WithTop ℝ≥0) := by
          have := WithTop.coe_le_coe.mpr hs1
          rw [hσ_coe] at this; exact (min_eq_right hωA).symm.trans_le this
        have hρs : ρ ω ≤ (s : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN hsσ (Or.inl hsd.le)
        have hsu : s = u := le_antisymm hs2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρs))
        rw [hsu] at hsd; linarith
      · by_contra hgt
        push Not at hgt
        have hIVT : ∃ s ∈ Set.Icc ((σt ω).untopD t) u, X s ω = (M : ℝ) :=
          intermediate_value_Icc hu1 hcont.continuousOn ⟨by linarith [hstart.2], hgt.le⟩
        obtain ⟨s, ⟨hs1, hs2⟩, hsM⟩ := hIVT
        have hsσ : σl ω ≤ (s : WithTop ℝ≥0) := by
          have := WithTop.coe_le_coe.mpr hs1
          rw [hσ_coe] at this; exact (min_eq_right hωA).symm.trans_le this
        have hρs : ρ ω ≤ (s : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN hsσ (Or.inr hsM.ge)
        have hsu : s = u := le_antisymm hs2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρs))
        rw [hsu] at hsM; linarith
    have hstep := generator_stopped_le hcomplete hb.continuous hσc.continuous hX hφ hsupp
      hσt_st hρt_st hσρ hρt_T hA (C := 0) (by
        filter_upwards [hX.2.1] with ω hω hωA u hu1 hu2
        have hωN : ω ∉ N := not_not.mpr hω
        have h1 : (σt ω).untopD t ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le (by linarith [NNReal.coe_nonneg ((σt ω).untopD t)])).mpr hu1
        have h2 : u.toNNReal ≤ (ρt ω).untopD t := Real.toNNReal_le_iff_le_coe.mpr hu2
        exact hgen_le _ (hX_in ω hωN hωA u.toNNReal h1 h2))
    simp only [zero_mul, add_zero] at hstep
    have hφσ0 : ∫ ω in A, φ (X ((σt ω).untopD t) ω) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hA_m : MeasurableSet A := F.le t _ (hσl_st t)
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hA_m] with ω hω hωA
      have hωN : ω ∉ N := not_not.mpr hω
      have hstart := hX_σ ω hωN hωA
      change localizeC2 (l - δ) (M : ℝ) 1 hlM one_pos φ₀ (X ((σt ω).untopD t) ω) = 0
      rw [localizeC2_eq_on hlM one_pos φ₀ ⟨by linarith [hstart.1, hδ_pos], by linarith [hstart.2, hM]⟩]
      exact (posPartCube_eq_zero_iff (l - X ((σt ω).untopD t) ω)).mpr (by linarith [hstart.1])
    rw [hφσ0] at hstep
    have hφρ_nn : 0 ≤ᵐ[μ.restrict A] fun ω => φ (X ((ρt ω).untopD t) ω) := by
      have hA_m : MeasurableSet A := F.le t _ (hσl_st t)
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hA_m] with ω hω hωA
      have hωN : ω ∉ N := not_not.mpr hω
      have hle_ρ : (σt ω).untopD t ≤ (ρt ω).untopD t := by
        have hρt := hρt_T ω
        have hσt := (hσρ ω).trans hρt
        cases hs : σt ω with
        | top => rw [hs] at hσt; exact (not_le_of_gt (WithTop.coe_lt_top t) hσt).elim
        | coe u =>
          cases hr : ρt ω with
          | top => rw [hr] at hρt; exact (not_le_of_gt (WithTop.coe_lt_top t) hρt).elim
          | coe v =>
            simp only [WithTop.untopD_coe]
            have h' := hσρ ω; rw [hs, hr] at h'
            exact WithTop.coe_le_coe.mp h'
      have hmem := hX_in ω hωN hωA ((ρt ω).untopD t) hle_ρ le_rfl
      change 0 ≤ localizeC2 (l - δ) (M : ℝ) 1 hlM one_pos φ₀ (X ((ρt ω).untopD t) ω)
      rw [localizeC2_eq_on hlM one_pos φ₀ hmem]
      exact posPartCube_nonneg _
    have hφρ_int : Integrable (fun ω => φ (X ((ρt ω).untopD t) ω)) (μ.restrict A) := by
      obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hφ.continuous
      refine Integrable.mono' (integrable_const B) ?_ (ae_of_all _ fun ω => hB _)
      have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun s => X s ω) := by
        filter_upwards [hX.2.1] with ω hω; exact hω.2
      have h1 : (fun ω => X ((ρt ω).untopD t) ω) = fun ω => X (stopVal ρ t ω) ω := by
        ext ω; rfl
      change AEStronglyMeasurable (φ ∘ fun ω => X ((ρt ω).untopD t) ω) (μ.restrict A)
      rw [h1]
      exact hφ.continuous.comp_aestronglyMeasurable
        (((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρ_st t).mono (F.le t)).aestronglyMeasurable.restrict)
    have hφρ_eq0 : ∫ ω in A, φ (X ((ρt ω).untopD t) ω) ∂μ = 0 :=
      le_antisymm hstep (integral_nonneg_of_ae hφρ_nn)
    have hae0 : ∀ᵐ ω ∂(μ.restrict A), φ (X ((ρt ω).untopD t) ω) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hφρ_nn hφρ_int).mp hφρ_eq0
    have hA_m : MeasurableSet A := F.le t _ (hσl_st t)
    rw [MeasureTheory.ae_restrict_iff' hA_m] at hae0
    filter_upwards [hae0, hX.2.1] with ω hω0 hω hωA
    have hωN : ω ∉ N := not_not.mpr hω
    have hle_ρ : (σt ω).untopD t ≤ (ρt ω).untopD t := by
      have hρt := hρt_T ω
      have hσt := (hσρ ω).trans hρt
      cases hs : σt ω with
      | top => rw [hs] at hσt; exact (not_le_of_gt (WithTop.coe_lt_top t) hσt).elim
      | coe u =>
        cases hr : ρt ω with
        | top => rw [hr] at hρt; exact (not_le_of_gt (WithTop.coe_lt_top t) hρt).elim
        | coe v =>
          simp only [WithTop.untopD_coe]
          have h' := hσρ ω; rw [hs, hr] at h'
          exact WithTop.coe_le_coe.mp h'
    have hmem := hX_in ω hωN hωA ((ρt ω).untopD t) hle_ρ le_rfl
    have h0 := hω0 hωA
    change localizeC2 (l - δ) (M : ℝ) 1 hlM one_pos φ₀ (X ((ρt ω).untopD t) ω) = 0 at h0
    rw [localizeC2_eq_on hlM one_pos φ₀ hmem] at h0
    have := (posPartCube_eq_zero_iff (l - X ((ρt ω).untopD t) ω)).mp h0
    linarith
  have hall : ∀ᵐ ω ∂μ, ∀ (T M : ℕ), max l x₀ < (M : ℝ) →
      ∀ (q : ℚ≥0), (q : ℝ) ≤ (T : ℝ) →
      σl ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0) →
      l ≤ X ((min ((q : ℝ).toNNReal : WithTop ℝ≥0)
        (hitClosedAfter N X σl {y | y ≤ l - δ ∨ (M : ℝ) ≤ y} ω)).untopD (q : ℝ).toNNReal) ω := by
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro M
    by_cases hM : max l x₀ < (M : ℝ)
    · have hq_all : ∀ᵐ ω ∂μ, ∀ (q : ℚ≥0), (q : ℝ) ≤ (T : ℝ) →
          σl ω ≤ ((q : ℝ).toNNReal : WithTop ℝ≥0) →
          l ≤ X ((min ((q : ℝ).toNNReal : WithTop ℝ≥0)
            (hitClosedAfter N X σl {y | y ≤ l - δ ∨ (M : ℝ) ≤ y} ω)).untopD (q : ℝ).toNNReal) ω := by
        rw [ae_all_iff]; intro q
        by_cases hq : (q : ℝ) ≤ (T : ℝ)
        · filter_upwards [hMT T M hM q hq] with ω hω _ hσq; exact hω hσq
        · exact ae_of_all _ fun _ hq' => (hq hq').elim
      filter_upwards [hq_all] with ω hω _ q hq hσq
      exact hω q hq hσq
    · exact ae_of_all _ fun _ hM' => (hM hM').elim
  filter_upwards [hall, hX.2.1] with ω hω ⟨h0, hcont⟩ u₁ u₂ hu12 hlu₁
  obtain ⟨T, hT⟩ := exists_nat_ge (u₂ : ℝ)
  have hcp : IsCompact (Set.Icc (0 : ℝ≥0) (T : ℝ≥0)) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcp.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max l x₀) B)
  have hMl : max l x₀ < (M : ℝ) := (le_max_left _ _).trans_lt hM
  have hBM : ∀ u : ℝ≥0, u ≤ (T : ℝ≥0) → X u ω < (M : ℝ) := fun u hu => by
    have := hB u ⟨bot_le, hu⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt (this.trans_lt ((le_max_right _ _).trans_lt hM))
  set ρ := hitClosedAfter N X σl {y | y ≤ l - δ ∨ (M : ℝ) ≤ y}
  have hωN : ω ∉ N := by simp [N, h0, hcont]
  have hσ_le : σl ω ≤ (u₁ : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le hlu₁
  have hcont_stop : ∀ u : ℝ≥0, σl ω ≤ (u : WithTop ℝ≥0) → u ≤ (T : ℝ≥0) →
      l ≤ X ((min (u : WithTop ℝ≥0) (ρ ω)).untopD u) ω := by
    intro u hσu huT
    by_cases hu_eq : (u : WithTop ℝ≥0) = σl ω
    · have hρu : min (u : WithTop ℝ≥0) (ρ ω) = (u : WithTop ℝ≥0) := by
        rw [hu_eq]; exact min_eq_left (le_hitClosedAfter hωN)
      rw [hρu, WithTop.untopD_coe]
      have hmem : l ≤ X ((σl ω).untopD u) ω := hitClosedAfter_mem_of_le isClosed_Ici hωN hcont hσu
      have hcoe : WithTop.some ((σl ω).untopD u) = WithTop.some u := by
        rw [← hu_eq]; rfl
      have hcoe' : (σl ω).untopD u = u := WithTop.coe_eq_coe.mp hcoe
      rw [hcoe'] at hmem
      exact hmem
    · have hlt_u : σl ω < (u : WithTop ℝ≥0) := lt_of_le_of_ne hσu (Ne.symm hu_eq)
      cases hσw : σl ω with
      | top => rw [hσw] at hlt_u; exact (not_top_lt hlt_u).elim
      | coe u₀ =>
        rw [hσw, WithTop.coe_lt_coe] at hlt_u
        -- Approximate u from below by rationals in (u₀, u]
        have hseq : ∀ n : ℕ, ∃ q : ℚ≥0, u₀ < (q : ℝ).toNNReal ∧ (q : ℝ) ≤ (u : ℝ) ∧
            (u : ℝ) - 1 / (n + 1 : ℝ) < (q : ℝ) := by
          intro n
          set lo := max (u₀ : ℝ) ((u : ℝ) - 1 / (n + 1 : ℝ))
          have hlo_lt : lo < (u : ℝ) := max_lt hlt_u (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (u₀.coe_nonneg.trans (le_max_left _ _)).trans hq1.le
          let qnn : ℚ≥0 := ⟨q, by exact_mod_cast hq_nn⟩
          refine ⟨qnn, ?_, hq2.le, (le_max_right _ _).trans_lt hq1⟩
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal (qnn : ℝ) (NNReal.coe_nonneg qnn)]
          exact (le_max_left _ _).trans_lt hq1
        choose q hq_gt hq_le hq_low using hseq
        have hge_n : ∀ n : ℕ, l ≤ X (stopVal ρ (q n : ℝ).toNNReal ω) ω := fun n => by
          have h1 := hω T M hMl (q n) ((hq_le n).trans ((NNReal.coe_le_coe.mpr huT).trans_eq (by simp)))
            (by rw [hσw, WithTop.coe_le_coe]; exact (hq_gt n).le)
          exact h1
        have htend_q : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
          refine ⟨K, fun n hn => ?_⟩
          have h1 : (q n : ℝ) ≤ (u : ℝ) := hq_le n
          have h2 : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
            have hK' : 1 < (K : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hK
            have hn' : (K : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ n + 1)
            nlinarith
          have hcoe : (((q n : ℝ).toNNReal : ℝ≥0) : ℝ) = (q n : ℝ) :=
            Real.coe_toNNReal _ (NNReal.coe_nonneg (q n))
          rw [NNReal.dist_eq, hcoe, abs_of_nonpos (by linarith)]
          linarith [hq_low n]
        have hcont_sv : Continuous (fun s : ℝ≥0 => X (stopVal ρ s ω) ω) := by
          cases hρw : ρ ω with
          | top =>
            have : (fun s : ℝ≥0 => stopVal ρ s ω) = id := by
              ext s; simp only [stopVal, hρw, min_top_right, WithTop.untopD_coe, id_eq]
            exact hcont.congr fun s => by rw [congrFun this s]; rfl
          | coe v =>
            have : (fun s : ℝ≥0 => stopVal ρ s ω) = fun s => min s v := by
              ext s; unfold stopVal; rw [hρw]
              rw [show min (s : WithTop ℝ≥0) (v : WithTop ℝ≥0) = ((min s v : ℝ≥0) : WithTop ℝ≥0) from
                (WithTop.coe_min s v).symm, WithTop.untopD_coe]
            exact (hcont.comp (continuous_id.min continuous_const)).congr fun s => by
              change X (min s v) ω = X (stopVal ρ s ω) ω; rw [← congrFun this s]
        exact ge_of_tendsto ((hcont_sv.tendsto u).comp htend_q) (Eventually.of_forall hge_n)
  have hu₂T : u₂ ≤ (T : ℝ≥0) := by exact_mod_cast hT
  have hge_u₂ := hcont_stop u₂ (hσ_le.trans (WithTop.coe_le_coe.mpr hu12)) hu₂T
  have hρ_ge : (u₂ : WithTop ℝ≥0) ≤ ρ ω := by
    by_contra hlt
    push Not at hlt
    let Tnn : ℝ≥0 := T
    have hρ_le_T : ρ ω ≤ (Tnn : WithTop ℝ≥0) := hlt.le.trans (WithTop.coe_le_coe.mpr hu₂T)
    set v := (ρ ω).untopD Tnn
    have hv_coe : WithTop.some v = ρ ω := by
      show WithTop.some ((ρ ω).untopD Tnn) = ρ ω
      cases h : ρ ω with
      | top => rw [h] at hρ_le_T; exact (not_le_of_gt (WithTop.coe_lt_top Tnn) hρ_le_T).elim
      | coe r => rfl
    have hσv : σl ω ≤ (v : WithTop ℝ≥0) := by rw [hv_coe]; exact le_hitClosedAfter hωN
    have hvT : v ≤ (T : ℝ≥0) := WithTop.coe_le_coe.mp (hv_coe.trans_le hρ_le_T)
    have hge_v := hcont_stop v hσv hvT
    have hρv_eq : min (v : WithTop ℝ≥0) (ρ ω) = (v : WithTop ℝ≥0) := by rw [hv_coe, min_self]
    rw [hρv_eq, WithTop.untopD_coe] at hge_v
    have hmem := hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici) hωN hcont hρ_le_T
    rcases hmem with h1 | h2
    · have h1' : X v ω ≤ l - δ := h1; linarith
    · have h2' : (M : ℝ) ≤ X v ω := h2; linarith [hBM v hvT]
  rw [min_eq_left hρ_ge, WithTop.untopD_coe] at hge_u₂
  exact hge_u₂

/-- Uniform left one-way barrier across ALL `z ∈ {σ_c = 0, b > 0}` simultaneously. -/
lemma one_way_barrier_left {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, σ_c z = 0 → 0 < b z →
      ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → z ≤ X u₁ ω → z ≤ X u₂ ω := by
  let Zp : Set ℝ := {z | σ_c z = 0 ∧ 0 < b z}
  obtain ⟨D₁, hD₁_cnt, hD₁_dense⟩ := TopologicalSpace.exists_countable_dense Zp
  let D₁' : Set ℝ := Subtype.val '' D₁
  have hD₁'_cnt : D₁'.Countable := hD₁_cnt.image _
  have hD₁'_sub : D₁' ⊆ Zp := by rintro _ ⟨⟨z, hz⟩, _, rfl⟩; exact hz
  let D₂ : Set ℝ := {z ∈ Zp | ∃ r < z, Disjoint (Set.Ioo r z) Zp}
  have hD₂_cnt : D₂.Countable := by
    have hq_ex : ∀ z : D₂, ∃ q : ℚ, (∃ r < z.1, Disjoint (Set.Ioo r z.1) Zp ∧ r < (q : ℝ)) ∧ (q : ℝ) < z.1 := by
      rintro ⟨z, hz, r, hrz, hdisj⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrz
      exact ⟨q, ⟨r, hrz, hdisj, hq1⟩, hq2⟩
    choose f hf1 hf2 using hq_ex
    have hinj : Function.Injective f := by
      intro z₁ z₂ hfeq
      by_contra hne
      have hne' : z₁.1 ≠ z₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · obtain ⟨r₂, _, hdisj₂, hrf₂⟩ := hf1 z₂
        have hmem : z₁.1 ∈ Set.Ioo r₂ z₂.1 := ⟨by
          have heq_r : (f z₁ : ℝ) = (f z₂ : ℝ) := congrArg (fun q : ℚ => (q : ℝ)) hfeq
          linarith [hf2 z₁, hrf₂], hlt⟩
        exact Set.disjoint_left.mp hdisj₂ hmem z₁.2.1
      · obtain ⟨r₁, _, hdisj₁, hrf₁⟩ := hf1 z₁
        have hmem : z₂.1 ∈ Set.Ioo r₁ z₁.1 := ⟨by
          have heq_r : (f z₁ : ℝ) = (f z₂ : ℝ) := congrArg (fun q : ℚ => (q : ℝ)) hfeq
          linarith [hf2 z₂, hrf₁], hgt⟩
        exact Set.disjoint_left.mp hdisj₁ hmem z₂.2.1
    exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
  let D : Set ℝ := D₁' ∪ D₂
  have hD_cnt : D.Countable := hD₁'_cnt.union hD₂_cnt
  have hD_sub : D ⊆ Zp := Set.union_subset hD₁'_sub (fun _ hz => hz.1)
  have hall : ∀ᵐ ω ∂μ, ∀ z ∈ D, ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → z ≤ X u₁ ω → z ≤ X u₂ ω := by
    rw [ae_ball_iff hD_cnt]
    intro z hz
    exact one_way_barrier_left_pt hcomplete hb hσc hX (hD_sub hz).1 (hD_sub hz).2
  filter_upwards [hall] with ω hω z hσz hbz u₁ u₂ hu12 hzu₁
  have hz : z ∈ Zp := ⟨hσz, hbz⟩
  by_cases hiso : z ∈ D₂
  · exact hω z (Or.inr hiso) u₁ u₂ hu12 hzu₁
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hnot : ¬(∃ r < z, Disjoint (Set.Ioo r z) Zp) := fun h => hiso ⟨hz, h⟩
    push Not at hnot
    obtain ⟨w, hw_ioo, hw_Z⟩ := Set.not_disjoint_iff.mp (hnot (z - ε) (by linarith))
    have hopen : IsOpen ((Subtype.val : Zp → ℝ) ⁻¹' Set.Ioo (z - ε) z) :=
      isOpen_Ioo.preimage continuous_subtype_val
    have hne : ((Subtype.val : Zp → ℝ) ⁻¹' Set.Ioo (z - ε) z).Nonempty := ⟨⟨w, hw_Z⟩, hw_ioo⟩
    obtain ⟨d, hd_ioo, hd_D1⟩ := hD₁_dense.inter_open_nonempty _ hopen hne
    have hdu₂ : d.1 ≤ X u₂ ω := hω d.1 (Or.inl ⟨d, hd_D1, rfl⟩) u₁ u₂ hu12 (hd_ioo.2.le.trans hzu₁)
    linarith [hd_ioo.1]

/-- Uniform right one-way barrier across ALL `z ∈ {σ_c = 0, b < 0}` simultaneously, via reflection. -/
lemma one_way_barrier_right {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσc : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, σ_c z = 0 → b z < 0 →
      ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → X u₁ ω ≤ z → X u₂ ω ≤ z := by
  have hb' : LipschitzWith Kb (fun z => -b (-z)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq, neg_sub_neg] using hb.dist_le_mul (-x) (-y)
  have hσ' : LipschitzWith Kσ (fun z => σ_c (-z)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq, neg_sub_neg] using hσc.dist_le_mul (-x) (-y)
  filter_upwards [one_way_barrier_left hcomplete hb' hσ' (isDiffusion_reflect hX)]
    with ω hω z hσz hbz u₁ u₂ hu12 hzu₁
  have := hω (-z) (by simp [hσz]) (by simp [hbz]) u₁ u₂ hu12 (neg_le_neg hzu₁)
  linarith

/-! ## Section 4: Viscosity truncation, natural scale, concavity, and monotonicity -/

/-- Elementary 1D second-derivative test at a local maximum of a `C²` function. -/
lemma localMax_deriv2_nonpos {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiff ℝ 2 φ) (hmax : IsLocalMax φ x) :
    deriv (deriv φ) x ≤ 0 := by
  have hd0 : deriv φ x = 0 := hmax.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hφ2 : ContDiff ℝ (1 + 1) φ := by rwa [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]
  have hd1_diff : DifferentiableAt ℝ (deriv φ) x :=
    ((contDiff_succ_iff_deriv.mp hφ2).2.2.differentiable (by norm_num)).differentiableAt
  have hlim : Tendsto (fun h : ℝ => (deriv φ (x + h) - deriv φ x) / h) (𝓝[>] 0)
      (𝓝 (deriv (deriv φ) x)) := by
    have := hd1_diff.hasDerivAt.tendsto_slope_zero_right
    simpa [slope_def_field, smul_eq_mul, inv_mul_eq_div] using this
  have hev1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < (deriv φ (x + h) - deriv φ x) / h :=
    hlim.eventually (Ioi_mem_nhds hpos)
  rw [IsLocalMax, IsMaxFilter] at hmax
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hmax
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hev3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev1.and (hev2.and hev3)))
  set h0 : ℝ := r / 2
  have hh0 : 0 < h0 := by positivity
  have hpos_d : ∀ y ∈ Set.Ioc x (x + h0), 0 < deriv φ y := by
    intro y hy
    have hd_mem : dist (y - x) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy.1)]
      have hh0_lt : h0 < r := half_lt_self hr
      linarith [hy.2]
    have hspec := hrp hd_mem (sub_pos.mpr hy.1)
    have hdiv := hspec.1
    rw [hd0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hy.1)] at hdiv
    simpa [add_sub_cancel] using hdiv
  have hdiff_φ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ (by linarith : x < x + h0)
    hdiff_φ.continuous.continuousOn hdiff_φ.differentiableOn
  have hc_pos : 0 < deriv φ c := hpos_d c ⟨hc_mem.1, hc_mem.2.le⟩
  have hgt : φ x < φ (x + h0) := by
    rw [hc_eq, div_pos_iff_of_pos_right (by linarith)] at hc_pos
    linarith
  have hh0_δ : h0 < δ := (hrp (by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact half_lt_self hr) hh0).2.1
  have hle : φ (x + h0) ≤ φ x := hδp (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]; exact hh0_δ)
  linarith

/-- Truncation `x ↦ min (v x - m) k` preserves `IsViscositySupersolution`. -/
lemma isViscositySupersolution_min_const {b σ_c v : ℝ → ℝ}
    (hv : IsViscositySupersolution b σ_c v) (m k : ℝ) :
    IsViscositySupersolution b σ_c (fun x => min (v x - m) k) := by
  refine ⟨?_, ?_⟩
  · intro x c hc
    rcases lt_min_iff.mp hc with ⟨h1, h2⟩
    filter_upwards [hv.1 x (c + m) (by linarith)] with y hy
    exact lt_min (by linarith) h2
  · intro x φ hφ hval hmin
    by_cases hcmp : v x - m ≤ k
    · have hmin_eq : min (v x - m) k = v x - m := min_eq_left hcmp
      let ψ : ℝ → ℝ := fun y => φ y + m
      have hψ : ContDiff ℝ 2 ψ := hφ.add contDiff_const
      have hψ_val : ψ x = v x := by dsimp [ψ]; linarith
      have hψ_min : IsLocalMin (fun y => v y - ψ y) x := by
        rw [IsLocalMin, IsMinFilter] at hmin ⊢
        filter_upwards [hmin] with y hy
        have h1 : v x - m - φ x ≤ min (v y - m) k - φ y := by simpa [hmin_eq] using hy
        have h2 : min (v y - m) k ≤ v y - m := min_le_left _ _
        dsimp [ψ]; linarith
      have hle := hv.2 x ψ hψ hψ_val hψ_min
      have hd1 : deriv ψ = deriv φ := by ext y; exact deriv_add_const m
      have hgen_eq : generator b σ_c φ x = generator b σ_c ψ x := by
        unfold generator; rw [hd1, show deriv φ x = deriv ψ x from (congrFun hd1 x).symm]
      rwa [hgen_eq]
    · push Not at hcmp
      have hmin_eq : min (v x - m) k = k := min_eq_right hcmp.le
      have hmax : IsLocalMax φ x := by
        rw [IsLocalMax, IsMaxFilter]; rw [IsLocalMin, IsMinFilter] at hmin
        filter_upwards [hmin] with y hy
        have h1 : k - φ x ≤ min (v y - m) k - φ y := by simpa [hmin_eq] using hy
        have h2 : min (v y - m) k ≤ k := min_le_right _ _
        linarith
      have hd1 : deriv φ x = 0 := hmax.deriv_eq_zero
      have hd2 : deriv (deriv φ) x ≤ 0 := localMax_deriv2_nonpos hφ hmax
      unfold generator
      rw [hd1, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2

/-- Auxiliary integral `G(y) = ∫_c^y 2 b(t) / σ(t)² dt` for the 1D natural scale function. -/
noncomputable def scaleG (b σ_c : ℝ → ℝ) (c y : ℝ) : ℝ :=
  ∫ t in c..y, 2 * b t / (σ_c t) ^ 2

/-- Derivative of the 1D natural scale function: `s'(y) = exp(-G(y))`. -/
noncomputable def scaleDeriv (b σ_c : ℝ → ℝ) (c y : ℝ) : ℝ :=
  Real.exp (-scaleG b σ_c c y)

/-- 1D natural scale function on an interval where `σ ≠ 0`: `s(x) = ∫_c^x exp(-G(y)) dy`. -/
noncomputable def scaleFn (b σ_c : ℝ → ℝ) (c x : ℝ) : ℝ :=
  ∫ y in c..x, scaleDeriv b σ_c c y

lemma scaleDeriv_pos (b σ_c : ℝ → ℝ) (c y : ℝ) : 0 < scaleDeriv b σ_c c y :=
  Real.exp_pos _

private lemma uIcc_sub_Ioo {p q a b : ℝ} (ha : a ∈ Set.Ioo p q) (hb : b ∈ Set.Ioo p q) :
    Set.uIcc a b ⊆ Set.Ioo p q := fun _ hz =>
  ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hz.1, lt_of_le_of_lt hz.2 (max_lt ha.2 hb.2)⟩

lemma scaleG_hasDerivAt {b σ_c : ℝ → ℝ} {p q c y : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) (hy : y ∈ Set.Ioo p q) :
    HasDerivAt (scaleG b σ_c c) (2 * b y / (σ_c y) ^ 2) y := by
  have hg_cont : ContinuousOn (fun t => 2 * b t / (σ_c t) ^ 2) (Set.Ioo p q) :=
    (continuous_const.mul hb).continuousOn.div (hσ.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (hσ_ne z hz))
  have hint : IntervalIntegrable (fun t => 2 * b t / (σ_c t) ^ 2) volume c y :=
    (hg_cont.mono (uIcc_sub_Ioo hc hy)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t => 2 * b t / (σ_c t) ^ 2) (𝓝 y) volume :=
    hg_cont.stronglyMeasurableAtFilter isOpen_Ioo y hy
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hy))

lemma scaleDeriv_hasDerivAt {b σ_c : ℝ → ℝ} {p q c y : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) (hy : y ∈ Set.Ioo p q) :
    HasDerivAt (scaleDeriv b σ_c c) (-(2 * b y / (σ_c y) ^ 2) * scaleDeriv b σ_c c y) y := by
  have h := (scaleG_hasDerivAt hb hσ hσ_ne hc hy).neg.exp
  have : scaleDeriv b σ_c c = fun z => Real.exp (-scaleG b σ_c c z) := rfl
  rw [this]
  exact h.congr_deriv (by
    change Real.exp (-scaleG b σ_c c y) * -(2 * b y / (σ_c y) ^ 2) =
      -(2 * b y / (σ_c y) ^ 2) * Real.exp (-scaleG b σ_c c y)
    ring)

lemma scaleDeriv_continuousOn {b σ_c : ℝ → ℝ} {p q c : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) :
    ContinuousOn (scaleDeriv b σ_c c) (Set.Ioo p q) := fun _y hy =>
  (scaleDeriv_hasDerivAt hb hσ hσ_ne hc hy).continuousAt.continuousWithinAt

lemma scaleFn_hasDerivAt {b σ_c : ℝ → ℝ} {p q c y : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) (hy : y ∈ Set.Ioo p q) :
    HasDerivAt (scaleFn b σ_c c) (scaleDeriv b σ_c c y) y := by
  have hcont := scaleDeriv_continuousOn hb hσ hσ_ne hc
  have hint : IntervalIntegrable (scaleDeriv b σ_c c) volume c y :=
    (hcont.mono (uIcc_sub_Ioo hc hy)).intervalIntegrable
  have hca := hcont.continuousAt (isOpen_Ioo.mem_nhds hy)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy) hca

lemma scaleFn_contDiffOn {b σ_c : ℝ → ℝ} {p q c : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) :
    ContDiffOn ℝ 2 (scaleFn b σ_c c) (Set.Ioo p q) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun y hy => (scaleFn_hasDerivAt hb hσ hσ_ne hc hy).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  have hd1 : ∀ y ∈ Set.Ioo p q, deriv (scaleFn b σ_c c) y = scaleDeriv b σ_c c y := fun y hy =>
    (scaleFn_hasDerivAt hb hσ hσ_ne hc hy).deriv
  have hsd_eq : Set.EqOn (deriv (scaleFn b σ_c c)) (scaleDeriv b σ_c c) (Set.Ioo p q) := hd1
  refine ⟨fun y hy => ((scaleDeriv_hasDerivAt hb hσ hσ_ne hc hy).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hsd_eq)).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hd2 : Set.EqOn (deriv (deriv (scaleFn b σ_c c)))
      (fun y => -(2 * b y / (σ_c y) ^ 2) * scaleDeriv b σ_c c y) (Set.Ioo p q) := by
    intro y hy
    have h1 := (scaleDeriv_hasDerivAt hb hσ hσ_ne hc hy).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hsd_eq)
    exact h1.deriv
  refine ContinuousOn.congr ?_ hd2
  exact (((continuous_const.mul hb).continuousOn.div (hσ.pow 2).continuousOn
    (fun z hz => pow_ne_zero 2 (hσ_ne z hz))).neg).mul (scaleDeriv_continuousOn hb hσ hσ_ne hc)

lemma scaleFn_strictMonoOn {b σ_c : ℝ → ℝ} {p q c : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) :
    StrictMonoOn (scaleFn b σ_c c) (Set.Ioo p q) :=
  strictMonoOn_of_deriv_pos (convex_Ioo p q)
    (fun y hy => (scaleFn_hasDerivAt hb hσ hσ_ne hc hy).continuousAt.continuousWithinAt)
    (fun y hy => by
      rw [interior_Ioo] at hy
      rw [(scaleFn_hasDerivAt hb hσ hσ_ne hc hy).deriv]
      exact scaleDeriv_pos b σ_c c y)

lemma scaleFn_generator_eq_zero {b σ_c : ℝ → ℝ} {p q c y : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hc : c ∈ Set.Ioo p q) (hy : y ∈ Set.Ioo p q) :
    generator b σ_c (scaleFn b σ_c c) y = 0 := by
  have hd1_eq : deriv (scaleFn b σ_c c) =ᶠ[𝓝 y] scaleDeriv b σ_c c := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (scaleFn_hasDerivAt hb hσ hσ_ne hc hz).deriv
  have hd1 := (scaleFn_hasDerivAt hb hσ hσ_ne hc hy).deriv
  have hd2 : deriv (deriv (scaleFn b σ_c c)) y =
      -(2 * b y / (σ_c y) ^ 2) * scaleDeriv b σ_c c y := by
    rw [hd1_eq.deriv_eq, (scaleDeriv_hasDerivAt hb hσ hσ_ne hc hy).deriv]
  have hne : σ_c y ≠ 0 := hσ_ne y hy
  unfold generator
  rw [hd1, hd2]
  field_simp [hne]
  ring

/-- `s`-concavity of a viscosity supersolution on an interval `(p, q)` where `σ ≠ 0`. -/
lemma scale_secant_le {b σ_c w : ℝ → ℝ} {p q c x₁ x₂ y : ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0)
    (hw : IsViscositySupersolution b σ_c w)
    (hc : c ∈ Set.Ioo p q) (hx₁ : x₁ ∈ Set.Ioo p q) (hx₂ : x₂ ∈ Set.Ioo p q)
    (h12 : x₁ < x₂) (hy : y ∈ Set.Icc x₁ x₂) :
    let s := scaleFn b σ_c c
    w x₁ + (w x₂ - w x₁) / (s x₂ - s x₁) * (s y - s x₁) ≤ w y := by
  intro s
  have hs_lt : s x₁ < s x₂ := scaleFn_strictMonoOn hb hσ hσ_ne hc hx₁ hx₂ h12
  have hs_cd : ContDiffOn ℝ 2 s (Set.Ioo p q) := scaleFn_contDiffOn hb hσ hσ_ne hc
  set m : ℝ := (w x₂ - w x₁) / (s x₂ - s x₁)
  let l : ℝ → ℝ := fun z => w x₁ + m * (s z - s x₁)
  have heps : ∀ ε : ℝ, 0 < ε → l y - ε * (s y - s x₁) * (s x₂ - s y) ≤ w y := by
    intro ε hε
    let h : ℝ → ℝ := fun z => w z - l z + ε * (s z - s x₁) * (s x₂ - s z)
    have hsub_oo : Set.Icc x₁ x₂ ⊆ Set.Ioo p q := fun z hz =>
      ⟨hx₁.1.trans_le hz.1, hz.2.trans_lt hx₂.2⟩
    have hs_cont : ContinuousOn s (Set.Icc x₁ x₂) := hs_cd.continuousOn.mono hsub_oo
    have hl_cont : ContinuousOn l (Set.Icc x₁ x₂) :=
      continuousOn_const.add (continuousOn_const.mul (hs_cont.sub continuousOn_const))
    have hq_cont : ContinuousOn (fun z => ε * (s z - s x₁) * (s x₂ - s z)) (Set.Icc x₁ x₂) :=
      (continuousOn_const.mul (hs_cont.sub continuousOn_const)).mul (continuousOn_const.sub hs_cont)
    have hh_lsc : LowerSemicontinuousOn h (Set.Icc x₁ x₂) := by
      have h1 : LowerSemicontinuousOn w (Set.Icc x₁ x₂) := hw.1.lowerSemicontinuousOn _
      have h2 : ContinuousOn (fun z => -l z + ε * (s z - s x₁) * (s x₂ - s z)) (Set.Icc x₁ x₂) :=
        hl_cont.neg.add hq_cont
      have hadd := h1.add h2.lowerSemicontinuousOn
      have hEq : (fun z => w z + (-l z + ε * (s z - s x₁) * (s x₂ - s z))) = h := by
        ext z; dsimp [h]; ring
      rwa [hEq] at hadd
    obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
      hh_lsc.exists_isMinOn (⟨x₁, le_rfl, h12.le⟩ : (Set.Icc x₁ x₂).Nonempty) isCompact_Icc
    have h_end1 : h x₁ = 0 := by simp [h, l]
    have h_end2 : h x₂ = 0 := by
      simp only [h, l, sub_self, mul_zero, add_zero]
      have : s x₂ - s x₁ ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
      dsimp [m]; field_simp [this]; ring
    have hh_nn : 0 ≤ h xstar := by
      by_contra hneg
      push Not at hneg
      have hlt1 : x₁ < xstar := lt_of_le_of_ne hxstar_mem.1 fun heq => by
        rw [← heq, h_end1] at hneg; linarith
      have hlt2 : xstar < x₂ := lt_of_le_of_ne hxstar_mem.2 fun heq => by
        rw [heq, h_end2] at hneg; linarith
      have hxstar_oo : xstar ∈ Set.Ioo p q := hsub_oo hxstar_mem
      let φ₀ : ℝ → ℝ := fun z => l z - ε * (s z - s x₁) * (s x₂ - s z) + h xstar
      set δ : ℝ := min (xstar - x₁) (x₂ - xstar) / 2
      have hδ_pos : 0 < δ := by
        dsimp [δ]; exact half_pos (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2))
      let φ : ℝ → ℝ := localizeC2 xstar xstar δ le_rfl hδ_pos φ₀
      have hsub_δ : Set.Icc (xstar - δ) (xstar + δ) ⊆ Set.Ioo x₁ x₂ := fun z hz => by
        dsimp only [δ] at hz
        exact ⟨by linarith [hz.1, min_le_left (xstar - x₁) (x₂ - xstar)],
               by linarith [hz.2, min_le_right (xstar - x₁) (x₂ - xstar)]⟩
      have hφ₀_cd : ContDiffOn ℝ 2 φ₀ (Set.Ioo p q) := by
        have hl_cd : ContDiffOn ℝ 2 l (Set.Ioo p q) :=
          contDiffOn_const.add (contDiffOn_const.mul (hs_cd.sub contDiffOn_const))
        have hq_cd : ContDiffOn ℝ 2 (fun z => ε * (s z - s x₁) * (s x₂ - s z)) (Set.Ioo p q) :=
          (contDiffOn_const.mul (hs_cd.sub contDiffOn_const)).mul (contDiffOn_const.sub hs_cd)
        exact (hl_cd.sub hq_cd).add contDiffOn_const
      have hφ_cd : ContDiff ℝ 2 φ :=
        localizeC2_contDiff le_rfl hδ_pos isOpen_Ioo (fun z hz => hsub_oo (Set.Ioo_subset_Icc_self (hsub_δ hz))) hφ₀_cd
      have hφ_val : φ xstar = w xstar := by
        change localizeC2 xstar xstar δ le_rfl hδ_pos φ₀ xstar = w xstar
        rw [localizeC2_eq_on le_rfl hδ_pos φ₀ ⟨le_rfl, le_rfl⟩]
        dsimp [φ₀, h]; ring
      have hφ_min : IsLocalMin (fun z => w z - φ z) xstar := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : xstar ∈ Set.Ioo (xstar - δ / 2) (xstar + δ / 2))] with z hz
        have hmem_z : z ∈ Set.Icc x₁ x₂ := Set.Ioo_subset_Icc_self (hsub_δ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        have heq_z : φ z = φ₀ z := by
          simp [φ, localizeC2, smoothCutoff_eq_one_on_nhds le_rfl hδ_pos hz]
        have heq_x : φ xstar = φ₀ xstar := localizeC2_eq_on le_rfl hδ_pos φ₀ ⟨le_rfl, le_rfl⟩
        rw [heq_z, heq_x]
        have hmin_z : h xstar ≤ h z := hxstar_min hmem_z
        dsimp [φ₀, h] at hmin_z ⊢; linarith
      have hgen_le := hw.2 xstar φ hφ_cd hφ_val hφ_min
      rw [localizeC2_generator_eq le_rfl hδ_pos b σ_c φ₀ ⟨le_rfl, le_rfl⟩] at hgen_le
      have hs_hd : ∀ z ∈ Set.Ioo p q, HasDerivAt s (scaleDeriv b σ_c c z) z := fun z hz =>
        scaleFn_hasDerivAt hb hσ hσ_ne hc hz
      have hd1_all : ∀ z ∈ Set.Ioo p q, HasDerivAt φ₀
          ((m - ε * (s x₁ + s x₂) + 2 * ε * s z) * scaleDeriv b σ_c c z) z := fun z hz => by
        have hφ₀_rw : φ₀ = fun u =>
            w x₁ + (m - ε * (s x₁ + s x₂)) * s u + ε * (s u) ^ 2 +
            (-m * s x₁ + ε * s x₁ * s x₂ + h xstar) := by
          ext u; dsimp [φ₀, l]; ring
        rw [hφ₀_rw]
        have hsz := hs_hd z hz
        have h1 := (((hasDerivAt_const z (w x₁)).add (hsz.const_mul (m - ε * (s x₁ + s x₂)))).add
          ((hsz.pow 2).const_mul ε)).add (hasDerivAt_const z (-m * s x₁ + ε * s x₁ * s x₂ + h xstar))
        exact h1.congr_deriv (by ring)
      have hd1_ev : deriv φ₀ =ᶠ[𝓝 xstar]
          fun z => (m - ε * (s x₁ + s x₂) + 2 * ε * s z) * scaleDeriv b σ_c c z := by
        filter_upwards [isOpen_Ioo.mem_nhds hxstar_oo] with z hz
        exact (hd1_all z hz).deriv
      have hd2 : HasDerivAt
          (fun z => (m - ε * (s x₁ + s x₂) + 2 * ε * s z) * scaleDeriv b σ_c c z)
          ((2 * ε * scaleDeriv b σ_c c xstar) * scaleDeriv b σ_c c xstar +
            (m - ε * (s x₁ + s x₂) + 2 * ε * s xstar) *
              (-(2 * b xstar / (σ_c xstar) ^ 2) * scaleDeriv b σ_c c xstar)) xstar := by
        have h1 : HasDerivAt (fun z => m - ε * (s x₁ + s x₂) + 2 * ε * s z)
            (2 * ε * scaleDeriv b σ_c c xstar) xstar :=
          ((hasDerivAt_const xstar (m - ε * (s x₁ + s x₂))).add
            ((hs_hd xstar hxstar_oo).const_mul (2 * ε))).congr_deriv (by ring)
        exact h1.mul (scaleDeriv_hasDerivAt hb hσ hσ_ne hc hxstar_oo)
      have hgen_eq : generator b σ_c φ₀ xstar =
          ε * (σ_c xstar) ^ 2 * (scaleDeriv b σ_c c xstar) ^ 2 := by
        unfold generator
        rw [(hd1_all xstar hxstar_oo).deriv, hd1_ev.deriv_eq, hd2.deriv]
        have hne : σ_c xstar ≠ 0 := hσ_ne xstar hxstar_oo
        field_simp [hne]; ring
      rw [hgen_eq] at hgen_le
      have hpos : 0 < ε * (σ_c xstar) ^ 2 * (scaleDeriv b σ_c c xstar) ^ 2 :=
        mul_pos (mul_pos hε (sq_pos_of_ne_zero (hσ_ne xstar hxstar_oo)))
          (sq_pos_of_pos (scaleDeriv_pos b σ_c c xstar))
      linarith
    have hmin_y : h xstar ≤ h y := hxstar_min hy
    have hnn_y : 0 ≤ h y := hh_nn.trans hmin_y
    dsimp [h] at hnn_y; linarith
  by_contra hlt
  push Not at hlt
  set d := l y - w y
  have hd_pos : 0 < d := sub_pos.mpr hlt
  set qv := (s y - s x₁) * (s x₂ - s y)
  have hqv_nn : 0 ≤ qv :=
    mul_nonneg (sub_nonneg.mpr (scaleFn_strictMonoOn hb hσ hσ_ne hc |>.monotoneOn hx₁ (⟨hx₁.1.trans_le hy.1, hy.2.trans_lt hx₂.2⟩) hy.1))
      (sub_nonneg.mpr (scaleFn_strictMonoOn hb hσ hσ_ne hc |>.monotoneOn (⟨hx₁.1.trans_le hy.1, hy.2.trans_lt hx₂.2⟩) hx₂ hy.2))
  have := heps (d / (2 * (qv + 1))) (by positivity)
  have hsm : d / (2 * (qv + 1)) * qv < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `σ_c p = 0`, `b p > 0`, and `σ_c ≠ 0` on `(p, q)`, then `s(x) → -∞` as `x ↓ p`. -/
lemma scaleFn_tendsto_atBot_of_Zp {b σ_c : ℝ → ℝ} {p q c : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hσp : σ_c p = 0) (hbp : 0 < b p)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0) (hc : c ∈ Set.Ioo p q) :
    Tendsto (scaleFn b σ_c c) (𝓝[>] p) atBot := by
  set δ : ℝ := min (c - p) (b p / (2 * (Kb : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hc.1) (by positivity)
  have hδ_le_cp : p + δ ≤ c := by linarith [min_le_left (c - p) (b p / (2 * (Kb : ℝ) + 1))]
  have hKσ_pos : 0 < (Kσ : ℝ) := by
    by_contra h0
    have h0' : (Kσ : ℝ) = 0 := le_antisymm (not_lt.mp h0) (NNReal.coe_nonneg Kσ)
    have hdist := hσ.dist_le_mul (p + δ / 2) p
    rw [h0', zero_mul, Real.dist_eq, hσp, sub_zero] at hdist
    exact hσ_ne (p + δ / 2) ⟨by linarith, by linarith [hc.2]⟩ (abs_nonpos_iff.mp hdist)
  have hby : ∀ y ∈ Set.Ioc p (p + δ), b p / 2 ≤ b y := fun y hy => by
    have hb_d := hb.dist_le_mul y p
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)] at hb_d
    have hδ2 : δ ≤ b p / (2 * (Kb : ℝ) + 1) := min_le_right _ _
    have hKb_d : (Kb : ℝ) * (y - p) ≤ b p / 2 := by
      have h1 : (Kb : ℝ) * (y - p) ≤ (Kb : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith [hy.2]) (NNReal.coe_nonneg Kb)
      have h2 : (Kb : ℝ) * δ ≤ (Kb : ℝ) * (b p / (2 * (Kb : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hδ2 (NNReal.coe_nonneg Kb)
      have h3 : (Kb : ℝ) * (b p / (2 * (Kb : ℝ) + 1)) ≤ b p / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (h1.trans h2).trans h3
    linarith [(abs_le.mp hb_d).1]
  have hσ_bd : ∀ y ∈ Set.Ioc p (p + δ), (σ_c y) ^ 2 ≤ (Kσ : ℝ) ^ 2 * (y - p) ^ 2 := fun y hy => by
    have h := hσ.dist_le_mul y p
    rw [Real.dist_eq, Real.dist_eq, hσp, sub_zero, abs_of_pos (sub_pos.mpr hy.1)] at h
    rw [← sq_abs (σ_c y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by ring)
  set c₁ : ℝ := b p / (Kσ : ℝ) ^ 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hg_low : ∀ y ∈ Set.Ioc p (p + δ), c₁ / (y - p) ^ 2 ≤ 2 * b y / (σ_c y) ^ 2 := fun y hy => by
    have hpos : 0 < (σ_c y) ^ 2 := sq_pos_of_ne_zero (hσ_ne y ⟨hy.1, hy.2.trans_lt (hδ_le_cp.trans_lt hc.2)⟩)
    rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hy.1)) hpos]
    have h1 := hσ_bd y hy
    have h2 := hby y hy
    have : c₁ * (Kσ : ℝ) ^ 2 = b p := by dsimp [c₁]; field_simp [hKσ_pos.ne']
    nlinarith [sq_nonneg (y - p)]
  set pδ : ℝ := p + δ
  have hpδ_oo : pδ ∈ Set.Ioo p q := ⟨by linarith, hδ_le_cp.trans_lt hc.2⟩
  set C₀ : ℝ := Real.exp (-scaleG b σ_c c pδ - c₁ / δ) * c₁
  have hC₀_pos : 0 < C₀ := by positivity
  have hsd_low : ∀ y ∈ Set.Ioc p pδ, C₀ / (y - p) ≤ scaleDeriv b σ_c c y := fun y hy => by
    have hg_cont : ContinuousOn (fun t => 2 * b t / (σ_c t) ^ 2) (Set.Ioo p q) :=
      (continuous_const.mul hb.continuous).continuousOn.div (hσ.continuous.pow 2).continuousOn
        (fun z hz => pow_ne_zero 2 (hσ_ne z hz))
    have hG_add : scaleG b σ_c c pδ = scaleG b σ_c c y + ∫ t in y..pδ, 2 * b t / (σ_c t) ^ 2 := by
      unfold scaleG
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (uIcc_sub_Ioo hc ⟨hy.1, hy.2.trans_lt hpδ_oo.2⟩)).intervalIntegrable)
        ((hg_cont.mono (uIcc_sub_Ioo ⟨hy.1, hy.2.trans_lt hpδ_oo.2⟩ hpδ_oo)).intervalIntegrable)).symm
    have hinv_int : ∫ t in y..pδ, c₁ / (t - p) ^ 2 = c₁ / (y - p) - c₁ / δ := by
      have hF : ∀ t ∈ Set.uIcc y pδ, HasDerivAt (fun u => -c₁ / (u - p)) (c₁ / (t - p) ^ 2) t := fun t ht => by
        have ht_pos : 0 < t - p := by
          rw [Set.uIcc_of_le hy.2] at ht; linarith [ht.1, hy.1]
        have hlin : HasDerivAt (fun u => u - p) 1 t := by
          have := (hasDerivAt_id t).sub (hasDerivAt_const t p)
          rwa [sub_zero] at this
        refine ((hasDerivAt_const t (-c₁)).div hlin ht_pos.ne').congr_deriv ?_
        field_simp [ht_pos.ne']; ring
      have hci : IntervalIntegrable (fun t => c₁ / (t - p) ^ 2) volume y pδ := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [Set.uIcc_of_le hy.2] at ht
        have ht_pos : 0 < t - p := by linarith [ht.1, hy.1]
        exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
          (sq_pos_of_pos ht_pos).ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
      dsimp [pδ]; ring
    have hint_low : c₁ / (y - p) - c₁ / δ ≤ ∫ t in y..pδ, 2 * b t / (σ_c t) ^ 2 := by
      rw [← hinv_int]
      refine intervalIntegral.integral_mono_on hy.2 ?_
        ((hg_cont.mono (uIcc_sub_Ioo ⟨hy.1, hy.2.trans_lt hpδ_oo.2⟩ hpδ_oo)).intervalIntegrable)
        fun t ht => hg_low t ⟨hy.1.trans_le ht.1, ht.2⟩
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hy.2] at ht
      have ht_pos : 0 < t - p := by linarith [ht.1, hy.1]
      exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
        (sq_pos_of_pos ht_pos).ne').continuousWithinAt
    have hexp_ge : c₁ / (y - p) ≤ Real.exp (c₁ / (y - p)) := by
      linarith [Real.add_one_le_exp (c₁ / (y - p))]
    unfold scaleDeriv
    calc C₀ / (y - p)
        = Real.exp (-scaleG b σ_c c pδ - c₁ / δ) * (c₁ / (y - p)) := by dsimp [C₀]; ring
      _ ≤ Real.exp (-scaleG b σ_c c pδ - c₁ / δ) * Real.exp (c₁ / (y - p)) :=
          mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
      _ = Real.exp (-scaleG b σ_c c pδ + (c₁ / (y - p) - c₁ / δ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-scaleG b σ_c c y) := Real.exp_le_exp.mpr (by linarith)
  rw [tendsto_atBot]
  intro M
  set target : ℝ := Real.exp ((scaleFn b σ_c c pδ - M) / C₀)
  have hev : Set.Ioo p (min pδ (p + δ / target)) ∈ 𝓝[>] p :=
    Ioo_mem_nhdsGT (lt_min hpδ_oo.1 (by linarith [show 0 < δ / target by positivity]))
  filter_upwards [hev] with x hx
  have hx_lt : x < pδ := hx.2.trans_le (min_le_left _ _)
  have hsd_cont := scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc
  have hs_add : scaleFn b σ_c c pδ = scaleFn b σ_c c x + ∫ y in x..pδ, scaleDeriv b σ_c c y := by
    unfold scaleFn
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hsd_cont.mono (uIcc_sub_Ioo hc ⟨hx.1, hx_lt.trans hpδ_oo.2⟩)).intervalIntegrable)
      ((hsd_cont.mono (uIcc_sub_Ioo ⟨hx.1, hx_lt.trans hpδ_oo.2⟩ hpδ_oo)).intervalIntegrable)).symm
  have hlog_int : ∫ y in x..pδ, C₀ / (y - p) = C₀ * Real.log (δ / (x - p)) := by
    have hF : ∀ y ∈ Set.uIcc x pδ, HasDerivAt (fun u => C₀ * Real.log (u - p)) (C₀ / (y - p)) y := fun y hy => by
      have hy_pos : 0 < y - p := by rw [Set.uIcc_of_le hx_lt.le] at hy; linarith [hy.1, hx.1]
      have hlin : HasDerivAt (fun u => u - p) 1 y := by
        have := (hasDerivAt_id y).sub (hasDerivAt_const y p); rwa [sub_zero] at this
      exact ((hlin.log hy_pos.ne').const_mul C₀).congr_deriv (by ring)
    have hci : IntervalIntegrable (fun y => C₀ / (y - p)) volume x pδ := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      rw [Set.uIcc_of_le hx_lt.le] at hy
      have hy_pos : 0 < y - p := by linarith [hy.1, hx.1]
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hy_pos.ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
    rw [← mul_sub, ← Real.log_div (by dsimp [pδ]; linarith) (by linarith [hx.1])]
    dsimp [pδ]; ring
  have hint_ge : C₀ * Real.log (δ / (x - p)) ≤ ∫ y in x..pδ, scaleDeriv b σ_c c y := by
    rw [← hlog_int]
    refine intervalIntegral.integral_mono_on hx_lt.le ?_
      ((hsd_cont.mono (uIcc_sub_Ioo ⟨hx.1, hx_lt.trans hpδ_oo.2⟩ hpδ_oo)).intervalIntegrable)
      fun y hy => hsd_low y ⟨hx.1.trans_le hy.1, hy.2⟩
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [Set.uIcc_of_le hx_lt.le] at hy
    have hy_pos : 0 < y - p := by linarith [hy.1, hx.1]
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hy_pos.ne').continuousWithinAt
  have hxp_lt : x - p < δ / target := by linarith [hx.2.trans_le (min_le_right _ _)]
  have hdiv_gt : target < δ / (x - p) := by
    rw [lt_div_iff₀ (sub_pos.mpr hx.1)]
    rwa [lt_div_iff₀ (Real.exp_pos _), mul_comm] at hxp_lt
  have hlog_gt : (scaleFn b σ_c c pδ - M) / C₀ < Real.log (δ / (x - p)) := by
    rw [← Real.log_exp ((scaleFn b σ_c c pδ - M) / C₀)]
    exact Real.log_lt_log (Real.exp_pos _) hdiv_gt
  have : scaleFn b σ_c c pδ - M < C₀ * Real.log (δ / (x - p)) := by
    rwa [div_lt_iff₀ hC₀_pos, mul_comm] at hlog_gt
  linarith

/-- If `σ_c p = 0`, `b p > 0`, `σ_c ≠ 0` on `(p, q)`, and `w ≥ 0` on `(p, q)`,
then `w` is `AntitoneOn (Set.Ioo p q)`. -/
lemma antitoneOn_of_Zp_left {b σ_c w : ℝ → ℝ} {p q : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hw : IsViscositySupersolution b σ_c w)
    (hw_nn : ∀ y ∈ Set.Ioo p q, 0 ≤ w y)
    (hσp : σ_c p = 0) (hbp : 0 < b p)
    (hσ_ne : ∀ z ∈ Set.Ioo p q, σ_c z ≠ 0) :
    AntitoneOn w (Set.Ioo p q) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  rcases eq_or_lt_of_le hy12 with rfl | hlt
  · exact le_rfl
  set c : ℝ := (p + q) / 2
  have hc : c ∈ Set.Ioo p q := ⟨by dsimp [c]; linarith [hy₁.1, hy₁.2], by dsimp [c]; linarith [hy₁.1, hy₁.2]⟩
  set s := scaleFn b σ_c c
  have hs_mono : StrictMonoOn s (Set.Ioo p q) := scaleFn_strictMonoOn hb.continuous hσ.continuous hσ_ne hc
  have htend : Tendsto s (𝓝[>] p) atBot := scaleFn_tendsto_atBot_of_Zp hb hσ hσp hbp hσ_ne hc
  have h1 : ∀ x₁ ∈ Set.Ioo p y₁, w y₂ * ((s y₁ - s x₁) / (s y₂ - s x₁)) ≤ w y₁ := by
    intro x₁ hx₁
    have hx₁_oo : x₁ ∈ Set.Ioo p q := ⟨hx₁.1, hx₁.2.trans hy₁.2⟩
    have hsec : w x₁ + (w y₂ - w x₁) / (s y₂ - s x₁) * (s y₁ - s x₁) ≤ w y₁ :=
      scale_secant_le hb.continuous hσ.continuous hσ_ne hw hc hx₁_oo hy₂ (hx₁.2.trans hlt)
        ⟨hx₁.2.le, hlt.le⟩
    have hs1 : s x₁ < s y₁ := hs_mono hx₁_oo hy₁ hx₁.2
    have hs2 : s y₁ < s y₂ := hs_mono hy₁ hy₂ hlt
    have hpos : 0 < s y₂ - s x₁ := by linarith
    have hcoeff_nn : 0 ≤ 1 - (s y₁ - s x₁) / (s y₂ - s x₁) := by
      rw [sub_nonneg, div_le_one hpos]; linarith
    have hwx_nn : 0 ≤ w x₁ := hw_nn x₁ hx₁_oo
    have hrw : w x₁ + (w y₂ - w x₁) / (s y₂ - s x₁) * (s y₁ - s x₁) =
        w y₂ * ((s y₁ - s x₁) / (s y₂ - s x₁)) + w x₁ * (1 - (s y₁ - s x₁) / (s y₂ - s x₁)) := by
      ring
    rw [hrw] at hsec
    linarith [mul_nonneg hwx_nn hcoeff_nn]
  have hratio : Tendsto (fun x₁ => (s y₁ - s x₁) / (s y₂ - s x₁)) (𝓝[>] p) (𝓝 1) := by
    have hsub : Tendsto (fun x₁ => (s y₂ - s y₁) / (s y₂ - s x₁)) (𝓝[>] p) (𝓝 0) := by
      have hbot : Tendsto (fun x₁ => s y₂ - s x₁) (𝓝[>] p) atTop := by
        have h1 : Tendsto (fun x₁ => s y₂ + (-s x₁)) (𝓝[>] p) atTop :=
          tendsto_atTop_add_const_left _ (s y₂) (tendsto_neg_atBot_atTop.comp htend)
        exact h1.congr fun x => (sub_eq_add_neg _ _).symm
      simpa using tendsto_const_nhds.div_atTop hbot
    have hlim : Tendsto (fun x₁ => 1 - (s y₂ - s y₁) / (s y₂ - s x₁)) (𝓝[>] p) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hsub
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [htend.eventually (eventually_lt_atBot (s y₂))] with x₁ hx₁
    have hne : s y₂ - s x₁ ≠ 0 := by linarith
    field_simp [hne]; ring
  have hlim := hratio.const_mul (w y₂)
  rw [mul_one] at hlim
  exact le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hy₁.1] with x₁ hx₁; exact h1 x₁ hx₁)

/-- Near a right endpoint `z` with `σ_c z = 0`, `b z > 0`, and `σ_c ≠ 0` on `(p', z)`,
`s(y) - s(t) = o(z - t)` as `t ↑ z` (where `s` is normalized at `c ∈ (p', z)`). -/
lemma scaleFn_sub_littleO_of_Zp {b σ_c : ℝ → ℝ} {p' z c : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hσz : σ_c z = 0) (hbz : 0 < b z)
    (hσ_ne : ∀ w ∈ Set.Ioo p' z, σ_c w ≠ 0) (hc : c ∈ Set.Ioo p' z) :
    Tendsto (fun t => (scaleFn b σ_c c z - scaleFn b σ_c c t) / (z - t)) (𝓝[<] z) (𝓝 0) ∧
    (∀ t ∈ Set.Ioo c z, scaleFn b σ_c c t < scaleFn b σ_c c z) ∧
    ContinuousOn (scaleFn b σ_c c) (Set.Icc c z) := by
  set δ : ℝ := min (z - c) (b z / (2 * (Kb : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hc.2) (by positivity)
  have hzδ_ge : c ≤ z - δ := by linarith [min_le_left (z - c) (b z / (2 * (Kb : ℝ) + 1))]
  have hKσ_pos : 0 < (Kσ : ℝ) := by
    by_contra h0
    have h0' : (Kσ : ℝ) = 0 := le_antisymm (not_lt.mp h0) (NNReal.coe_nonneg Kσ)
    have hd := hσ.dist_le_mul (z - δ / 2) z
    rw [h0', zero_mul, Real.dist_eq, hσz, sub_zero] at hd
    exact hσ_ne (z - δ / 2) ⟨by linarith [hc.1], by linarith⟩ (abs_nonpos_iff.mp hd)
  have hby : ∀ y ∈ Set.Ico (z - δ) z, b z / 2 ≤ b y := fun y hy => by
    have hb_d := hb.dist_le_mul y z
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)] at hb_d
    have hδ2 : δ ≤ b z / (2 * (Kb : ℝ) + 1) := min_le_right _ _
    have hKb_d : (Kb : ℝ) * (z - y) ≤ b z / 2 := by
      have h1 : (Kb : ℝ) * (z - y) ≤ (Kb : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith [hy.1]) (NNReal.coe_nonneg Kb)
      have h2 : (Kb : ℝ) * δ ≤ (Kb : ℝ) * (b z / (2 * (Kb : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hδ2 (NNReal.coe_nonneg Kb)
      have h3 : (Kb : ℝ) * (b z / (2 * (Kb : ℝ) + 1)) ≤ b z / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (h1.trans h2).trans h3
    linarith [(abs_le.mp hb_d).1]
  have hσ_bd : ∀ y ∈ Set.Ico (z - δ) z, (σ_c y) ^ 2 ≤ (Kσ : ℝ) ^ 2 * (z - y) ^ 2 := fun y hy => by
    have h := hσ.dist_le_mul y z
    rw [Real.dist_eq, Real.dist_eq, hσz, sub_zero, abs_of_neg (sub_neg.mpr hy.2)] at h
    rw [← sq_abs (σ_c y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by ring)
  set c₁ : ℝ := b z / (Kσ : ℝ) ^ 2
  have hc₁_pos : 0 < c₁ := by positivity
  set zδ : ℝ := z - δ
  have hzδ_oo : zδ ∈ Set.Ioo p' z := ⟨hc.1.trans_le hzδ_ge, by linarith⟩
  set C₀ : ℝ := Real.exp (-scaleG b σ_c c zδ + c₁ / δ)
  have hC₀_pos : 0 < C₀ := by positivity
  have hg_cont : ContinuousOn (fun t => 2 * b t / (σ_c t) ^ 2) (Set.Ioo p' z) :=
    (continuous_const.mul hb.continuous).continuousOn.div (hσ.continuous.pow 2).continuousOn
      (fun w hw => pow_ne_zero 2 (hσ_ne w hw))
  have hsd_up : ∀ y ∈ Set.Ico zδ z, scaleDeriv b σ_c c y ≤ C₀ * Real.exp (-c₁ / (z - y)) := fun y hy => by
    have hG_add : scaleG b σ_c c y = scaleG b σ_c c zδ + ∫ t in zδ..y, 2 * b t / (σ_c t) ^ 2 := by
      unfold scaleG
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (uIcc_sub_Ioo hc hzδ_oo)).intervalIntegrable)
        ((hg_cont.mono (uIcc_sub_Ioo hzδ_oo ⟨hzδ_oo.1.trans_le hy.1, hy.2⟩)).intervalIntegrable)).symm
    have hinv_int : ∫ t in zδ..y, c₁ / (z - t) ^ 2 = c₁ / (z - y) - c₁ / δ := by
      have hF : ∀ t ∈ Set.uIcc zδ y, HasDerivAt (fun u => c₁ / (z - u)) (c₁ / (z - t) ^ 2) t := fun t ht => by
        rw [Set.uIcc_of_le hy.1] at ht
        have ht_pos : 0 < z - t := by linarith [ht.2, hy.2]
        have hlin : HasDerivAt (fun u => z - u) (-1) t := by
          have := (hasDerivAt_const t z).sub (hasDerivAt_id t); rwa [zero_sub] at this
        refine ((hasDerivAt_const t c₁).div hlin ht_pos.ne').congr_deriv ?_
        field_simp [ht_pos.ne']; ring
      have hci : IntervalIntegrable (fun t => c₁ / (z - t) ^ 2) volume zδ y := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [Set.uIcc_of_le hy.1] at ht
        have ht_pos : 0 < z - t := by linarith [ht.2, hy.2]
        exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
          (sq_pos_of_pos ht_pos).ne').continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
      dsimp [zδ]; ring
    have hint_ge : c₁ / (z - y) - c₁ / δ ≤ ∫ t in zδ..y, 2 * b t / (σ_c t) ^ 2 := by
      rw [← hinv_int]
      refine intervalIntegral.integral_mono_on hy.1 ?_
        ((hg_cont.mono (uIcc_sub_Ioo hzδ_oo ⟨hzδ_oo.1.trans_le hy.1, hy.2⟩)).intervalIntegrable)
        fun t ht => by
          have ht_ico : t ∈ Set.Ico zδ z := ⟨ht.1, ht.2.trans_lt hy.2⟩
          have hpos : 0 < (σ_c t) ^ 2 := sq_pos_of_ne_zero (hσ_ne t ⟨hzδ_oo.1.trans_le ht_ico.1, ht_ico.2⟩)
          rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht_ico.2)) hpos]
          have h1 := hσ_bd t ht_ico
          have h2 := hby t ht_ico
          have : c₁ * (Kσ : ℝ) ^ 2 = b z := by dsimp [c₁]; field_simp [hKσ_pos.ne']
          nlinarith [sq_nonneg (z - t)]
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hy.1] at ht
      have ht_pos : 0 < z - t := by linarith [ht.2, hy.2]
      exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (sq_pos_of_pos ht_pos).ne').continuousWithinAt
    unfold scaleDeriv
    rw [hG_add, show C₀ * Real.exp (-c₁ / (z - y)) = Real.exp (-scaleG b σ_c c zδ + c₁ / δ + -c₁ / (z - y)) from by
      dsimp [C₀]; rw [← Real.exp_add]]
    exact Real.exp_le_exp.mpr (by ring_nf at hint_ge ⊢; linarith)
  have hsd_tend : Tendsto (scaleDeriv b σ_c c) (𝓝[<] z) (𝓝 0) := by
    have hupper : Tendsto (fun y => C₀ * Real.exp (-c₁ / (z - y))) (𝓝[<] z) (𝓝 0) := by
      have h1 : Tendsto (fun y => z - y) (𝓝[<] z) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hsub : Tendsto (fun y : ℝ => z - y) (𝓝 z) (𝓝 (z - z)) :=
            (tendsto_const_nhds (x := z)).sub tendsto_id
          rw [sub_self] at hsub
          exact hsub.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.mpr (show y < z from hy)
      have h2 : Tendsto (fun y => -c₁ / (z - y)) (𝓝[<] z) atBot := by
        have hinv := Tendsto.inv_tendsto_nhdsGT_zero h1
        have hmul := hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁_pos)
        exact hmul.congr fun y => (div_eq_mul_inv (-c₁) (z - y)).symm
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C₀
    exact squeeze_zero' (Eventually.of_forall fun y => (scaleDeriv_pos b σ_c c y).le)
      (by filter_upwards [Ioo_mem_nhdsLT hzδ_oo.2] with y hy; exact hsd_up y ⟨hy.1.le, hy.2⟩) hupper
  let f : ℝ → ℝ := fun y => if y = z then 0 else scaleDeriv b σ_c c y
  have hf_cont : ContinuousOn f (Set.Icc c z) := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with heq | hlt
    · rw [heq, ContinuousWithinAt, show f z = 0 by simp [f], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hsd_tend.eventually (Iio_mem_nhds hε)))
      refine ⟨r, hr, fun w hw hdw => ?_⟩
      by_cases hwz : w = z
      · simp [f, hwz, hε]
      · have hwlt : w < z := lt_of_le_of_ne hw.2 hwz
        have h1 := hrp hdw hwlt
        simp only [f, if_neg hwz, Real.dist_eq, sub_zero, abs_of_pos (scaleDeriv_pos b σ_c c w)]
        exact h1
    · have hy_oo : y ∈ Set.Ioo p' z := ⟨hc.1.trans_le hy.1, hlt⟩
      have heq : f =ᶠ[𝓝 y] scaleDeriv b σ_c c := by
        filter_upwards [isOpen_Ioo.mem_nhds hy_oo] with w hw
        simp [f, hw.2.ne]
      have hca := ((scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc).continuousAt
        (isOpen_Ioo.mem_nhds hy_oo)).congr heq.symm
      exact hca.continuousWithinAt
  have hf_int : ∀ a ∈ Set.Icc c z, IntervalIntegrable (scaleDeriv b σ_c c) volume a z := fun a ha => by
    have h1 : IntervalIntegrable f volume a z :=
      (hf_cont.mono (by rw [Set.uIcc_of_le ha.2]; exact fun y hy => ⟨ha.1.trans hy.1, hy.2⟩)).intervalIntegrable
    refine h1.congr_ae ?_
    have hne : ∀ᵐ y ∂volume, y ≠ z := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with y hy
    simp [f, hy]
  have hs_eq_f : ∀ t ∈ Set.Icc c z, scaleFn b σ_c c t = ∫ y in c..t, f y := fun t ht => by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ y ∂volume, y ≠ z := by simp [ae_iff]
    filter_upwards [hne] with y hy _
    simp [f, hy]
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hsd_tend.eventually (Iio_mem_nhds (half_pos hε))))
    refine ⟨min r (z - c), lt_min hr (sub_pos.mpr hc.2), fun t ht hdt => ?_⟩
    have htc : c < t := by
      have : z - t < z - c := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht)] at hdt
        exact (neg_sub t z ▸ hdt).trans_le (min_le_right _ _)
      linarith
    have hadd : scaleFn b σ_c c z - scaleFn b σ_c c t = ∫ y in t..z, scaleDeriv b σ_c c y := by
      unfold scaleFn
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc |>.mono
          (uIcc_sub_Ioo hc ⟨hc.1.trans htc, ht⟩)).intervalIntegrable)
        (hf_int t ⟨htc.le, ht.le⟩)
      linarith
    have hbd : ∫ y in t..z, scaleDeriv b σ_c c y ≤ (ε / 2) * (z - t) := by
      calc ∫ y in t..z, scaleDeriv b σ_c c y
          ≤ ∫ _ in t..z, (ε / 2) := by
            refine intervalIntegral.integral_mono_ae_restrict ht.le (hf_int t ⟨htc.le, ht.le⟩)
              intervalIntegrable_const ?_
            have hne : ∀ᵐ y ∂volume, y ≠ z := by simp [ae_iff]
            filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc t z)),
              ae_restrict_of_ae hne] with y hy hyne
            have hylt : y < z := lt_of_le_of_ne hy.2 hyne
            have hdy : dist y z < r := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hylt)]
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht)] at hdt
              linarith [hy.1, min_le_left r (z - c)]
            exact (hrp hdy hylt).le
        _ = (ε / 2) * (z - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hnn : 0 ≤ ∫ y in t..z, scaleDeriv b σ_c c y :=
      intervalIntegral.integral_nonneg ht.le (fun y _ => (scaleDeriv_pos b σ_c c y).le)
    rw [Real.dist_eq, sub_zero, hadd, abs_of_nonneg (div_nonneg hnn (sub_pos.mpr ht).le)]
    have hle : (∫ y in t..z, scaleDeriv b σ_c c y) / (z - t) ≤ ε / 2 := by
      rw [div_le_iff₀ (sub_pos.mpr ht)]; exact hbd
    linarith
  · -- s t < s z for t ∈ (c, z)
    intro t ht
    have hadd : scaleFn b σ_c c z - scaleFn b σ_c c t = ∫ y in t..z, scaleDeriv b σ_c c y := by
      unfold scaleFn
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc |>.mono
          (uIcc_sub_Ioo hc ⟨hc.1.trans ht.1, ht.2⟩)).intervalIntegrable)
        (hf_int t ⟨ht.1.le, ht.2.le⟩)
      linarith
    set mid := (t + z) / 2
    have hmid_lt : t < mid := by dsimp [mid]; linarith [ht.2]
    have hmid_oo : mid ∈ Set.Ioo p' z := ⟨hc.1.trans (ht.1.trans hmid_lt), by dsimp [mid]; linarith [ht.2]⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc |>.mono
        (uIcc_sub_Ioo ⟨hc.1.trans ht.1, ht.2⟩ hmid_oo)).intervalIntegrable)
      (hf_int mid ⟨(ht.1.trans hmid_lt).le, hmid_oo.2.le⟩)
    have hpos1 : 0 < ∫ y in t..mid, scaleDeriv b σ_c c y :=
      intervalIntegral.integral_pos hmid_lt
        (scaleDeriv_continuousOn hb.continuous hσ.continuous hσ_ne hc |>.mono
          (fun y hy => ⟨hc.1.trans (ht.1.trans_le hy.1), hy.2.trans_lt hmid_oo.2⟩))
        (fun y _ => (scaleDeriv_pos b σ_c c y).le)
        ⟨t, ⟨le_rfl, hmid_lt.le⟩, scaleDeriv_pos b σ_c c t⟩
    have hnn2 : 0 ≤ ∫ y in mid..z, scaleDeriv b σ_c c y :=
      intervalIntegral.integral_nonneg hmid_oo.2.le (fun y _ => (scaleDeriv_pos b σ_c c y).le)
    linarith
  · -- ContinuousOn s [c, z]
    have hf_io : IntegrableOn f (Set.uIcc c z) volume := by
      rw [Set.uIcc_of_le hc.2.le]; exact hf_cont.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hf_io
    rw [Set.uIcc_of_le hc.2.le] at hprim
    exact hprim.congr fun t ht => hs_eq_f t ht

/-! ## Section 4b: Gap supermartingale, right liminf, and monotonicity on `[z, r]` -/

/-- Scale supermartingale inequality on an open gap `(p, q)` where `σ_c ≠ 0`. -/
lemma scale_supermartingale_gap {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c w : ℝ → ℝ} {x₀ p q k : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hb : Continuous b) (hσ : Continuous σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hw : IsViscositySupersolution b σ_c w)
    (hpq : p < q) (hσ_ne : ∀ y ∈ Set.Ioo p q, σ_c y ≠ 0)
    (hw_bd : ∀ y ∈ Set.Icc p q, 0 ≤ w y ∧ w y ≤ k)
    {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set Ω} (hB_m : MeasurableSet[F s] B)
    (hB_in : ∀ ω ∈ B, (X 0 ω = x₀ ∧ Continuous (fun u => X u ω)) → X s ω ∈ Set.Ioo p q) :
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun u => X u ω))}
    let ρ := hitClosedAfter N X (fun _ => (s : WithTop ℝ≥0)) {y | y ≤ p ∨ q ≤ y}
    ∫ ω in B, w (X (stopVal ρ t ω) ω) ∂μ ≤ ∫ ω in B, w (X s ω) ∂μ := by
  intro N ρ
  have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
  have hcont_N : ∀ ω, ω ∉ N → Continuous (fun u => X u ω) := fun ω hω => (not_not.mp hω).2
  have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun u => X u ω) := by filter_upwards [hX.2.1] with ω h; exact h.2
  have hk_nn : 0 ≤ k := (hw_bd p ⟨le_rfl, hpq.le⟩).1.trans (hw_bd p ⟨le_rfl, hpq.le⟩).2
  set c : ℝ := (p + q) / 2
  have hc : c ∈ Set.Ioo p q := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  let sc : ℝ → ℝ := scaleFn b σ_c c
  have hsc_mono : StrictMonoOn sc (Set.Ioo p q) := scaleFn_strictMonoOn hb hσ hσ_ne hc
  have hsc_cd : ContDiffOn ℝ 2 sc (Set.Ioo p q) := scaleFn_contDiffOn hb hσ hσ_ne hc
  -- Chord slope monotonicity from s-concavity
  have hslope_mono : ∀ x₁ x₂ x₃ : ℝ,
      x₁ ∈ Set.Ioo p q → x₂ ∈ Set.Ioo p q → x₃ ∈ Set.Ioo p q → x₁ < x₂ → x₂ < x₃ →
      (w x₃ - w x₁) / (sc x₃ - sc x₁) ≤ (w x₂ - w x₁) / (sc x₂ - sc x₁) ∧
      (w x₃ - w x₂) / (sc x₃ - sc x₂) ≤ (w x₃ - w x₁) / (sc x₃ - sc x₁) := by
    intro x₁ x₂ x₃ hx₁ hx₂ hx₃ h12 h23
    have hsec : w x₁ + (w x₃ - w x₁) / (sc x₃ - sc x₁) * (sc x₂ - sc x₁) ≤ w x₂ :=
      scale_secant_le hb hσ hσ_ne hw hc hx₁ hx₃ (h12.trans h23) ⟨h12.le, h23.le⟩
    have hs12 : 0 < sc x₂ - sc x₁ := sub_pos.mpr (hsc_mono hx₁ hx₂ h12)
    have hs23 : 0 < sc x₃ - sc x₂ := sub_pos.mpr (hsc_mono hx₂ hx₃ h23)
    have hs13 : 0 < sc x₃ - sc x₁ := by linarith
    constructor
    · rw [le_div_iff₀ hs12]; linarith
    · rw [div_le_iff₀ hs23]
      have h1 : (w x₃ - w x₁) / (sc x₃ - sc x₁) * (sc x₂ - sc x₁) ≤ w x₂ - w x₁ := by linarith
      have h2 : (w x₃ - w x₁) / (sc x₃ - sc x₁) * (sc x₃ - sc x₁) = w x₃ - w x₁ :=
        div_mul_cancel₀ _ hs13.ne'
      linarith
  -- Right supporting slope of w ∘ sc⁻¹
  let suppSlope : ℝ → ℝ := fun x => sSup ((fun r => (w r - w x) / (sc r - sc x)) '' Set.Ioo x q)
  have hsupp_bdd : ∀ x ∈ Set.Ioo p q, BddAbove ((fun r => (w r - w x) / (sc r - sc x)) '' Set.Ioo x q) := by
    intro x hx
    set x₁ : ℝ := (p + x) / 2
    have hx₁ : x₁ ∈ Set.Ioo p q := ⟨by dsimp [x₁]; linarith [hx.1], by dsimp [x₁]; linarith [hx.1, hx.2]⟩
    have h1x : x₁ < x := by dsimp [x₁]; linarith [hx.1]
    refine ⟨(w x - w x₁) / (sc x - sc x₁), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hr_oo : r ∈ Set.Ioo p q := ⟨hx.1.trans hr.1, hr.2⟩
    have ⟨h1, h2⟩ := hslope_mono x₁ x r hx₁ hx hr_oo h1x hr.1
    exact h2.trans h1
  have hsupp_ne : ∀ x ∈ Set.Ioo p q, ((fun r => (w r - w x) / (sc r - sc x)) '' Set.Ioo x q).Nonempty := by
    intro x hx; exact ⟨_, ⟨(x + q) / 2, ⟨by linarith [hx.2], by linarith [hx.2]⟩, rfl⟩⟩
  have hsupp_ineq : ∀ x ∈ Set.Ioo p q, ∀ y ∈ Set.Ioo p q,
      w y ≤ w x + suppSlope x * (sc y - sc x) := by
    intro x hx y hy
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hle : suppSlope x ≤ (w x - w y) / (sc x - sc y) := by
        apply csSup_le (hsupp_ne x hx)
        rintro _ ⟨r, hr, rfl⟩
        have ⟨h1, h2⟩ := hslope_mono y x r hy hx ⟨hx.1.trans hr.1, hr.2⟩ hlt hr.1
        exact h2.trans h1
      have hpos : 0 < sc x - sc y := sub_pos.mpr (hsc_mono hy hx hlt)
      have := (le_div_iff₀ hpos).mp hle
      linarith
    · simp
    · have hle : (w y - w x) / (sc y - sc x) ≤ suppSlope x :=
        le_csSup (hsupp_bdd x hx) ⟨y, ⟨hgt, hy.2⟩, rfl⟩
      have hpos : 0 < sc y - sc x := sub_pos.mpr (hsc_mono hx hy hgt)
      have := (div_le_iff₀ hpos).mp hle
      linarith
  have hsupp_anti : AntitoneOn suppSlope (Set.Ioo p q) := by
    intro x₁ hx₁ x₂ hx₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    have hupper : suppSlope x₂ ≤ (w x₂ - w x₁) / (sc x₂ - sc x₁) := by
      apply csSup_le (hsupp_ne x₂ hx₂)
      rintro _ ⟨r, hr, rfl⟩
      have ⟨h1, h2⟩ := hslope_mono x₁ x₂ r hx₁ hx₂ ⟨hx₂.1.trans hr.1, hr.2⟩ hlt hr.1
      exact h2.trans h1
    have hlow : (w x₂ - w x₁) / (sc x₂ - sc x₁) ≤ suppSlope x₁ :=
      le_csSup (hsupp_bdd x₁ hx₁) ⟨x₂, ⟨hlt, hx₂.2⟩, rfl⟩
    exact hupper.trans hlow
  -- Exhaust (p, q) by [p_n, q_n] = [p + d_n, q - d_n] where d_n = (q - p) / (2 * (n + 2))
  let d : ℕ → ℝ := fun n => (q - p) / (2 * (n + 2 : ℝ))
  let pn : ℕ → ℝ := fun n => p + d n
  let qn : ℕ → ℝ := fun n => q - d n
  let Bn : ℕ → Set Ω := fun n => B ∩ {ω | X s ω ∈ Set.Ioo (pn n) (qn n)}
  let ρn : ℕ → Ω → WithTop ℝ≥0 := fun n =>
    hitClosedAfter N X (fun _ => (s : WithTop ℝ≥0)) {y | y ≤ pn n ∨ qn n ≤ y}
  have hstep_n : ∀ n : ℕ,
      ∫ ω in Bn n, w (X (stopVal (ρn n) t ω) ω) ∂μ ≤ ∫ ω in Bn n, w (X s ω) ∂μ := by
    intro n
    have hd_pos : 0 < d n := by dsimp [d]; positivity
    have hpn_lt_qn : pn n < qn n := by
      dsimp [pn, qn, d]
      have : (q - p) / (2 * (n + 2 : ℝ)) < (q - p) / 2 :=
        div_lt_div_of_pos_left (sub_pos.mpr hpq) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hpn_oo : pn n ∈ Set.Ioo p q := ⟨by linarith, by dsimp [pn, qn]; linarith [show qn n < q by dsimp [qn]; linarith]⟩
    have hqn_oo : qn n ∈ Set.Ioo p q := ⟨by linarith [hpn_oo.1], by dsimp [qn]; linarith⟩
    have hδ_pos : 0 < d n / 2 := half_pos hd_pos
    let φn : ℝ → ℝ := localizeC2 (pn n) (qn n) (d n / 2) hpn_lt_qn.le hδ_pos sc
    have hφn_cd : ContDiff ℝ 2 φn :=
      localizeC2_contDiff hpn_lt_qn.le hδ_pos isOpen_Ioo
        (fun y hy => ⟨by dsimp [pn] at hy; linarith [hy.1], by dsimp [qn] at hy; linarith [hy.2]⟩) hsc_cd
    have hφn_supp : HasCompactSupport φn := localizeC2_hasCompactSupport (pn n) (qn n) (d n / 2) hpn_lt_qn.le hδ_pos sc
    have hρn_st : IsStoppingTime F (ρn n) :=
      hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F s)
        (isClosed_Iic.union isClosed_Ici) ⟨pn n, Or.inl le_rfl⟩
    let τn : Ω → WithTop ℝ≥0 := fun ω => max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (ρn n ω))
    have hτn_st : IsStoppingTime F τn :=
      IsStoppingTime.max (isStoppingTime_const F s) (IsStoppingTime.min (isStoppingTime_const F t) hρn_st)
    have hsτn : ∀ ω, (s : WithTop ℝ≥0) ≤ τn ω := fun _ => le_max_left _ _
    have hτn_T : ∀ ω, τn ω ≤ (t : WithTop ℝ≥0) := fun _ => max_le (WithTop.coe_le_coe.mpr hst) (min_le_left _ _)
    have hτn_eq_N : ∀ ω, ω ∉ N → (τn ω).untopD t = stopVal (ρn n) t ω := fun ω hωN => by
      have hle_ρ : (s : WithTop ℝ≥0) ≤ ρn n ω := le_hitClosedAfter hωN
      change (max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (ρn n ω))).untopD t =
        (min (t : WithTop ℝ≥0) (ρn n ω)).untopD t
      rw [max_eq_right (le_min (WithTop.coe_le_coe.mpr hst) hle_ρ)]
    have hBn_m : MeasurableSet[F s] (Bn n) :=
      hB_m.inter (isOpen_Ioo.measurableSet.preimage (hX.1 s))
    have hX_in_n : ∀ ω ∈ Bn n, ω ∉ N → ∀ u : ℝ≥0,
        s ≤ u → u ≤ stopVal (ρn n) t ω → X u ω ∈ Set.Icc (pn n) (qn n) := by
      intro ω hωB hωN u hsu hu_le
      obtain ⟨_, hcont⟩ := not_not.mp hωN
      have hstart : X s ω ∈ Set.Ioo (pn n) (qn n) := hωB.2
      have hu_ρ : (u : WithTop ℝ≥0) ≤ ρn n ω := by
        have hcoe : WithTop.some (stopVal (ρn n) t ω) = min (t : WithTop ℝ≥0) (ρn n ω) := by
          unfold stopVal
          have hle : min (t : WithTop ℝ≥0) (ρn n ω) ≤ (t : WithTop ℝ≥0) := min_le_left _ _
          cases h : min (t : WithTop ℝ≥0) (ρn n ω) with
          | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top t) hle).elim
          | coe v => rfl
        exact (WithTop.coe_le_coe.mpr hu_le).trans (hcoe.trans_le (min_le_right _ _))
      constructor
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) hsu hcont.continuousOn
          ⟨hlt.le, hstart.1.le⟩
        have hρr : ρn n ω ≤ (r : WithTop ℝ≥0) :=
          hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inl hrr.le)
        have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
        rw [hru] at hrr; linarith
      · by_contra hgt
        push Not at hgt
        obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) hsu hcont.continuousOn
          ⟨hstart.2.le, hgt.le⟩
        have hρr : ρn n ω ≤ (r : WithTop ℝ≥0) :=
          hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inr hrr.ge)
        have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
        rw [hru] at hrr; linarith
    -- Martingale difference Δ = φn(X τn) - φn(X s) satisfies E[1_{Bn} Δ | F_s] = 0
    let Δ : Ω → ℝ := fun ω => φn (X (stopVal (ρn n) t ω) ω) - φn (X s ω)
    have hΔ_int : Integrable ((Bn n).indicator Δ) μ := by
      obtain ⟨Mφ, hMφ⟩ := hφn_supp.exists_bound_of_continuous hφn_cd.continuous
      refine Integrable.mono' (integrable_const (2 * Mφ)) ?_ (ae_of_all _ fun ω => by
        by_cases hω : ω ∈ Bn n
        · rw [Set.indicator_of_mem hω]
          have := norm_sub_le (φn (X (stopVal (ρn n) t ω) ω)) (φn (X s ω))
          linarith [hMφ (X (stopVal (ρn n) t ω) ω), hMφ (X s ω)]
        · rw [Set.indicator_of_notMem hω, norm_zero]
          linarith [norm_nonneg (φn 0), hMφ 0])
      have h1 : (fun ω => X (stopVal (ρn n) t ω) ω) =ᵐ[μ] fun ω => X ((τn ω).untopD t) ω := by
        filter_upwards [hX.2.1] with ω hω; rw [hτn_eq_N ω (not_not.mpr hω)]
      have hsm_τ : AEStronglyMeasurable (fun ω => φn (X (stopVal (ρn n) t ω) ω)) μ :=
        hφn_cd.continuous.comp_aestronglyMeasurable
          ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρn_st t).mono (F.le t)).aestronglyMeasurable
      have hsm_s : AEStronglyMeasurable (fun ω => φn (X s ω)) μ :=
        hφn_cd.continuous.comp_aestronglyMeasurable
          (((hX.1 s).mono (F.le s) le_rfl).stronglyMeasurable.aestronglyMeasurable)
      exact (hsm_τ.sub hsm_s).indicator (F.le s _ hBn_m)
    have hset_eq0 : ∀ A : Set Ω, MeasurableSet[F s] A →
        ∫ ω in A, (Bn n).indicator Δ ω ∂μ = 0 := by
      intro A hA_m
      have hAB_m : MeasurableSet[F s] (A ∩ Bn n) := hA_m.inter hBn_m
      have hAB_st : ∀ u : ℝ≥0, MeasurableSet[F u] ((A ∩ Bn n) ∩ {ω | (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)}) := by
        intro u
        by_cases hsu : s ≤ u
        · have : (A ∩ Bn n) ∩ {ω | (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = A ∩ Bn n := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, and_iff_left_iff_imp]
            exact fun _ => hsu
          rw [this]; exact F.mono hsu _ hAB_m
        · have : (A ∩ Bn n) ∩ {ω | (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = ∅ := by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_empty_iff_false, iff_false]
            exact fun h => hsu h.2
          rw [this]; exact @MeasurableSet.empty _ (F u)
      have heq := generator_stopped_eq hcomplete hb hσ hX hφn_cd hφn_supp
        (isStoppingTime_const F s) hτn_st hsτn hτn_T hAB_st (by
          filter_upwards [hX.2.1] with ω hω hωAB u hu1 hu2
          have hωN : ω ∉ N := not_not.mpr hω
          have hu1' : (s : ℝ) ≤ u := by
            change ((WithTop.untopD t (WithTop.some s) : ℝ≥0) : ℝ) ≤ u at hu1
            rwa [WithTop.untopD_coe] at hu1
          have h1 : s ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le (by linarith [NNReal.coe_nonneg s])).mpr hu1'
          have h2 : u.toNNReal ≤ stopVal (ρn n) t ω :=
            Real.toNNReal_le_iff_le_coe.mpr (by rwa [hτn_eq_N ω hωN] at hu2)
          have hmem := hX_in_n ω hωAB.2 hωN u.toNNReal h1 h2
          rw [localizeC2_generator_eq hpn_lt_qn.le hδ_pos b σ_c sc hmem]
          exact scaleFn_generator_eq_zero hb hσ hσ_ne hc
            ⟨hpn_oo.1.trans_le hmem.1, hmem.2.trans_lt hqn_oo.2⟩)
      simp only [WithTop.untopD_coe] at heq
      have heq1 : ∫ ω in A ∩ Bn n, φn (X ((τn ω).untopD t) ω) ∂μ =
          ∫ ω in A ∩ Bn n, φn (X (stopVal (ρn n) t ω) ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hX.2.1] with ω hω
        rw [hτn_eq_N ω (not_not.mpr hω)]
      rw [heq1] at heq
      rw [setIntegral_indicator (F.le s _ hBn_m)]
      have hsub_int : ∫ ω in A ∩ Bn n, Δ ω ∂μ =
          ∫ ω in A ∩ Bn n, φn (X (stopVal (ρn n) t ω) ω) ∂μ - ∫ ω in A ∩ Bn n, φn (X s ω) ∂μ := by
        obtain ⟨Mφ, hMφ⟩ := hφn_supp.exists_bound_of_continuous hφn_cd.continuous
        exact integral_sub
          (Integrable.mono' (integrable_const Mφ)
            (hφn_cd.continuous.comp_aestronglyMeasurable
              ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρn_st t).mono (F.le t)).aestronglyMeasurable.restrict)
            (ae_of_all _ fun ω => hMφ _))
          (Integrable.mono' (integrable_const Mφ)
            (hφn_cd.continuous.comp_aestronglyMeasurable
              (((hX.1 s).mono (F.le s) le_rfl).stronglyMeasurable.aestronglyMeasurable).restrict)
            (ae_of_all _ fun ω => hMφ _))
      rw [hsub_int]
      have heq' : ∫ ω in A ∩ Bn n, φn (X (stopVal (ρn n) t ω) ω) ∂μ = ∫ ω in A ∩ Bn n, φn (X s ω) ∂μ := heq
      linarith
    have hce0 : (0 : Ω → ℝ) =ᵐ[μ] μ[(Bn n).indicator Δ | F s] :=
      ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hΔ_int
        (fun _ _ _ => integrableOn_zero)
        (fun A hA _ => by simp only [Pi.zero_apply, integral_zero, hset_eq0 A hA])
        aestronglyMeasurable_const
    -- Measurable bounded supporting slope on Bn n
    let sln : ℝ → ℝ := fun x => if x ∈ Set.Ioo (pn n) (qn n) then suppSlope x else 0
    have hsln_meas : Measurable sln := by
      apply measurable_of_Iic
      intro r
      have hS_meas : MeasurableSet {x ∈ Set.Ioo (pn n) (qn n) | suppSlope x ≤ r} := by
        set S := {x ∈ Set.Ioo (pn n) (qn n) | suppSlope x ≤ r}
        by_cases hne : S.Nonempty
        · set a := sInf S
          have hbdd : BddBelow S := ⟨pn n, fun x hx => hx.1.1.le⟩
          have ha_ge : pn n ≤ a := le_csInf hne fun x hx => hx.1.1.le
          have ha_lt : a < qn n := by
            obtain ⟨x, hx⟩ := hne; exact (csInf_le hbdd hx).trans_lt hx.1.2
          have hIoo_sub : Set.Ioo a (qn n) ⊆ S := fun y hy => by
            obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy.1
            exact ⟨⟨ha_ge.trans_lt hy.1, hy.2⟩,
              (hsupp_anti ⟨hpn_oo.1.trans_le hx.1.1.le, hx.1.2.trans hqn_oo.2⟩
                ⟨hpn_oo.1.trans_le (ha_ge.trans_lt hy.1).le, hy.2.trans hqn_oo.2⟩ hxy.le).trans hx.2⟩
          have hsub_Ico : S ⊆ Set.Ico a (qn n) := fun x hx => ⟨csInf_le hbdd hx, hx.1.2⟩
          by_cases ha_mem : a ∈ S
          · have : S = Set.Ico a (qn n) := Set.Subset.antisymm hsub_Ico fun y hy => by
              rcases eq_or_lt_of_le hy.1 with rfl | hlt
              · exact ha_mem
              · exact hIoo_sub ⟨hlt, hy.2⟩
            rw [this]; exact measurableSet_Ico
          · have : S = Set.Ioo a (qn n) := Set.Subset.antisymm
              (fun x hx => ⟨lt_of_le_of_ne (csInf_le hbdd hx) (fun heq => ha_mem (heq ▸ hx)), hx.1.2⟩)
              hIoo_sub
            rw [this]; exact measurableSet_Ioo
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
      have heq : sln ⁻¹' Set.Iic r = {x ∈ Set.Ioo (pn n) (qn n) | suppSlope x ≤ r} ∪
          if 0 ≤ r then (Set.Ioo (pn n) (qn n))ᶜ else ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq]
        by_cases hx : x ∈ Set.Ioo (pn n) (qn n)
        · by_cases hr : 0 ≤ r
          · simp only [sln, if_pos hx, if_pos hr, hx, true_and, Set.mem_compl_iff, not_true_eq_false, or_false]
          · simp only [sln, if_pos hx, if_neg hr, hx, true_and, Set.mem_empty_iff_false, or_false]
        · by_cases hr : 0 ≤ r
          · simp only [sln, if_neg hx, if_pos hr, hx, false_and, false_or]
            exact iff_of_true hr hx
          · simp only [sln, if_neg hx, if_neg hr, hx, false_and, Set.mem_empty_iff_false, or_false]
            exact iff_of_false hr id
      rw [heq]
      refine hS_meas.union ?_
      by_cases hr : 0 ≤ r <;> simp [hr, measurableSet_Ioo.compl]
    let g : Ω → ℝ := (Bn n).indicator (fun ω => sln (X s ω))
    have hg_sm : StronglyMeasurable[F s] g :=
      ((hsln_meas.comp (hX.1 s)).stronglyMeasurable).indicator hBn_m
    set Msl : ℝ := max |suppSlope (pn n)| |suppSlope (qn n)|
    have hg_bd : ∀ ω, ‖g ω‖ ≤ Msl := fun ω => by
      dsimp only [g]
      by_cases hω : ω ∈ Bn n
      · rw [Set.indicator_of_mem hω]
        have hioo : X s ω ∈ Set.Ioo (pn n) (qn n) := hω.2
        have hsln_eq : sln (X s ω) = suppSlope (X s ω) := if_pos hioo
        rw [hsln_eq, Real.norm_eq_abs]
        have h1 : suppSlope (qn n) ≤ suppSlope (X s ω) := hsupp_anti ⟨hpn_oo.1.trans hioo.1, hioo.2.trans hqn_oo.2⟩ hqn_oo hioo.2.le
        have h2 : suppSlope (X s ω) ≤ suppSlope (pn n) := hsupp_anti hpn_oo ⟨hpn_oo.1.trans hioo.1, hioo.2.trans hqn_oo.2⟩ hioo.1.le
        exact abs_le.mpr ⟨by linarith [neg_abs_le (suppSlope (qn n)), le_max_right |suppSlope (pn n)| |suppSlope (qn n)|],
          h2.trans ((le_abs_self _).trans (le_max_left _ _))⟩
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact (abs_nonneg (suppSlope (pn n))).trans (le_max_left _ _)
    have hgΔ_int : Integrable (g * (Bn n).indicator Δ) μ := by
      refine Integrable.mono' (hΔ_int.norm.const_mul Msl)
        ((hg_sm.mono (F.le s)).aestronglyMeasurable.mul hΔ_int.aestronglyMeasurable)
        (ae_of_all _ fun ω => by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_mul_of_nonneg_right (hg_bd ω) (norm_nonneg _))
    have hmul_zero : ∫ ω in Bn n, suppSlope (X s ω) * Δ ω ∂μ = 0 := by
      have h1 : ∫ ω in Bn n, suppSlope (X s ω) * Δ ω ∂μ = ∫ ω, (g * (Bn n).indicator Δ) ω ∂μ := by
        rw [← integral_indicator (F.le s _ hBn_m)]
        congr 1; ext ω
        by_cases hω : ω ∈ Bn n
        · show (Bn n).indicator (fun ω => suppSlope (X s ω) * Δ ω) ω =
            (Bn n).indicator (fun ω => sln (X s ω)) ω * (Bn n).indicator Δ ω
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          have hioo : X s ω ∈ Set.Ioo (pn n) (qn n) := hω.2
          rw [show sln (X s ω) = suppSlope (X s ω) from if_pos hioo]
        · show (Bn n).indicator (fun ω => suppSlope (X s ω) * Δ ω) ω =
            (Bn n).indicator (fun ω => sln (X s ω)) ω * (Bn n).indicator Δ ω
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
      rw [h1, ← integral_condExp (F.le s)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hgΔ_int hΔ_int, hce0] with ω hce h0
      rw [hce, Pi.mul_apply, ← h0, Pi.zero_apply, mul_zero]
    -- Integrate supporting line inequality over Bn n
    have hw_meas : Measurable w := hw.1.measurable
    have hw_stop_int : Integrable (fun ω => w (X (stopVal (ρn n) t ω) ω)) (μ.restrict (Bn n)) := by
      refine Integrable.mono' (integrable_const k)
        ((hw_meas.comp ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρn_st t).mono (F.le t)).measurable).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem (F.le s _ hBn_m)] with ω hω hωB
      have hωN : ω ∉ N := not_not.mpr hω
      have hs_le : s ≤ stopVal (ρn n) t ω := by
        have h1 := hsτn ω; have h2 := hτn_T ω
        rw [← hτn_eq_N ω hωN]
        cases h : τn ω with
        | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
        | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem := hX_in_n ω hωB hωN (stopVal (ρn n) t ω) hs_le le_rfl
      have hbd := hw_bd _ ⟨hpn_oo.1.le.trans hmem.1, hmem.2.trans hqn_oo.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
    have hw_s_int : Integrable (fun ω => w (X s ω)) (μ.restrict (Bn n)) := by
      refine Integrable.mono' (integrable_const k)
        ((hw_meas.comp ((hX.1 s).mono (F.le s) le_rfl)).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem (F.le s _ hBn_m)] with ω hωB
      have hbd := hw_bd _ ⟨hpn_oo.1.le.trans hωB.2.1.le, hωB.2.2.le.trans hqn_oo.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
    have hmul_int : Integrable (fun ω => suppSlope (X s ω) * Δ ω) (μ.restrict (Bn n)) := by
      refine (hgΔ_int.integrableOn).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem (F.le s _ hBn_m)] with ω hωB
      show (Bn n).indicator (fun ω => sln (X s ω)) ω * (Bn n).indicator Δ ω = suppSlope (X s ω) * Δ ω
      rw [Set.indicator_of_mem hωB, Set.indicator_of_mem hωB]
      have hioo : X s ω ∈ Set.Ioo (pn n) (qn n) := hωB.2
      rw [show sln (X s ω) = suppSlope (X s ω) from if_pos hioo]
    have hpw : (fun ω => w (X (stopVal (ρn n) t ω) ω)) ≤ᵐ[μ.restrict (Bn n)]
        fun ω => w (X s ω) + suppSlope (X s ω) * Δ ω := by
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem (F.le s _ hBn_m)] with ω hω hωB
      have hωN : ω ∉ N := not_not.mpr hω
      have hs_le : s ≤ stopVal (ρn n) t ω := by
        have h1 := hsτn ω; have h2 := hτn_T ω
        rw [← hτn_eq_N ω hωN]
        cases h : τn ω with
        | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
        | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem := hX_in_n ω hωB hωN (stopVal (ρn n) t ω) hs_le le_rfl
      have hφ1 : φn (X (stopVal (ρn n) t ω) ω) = sc (X (stopVal (ρn n) t ω) ω) :=
        localizeC2_eq_on hpn_lt_qn.le hδ_pos sc hmem
      have hφ2 : φn (X s ω) = sc (X s ω) :=
        localizeC2_eq_on hpn_lt_qn.le hδ_pos sc ⟨hωB.2.1.le, hωB.2.2.le⟩
      dsimp only [Δ]; rw [hφ1, hφ2]
      exact hsupp_ineq (X s ω) ⟨hpn_oo.1.trans hωB.2.1, hωB.2.2.trans hqn_oo.2⟩
        (X (stopVal (ρn n) t ω) ω) ⟨hpn_oo.1.trans_le hmem.1, hmem.2.trans_lt hqn_oo.2⟩
    have hle := integral_mono_ae hw_stop_int (hw_s_int.add hmul_int) hpw
    change ∫ ω in Bn n, w (X (stopVal (ρn n) t ω) ω) ∂μ ≤
      ∫ ω in Bn n, (w (X s ω) + suppSlope (X s ω) * Δ ω) ∂μ at hle
    rw [integral_add hw_s_int hmul_int, hmul_zero, add_zero] at hle
    exact hle
  -- Pass n → ∞ by Fatou's lemma (lintegral_liminf_le) + lower semicontinuity of w
  have hρ_st : IsStoppingTime F ρ :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F s)
      (isClosed_Iic.union isClosed_Ici) ⟨p, Or.inl le_rfl⟩
  have hw_meas : Measurable w := hw.1.measurable
  have hX_in_pq : ∀ ω ∈ B, ω ∉ N → ∀ u : ℝ≥0, s ≤ u → u ≤ stopVal ρ t ω → X u ω ∈ Set.Icc p q := by
    intro ω hωB hωN u hsu hu_le
    obtain ⟨h0, hcont⟩ := not_not.mp hωN
    have hstart := hB_in ω hωB ⟨h0, hcont⟩
    have hu_ρ : (u : WithTop ℝ≥0) ≤ ρ ω := by
      have hle : min (t : WithTop ℝ≥0) (ρ ω) ≤ (t : WithTop ℝ≥0) := min_le_left _ _
      have hcoe : WithTop.some (stopVal ρ t ω) = min (t : WithTop ℝ≥0) (ρ ω) := by
        show WithTop.some ((min (t : WithTop ℝ≥0) (ρ ω)).untopD t) = _
        cases h : min (t : WithTop ℝ≥0) (ρ ω) with
        | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top t) hle).elim
        | coe v => rfl
      exact (WithTop.coe_le_coe.mpr hu_le).trans (hcoe.trans_le (min_le_right _ _))
    constructor
    · by_contra hlt; push Not at hlt
      obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) hsu hcont.continuousOn
        ⟨hlt.le, hstart.1.le⟩
      have hρr : ρ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inl hrr.le)
      have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
      rw [hru] at hrr; linarith
    · by_contra hgt; push Not at hgt
      obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) hsu hcont.continuousOn
        ⟨hstart.2.le, hgt.le⟩
      have hρr : ρ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inr hrr.ge)
      have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
      rw [hru] at hrr; linarith
  have hs_le_stop : ∀ ω, ω ∉ N → s ≤ stopVal ρ t ω := fun ω hωN => by
    have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
      le_min (WithTop.coe_le_coe.mpr hst) (le_hitClosedAfter hωN)
    have h2 : min (t : WithTop ℝ≥0) (ρ ω) ≤ (t : WithTop ℝ≥0) := min_le_left _ _
    unfold stopVal
    cases h : min (t : WithTop ℝ≥0) (ρ ω) with
    | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
    | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
  let fn : ℕ → Ω → ENNReal := fun n ω =>
    (Bn n).indicator (fun ω => ENNReal.ofReal (w (X (stopVal (ρn n) t ω) ω))) ω
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => by
    have hρn_st : IsStoppingTime F (ρn n) :=
      hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F s)
        (isClosed_Iic.union isClosed_Ici) ⟨pn n, Or.inl le_rfl⟩
    have h1 := ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρn_st t).mono (F.le t)).measurable
    exact (ENNReal.measurable_ofReal.comp (hw_meas.comp h1)).indicator
      (F.le s _ (hB_m.inter (isOpen_Ioo.measurableSet.preimage (hX.1 s))))
  have hliminf_ge : ∀ᵐ ω ∂μ, ω ∈ B →
      ENNReal.ofReal (w (X (stopVal ρ t ω) ω)) ≤ liminf (fun n => fn n ω) atTop := by
    filter_upwards [hX.2.1] with ω hω hωB
    have hωN : ω ∉ N := not_not.mpr hω
    have hstart := hB_in ω hωB hω
    have hBn_ev : ∀ᶠ n in atTop, ω ∈ Bn n := by
      set gap := min (X s ω - p) (q - X s ω)
      have hgap : 0 < gap := lt_min (sub_pos.mpr hstart.1) (sub_pos.mpr hstart.2)
      obtain ⟨M, hM⟩ := exists_nat_gt ((q - p) / (2 * gap))
      filter_upwards [Filter.eventually_ge_atTop M] with n hn
      have hd_lt : d n < gap := by
        dsimp [d]; rw [div_lt_iff₀ (by positivity)]
        have hM' : q - p < (M : ℝ) * (2 * gap) := by rwa [div_lt_iff₀ (by positivity)] at hM
        have hn' : (M : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : M ≤ n + 2)
        nlinarith
      exact ⟨hωB, ⟨by dsimp [pn]; linarith [min_le_left (X s ω - p) (q - X s ω)],
        by dsimp [qn]; linarith [min_le_right (X s ω - p) (q - X s ω)]⟩⟩
    -- Show stopVal (ρn n) t ω → stopVal ρ t ω
    have hu_mono : Monotone (fun n => stopVal (ρn n) t ω) := fun i j hij => by
      have hd_le : d j ≤ d i := by
        dsimp [d]; exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpq.le) (by positivity)
          (by exact_mod_cast (by omega : 2 * (i + 2) ≤ 2 * (j + 2)))
      have hρ_le : ρn i ω ≤ ρn j ω := by
        classical
        simp only [ρn, hitClosedAfter, if_neg hωN]
        refine sInf_le_sInf fun r ⟨hsr, u, hu, hmem⟩ => ⟨hsr, u, hu, ?_⟩
        rcases hmem with h1 | h2
        · exact Or.inl (by dsimp [pn] at h1 ⊢; linarith)
        · exact Or.inr (by dsimp [qn] at h2 ⊢; linarith)
      have hmin : min (t : WithTop ℝ≥0) (ρn i ω) ≤ min (t : WithTop ℝ≥0) (ρn j ω) :=
        min_le_min_left _ hρ_le
      unfold stopVal
      have hle2 := min_le_left (t : WithTop ℝ≥0) (ρn j ω)
      cases hi : min (t : WithTop ℝ≥0) (ρn i ω) with
      | top =>
        have : min (t : WithTop ℝ≥0) (ρn j ω) = ⊤ := top_le_iff.mp (hi ▸ hmin)
        rw [this] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
      | coe vi =>
        cases hj : min (t : WithTop ℝ≥0) (ρn j ω) with
        | top => rw [hj] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
        | coe vj =>
          dsimp only
          rw [hi, hj] at hmin ⊢
          simp only [WithTop.untopD_coe]
          exact WithTop.coe_le_coe.mp hmin
    have hu_le : ∀ n, stopVal (ρn n) t ω ≤ stopVal ρ t ω := fun n => by
      have hρ_le : ρn n ω ≤ ρ ω := by
        classical
        simp only [ρn, ρ, hitClosedAfter, if_neg hωN]
        refine sInf_le_sInf fun r ⟨hsr, u, hu, hmem⟩ => ⟨hsr, u, hu, ?_⟩
        have hd_pos : 0 < d n := by dsimp [d]; positivity
        rcases hmem with h1 | h2
        · exact Or.inl (by dsimp [pn]; linarith)
        · exact Or.inr (by dsimp [qn]; linarith)
      have hmin := min_le_min_left (t : WithTop ℝ≥0) hρ_le
      have hle2 := min_le_left (t : WithTop ℝ≥0) (ρ ω)
      unfold stopVal
      cases hi : min (t : WithTop ℝ≥0) (ρn n ω) with
      | top =>
        have : min (t : WithTop ℝ≥0) (ρ ω) = ⊤ := top_le_iff.mp (hi ▸ hmin)
        rw [this] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
      | coe vi =>
        cases hj : min (t : WithTop ℝ≥0) (ρ ω) with
        | top => rw [hj] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
        | coe vj => rw [hi, hj] at hmin; exact WithTop.coe_le_coe.mp hmin
    set r : ℝ≥0 := ⨆ n, stopVal (ρn n) t ω
    have hbdd_u : BddAbove (Set.range (fun n => stopVal (ρn n) t ω)) := ⟨stopVal ρ t ω, by rintro _ ⟨n, rfl⟩; exact hu_le n⟩
    have htend_u : Tendsto (fun n => stopVal (ρn n) t ω) atTop (𝓝 r) := tendsto_atTop_ciSup hu_mono hbdd_u
    have hr_le : r ≤ stopVal ρ t ω := ciSup_le hu_le
    have hr_eq : r = stopVal ρ t ω := by
      by_contra hne
      have hr_lt : r < stopVal ρ t ω := lt_of_le_of_ne hr_le hne
      have hr_lt_t : r < t := by
        refine hr_lt.trans_le ?_
        have hle := min_le_left (t : WithTop ℝ≥0) (ρ ω)
        unfold stopVal
        cases h : min (t : WithTop ℝ≥0) (ρ ω) with
        | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top t) hle).elim
        | coe v => rw [h] at hle; exact WithTop.coe_le_coe.mp hle
      have hr_lt_ρ : (r : WithTop ℝ≥0) < ρ ω := by
        have hle := min_le_left (t : WithTop ℝ≥0) (ρ ω)
        have hcoe : WithTop.some (stopVal ρ t ω) = min (t : WithTop ℝ≥0) (ρ ω) := by
          unfold stopVal
          cases h : min (t : WithTop ℝ≥0) (ρ ω) with
          | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top t) hle).elim
          | coe v => rfl
        exact (WithTop.coe_lt_coe.mpr hr_lt).trans_le (hcoe.trans_le (min_le_right _ _))
      have hsr : s ≤ r := (hs_le_stop ω hωN) |> fun _ => by
        obtain ⟨n₀, hn₀⟩ := hBn_ev.exists
        have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρn n₀ ω) :=
          le_min (WithTop.coe_le_coe.mpr hst) (le_hitClosedAfter hωN)
        have h2 := min_le_left (t : WithTop ℝ≥0) (ρn n₀ ω)
        have hsn₀ : s ≤ stopVal (ρn n₀) t ω := by
          unfold stopVal
          cases h : min (t : WithTop ℝ≥0) (ρn n₀ ω) with
          | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
          | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
        exact hsn₀.trans (le_ciSup hbdd_u n₀)
      have hXr_oo : X r ω ∈ Set.Ioo p q := by
        have hmem := hX_in_pq ω hωB hωN r hsr hr_lt.le
        have hnot := hitClosedAfter_not_mem_of_lt hωN (WithTop.coe_le_coe.mpr hsr) hr_lt_ρ
        exact ⟨lt_of_le_of_ne hmem.1 (fun heq => hnot (Or.inl heq.symm.le)),
               lt_of_le_of_ne hmem.2 (fun heq => hnot (Or.inr heq.ge))⟩
      have hρn_hit : ∀ n, X (stopVal (ρn n) t ω) ω ≤ pn n ∨ qn n ≤ X (stopVal (ρn n) t ω) ω := fun n => by
        have hun_lt_t : stopVal (ρn n) t ω < t := (le_ciSup hbdd_u n).trans_lt hr_lt_t
        have hρn_le_t : ρn n ω ≤ (t : WithTop ℝ≥0) := by
          by_contra hgt; push Not at hgt
          have : stopVal (ρn n) t ω = t := by unfold stopVal; rw [min_eq_left hgt.le, WithTop.untopD_coe]
          exact hun_lt_t.ne this
        have hmin_eq : stopVal (ρn n) t ω = (ρn n ω).untopD t := by unfold stopVal; rw [min_eq_right hρn_le_t]
        rw [hmin_eq]
        exact hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici) hωN hω.2 hρn_le_t
      have hX_tend : Tendsto (fun n => X (stopVal (ρn n) t ω) ω) atTop (𝓝 (X r ω)) :=
        (hω.2.tendsto r).comp htend_u
      have hpn_tend : Tendsto pn atTop (𝓝 p) := by
        have hd0 : Tendsto d atTop (𝓝 0) := by
          dsimp [d]
          have h1 : Tendsto (fun n : ℕ => 2 * (n + 2 : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
          simpa using tendsto_const_nhds.div_atTop h1
        simpa [pn] using tendsto_const_nhds.add hd0
      have hqn_tend : Tendsto qn atTop (𝓝 q) := by
        have hd0 : Tendsto d atTop (𝓝 0) := by
          dsimp [d]
          have h1 : Tendsto (fun n : ℕ => 2 * (n + 2 : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
          simpa using tendsto_const_nhds.div_atTop h1
        simpa [qn] using tendsto_const_nhds.sub hd0
      have hnot_l : ∀ᶠ n in atTop, pn n < X (stopVal (ρn n) t ω) ω :=
        (hX_tend.sub hpn_tend).eventually (Ioi_mem_nhds (sub_pos.mpr hXr_oo.1)) |>.mono fun n hn => by linarith [show 0 < X (stopVal (ρn n) t ω) ω - pn n from hn]
      have hnot_r : ∀ᶠ n in atTop, X (stopVal (ρn n) t ω) ω < qn n :=
        (hqn_tend.sub hX_tend).eventually (Ioi_mem_nhds (sub_pos.mpr hXr_oo.2)) |>.mono fun n hn => by linarith [show 0 < qn n - X (stopVal (ρn n) t ω) ω from hn]
      obtain ⟨n, hnl, hnr⟩ := (hnot_l.and hnot_r).exists
      rcases hρn_hit n with h1 | h2 <;> linarith
    rw [hr_eq] at htend_u
    -- Apply lower semicontinuity of w
    have hlow_sc : ∀ c0 : ℝ, c0 < w (X (stopVal ρ t ω) ω) →
        ∀ᶠ n in atTop, ENNReal.ofReal c0 ≤ fn n ω := fun c0 hc0 => by
      have hev_w : ∀ᶠ n in atTop, c0 < w (X (stopVal (ρn n) t ω) ω) :=
        ((hω.2.tendsto _).comp htend_u).eventually (hw.1 _ c0 hc0)
      filter_upwards [hBn_ev, hev_w] with n hn hwn
      simp only [fn, Set.indicator_of_mem hn]
      exact ENNReal.ofReal_le_ofReal hwn.le
    by_contra hlt_e
    push Not at hlt_e
    have hw_pos : 0 < w (X (stopVal ρ t ω) ω) := by
      by_contra h0; push Not at h0
      rw [ENNReal.ofReal_of_nonpos h0] at hlt_e; exact not_lt_bot hlt_e
    have hlim_lt : (liminf (fun n => fn n ω) atTop).toReal < w (X (stopVal ρ t ω) ω) := by
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt_e
      rwa [ENNReal.toReal_ofReal hw_pos.le] at h
    set c0 := ((liminf (fun n => fn n ω) atTop).toReal + w (X (stopVal ρ t ω) ω)) / 2
    have hc0_lt : c0 < w (X (stopVal ρ t ω) ω) := by dsimp [c0]; linarith
    have hc0_pos : 0 ≤ c0 := by dsimp [c0]; positivity
    have hle_li : ENNReal.ofReal c0 ≤ liminf (fun n => fn n ω) atTop :=
      le_liminf_of_le (by isBoundedDefault) (hlow_sc c0 hc0_lt)
    have hfin : liminf (fun n => fn n ω) atTop ≠ ⊤ := ne_top_of_lt (hlt_e.trans ENNReal.ofReal_lt_top)
    have := ENNReal.toReal_mono hfin hle_li
    rw [ENNReal.toReal_ofReal hc0_pos] at this
    dsimp [c0] at this; linarith
  have hB_meas : MeasurableSet B := F.le s _ hB_m
  have hlint_le : ∫⁻ ω in B, ENNReal.ofReal (w (X (stopVal ρ t ω) ω)) ∂μ ≤
      ∫⁻ ω in B, ENNReal.ofReal (w (X s ω)) ∂μ := by
    calc ∫⁻ ω in B, ENNReal.ofReal (w (X (stopVal ρ t ω) ω)) ∂μ
        ≤ ∫⁻ ω in B, liminf (fun n => fn n ω) atTop ∂μ := by
          refine lintegral_mono_ae ?_
          rw [MeasureTheory.ae_restrict_iff' hB_meas]
          exact hliminf_ge
      _ ≤ liminf (fun n => ∫⁻ ω in B, fn n ω ∂μ) atTop :=
          lintegral_liminf_le hfn_meas
      _ ≤ ∫⁻ ω in B, ENNReal.ofReal (w (X s ω)) ∂μ := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
          have hBn_sub : Bn n ⊆ B := Set.inter_subset_left
          have hBn_ms : MeasurableSet (Bn n) := F.le s _ (hB_m.inter (isOpen_Ioo.measurableSet.preimage (hX.1 s)))
          have hl1 : ∫⁻ ω in B, fn n ω ∂μ = ∫⁻ ω in Bn n, ENNReal.ofReal (w (X (stopVal (ρn n) t ω) ω)) ∂μ := by
            dsimp [fn]; rw [setLIntegral_indicator hBn_ms, Set.inter_eq_left.mpr hBn_sub]
          have hstopn_le : ∀ ω, ω ∉ N → s ≤ stopVal (ρn n) t ω ∧ stopVal (ρn n) t ω ≤ stopVal ρ t ω := by
            intro ω hωN
            have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρn n ω) :=
              le_min (WithTop.coe_le_coe.mpr hst) (le_hitClosedAfter hωN)
            have h2 : min (t : WithTop ℝ≥0) (ρn n ω) ≤ (t : WithTop ℝ≥0) := min_le_left _ _
            have hρ_le : ρn n ω ≤ ρ ω := by
              classical
              simp only [ρn, ρ, hitClosedAfter, if_neg hωN]
              refine sInf_le_sInf fun r ⟨hsr, u, hu, hmem⟩ => ⟨hsr, u, hu, ?_⟩
              have hd_pos : 0 < d n := by dsimp [d]; positivity
              rcases hmem with h1 | h2
              · exact Or.inl (by dsimp [pn]; linarith)
              · exact Or.inr (by dsimp [qn]; linarith)
            have hmin := min_le_min_left (t : WithTop ℝ≥0) hρ_le
            have hle_t2 := min_le_left (t : WithTop ℝ≥0) (ρ ω)
            unfold stopVal
            cases hi : min (t : WithTop ℝ≥0) (ρn n ω) with
            | top => rw [hi] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
            | coe vi =>
              cases hj : min (t : WithTop ℝ≥0) (ρ ω) with
              | top => rw [hj] at hle_t2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle_t2).elim
              | coe vj =>
                rw [hi] at h1; rw [hi, hj] at hmin
                exact ⟨WithTop.coe_le_coe.mp h1, WithTop.coe_le_coe.mp hmin⟩
          have hl_eq1 : ∫⁻ ω in Bn n, ENNReal.ofReal (w (X (stopVal (ρn n) t ω) ω)) ∂μ =
              ENNReal.ofReal (∫ ω in Bn n, w (X (stopVal (ρn n) t ω) ω) ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · refine Integrable.mono' (integrable_const k)
                ((hw_meas.comp ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X
                  (hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F s)
                    (isClosed_Iic.union isClosed_Ici) ⟨pn n, Or.inl le_rfl⟩) t).mono (F.le t)).measurable).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
              filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hBn_ms] with ω hω hωB
              have hωN : ω ∉ N := not_not.mpr hω
              have hsr := hstopn_le ω hωN
              have hmem := hX_in_pq ω hωB.1 hωN (stopVal (ρn n) t ω) hsr.1 hsr.2
              have hbd := hw_bd _ hmem
              rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
            · filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hBn_ms] with ω hω hωB
              have hωN : ω ∉ N := not_not.mpr hω
              have hsr := hstopn_le ω hωN
              exact (hw_bd _ (hX_in_pq ω hωB.1 hωN (stopVal (ρn n) t ω) hsr.1 hsr.2)).1
          have hl_eq2 : ∫⁻ ω in Bn n, ENNReal.ofReal (w (X s ω)) ∂μ =
              ENNReal.ofReal (∫ ω in Bn n, w (X s ω) ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal]
            · refine Integrable.mono' (integrable_const k)
                ((hw_meas.comp ((hX.1 s).mono (F.le s) le_rfl)).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
              filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hBn_ms] with ω hω hωB
              have hbd := hw_bd _ (Set.Ioo_subset_Icc_self (hB_in ω hωB.1 hω))
              rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
            · filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hBn_ms] with ω hω hωB
              exact (hw_bd _ (Set.Ioo_subset_Icc_self (hB_in ω hωB.1 hω))).1
          rw [hl1, hl_eq1]
          exact (ENNReal.ofReal_le_ofReal (hstep_n n)).trans (by rw [← hl_eq2]; exact lintegral_mono_set hBn_sub)
  have hI1 : Integrable (fun ω => w (X (stopVal ρ t ω) ω)) (μ.restrict B) := by
    refine Integrable.mono' (integrable_const k)
      ((hw_meas.comp ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρ_st t).mono (F.le t)).measurable).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hB_meas] with ω hω hωB
    have hbd := hw_bd _ (hX_in_pq ω hωB (not_not.mpr hω) (stopVal ρ t ω) (hs_le_stop ω (not_not.mpr hω)) le_rfl)
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
  have hI2 : Integrable (fun ω => w (X s ω)) (μ.restrict B) := by
    refine Integrable.mono' (integrable_const k)
      ((hw_meas.comp ((hX.1 s).mono (F.le s) le_rfl)).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hB_meas] with ω hω hωB
    have hbd := hw_bd _ (Set.Ioo_subset_Icc_self (hB_in ω hωB hω))
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
  have hnn1 : 0 ≤ᵐ[μ.restrict B] fun ω => w (X (stopVal ρ t ω) ω) := by
    filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hB_meas] with ω hω hωB
    exact (hw_bd _ (hX_in_pq ω hωB (not_not.mpr hω) (stopVal ρ t ω) (hs_le_stop ω (not_not.mpr hω)) le_rfl)).1
  have hnn2 : 0 ≤ᵐ[μ.restrict B] fun ω => w (X s ω) := by
    filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hB_meas] with ω hω hωB
    exact (hw_bd _ (Set.Ioo_subset_Icc_self (hB_in ω hωB hω))).1
  rw [← ofReal_integral_eq_lintegral_ofReal hI1 hnn1, ← ofReal_integral_eq_lintegral_ofReal hI2 hnn2] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn2)).mp hlint_le

/-- Right-approach lemma at `z ∈ Z_+`: for every `ε, δ > 0`, there is `t ∈ (z, z + δ)`
with `w t < w z + ε` (so `liminf_{t↓z} w t ≤ w z`). -/
lemma right_approach_le_of_Zp {b σ_c w : ℝ → ℝ} {a' b' z k : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hw : IsViscositySupersolution b σ_c w)
    (ha'z : a' < z) (hzb' : z < b')
    (hw_bd : ∀ y ∈ Set.Icc a' b', 0 ≤ w y ∧ w y ≤ k)
    (hσz : σ_c z = 0) (hbz : 0 < b z)
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ t ∈ Set.Ioo z (z + δ₀), w t < w z + ε := by
  by_contra hnone
  push Not at hnone
  set δ : ℝ := min δ₀ (b' - z)
  have hδ_pos : 0 < δ := lt_min hδ₀ (sub_pos.mpr hzb')
  have hge : ∀ t ∈ Set.Ioo z (z + δ), w z + ε ≤ w t := fun t ht =>
    hnone t ⟨ht.1, ht.2.trans_le (by linarith [min_le_left δ₀ (b' - z)])⟩
  set δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  have hge_Ioc : ∀ t ∈ Set.Ioc z (z + δ₁), w z + ε ≤ w t := fun t ht =>
    hge t ⟨ht.1, ht.2.trans_lt (by dsimp [δ₁]; linarith)⟩
  have hb_nhds : ∀ᶠ y in 𝓝 z, 0 < b y := (hb.continuous.tendsto z).eventually (Ioi_mem_nhds hbz)
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp hb_nhds
  set δ' : ℝ := min (z - a') (r / 2)
  have hδ'_pos : 0 < δ' := lt_min (sub_pos.mpr ha'z) (half_pos hr)
  have hb_pos_l : ∀ y ∈ Set.Icc (z - δ') z, 0 < b y := fun y hy =>
    hrp (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
            have h1 : δ' ≤ r / 2 := min_le_right _ _
            linarith [hy.1])
  have ha'_le : a' ≤ z - δ' := by linarith [min_le_left (z - a') (r / 2)]
  have hzb'_le : z + δ₁ ≤ b' := by dsimp [δ₁]; linarith [min_le_right δ₀ (b' - z)]
  have hk_nn : 0 ≤ k := (hw_bd z ⟨ha'z.le, hzb'.le⟩).1.trans (hw_bd z ⟨ha'z.le, hzb'.le⟩).2
  set α : ℝ := ε / (2 * δ₁)
  have hα_pos : 0 < α := by positivity
  by_cases hZ_left : ∃ z₁ ∈ Set.Ioo (z - δ') z, σ_c z₁ = 0
  · obtain ⟨z₁, hz₁_oo, hσz₁⟩ := hZ_left
    set A : ℝ := (k + 1) / (z - z₁) ^ 2
    have hA_pos : 0 < A := div_pos (by linarith) (sq_pos_of_pos (sub_pos.mpr hz₁_oo.2))
    let φ : ℝ → ℝ := fun t => w z + α * (t - z) - A * (t - z) ^ 2
    have hφ_cd : ContDiff ℝ 2 φ :=
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (α - 2 * A * (t - z)) t := fun t => by
      have hlin : HasDerivAt (fun u : ℝ => u - z) 1 t := by
        have := (hasDerivAt_id t).sub (hasDerivAt_const t z); rwa [sub_zero] at this
      have h1 := ((hasDerivAt_const t (w z)).add (hlin.const_mul α)).sub ((hlin.pow 2).const_mul A)
      exact h1.congr_deriv (by ring)
    let h : ℝ → ℝ := fun t => w t - φ t
    have hh_lsc : LowerSemicontinuousOn h (Set.Icc z₁ (z + δ₁)) := by
      have hadd := (hw.1.lowerSemicontinuousOn (Set.Icc z₁ (z + δ₁))).add
        hφ_cd.continuous.neg.continuousOn.lowerSemicontinuousOn
      have hEq : (fun t => w t + (-φ) t) = h := by ext t; dsimp [h]; ring
      rwa [hEq] at hadd
    obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
      hh_lsc.exists_isMinOn (⟨z, hz₁_oo.2.le, by linarith⟩ : (Set.Icc z₁ (z + δ₁)).Nonempty) isCompact_Icc
    have hz_mem : z ∈ Set.Icc z₁ (z + δ₁) := ⟨hz₁_oo.2.le, by linarith⟩
    have hh_z : h z = 0 := by simp [h, φ]
    have hh_z1 : 0 < h z₁ := by
      have hbz1 := hw_bd z₁ ⟨ha'_le.trans hz₁_oo.1.le, hz₁_oo.2.le.trans hzb'.le⟩
      have hbz0 := hw_bd z ⟨ha'z.le, hzb'.le⟩
      have hsq : A * (z₁ - z) ^ 2 = k + 1 := by
        dsimp [A]; have hne : z - z₁ ≠ 0 := sub_ne_zero.mpr hz₁_oo.2.ne'
        field_simp [hne]; ring
      dsimp [h, φ]
      have : α * (z₁ - z) < 0 := mul_neg_of_pos_of_neg hα_pos (sub_neg.mpr hz₁_oo.2)
      linarith
    have hh_r : ∀ t ∈ Set.Ioc z (z + δ₁), 0 < h t := fun t ht => by
      have h1 := hge_Ioc t ht
      have h2 : α * (t - z) ≤ ε / 2 := by
        have hle : t - z ≤ δ₁ := by linarith [ht.2]
        have := mul_le_mul_of_nonneg_left hle hα_pos.le
        have hαδ : α * δ₁ = ε / 2 := by dsimp [α]; field_simp [hδ₁_pos.ne']
        linarith
      have h3 : 0 ≤ A * (t - z) ^ 2 := by positivity
      dsimp [h, φ]; linarith
    by_cases hnn : 0 ≤ h tstar
    · have hmin_z : IsLocalMin (fun t => w t - φ t) z := by
        rw [IsLocalMin, IsMinFilter]
        filter_upwards [isOpen_Ioo.mem_nhds (⟨hz₁_oo.2, by linarith⟩ : z ∈ Set.Ioo z₁ (z + δ₁))] with t ht
        have := hnn.trans (htstar_min ⟨ht.1.le, ht.2.le⟩)
        simpa [h, φ] using this
      have hgen := hw.2 z φ hφ_cd (by simp [φ]) hmin_z
      unfold generator at hgen
      rw [hσz, (hφ_deriv z).deriv] at hgen
      simp at hgen
      nlinarith
    · push Not at hnn
      have htstar_oo : tstar ∈ Set.Ioo z₁ z := by
        constructor
        · exact lt_of_le_of_ne htstar_mem.1 fun heq => by rw [← heq] at hnn; linarith
        · by_contra hge_z; push Not at hge_z
          rcases eq_or_lt_of_le hge_z with rfl | hgt_z
          · linarith
          · linarith [hh_r tstar ⟨hgt_z, htstar_mem.2⟩]
      by_cases hσt : σ_c tstar = 0
      · let ψ : ℝ → ℝ := fun t => φ t + h tstar
        have hψ_cd : ContDiff ℝ 2 ψ := hφ_cd.add contDiff_const
        have hψ_min : IsLocalMin (fun t => w t - ψ t) tstar := by
          rw [IsLocalMin, IsMinFilter]
          filter_upwards [isOpen_Ioo.mem_nhds (⟨htstar_oo.1, htstar_oo.2.trans (by linarith)⟩ : tstar ∈ Set.Ioo z₁ (z + δ₁))] with t ht
          have h1 : h tstar ≤ h t := htstar_min ⟨ht.1.le, ht.2.le⟩
          dsimp [ψ, h] at h1 ⊢; linarith
        have hgen := hw.2 tstar ψ hψ_cd (by dsimp [ψ, h]; ring) hψ_min
        unfold generator at hgen
        have hd1 : deriv ψ tstar = α - 2 * A * (tstar - z) := by
          rw [show deriv ψ tstar = deriv φ tstar from deriv_add_const (h tstar), (hφ_deriv tstar).deriv]
        rw [hσt, hd1] at hgen
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero] at hgen
        have hbt : 0 < b tstar := hb_pos_l tstar ⟨hz₁_oo.1.le.trans htstar_oo.1.le, htstar_oo.2.le⟩
        have hdt : 0 < α - 2 * A * (tstar - z) := by nlinarith [htstar_oo.2]
        nlinarith
      · -- Gap (p', q') inside (z₁, z) containing tstar
        set SL : Set ℝ := {y ∈ Set.Icc z₁ tstar | σ_c y = 0}
        set SR : Set ℝ := {y ∈ Set.Icc tstar z | σ_c y = 0}
        set p' := sSup SL
        set q' := sInf SR
        have hSL_ne : SL.Nonempty := ⟨z₁, ⟨le_rfl, htstar_oo.1.le⟩, hσz₁⟩
        have hSR_ne : SR.Nonempty := ⟨z, ⟨htstar_oo.2.le, le_rfl⟩, hσz⟩
        have hSL_cl : IsClosed SL := isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)
        have hSR_cl : IsClosed SR := isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)
        have hp'_mem : p' ∈ SL := hSL_cl.csSup_mem hSL_ne ⟨tstar, fun _ hy => hy.1.2⟩
        have hq'_mem : q' ∈ SR := hSR_cl.csInf_mem hSR_ne ⟨tstar, fun _ hy => hy.1.1⟩
        have hp'_lt : p' < tstar := lt_of_le_of_ne hp'_mem.1.2 fun heq => hσt (heq ▸ hp'_mem.2)
        have ht_lt_q' : tstar < q' := lt_of_le_of_ne hq'_mem.1.1 fun heq => hσt (heq ▸ hq'_mem.2)
        have hσ_ne_gap : ∀ y ∈ Set.Ioo p' q', σ_c y ≠ 0 := fun y hy hσy => by
          rcases le_total y tstar with hyt | hty
          · exact not_le_of_gt hy.1 (le_csSup ⟨tstar, fun _ hw => hw.1.2⟩ ⟨⟨hp'_mem.1.1.trans hy.1.le, hyt⟩, hσy⟩)
          · exact not_le_of_gt hy.2 (csInf_le ⟨tstar, fun _ hw => hw.1.1⟩ ⟨⟨hty, hy.2.le.trans hq'_mem.1.2⟩, hσy⟩)
        have hw_anti : AntitoneOn w (Set.Ioo p' q') :=
          antitoneOn_of_Zp_left hb hσ hw
            (fun y hy => (hw_bd y ⟨ha'_le.trans (hz₁_oo.1.le.trans (hp'_mem.1.1.trans hy.1.le)),
              hy.2.le.trans (hq'_mem.1.2.trans hzb'.le)⟩).1)
            hp'_mem.2 (hb_pos_l p' ⟨hz₁_oo.1.le.trans hp'_mem.1.1, hp'_mem.1.2.trans htstar_oo.2.le⟩) hσ_ne_gap
        set u : ℝ := (tstar + q') / 2
        have hu_oo : u ∈ Set.Ioo p' q' := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
        have hwu_le : w u ≤ w tstar := hw_anti ⟨hp'_lt, ht_lt_q'⟩ hu_oo (by dsimp [u]; linarith)
        have hφ_lt : φ tstar < φ u := by
          have hsub_eq : φ u - φ tstar = (u - tstar) * (α + A * ((z - tstar) + (z - u))) := by
            dsimp [φ]; ring
          have hu_gt : 0 < u - tstar := by dsimp [u]; linarith
          have hu_lz : 0 < z - u := by linarith [hu_oo.2, hq'_mem.1.2]
          have ht_lz : 0 < z - tstar := sub_pos.mpr htstar_oo.2
          have : 0 < (u - tstar) * (α + A * ((z - tstar) + (z - u))) := by positivity
          linarith
        have hu_mem : u ∈ Set.Icc z₁ (z + δ₁) :=
          ⟨htstar_oo.1.le.trans (by dsimp [u]; linarith), hu_oo.2.le.trans (hq'_mem.1.2.trans (by linarith))⟩
        have hmin_u : h tstar ≤ h u := htstar_min hu_mem
        dsimp [h] at hmin_u; linarith
  · push Not at hZ_left
    set p' : ℝ := z - δ'
    set c : ℝ := (p' + z) / 2
    have hc : c ∈ Set.Ioo p' z := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    set mid : ℝ := (c + z) / 2
    have hmid_oo : mid ∈ Set.Ioo c z := ⟨by dsimp [mid]; linarith [hc.2], by dsimp [mid]; linarith [hc.2]⟩
    have hσ_ne : ∀ y ∈ Set.Ioo p' z, σ_c y ≠ 0 := hZ_left
    have ⟨hlO, hs_lt_z, _⟩ := scaleFn_sub_littleO_of_Zp hb hσ hσz hbz hσ_ne hc
    let sc : ℝ → ℝ := scaleFn b σ_c c
    have hsm_pos : 0 < sc mid - sc c := sub_pos.mpr
      (scaleFn_strictMonoOn hb.continuous hσ.continuous hσ_ne hc hc ⟨hc.1.trans hmid_oo.1, hmid_oo.2⟩ hmid_oo.1)
    set C₀ : ℝ := (k + 1) / (sc mid - sc c)
    have hC₀_pos : 0 < C₀ := by
      have hk_nn : 0 ≤ k := (hw_bd z ⟨ha'z.le, hzb'.le⟩).1.trans (hw_bd z ⟨ha'z.le, hzb'.le⟩).2
      positivity
    obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlO.eventually (Iio_mem_nhds (div_pos hα_pos hC₀_pos))))
    set η : ℝ := min (z - mid) (r₂ / 2)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hmid_oo.2) (half_pos hr₂)
    let φ : ℝ → ℝ := fun t => w z + α * (t - z)
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hφ_min : IsLocalMin (fun t => w t - φ t) z := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : z ∈ Set.Ioo (z - η) (z + δ₁))] with t ht
      rw [show w z - φ z = 0 by simp [φ]]
      rcases lt_trichotomy t z with hlt | rfl | hgt
      · have ht_gt_mid : mid < t := by linarith [ht.1, min_le_left (z - mid) (r₂ / 2)]
        have ht_oo : t ∈ Set.Ioo p' z := ⟨hc.1.trans (hmid_oo.1.trans ht_gt_mid), hlt⟩
        have hdt_lt : dist t z < r₂ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          linarith [ht.1, min_le_right (z - mid) (r₂ / 2)]
        have hs_ratio : (sc z - sc t) / (z - t) < α / C₀ := hr₂p hdt_lt hlt
        have hC₀_s : C₀ * (sc z - sc t) < α * (z - t) := by
          have h1 : (sc z - sc t) < (α / C₀) * (z - t) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hs_ratio
          have h2 := mul_lt_mul_of_pos_left h1 hC₀_pos
          have : C₀ * (α / C₀ * (z - t)) = α * (z - t) := by field_simp [hC₀_pos.ne']
          linarith
        have hw_le_tj : ∀ tj ∈ Set.Ioo t z, w tj ≤ w t + α * (z - t) := fun tj htj => by
          have htj_oo : tj ∈ Set.Ioo p' z := ⟨ht_oo.1.trans htj.1, htj.2⟩
          have hsec := scale_secant_le hb.continuous hσ.continuous hσ_ne hw hc hc htj_oo (hc.2.trans_le le_rfl |> fun _ => htj.1.trans' (hmid_oo.1.trans ht_gt_mid))
            ⟨(hmid_oo.1.trans ht_gt_mid).le, htj.1.le⟩
          have hsc_mono := scaleFn_strictMonoOn hb.continuous hσ.continuous hσ_ne hc
          have htc_pos : 0 < sc t - sc c := sub_pos.mpr (hsc_mono hc ht_oo (hmid_oo.1.trans ht_gt_mid))
          have htj_pos : 0 < sc tj - sc t := sub_pos.mpr (hsc_mono ht_oo htj_oo htj.1)
          have hctj_pos : 0 < sc tj - sc c := by linarith
          have hslope : (w tj - w t) / (sc tj - sc t) ≤ (w t - w c) / (sc t - sc c) := by
            have h1 : (w tj - w c) / (sc tj - sc c) * (sc t - sc c) ≤ w t - w c := by linarith
            have h2 : (w tj - w c) / (sc tj - sc c) * (sc tj - sc c) = w tj - w c := div_mul_cancel₀ _ hctj_pos.ne'
            rw [div_le_div_iff₀ htj_pos htc_pos]
            have h3 : (w tj - w t) / (sc tj - sc t) ≤ (w tj - w c) / (sc tj - sc c) := by
              rw [div_le_iff₀ htj_pos]; linarith
            exact (div_le_div_iff₀ htj_pos htc_pos).mp (h3.trans ((le_div_iff₀ htc_pos).mpr h1))
          have htc_ge : sc mid - sc c ≤ sc t - sc c := by
            have := hsc_mono ⟨hc.1.trans hmid_oo.1, hmid_oo.2⟩ ht_oo ht_gt_mid
            linarith
          have hw_c := hw_bd c ⟨ha'_le.trans hc.1.le, hc.2.le.trans hzb'.le⟩
          have hw_t := hw_bd t ⟨ha'_le.trans ht_oo.1.le, ht_oo.2.le.trans hzb'.le⟩
          have hbd1 : (w t - w c) / (sc t - sc c) ≤ C₀ := by
            rw [div_le_iff₀ htc_pos]
            have hmul : (k + 1) ≤ C₀ * (sc t - sc c) := by
              have := mul_le_mul_of_nonneg_left htc_ge hC₀_pos.le
              have hCeq : C₀ * (sc mid - sc c) = k + 1 := by dsimp [C₀]; field_simp [hsm_pos.ne']
              linarith
            linarith
          have hstj_le : sc tj - sc t ≤ sc z - sc t := by
            linarith [hs_lt_z tj ⟨hmid_oo.1.trans (ht_gt_mid.trans htj.1), htj.2⟩]
          have := (div_le_iff₀ htj_pos).mp (hslope.trans hbd1)
          have := mul_le_mul_of_nonneg_left hstj_le hC₀_pos.le
          linarith
        have hwz_le : w z ≤ w t + α * (z - t) := by
          by_contra hgt_w; push Not at hgt_w
          obtain ⟨ρ₂, hρ₂, hρ₂p⟩ := Metric.eventually_nhds_iff.mp (hw.1 z (w t + α * (z - t)) hgt_w)
          set tj := z - min (ρ₂ / 2) ((z - t) / 2)
          have htj_mem : tj ∈ Set.Ioo t z := ⟨by linarith [min_le_right (ρ₂ / 2) ((z - t) / 2)],
            by linarith [lt_min (half_pos hρ₂) (half_pos (sub_pos.mpr hlt))]⟩
          have htj_d : dist tj z < ρ₂ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htj_mem.2)]
            linarith [min_le_left (ρ₂ / 2) ((z - t) / 2)]
          linarith [hw_le_tj tj htj_mem, hρ₂p htj_d]
        dsimp [φ]; linarith
      · simp [φ]
      · have h1 := hge_Ioc t ⟨hgt, ht.2.le⟩
        have h2 : α * (t - z) ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_left (show t - z ≤ δ₁ by linarith [ht.2]) hα_pos.le
          have hαδ : α * δ₁ = ε / 2 := by dsimp [α]; field_simp [hδ₁_pos.ne']
          linarith
        dsimp [φ]; linarith
    have hgen := hw.2 z φ hφ_cd (by simp [φ]) hφ_min
    unfold generator at hgen
    have hd1 : deriv φ z = α := by
      have hlin : HasDerivAt (fun u : ℝ => u - z) 1 z := by
        have := (hasDerivAt_id z).sub (hasDerivAt_const z z); rwa [sub_zero] at this
      exact (((hasDerivAt_const z (w z)).add (hlin.const_mul α)).congr_deriv (by ring)).deriv
    rw [hσz, hd1] at hgen
    simp at hgen
    nlinarith

/-- Inf-convolution monotonicity from `z ∈ Z_+` to `r = inf (Z_- ∩ [z, b])` (or `b`). -/
lemma antitone_from_Zp {b σ_c w : ℝ → ℝ} {a' b' z r k : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hw : IsViscositySupersolution b σ_c w)
    (ha'z : a' < z) (hzr : z ≤ r) (hrb' : r < b')
    (hw_bd : ∀ y ∈ Set.Icc a' b', 0 ≤ w y ∧ w y ≤ k)
    (hno_Z0 : ∀ y ∈ Set.Icc a' b', ¬(σ_c y = 0 ∧ b y = 0))
    (hσz : σ_c z = 0) (hbz : 0 < b z)
    (hno_Zm : ∀ y ∈ Set.Ioo z r, ¬(σ_c y = 0 ∧ b y < 0)) :
    ∀ y ∈ Set.Icc z r, w y ≤ w z := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hzy
  · exact le_rfl
  have hk_nn : 0 ≤ k := (hw_bd z ⟨ha'z.le, (hzr.trans_lt hrb').le⟩).1.trans (hw_bd z ⟨ha'z.le, (hzr.trans_lt hrb').le⟩).2
  -- First prove w y' ≤ w z for every y' ∈ (z, r) via inf-convolution w_ε
  have hinner : ∀ y' ∈ Set.Ioo z r, w y' ≤ w z := by
    intro y' hy'
    have hstep_δ : ∀ δ : ℝ, 0 < δ → δ < y' - z → w y' ≤ w (z + δ) := by
      intro δ hδ hδ_lt
      let wε : ℝ → ℝ → ℝ := fun ε t => sInf ((fun u => w u + (t - u) ^ 2 / (2 * ε)) '' Set.Icc a' r)
      have hmin_ex : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Set.Icc a' r,
          ∃ u ∈ Set.Icc a' r, w u + (t - u) ^ 2 / (2 * ε) = wε ε t ∧
            ∀ v ∈ Set.Icc a' r, wε ε t ≤ w v + (t - v) ^ 2 / (2 * ε) := by
        intro ε hε t ht
        let g : ℝ → ℝ := fun u => w u + (t - u) ^ 2 / (2 * ε)
        have hg_lsc : LowerSemicontinuousOn g (Set.Icc a' r) :=
          (hw.1.lowerSemicontinuousOn _).add
            ((((continuous_const.sub continuous_id).pow 2).div_const (2 * ε)).continuousOn.lowerSemicontinuousOn)
        obtain ⟨u, hu_mem, hu_min⟩ := hg_lsc.exists_isMinOn ⟨t, ht⟩ isCompact_Icc
        have hbdd : BddBelow (g '' Set.Icc a' r) := ⟨g u, by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv⟩
        have heq : g u = sInf (g '' Set.Icc a' r) :=
          le_antisymm (le_csInf (⟨g u, ⟨u, hu_mem, rfl⟩⟩ : (g '' Set.Icc a' r).Nonempty) (by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv))
            (csInf_le hbdd ⟨u, hu_mem, rfl⟩)
        exact ⟨u, hu_mem, heq, fun v hv => by
          change g u = wε ε t at heq
          rw [← heq]; exact hu_min hv⟩
      have hstep_eps : ∀ ε : ℝ, 0 < ε →
          Real.sqrt (2 * (k + 1) * ε) < min δ (r - y') → wε ε y' ≤ wε ε (z + δ) := by
        intro ε hε hsqrt
        set R := Real.sqrt (2 * (k + 1) * ε)
        have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
        have hR_sq : R ^ 2 = 2 * (k + 1) * ε := Real.sq_sqrt (by positivity)
        have hquad : ∀ t ∈ Set.Ioo (z + R) (r - R), ∀ h : ℝ, 0 < h →
            wε ε (t + h) ≤ wε ε t + h ^ 2 / (2 * ε) := by
          intro t ht h hh
          have ht_mem : t ∈ Set.Icc a' r := ⟨by linarith [ht.1, ha'z, hR_pos], by linarith [ht.2, hR_pos]⟩
          obtain ⟨u, hu_mem, hu_eq, _⟩ := hmin_ex ε hε t ht_mem
          have hwt_le : wε ε t ≤ k := by
            obtain ⟨_, _, _, hle⟩ := hmin_ex ε hε t ht_mem
            have h1 := hle t ht_mem
            simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at h1
            exact h1.trans (hw_bd t ⟨ht_mem.1, ht_mem.2.trans hrb'.le⟩).2
          have htu_sq : (t - u) ^ 2 ≤ 2 * (k + 1) * ε := by
            have hwu_nn := (hw_bd u ⟨hu_mem.1, hu_mem.2.trans hrb'.le⟩).1
            have : (t - u) ^ 2 / (2 * ε) ≤ k + 1 := by linarith
            rw [div_le_iff₀ (by positivity)] at this; linarith
          have htu_abs : |t - u| ≤ R := by
            rw [← sq_le_sq₀ (abs_nonneg _) hR_pos.le, sq_abs, hR_sq]; exact htu_sq
          have hu_oo : u ∈ Set.Ioo z r := ⟨by linarith [(abs_le.mp htu_abs).2, ht.1],
            by linarith [(abs_le.mp htu_abs).1, ht.2]⟩
          -- Prove t ≤ u
          have htu_le : t ≤ u := by
            by_contra hlt; push Not at hlt
            by_cases hσu : σ_c u = 0
            · have hbu_ne : b u ≠ 0 := fun hb0 => hno_Z0 u ⟨hu_mem.1, hu_mem.2.trans hrb'.le⟩ ⟨hσu, hb0⟩
              have hbu_pos : 0 < b u := lt_of_le_of_ne (not_lt.mp fun hneg => hno_Zm u hu_oo ⟨hσu, hneg⟩) hbu_ne.symm
              let φ : ℝ → ℝ := fun x => wε ε t - (t - x) ^ 2 / (2 * ε)
              have hφ_cd : ContDiff ℝ 2 φ :=
                contDiff_const.sub (((contDiff_const.sub contDiff_id).pow 2).div_const (2 * ε))
              have hφ_min : IsLocalMin (fun x => w x - φ x) u := by
                rw [IsLocalMin, IsMinFilter]
                filter_upwards [isOpen_Ioo.mem_nhds (⟨ha'z.trans hu_oo.1, hu_oo.2⟩ : u ∈ Set.Ioo a' r)] with x hx
                obtain ⟨_, _, _, hle⟩ := hmin_ex ε hε t ht_mem
                have h1 := hle x ⟨hx.1.le, hx.2.le⟩
                dsimp [φ] at h1 ⊢; linarith
              have hgen := hw.2 u φ hφ_cd (by dsimp [φ]; linarith) hφ_min
              have hd1 : deriv φ u = (t - u) / ε := by
                have hlin : HasDerivAt (fun x : ℝ => t - x) (-1) u := by
                  have := (hasDerivAt_const u t).sub (hasDerivAt_id u); rwa [zero_sub] at this
                have h := (hasDerivAt_const u (wε ε t)).sub ((hlin.pow 2).div_const (2 * ε))
                exact (h.congr_deriv (by field_simp [hε.ne']; ring)).deriv
              unfold generator at hgen
              rw [hσu, hd1] at hgen
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero] at hgen
              have : 0 < (t - u) / ε := div_pos (sub_pos.mpr hlt) hε
              nlinarith
            · set SL : Set ℝ := {x ∈ Set.Icc z u | σ_c x = 0}
              set SR : Set ℝ := {x ∈ Set.Icc u r | σ_c x = 0} ∪ {r}
              set p' := sSup SL
              set q' := sInf SR
              have hSL_ne : SL.Nonempty := ⟨z, ⟨le_rfl, hu_oo.1.le⟩, hσz⟩
              have hSR_ne : SR.Nonempty := ⟨r, Or.inr rfl⟩
              have hp'_mem : p' ∈ SL :=
                (isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)).csSup_mem hSL_ne
                  ⟨u, fun _ hx => hx.1.2⟩
              have hq'_mem : q' ∈ SR :=
                ((isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)).union isClosed_singleton).csInf_mem hSR_ne
                  ⟨u, fun _ hx => by rcases hx with hx | rfl; exact hx.1.1; exact hu_oo.2.le⟩
              have hp'_lt : p' < u := lt_of_le_of_ne hp'_mem.1.2 fun heq => hσu (heq ▸ hp'_mem.2)
              have hu_lt_q' : u < q' := by
                rcases hq'_mem with hq | hq
                · exact lt_of_le_of_ne hq.1.1 fun heq => hσu (heq ▸ hq.2)
                · rw [hq]; exact hu_oo.2
              have hq'_le_r : q' ≤ r := by rcases hq'_mem with hq | hq; exact hq.1.2; rw [hq]
              have hσ_ne_g : ∀ x ∈ Set.Ioo p' q', σ_c x ≠ 0 := fun x hx hσx => by
                rcases le_total x u with hxu | hux
                · exact not_le_of_gt hx.1 (le_csSup ⟨u, fun _ hw => hw.1.2⟩ ⟨⟨hp'_mem.1.1.trans hx.1.le, hxu⟩, hσx⟩)
                · exact not_le_of_gt hx.2 (csInf_le ⟨u, fun _ hw => by rcases hw with hw | rfl; exact hw.1.1; exact hu_oo.2.le⟩
                    (Or.inl ⟨⟨hux, hx.2.le.trans hq'_le_r⟩, hσx⟩))
              have hbp'_pos : 0 < b p' := by
                have hne : b p' ≠ 0 := fun hb0 => hno_Z0 p' ⟨ha'z.le.trans hp'_mem.1.1, hp'_mem.1.2.trans (hu_oo.2.le.trans hrb'.le)⟩ ⟨hp'_mem.2, hb0⟩
                rcases eq_or_lt_of_le hp'_mem.1.1 with heq_p | hgt
                · rwa [← heq_p]
                · exact lt_of_le_of_ne (not_lt.mp fun hneg => hno_Zm p' ⟨hgt, hp'_mem.1.2.trans_lt hu_oo.2⟩ ⟨hp'_mem.2, hneg⟩) hne.symm
              have hw_anti : AntitoneOn w (Set.Ioo p' q') :=
                antitoneOn_of_Zp_left hb hσ hw
                  (fun x hx => (hw_bd x ⟨ha'z.le.trans (hp'_mem.1.1.trans hx.1.le), hx.2.le.trans (hq'_le_r.trans hrb'.le)⟩).1)
                  hp'_mem.2 hbp'_pos hσ_ne_g
              set u' : ℝ := (u + min q' t) / 2
              have hu'_gt : u < u' := by dsimp [u']; linarith [lt_min hu_lt_q' hlt]
              have hu'_lt_q : u' < q' := by dsimp [u']; linarith [min_le_left q' t]
              have hu'_lt_t : u' < t := by dsimp [u']; linarith [min_le_right q' t]
              have hwu' : w u' ≤ w u := hw_anti ⟨hp'_lt, hu_lt_q'⟩ ⟨hp'_lt.trans hu'_gt, hu'_lt_q⟩ hu'_gt.le
              have hsq_lt : (t - u') ^ 2 < (t - u) ^ 2 := by nlinarith
              obtain ⟨_, _, _, hle⟩ := hmin_ex ε hε t ht_mem
              have h1 := hle u' ⟨ha'z.le.trans (hu_oo.1.le.trans hu'_gt.le), hu'_lt_q.le.trans hq'_le_r⟩
              have hdiv_lt : (t - u') ^ 2 / (2 * ε) < (t - u) ^ 2 / (2 * ε) :=
                div_lt_div_of_pos_right hsq_lt (by positivity)
              linarith
          have hbdd_th : BddBelow ((fun v => w v + (t + h - v) ^ 2 / (2 * ε)) '' Set.Icc a' r) := by
            refine ⟨0, ?_⟩; rintro _ ⟨v, hv, rfl⟩
            exact add_nonneg (hw_bd v ⟨hv.1, hv.2.trans hrb'.le⟩).1 (by positivity)
          have hle_th : wε ε (t + h) ≤ w u + (t + h - u) ^ 2 / (2 * ε) :=
            csInf_le hbdd_th ⟨u, hu_mem, rfl⟩
          have hexp : (t + h - u) ^ 2 / (2 * ε) = (t - u) ^ 2 / (2 * ε) + (t - u) * h / ε + h ^ 2 / (2 * ε) := by
            field_simp [hε.ne']; ring
          have hneg : (t - u) * h / ε ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htu_le) hh.le) hε.le
          linarith
        -- Telescoping bound wε ε y' - wε ε (z + δ) ≤ (y' - (z + δ))² / (2 ε N) → 0
        have hdiff_N : ∀ N : ℕ, 0 < N →
            wε ε y' - wε ε (z + δ) ≤ (y' - (z + δ)) ^ 2 / (2 * ε * (N : ℝ)) := by
          intro N hN
          set step : ℝ := (y' - (z + δ)) / (N : ℝ)
          have hstep_pos : 0 < step := div_pos (by linarith) (Nat.cast_pos.mpr hN)
          have hsum : ∀ j : ℕ, j ≤ N →
              wε ε (z + δ + (j : ℝ) * step) - wε ε (z + δ) ≤ (j : ℝ) * (step ^ 2 / (2 * ε)) := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ih =>
              intro hj
              have hjt : z + δ + (j : ℝ) * step ∈ Set.Ioo (z + R) (r - R) := by
                have h1 : (j : ℝ) * step ≤ y' - (z + δ) := by
                  have hleN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
                  have := mul_le_mul_of_nonneg_right hleN hstep_pos.le
                  have hNstep : (N : ℝ) * step = y' - (z + δ) := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne'
                  linarith
                exact ⟨by linarith [min_le_left δ (r - y'), mul_nonneg (Nat.cast_nonneg j) hstep_pos.le],
                  by linarith [min_le_right δ (r - y')]⟩
              have hst := hquad (z + δ + (j : ℝ) * step) hjt step hstep_pos
              have heq_j : z + δ + ((j + 1 : ℕ) : ℝ) * step = z + δ + (j : ℝ) * step + step := by push_cast; ring
              rw [heq_j]; push_cast; linarith [ih (by omega)]
          have hN_eq : z + δ + (N : ℝ) * step = y' := by
            dsimp [step]; rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']; ring
          have hfin := hsum N le_rfl
          rw [hN_eq] at hfin
          refine hfin.trans_eq ?_
          dsimp [step]; field_simp [hε.ne', (Nat.cast_pos.mpr hN).ne']
        have hle_0 : wε ε y' - wε ε (z + δ) ≤ 0 := by
          apply le_of_forall_pos_le_add
          intro η hη
          obtain ⟨N, hN⟩ := exists_nat_gt ((y' - (z + δ)) ^ 2 / (2 * ε * η))
          have hN_pos : 0 < N := by
            by_contra h0; push Not at h0
            have hN0 : (N : ℝ) = 0 := by exact_mod_cast (Nat.eq_zero_of_le_zero h0)
            rw [hN0] at hN; linarith [show 0 ≤ (y' - (z + δ)) ^ 2 / (2 * ε * η) by positivity]
          have hbd := hdiff_N N hN_pos
          have hlt : (y' - (z + δ)) ^ 2 / (2 * ε * (N : ℝ)) ≤ η := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : (y' - (z + δ)) ^ 2 < (N : ℝ) * (2 * ε * η) := by
              rwa [div_lt_iff₀ (by positivity)] at hN
            linarith
          linarith
        linarith
      -- Let ε ↓ 0 to get w y' ≤ w (z + δ)
      by_contra hgt; push Not at hgt
      set η := (w y' - w (z + δ)) / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      obtain ⟨ρ, hρ, hρp⟩ := Metric.eventually_nhds_iff.mp (hw.1 y' (w (z + δ) + η) (by dsimp [η]; linarith))
      set ε_bd := min (min δ (r - y')) (ρ / 2)
      have hε_bd_pos : 0 < ε_bd := lt_min (lt_min hδ (sub_pos.mpr hy'.2)) (half_pos hρ)
      set ε := ε_bd ^ 2 / (4 * (k + 1))
      have hε_pos : 0 < ε := by positivity
      have hR_lt : Real.sqrt (2 * (k + 1) * ε) < ε_bd := by
        rw [Real.sqrt_lt' hε_bd_pos]
        dsimp [ε]; field_simp [show k + 1 ≠ 0 by linarith]; nlinarith
      have hmono_ε := hstep_eps ε hε_pos (hR_lt.trans_le (min_le_left _ _))
      have hwε_r : wε ε (z + δ) ≤ w (z + δ) := by
        have hzd_mem : z + δ ∈ Set.Icc a' r := ⟨by linarith [ha'z, hδ], by linarith [hδ_lt, hy'.2]⟩
        obtain ⟨_, _, _, hle⟩ := hmin_ex ε hε_pos (z + δ) hzd_mem
        simpa using hle (z + δ) hzd_mem
      obtain ⟨u, hu_mem, hu_eq, _⟩ := hmin_ex ε hε_pos y' ⟨by linarith, hy'.2.le⟩
      have hyu_sq : (y' - u) ^ 2 ≤ 2 * (k + 1) * ε := by
        have hwu_nn := (hw_bd u ⟨hu_mem.1, hu_mem.2.trans hrb'.le⟩).1
        have hzd_b : z + δ ∈ Set.Icc a' b' := ⟨by linarith [ha'z, hδ], by linarith [hδ_lt, hy'.2, hrb']⟩
        have hwε_le : wε ε y' ≤ k := by
          have := (hw_bd (z + δ) hzd_b).2
          linarith
        have : (y' - u) ^ 2 / (2 * ε) ≤ k + 1 := by linarith
        rw [div_le_iff₀ (by positivity)] at this; linarith
      have hyu_dist : dist u y' < ρ := by
        rw [Real.dist_eq, abs_sub_comm]
        have hle_R : |y' - u| ≤ Real.sqrt (2 * (k + 1) * ε) := by
          rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt (by positivity)]
          exact hyu_sq
        linarith [min_le_right (min δ (r - y')) (ρ / 2)]
      have hwu_gt : w (z + δ) + η < w u := hρp hyu_dist
      have hdiv_nn : 0 ≤ (y' - u) ^ 2 / (2 * ε) := by positivity
      dsimp [η] at hwu_gt; linarith
    -- Now use right_approach_le_of_Zp to send δ ↓ 0
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, ht_oo, ht_lt⟩ := right_approach_le_of_Zp hb hσ hw ha'z (hzr.trans_lt hrb') hw_bd hσz hbz
      hε (sub_pos.mpr hy'.1)
    have h1 := hstep_δ (t - z) (sub_pos.mpr ht_oo.1) (by linarith [ht_oo.2])
    rw [add_sub_cancel] at h1
    linarith
  rcases eq_or_lt_of_le hy.2 with heq_y | hlt
  · have heq_r : r = y := heq_y.symm
    subst heq_r
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ρ, hρ, hρp⟩ := Metric.eventually_nhds_iff.mp (hw.1 r (w r - ε) (by linarith))
    set y' := r - min (ρ / 2) ((r - z) / 2)
    have hy'_oo : y' ∈ Set.Ioo z r := ⟨by dsimp [y']; linarith [min_le_right (ρ / 2) ((r - z) / 2)],
      by dsimp [y']; linarith [lt_min (half_pos hρ) (half_pos (sub_pos.mpr hzy))]⟩
    have hy'_d : dist y' r < ρ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy'_oo.2)]
      dsimp [y']; linarith [min_le_left (ρ / 2) ((r - z) / 2)]
    linarith [hρp hy'_d, hinner y' hy'_oo]
  · exact hinner y ⟨hzy, hlt⟩

/-- Symmetric monotonicity to `z ∈ Z_-` from `l = sup (Z_+ ∩ [a, z])` (or `a`), via reflection. -/
lemma monotone_to_Zm {b σ_c w : ℝ → ℝ} {a' b' l z k : ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hw : IsViscositySupersolution b σ_c w)
    (ha'l : a' < l) (hlz : l ≤ z) (hzb' : z < b')
    (hw_bd : ∀ y ∈ Set.Icc a' b', 0 ≤ w y ∧ w y ≤ k)
    (hno_Z0 : ∀ y ∈ Set.Icc a' b', ¬(σ_c y = 0 ∧ b y = 0))
    (hσz : σ_c z = 0) (hbz : b z < 0)
    (hno_Zp : ∀ y ∈ Set.Ioo l z, ¬(σ_c y = 0 ∧ 0 < b y)) :
    ∀ y ∈ Set.Icc l z, w y ≤ w z := by
  have hb' : LipschitzWith Kb (fun x => -b (-x)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq, neg_sub_neg] using hb.dist_le_mul (-x) (-y)
  have hσ' : LipschitzWith Kσ (fun x => σ_c (-x)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq, neg_sub_neg] using hσ.dist_le_mul (-x) (-y)
  have hres := antitone_from_Zp hb' hσ' (isViscositySupersolution_reflect hw)
    (a' := -b') (b' := -a') (z := -z) (r := -l) (k := k)
    (by linarith) (by linarith) (by linarith)
    (fun y hy => hw_bd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (fun y hy ⟨h1, h2⟩ => hno_Z0 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨h1, by linarith⟩)
    (by simp [hσz]) (by simp [hbz])
    (fun y hy ⟨h1, h2⟩ => hno_Zp (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨h1, by linarith⟩)
  intro y hy
  simpa using hres (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-! ## Section 5: Bounded & full local supermartingale assembly and `OMA.solution` -/

/-- On an interval `[a, b]` strictly inside `[a', b']` avoiding `Z_0`, the truncated
viscosity supersolution `w x = min (v x - m) k` gives a supermartingale inequality
in `lintegral` form for the stopped diffusion. -/
lemma bounded_lintegral_supermartingale_on_Icc {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c v : ℝ → ℝ} {x₀ a' a b_hi b' m_val k : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hv : IsViscositySupersolution b σ_c v)
    (ha'a : a' < a) (hax₀ : a < x₀) (hx₀b : x₀ < b_hi) (hbb' : b_hi < b')
    (hno_Z0 : ∀ y ∈ Set.Icc a' b', ¬(σ_c y = 0 ∧ b y = 0))
    (hm_le : ∀ y ∈ Set.Icc a' b', m_val ≤ v y) (hk_nn : 0 ≤ k)
    {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA_m : MeasurableSet[F s] A) :
    let w : ℝ → ℝ := fun x => min (v x - m_val) k
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun u => X u ω))}
    let τ := hitClosedAfter N X (fun _ => 0) {y | y ≤ a ∨ b_hi ≤ y}
    ∫⁻ ω in A, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
      ∫⁻ ω in A, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
  intro w N τ
  have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
  have hcont_N : ∀ ω, ω ∉ N → Continuous (fun u => X u ω) := fun ω hω => (not_not.mp hω).2
  have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun u => X u ω) := by filter_upwards [hX.2.1] with ω h; exact h.2
  have hw_visc : IsViscositySupersolution b σ_c w := isViscositySupersolution_min_const hv m_val k
  have hw_meas : Measurable w := hw_visc.1.measurable
  have hw_bd : ∀ y ∈ Set.Icc a' b', 0 ≤ w y ∧ w y ≤ k := fun y hy =>
    ⟨le_min (sub_nonneg.mpr (hm_le y hy)) hk_nn, min_le_right _ _⟩
  have hτ_st : IsStoppingTime F τ :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
      (isClosed_Iic.union isClosed_Ici) ⟨a, Or.inl le_rfl⟩
  have hX_in_ab : ∀ ω, ω ∉ N → ∀ u : ℝ≥0, u ≤ stopVal τ u ω → X u ω ∈ Set.Icc a b_hi := fun ω hωN u hu => by
    obtain ⟨h0, hcont⟩ := not_not.mp hωN
    have hu_τ : (u : WithTop ℝ≥0) ≤ τ ω := by
      have hle := min_le_left (u : WithTop ℝ≥0) (τ ω)
      have hcoe : WithTop.some (stopVal τ u ω) = min (u : WithTop ℝ≥0) (τ ω) := by
        unfold stopVal
        cases h : min (u : WithTop ℝ≥0) (τ ω) with
        | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top u) hle).elim
        | coe v => rfl
      exact (WithTop.coe_le_coe.mpr hu).trans (hcoe.trans_le (min_le_right _ _))
    constructor
    · by_contra hlt; push Not at hlt
      have h0ge : a ≤ X 0 ω := by rw [h0]; exact hax₀.le
      obtain ⟨r, ⟨_, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) (bot_le : (0 : ℝ≥0) ≤ u) hcont.continuousOn
        ⟨hlt.le, h0ge⟩
      have hτr : τ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inl hrr.le)
      have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_τ.trans hτr))
      rw [hru] at hrr; linarith
    · by_contra hgt; push Not at hgt
      have h0le : X 0 ω ≤ b_hi := by rw [h0]; exact hx₀b.le
      obtain ⟨r, ⟨_, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) (bot_le : (0 : ℝ≥0) ≤ u) hcont.continuousOn
        ⟨h0le, hgt.le⟩
      have hτr : τ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inr hrr.ge)
      have hru : r = u := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_τ.trans hτr))
      rw [hru] at hrr; linarith
  have hX_stop_in : ∀ ω, ω ∉ N → ∀ u : ℝ≥0, X (stopVal τ u ω) ω ∈ Set.Icc a b_hi := fun ω hωN u => by
    obtain ⟨h0, hcont⟩ := not_not.mp hωN
    set v := stopVal τ u ω
    have hv_τ : (v : WithTop ℝ≥0) ≤ τ ω := by
      have hle := min_le_left (u : WithTop ℝ≥0) (τ ω)
      have hcoe : WithTop.some v = min (u : WithTop ℝ≥0) (τ ω) := by
        show WithTop.some ((min (u : WithTop ℝ≥0) (τ ω)).untopD u) = _
        cases h : min (u : WithTop ℝ≥0) (τ ω) with
        | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top u) hle).elim
        | coe r => rfl
      exact hcoe.trans_le (min_le_right _ _)
    constructor
    · by_contra hlt; push Not at hlt
      have h0ge : a ≤ X 0 ω := by rw [h0]; exact hax₀.le
      obtain ⟨r, ⟨_, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun w => X w ω) (bot_le : (0 : ℝ≥0) ≤ v) hcont.continuousOn
        ⟨hlt.le, h0ge⟩
      have hτr : τ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inl hrr.le)
      have hrv : r = v := le_antisymm hr2 (WithTop.coe_le_coe.mp (hv_τ.trans hτr))
      rw [hrv] at hrr; linarith
    · by_contra hgt; push Not at hgt
      have h0le : X 0 ω ≤ b_hi := by rw [h0]; exact hx₀b.le
      obtain ⟨r, ⟨_, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun w => X w ω) (bot_le : (0 : ℝ≥0) ≤ v) hcont.continuousOn
        ⟨h0le, hgt.le⟩
      have hτr : τ ω ≤ (r : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inr hrr.ge)
      have hrv : r = v := le_antisymm hr2 (WithTop.coe_le_coe.mp (hv_τ.trans hτr))
      rw [hrv] at hrr; linarith
  -- Pointwise trap inequality: if ω satisfies both one-way barriers and X u₀ ω ∈ Z_+ ∩ [a, b_hi],
  -- then w(X u₁ ω) ≤ w(X u₀ ω) for all u₁ ≥ u₀ with X u₁ ω ∈ [a, b_hi] (in particular u₁ = stopVal τ t ω)
  have htrap_Zp' : ∀ ω,
      (∀ z, σ_c z = 0 → 0 < b z → ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → z ≤ X u₁ ω → z ≤ X u₂ ω) →
      (∀ z, σ_c z = 0 → b z < 0 → ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → X u₁ ω ≤ z → X u₂ ω ≤ z) →
      Continuous (fun u => X u ω) →
      ∀ u₀ u₁ : ℝ≥0, u₀ ≤ u₁ → X u₀ ω ∈ Set.Icc a b_hi → X u₁ ω ∈ Set.Icc a b_hi →
      σ_c (X u₀ ω) = 0 → 0 < b (X u₀ ω) → w (X u₁ ω) ≤ w (X u₀ ω) := by
    intro ω hbl hbr hcont u₀ u₁ hu01 hmem0 hmem1 hσ0 hb0
    set z := X u₀ ω
    have hge_z : z ≤ X u₁ ω := hbl z hσ0 hb0 u₀ u₁ hu01 le_rfl
    set SR : Set ℝ := {y ∈ Set.Icc z b_hi | σ_c y = 0 ∧ b y < 0} ∪ {b_hi}
    set r := sInf SR
    have hSR_ne : SR.Nonempty := ⟨b_hi, Or.inr rfl⟩
    have hSR_bdd : BddBelow SR := ⟨z, fun y hy => by rcases hy with hy | rfl; exact hy.1.1; exact hmem0.2⟩
    have hzr : z ≤ r := le_csInf hSR_ne fun y hy => by rcases hy with hy | rfl; exact hy.1.1; exact hmem0.2
    have hrb_hi : r ≤ b_hi := csInf_le hSR_bdd (Or.inr rfl)
    have hno_Zm : ∀ y ∈ Set.Ioo z r, ¬(σ_c y = 0 ∧ b y < 0) := fun y hy hZm =>
      not_le_of_gt hy.2 (csInf_le hSR_bdd (Or.inl ⟨⟨hy.1.le, hy.2.le.trans hrb_hi⟩, hZm⟩))
    have hle_r : X u₁ ω ≤ r := by
      by_contra hgt; push Not at hgt
      have hSr_lt : r < b_hi := hgt.trans_le hmem1.2
      have hr_cl : r ∈ closure ({y ∈ Set.Icc z b_hi | σ_c y = 0 ∧ b y < 0}) := by
        by_contra hnot
        obtain ⟨δ, hδ, hδp⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl r hnot
        have hlt_r : r < min b_hi (r + δ / 2) := lt_min hSr_lt (by linarith)
        obtain ⟨y, hySR, hylt⟩ := exists_lt_of_csInf_lt hSR_ne hlt_r
        rcases hySR with hy | hyb
        · have hyd : dist y r < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSR_bdd (Or.inl hy)))]
            linarith [min_le_right b_hi (r + δ / 2)]
          exact hδp hyd (subset_closure hy)
        · rw [hyb] at hylt; exact not_lt_of_ge (min_le_left b_hi _) hylt
      have hr_mem : r ∈ Set.Icc z b_hi ∧ σ_c r = 0 ∧ b r ≤ 0 := by
        have hsub : {y ∈ Set.Icc z b_hi | σ_c y = 0 ∧ b y < 0} ⊆
            {y : ℝ | y ∈ Set.Icc z b_hi ∧ σ_c y = 0 ∧ b y ≤ 0} :=
          fun y hy => ⟨hy.1, hy.2.1, hy.2.2.le⟩
        have hcl : IsClosed {y : ℝ | y ∈ Set.Icc z b_hi ∧ σ_c y = 0 ∧ b y ≤ 0} :=
          isClosed_Icc.inter ((isClosed_eq hσ.continuous continuous_const).inter
            (isClosed_le hb.continuous continuous_const))
        exact closure_minimal hsub hcl hr_cl
      have hr_neg : b r < 0 := lt_of_le_of_ne hr_mem.2.2 fun hb0' =>
        hno_Z0 r ⟨ha'a.le.trans (hmem0.1.trans hr_mem.1.1), hr_mem.1.2.trans hbb'.le⟩ ⟨hr_mem.2.1, hb0'⟩
      obtain ⟨u₂, ⟨_, hu22⟩, hu2r⟩ := intermediate_value_Icc (f := fun v => X v ω) hu01 hcont.continuousOn
        ⟨hr_mem.1.1, hgt.le⟩
      have := hbr r hr_mem.2.1 hr_neg u₂ u₁ hu22 hu2r.le
      linarith
    exact antitone_from_Zp hb hσ hw_visc (ha'a.trans_le hmem0.1) hzr (hrb_hi.trans_lt hbb')
      hw_bd hno_Z0 hσ0 hb0 hno_Zm (X u₁ ω) ⟨hge_z, hle_r⟩
  have htrap_Zm' : ∀ ω,
      (∀ z, σ_c z = 0 → 0 < b z → ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → z ≤ X u₁ ω → z ≤ X u₂ ω) →
      (∀ z, σ_c z = 0 → b z < 0 → ∀ u₁ u₂ : ℝ≥0, u₁ ≤ u₂ → X u₁ ω ≤ z → X u₂ ω ≤ z) →
      Continuous (fun u => X u ω) →
      ∀ u₀ u₁ : ℝ≥0, u₀ ≤ u₁ → X u₀ ω ∈ Set.Icc a b_hi → X u₁ ω ∈ Set.Icc a b_hi →
      σ_c (X u₀ ω) = 0 → b (X u₀ ω) < 0 → w (X u₁ ω) ≤ w (X u₀ ω) := by
    intro ω hbl hbr hcont u₀ u₁ hu01 hmem0 hmem1 hσ0 hb0
    set z := X u₀ ω
    have hle_z : X u₁ ω ≤ z := hbr z hσ0 hb0 u₀ u₁ hu01 le_rfl
    set SL : Set ℝ := {y ∈ Set.Icc a z | σ_c y = 0 ∧ 0 < b y} ∪ {a}
    set l := sSup SL
    have hSL_ne : SL.Nonempty := ⟨a, Or.inr rfl⟩
    have hSL_bdd : BddAbove SL := ⟨z, fun y hy => by rcases hy with hy | rfl; exact hy.1.2; exact hmem0.1⟩
    have hlz : l ≤ z := csSup_le hSL_ne fun y hy => by rcases hy with hy | rfl; exact hy.1.2; exact hmem0.1
    have ha_l : a ≤ l := le_csSup hSL_bdd (Or.inr rfl)
    have hno_Zp : ∀ y ∈ Set.Ioo l z, ¬(σ_c y = 0 ∧ 0 < b y) := fun y hy hZp =>
      not_le_of_gt hy.1 (le_csSup hSL_bdd (Or.inl ⟨⟨ha_l.trans hy.1.le, hy.2.le⟩, hZp⟩))
    have hge_l : l ≤ X u₁ ω := by
      by_contra hlt; push Not at hlt
      have ha_lt_l : a < l := hmem1.1.trans_lt hlt
      have hl_cl : l ∈ closure ({y ∈ Set.Icc a z | σ_c y = 0 ∧ 0 < b y}) := by
        by_contra hnot
        obtain ⟨δ, hδ, hδp⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl l hnot
        have hlt_l : max a (l - δ / 2) < l := max_lt ha_lt_l (by linarith)
        obtain ⟨y, hySL, hylt⟩ := exists_lt_of_lt_csSup hSL_ne hlt_l
        rcases hySL with hy | hya
        · have hyd : dist y l < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hSL_bdd (Or.inl hy)))]
            linarith [le_max_right a (l - δ / 2)]
          exact hδp hyd (subset_closure hy)
        · rw [hya] at hylt; exact not_lt_of_ge (le_max_left a _) hylt
      have hl_mem : l ∈ Set.Icc a z ∧ σ_c l = 0 ∧ 0 ≤ b l := by
        have hsub : {y ∈ Set.Icc a z | σ_c y = 0 ∧ 0 < b y} ⊆
            {y : ℝ | y ∈ Set.Icc a z ∧ σ_c y = 0 ∧ 0 ≤ b y} :=
          fun y hy => ⟨hy.1, hy.2.1, hy.2.2.le⟩
        have hcl : IsClosed {y : ℝ | y ∈ Set.Icc a z ∧ σ_c y = 0 ∧ 0 ≤ b y} :=
          isClosed_Icc.inter ((isClosed_eq hσ.continuous continuous_const).inter
            (isClosed_le continuous_const hb.continuous))
        exact closure_minimal hsub hcl hl_cl
      have hl_pos : 0 < b l := lt_of_le_of_ne hl_mem.2.2 fun hb0' =>
        hno_Z0 l ⟨ha'a.le.trans hl_mem.1.1, hl_mem.1.2.trans (hmem0.2.trans hbb'.le)⟩ ⟨hl_mem.2.1, hb0'.symm⟩
      obtain ⟨u₂, ⟨_, hu22⟩, hu2l⟩ := intermediate_value_Icc' (f := fun v => X v ω) hu01 hcont.continuousOn
        ⟨hlt.le, hl_mem.1.2⟩
      have := hbl l hl_mem.2.1 hl_pos u₂ u₁ hu22 hu2l.ge
      linarith
    exact monotone_to_Zm hb hσ hw_visc (ha'a.trans_le ha_l) hlz (hmem0.2.trans_lt hbb')
      hw_bd hno_Z0 hσ0 hb0 hno_Zp (X u₁ ω) ⟨hge_l, hle_z⟩
  -- Connected components of U = Ioo a b_hi ∩ {σ_c ≠ 0}
  let U : Set ℝ := Set.Ioo a b_hi ∩ {y | σ_c y ≠ 0}
  let compL : ℝ → ℝ := fun x => sSup ({y ∈ Set.Icc a x | σ_c y = 0} ∪ {a})
  let compR : ℝ → ℝ := fun x => sInf ({y ∈ Set.Icc x b_hi | σ_c y = 0} ∪ {b_hi})
  let G : Set (ℝ × ℝ) := (fun x => (compL x, compR x)) '' U
  have hcomp_spec : ∀ x ∈ U,
      compL x < x ∧ x < compR x ∧ a ≤ compL x ∧ compR x ≤ b_hi ∧
      (compL x = a ∨ σ_c (compL x) = 0) ∧ (compR x = b_hi ∨ σ_c (compR x) = 0) ∧
      (∀ y ∈ Set.Ioo (compL x) (compR x), σ_c y ≠ 0) := by
    intro x ⟨hx_oo, hx_σ⟩
    set SL : Set ℝ := {y ∈ Set.Icc a x | σ_c y = 0} ∪ {a}
    set SR : Set ℝ := {y ∈ Set.Icc x b_hi | σ_c y = 0} ∪ {b_hi}
    have hSL_cl : IsClosed SL := (isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)).union isClosed_singleton
    have hSR_cl : IsClosed SR := (isClosed_Icc.inter (isClosed_eq hσ.continuous continuous_const)).union isClosed_singleton
    have hp_mem : compL x ∈ SL := hSL_cl.csSup_mem ⟨a, Or.inr rfl⟩ ⟨x, fun y hy => by rcases hy with hy | rfl; exact hy.1.2; exact hx_oo.1.le⟩
    have hq_mem : compR x ∈ SR := hSR_cl.csInf_mem ⟨b_hi, Or.inr rfl⟩ ⟨x, fun y hy => by rcases hy with hy | rfl; exact hy.1.1; exact hx_oo.2.le⟩
    have hpl : compL x < x := by
      rcases hp_mem with h | h
      · exact lt_of_le_of_ne h.1.2 fun heq => hx_σ (heq ▸ h.2)
      · rw [h]; exact hx_oo.1
    have hqr : x < compR x := by
      rcases hq_mem with h | h
      · exact lt_of_le_of_ne h.1.1 fun heq => hx_σ (heq ▸ h.2)
      · rw [h]; exact hx_oo.2
    have ha_p : a ≤ compL x := by rcases hp_mem with h | h; exact h.1.1; rw [h]
    have hq_b : compR x ≤ b_hi := by rcases hq_mem with h | h; exact h.1.2; rw [h]
    refine ⟨hpl, hqr, ha_p, hq_b, ?_, ?_, fun y hy hσy => ?_⟩
    · rcases hp_mem with h | h; exact Or.inr h.2; exact Or.inl h
    · rcases hq_mem with h | h; exact Or.inr h.2; exact Or.inl h
    · rcases le_total y x with hyx | hxy
      · exact not_le_of_gt hy.1 (le_csSup ⟨x, fun w hw => by rcases hw with hw | rfl; exact hw.1.2; exact hx_oo.1.le⟩
          (Or.inl ⟨⟨ha_p.trans hy.1.le, hyx⟩, hσy⟩))
      · exact not_le_of_gt hy.2 (csInf_le ⟨x, fun w hw => by rcases hw with hw | rfl; exact hw.1.1; exact hx_oo.2.le⟩
          (Or.inl ⟨⟨hxy, hy.2.le.trans hq_b⟩, hσy⟩))
  have hG_disj : Pairwise (Function.onFun Disjoint fun g : G => Set.Ioo g.1.1 g.1.2) := by
    rintro ⟨⟨p₁, q₁⟩, x₁, hx₁, h1⟩ ⟨⟨p₂, q₂⟩, x₂, hx₂, h2⟩ hne
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hs1 := hcomp_spec x₁ hx₁; have hs2 := hcomp_spec x₂ hx₂
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have heq_p : compL x₁ = compL x₂ := by
      by_contra hnp
      rcases lt_or_gt_of_ne hnp with hlt | hgt
      · have hσ2 : σ_c (compL x₂) = 0 := hs2.2.2.2.2.1.resolve_left fun heq => by linarith [hs1.2.2.1]
        exact hs1.2.2.2.2.2.2 (compL x₂) ⟨hlt, hy2.1.trans hy1.2⟩ hσ2
      · have hσ1 : σ_c (compL x₁) = 0 := hs1.2.2.2.2.1.resolve_left fun heq => by linarith [hs2.2.2.1]
        exact hs2.2.2.2.2.2.2 (compL x₁) ⟨hgt, hy1.1.trans hy2.2⟩ hσ1
    have heq_q : compR x₁ = compR x₂ := by
      by_contra hnq
      rcases lt_or_gt_of_ne hnq with hlt | hgt
      · have hσ1 : σ_c (compR x₁) = 0 := hs1.2.2.2.2.2.1.resolve_left fun heq => by linarith [hs2.2.2.2.1]
        exact hs2.2.2.2.2.2.2 (compR x₁) ⟨by linarith [hy1.1, hy2.2, heq_p], hlt⟩ hσ1
      · have hσ2 : σ_c (compR x₂) = 0 := hs2.2.2.2.2.2.1.resolve_left fun heq => by linarith [hs1.2.2.2.1]
        exact hs1.2.2.2.2.2.2 (compR x₂) ⟨by linarith [hy1.1, hy2.2, heq_p], hgt⟩ hσ2
    exact hne (Subtype.ext (Prod.ext heq_p heq_q))
  have hG_cnt : Countable G := by
    have hq_ex : ∀ g : G, ∃ q : ℚ, g.1.1 < (q : ℝ) ∧ (q : ℝ) < g.1.2 := fun ⟨⟨p, q⟩, x, hx, heq⟩ => by
      have h1 := Prod.mk.inj heq; have hs := hcomp_spec x hx
      exact exists_rat_btwn (by linarith [hs.1, hs.2.1, h1.1, h1.2])
    choose f hf using hq_ex
    have hinj : Function.Injective f := fun g₁ g₂ hfeq => by
      by_contra hne
      have hd := hG_disj hne
      exact Set.disjoint_left.mp hd (hf g₁) (by rw [hfeq]; exact hf g₂)
    exact Function.Injective.countable hinj
  have : Countable G := hG_cnt
  -- Partition A (up to N) into: A_stop, A_zp, A_zm, and {A_g | g : G}
  let A_stop : Set Ω := A ∩ {ω | τ ω ≤ (s : WithTop ℝ≥0)}
  let A_live : Set Ω := A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}
  let A_zp : Set Ω := A_live ∩ {ω | σ_c (X s ω) = 0 ∧ 0 < b (X s ω)}
  let A_zm : Set Ω := A_live ∩ {ω | σ_c (X s ω) = 0 ∧ b (X s ω) < 0}
  let A_gap : G → Set Ω := fun g => A_live ∩ {ω | X s ω ∈ Set.Ioo g.1.1 g.1.2}
  have hA_stop_m : MeasurableSet A_stop := F.le s _ (hA_m.inter (hτ_st s))
  have hA_live_m : MeasurableSet[F s] A_live := by
    have hlt_eq : A_live = A ∩ {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
      ext ω; simp only [A_live, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hlt_eq]; exact hA_m.inter (hτ_st s).compl
  have hA_zp_m : MeasurableSet A_zp := by
    have h1 : MeasurableSet[F s] {ω | σ_c (X s ω) = 0} :=
      (isClosed_eq hσ.continuous continuous_const).measurableSet.preimage (hX.1 s)
    have h2 : MeasurableSet[F s] {ω | 0 < b (X s ω)} :=
      isOpen_Ioi.measurableSet.preimage (hb.continuous.measurable.comp (hX.1 s))
    exact F.le s _ (hA_live_m.inter (h1.inter h2))
  have hA_zm_m : MeasurableSet A_zm := by
    have h1 : MeasurableSet[F s] {ω | σ_c (X s ω) = 0} :=
      (isClosed_eq hσ.continuous continuous_const).measurableSet.preimage (hX.1 s)
    have h2 : MeasurableSet[F s] {ω | b (X s ω) < 0} :=
      isOpen_Iio.measurableSet.preimage (hb.continuous.measurable.comp (hX.1 s))
    exact F.le s _ (hA_live_m.inter (h1.inter h2))
  have hA_gap_m : ∀ g : G, MeasurableSet[F s] (A_gap g) := fun g =>
    hA_live_m.inter (isOpen_Ioo.measurableSet.preimage (hX.1 s))
  -- Inequality on A_stop (equality!)
  have hI_stop : ∫⁻ ω in A_stop, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
      ∫⁻ ω in A_stop, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
    refine le_of_eq (setLIntegral_congr_fun hA_stop_m fun ω hω => ?_)
    have h1 : stopVal τ t ω = stopVal τ s ω := by
      have hle : τ ω ≤ (s : WithTop ℝ≥0) := hω.2
      unfold stopVal
      cases hτw : τ ω with
      | top => rw [hτw] at hle; exact (not_le_of_gt (WithTop.coe_lt_top s) hle).elim
      | coe u =>
        have hut : (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := (hτw ▸ hle).trans (WithTop.coe_le_coe.mpr hst)
        have hus : (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := hτw ▸ hle
        rw [min_eq_right hut, min_eq_right hus, WithTop.untopD_coe, WithTop.untopD_coe]
    rw [h1]
  -- Inequality on A_zp (pointwise a.s. via htrap_Zp'!)
  have hI_zp : ∫⁻ ω in A_zp, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
      ∫⁻ ω in A_zp, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
    refine lintegral_mono_ae ?_
    rw [MeasureTheory.ae_restrict_iff' hA_zp_m]
    filter_upwards [hX.2.1, one_way_barrier_left hcomplete hb hσ hX,
      one_way_barrier_right hcomplete hb hσ hX] with ω hω hbl hbr hωA
    have hωN : ω ∉ N := not_not.mpr hω
    have hst_eq : stopVal τ s ω = s := stopVal_eq_self_of_le τ hωA.1.2.le
    rw [hst_eq]
    have hs_le_t : s ≤ stopVal τ t ω := by
      have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
        le_min (WithTop.coe_le_coe.mpr hst) hωA.1.2.le
      have h2 := min_le_left (t : WithTop ℝ≥0) (τ ω)
      unfold stopVal
      cases h : min (t : WithTop ℝ≥0) (τ ω) with
      | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
      | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
    exact ENNReal.ofReal_le_ofReal (htrap_Zp' ω hbl hbr hω.2 s (stopVal τ t ω) hs_le_t
      (hst_eq ▸ hX_stop_in ω hωN s) (hX_stop_in ω hωN t) hωA.2.1 hωA.2.2)
  -- Inequality on A_zm (pointwise a.s. via htrap_Zm'!)
  have hI_zm : ∫⁻ ω in A_zm, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
      ∫⁻ ω in A_zm, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
    refine lintegral_mono_ae ?_
    rw [MeasureTheory.ae_restrict_iff' hA_zm_m]
    filter_upwards [hX.2.1, one_way_barrier_left hcomplete hb hσ hX,
      one_way_barrier_right hcomplete hb hσ hX] with ω hω hbl hbr hωA
    have hωN : ω ∉ N := not_not.mpr hω
    have hst_eq : stopVal τ s ω = s := stopVal_eq_self_of_le τ hωA.1.2.le
    rw [hst_eq]
    have hs_le_t : s ≤ stopVal τ t ω := by
      have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
        le_min (WithTop.coe_le_coe.mpr hst) hωA.1.2.le
      have h2 := min_le_left (t : WithTop ℝ≥0) (τ ω)
      unfold stopVal
      cases h : min (t : WithTop ℝ≥0) (τ ω) with
      | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
      | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
    exact ENNReal.ofReal_le_ofReal (htrap_Zm' ω hbl hbr hω.2 s (stopVal τ t ω) hs_le_t
      (hst_eq ▸ hX_stop_in ω hωN s) (hX_stop_in ω hωN t) hωA.2.1 hωA.2.2)
  -- Inequality on each gap A_gap g
  have hI_gap : ∀ g : G, ∫⁻ ω in A_gap g, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
      ∫⁻ ω in A_gap g, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
    rintro ⟨⟨p, q⟩, x, hx, heq⟩
    have h1 := Prod.mk.inj heq
    have hs := hcomp_spec x hx
    have hpq : p < q := by linarith [hs.1, hs.2.1, h1.1, h1.2]
    have hap : a ≤ p := h1.1 ▸ hs.2.2.1
    have hqb : q ≤ b_hi := h1.2 ▸ hs.2.2.2.1
    have hp_end : p = a ∨ σ_c p = 0 := h1.1 ▸ hs.2.2.2.2.1
    have hq_end : q = b_hi ∨ σ_c q = 0 := h1.2 ▸ hs.2.2.2.2.2.1
    have hσ_ne : ∀ y ∈ Set.Ioo p q, σ_c y ≠ 0 := by rw [← h1.1, ← h1.2]; exact hs.2.2.2.2.2.2
    let ρg := hitClosedAfter N X (fun _ => (s : WithTop ℝ≥0)) {y | y ≤ p ∨ q ≤ y}
    have hρg_st : IsStoppingTime F ρg :=
      hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F s)
        (isClosed_Iic.union isClosed_Ici) ⟨p, Or.inl le_rfl⟩
    have hAg_ms : MeasurableSet (A_gap ⟨(p, q), x, hx, heq⟩) := F.le s _ (hA_gap_m ⟨(p, q), x, hx, heq⟩)
    -- Step 1: pointwise a.s. w(X (stopVal τ t)) ≤ w(X (stopVal ρg t))
    have hpw_gap : ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X (stopVal τ t ω) ω)) ∂μ ≤
        ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X (stopVal ρg t ω) ω)) ∂μ := by
      refine lintegral_mono_ae ?_
      rw [MeasureTheory.ae_restrict_iff' hAg_ms]
      filter_upwards [hX.2.1, one_way_barrier_left hcomplete hb hσ hX,
        one_way_barrier_right hcomplete hb hσ hX] with ω hω hbl hbr hωA
      have hωN : ω ∉ N := not_not.mpr hω
      have hρ_le_τ : ρg ω ≤ τ ω := by
        cases hτw : τ ω with
        | top => exact le_top
        | coe u =>
          have hsu : (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := by rw [← hτw]; exact hωA.1.2.le
          have hhit : X u ω ≤ a ∨ b_hi ≤ X u ω := by
            have hmem_t : X ((τ ω).untopD u) ω ≤ a ∨ b_hi ≤ X ((τ ω).untopD u) ω :=
              hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici) hωN hω.2 (show τ ω ≤ (u : WithTop ℝ≥0) from hτw.le)
            have hu_eq : (τ ω).untopD u = u := by rw [hτw, WithTop.untopD_coe]
            rwa [hu_eq] at hmem_t
          refine hitClosedAfter_le_of_mem hωN hsu ?_
          rcases hhit with h1' | h2'
          · exact Or.inl (h1'.trans hap)
          · exact Or.inr (hqb.trans h2')
      by_cases ht_ρ : (t : WithTop ℝ≥0) ≤ ρg ω
      · have hτt : (t : WithTop ℝ≥0) ≤ τ ω := ht_ρ.trans hρ_le_τ
        rw [stopVal_eq_self_of_le τ hτt, stopVal_eq_self_of_le ρg ht_ρ]
      · push Not at ht_ρ
        set u₀ := stopVal ρg t ω
        have hu₀_eq : u₀ = (ρg ω).untopD t := by
          change (min (t : WithTop ℝ≥0) (ρg ω)).untopD t = (ρg ω).untopD t
          rw [min_eq_right ht_ρ.le]
        have hu₀_le : u₀ ≤ stopVal τ t ω := by
          have hmin := min_le_min_left (t : WithTop ℝ≥0) hρ_le_τ
          have hle2 := min_le_left (t : WithTop ℝ≥0) (τ ω)
          dsimp [u₀]; unfold stopVal
          cases hi : min (t : WithTop ℝ≥0) (ρg ω) with
          | top =>
            have : min (t : WithTop ℝ≥0) (τ ω) = ⊤ := top_le_iff.mp (hi ▸ hmin)
            rw [this] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
          | coe vi =>
            cases hj : min (t : WithTop ℝ≥0) (τ ω) with
            | top => rw [hj] at hle2; exact (not_le_of_gt (WithTop.coe_lt_top t) hle2).elim
            | coe vj => rw [hi, hj] at hmin; exact WithTop.coe_le_coe.mp (show WithTop.some vi ≤ WithTop.some vj from hmin)
        have hs_u₀ : s ≤ u₀ := by
          have h1 : (s : WithTop ℝ≥0) ≤ ρg ω := le_hitClosedAfter hωN
          rw [hu₀_eq]
          cases hrw : ρg ω with
          | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
          | coe v => rw [hrw] at h1; exact WithTop.coe_le_coe.mp h1
        have hX_pq : X u₀ ω = p ∨ X u₀ ω = q := by
          have hhit : X u₀ ω ≤ p ∨ q ≤ X u₀ ω := by
            rw [hu₀_eq]; exact hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici) hωN hω.2 ht_ρ.le
          have hbdd : X u₀ ω ∈ Set.Icc p q := by
            have hu₀_ρ : (u₀ : WithTop ℝ≥0) ≤ ρg ω := by
              rw [hu₀_eq]
              cases hrw : ρg ω with
              | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
              | coe v => simp only [WithTop.untopD_coe, WithTop.coe_le_coe]; exact le_rfl
            constructor
            · by_contra hlt; push Not at hlt
              obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) hs_u₀ hω.2.continuousOn
                ⟨hlt.le, hωA.2.1.le⟩
              have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
                hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inl (show X r ω ≤ p from hrr.le))
              have hru : r = u₀ := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu₀_ρ.trans hρr))
              rw [hru] at hrr; linarith
            · by_contra hgt; push Not at hgt
              obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) hs_u₀ hω.2.continuousOn
                ⟨hωA.2.2.le, hgt.le⟩
              have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
                hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inr (show q ≤ X r ω from hrr.ge))
              have hru : r = u₀ := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu₀_ρ.trans hρr))
              rw [hru] at hrr; linarith
          rcases hhit with h1' | h2'
          · exact Or.inl (le_antisymm h1' hbdd.1)
          · exact Or.inr (le_antisymm hbdd.2 h2')
        apply ENNReal.ofReal_le_ofReal
        rcases hX_pq with hXp | hXq
        · rcases hp_end with hpa | hσp
          · have hτ_le_u₀ : τ ω ≤ (u₀ : WithTop ℝ≥0) :=
              hitClosedAfter_le_of_mem hωN bot_le (Or.inl (by linarith))
            have hτt_eq : stopVal τ t ω = u₀ := by
              have hu₀_t : (u₀ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
                have hle := min_le_left (t : WithTop ℝ≥0) (ρg ω)
                rw [hu₀_eq]
                cases hrw : ρg ω with
                | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
                | coe v => simp only [WithTop.untopD_coe]; rw [hrw] at ht_ρ; exact ht_ρ.le
              have heq_t : min (t : WithTop ℝ≥0) (τ ω) = (u₀ : WithTop ℝ≥0) := by
                have h1 : (u₀ : WithTop ℝ≥0) = ρg ω := by
                  rw [hu₀_eq]
                  cases hrw : ρg ω with
                  | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
                  | coe v => rfl
                exact le_antisymm (min_le_of_right_le hτ_le_u₀) (le_min hu₀_t (h1 ▸ hρ_le_τ))
              unfold stopVal; rw [heq_t, WithTop.untopD_coe]
            rw [hτt_eq]
          · have hbp_ne : b p ≠ 0 := fun hb0 => hno_Z0 p ⟨ha'a.le.trans hap, (hpq.le.trans hqb).trans hbb'.le⟩ ⟨hσp, hb0⟩
            have hmem_p : X u₀ ω ∈ Set.Icc a b_hi := by rw [hXp]; exact ⟨hap, hpq.le.trans hqb⟩
            rcases lt_or_gt_of_ne hbp_ne with hbn | hbp
            · exact htrap_Zm' ω hbl hbr hω.2 u₀ (stopVal τ t ω) hu₀_le
                hmem_p (hX_stop_in ω hωN t) (hXp ▸ hσp) (hXp ▸ hbn)
            · exact htrap_Zp' ω hbl hbr hω.2 u₀ (stopVal τ t ω) hu₀_le
                hmem_p (hX_stop_in ω hωN t) (hXp ▸ hσp) (hXp ▸ hbp)
        · rcases hq_end with hqb' | hσq
          · have hτ_le_u₀ : τ ω ≤ (u₀ : WithTop ℝ≥0) :=
              hitClosedAfter_le_of_mem hωN bot_le (Or.inr (by linarith))
            have hτt_eq : stopVal τ t ω = u₀ := by
              have hu₀_t : (u₀ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
                rw [hu₀_eq]
                cases hrw : ρg ω with
                | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
                | coe v => simp only [WithTop.untopD_coe]; rw [hrw] at ht_ρ; exact ht_ρ.le
              have heq_t : min (t : WithTop ℝ≥0) (τ ω) = (u₀ : WithTop ℝ≥0) := by
                have h1 : (u₀ : WithTop ℝ≥0) = ρg ω := by
                  rw [hu₀_eq]
                  cases hrw : ρg ω with
                  | top => rw [hrw] at ht_ρ; exact (not_le_of_gt ht_ρ le_top).elim
                  | coe v => rfl
                exact le_antisymm (min_le_of_right_le hτ_le_u₀) (le_min hu₀_t (h1 ▸ hρ_le_τ))
              unfold stopVal; rw [heq_t, WithTop.untopD_coe]
            rw [hτt_eq]
          · have hbq_ne : b q ≠ 0 := fun hb0 => hno_Z0 q ⟨ha'a.le.trans (hap.trans hpq.le), hqb.trans hbb'.le⟩ ⟨hσq, hb0⟩
            have hmem_q : X u₀ ω ∈ Set.Icc a b_hi := by rw [hXq]; exact ⟨hap.trans hpq.le, hqb⟩
            rcases lt_or_gt_of_ne hbq_ne with hbn | hbp
            · exact htrap_Zm' ω hbl hbr hω.2 u₀ (stopVal τ t ω) hu₀_le
                hmem_q (hX_stop_in ω hωN t) (hXq ▸ hσq) (hXq ▸ hbn)
            · exact htrap_Zp' ω hbl hbr hω.2 u₀ (stopVal τ t ω) hu₀_le
                hmem_q (hX_stop_in ω hωN t) (hXq ▸ hσq) (hXq ▸ hbp)
    -- Step 2: scale_supermartingale_gap on A_gap g
    have hgap_int := scale_supermartingale_gap hcomplete hb.continuous hσ.continuous hX hw_visc hpq hσ_ne
      (fun y hy => hw_bd y ⟨ha'a.le.trans (hap.trans hy.1), (hy.2.trans hqb).trans hbb'.le⟩)
      hst (hA_gap_m ⟨(p, q), x, hx, heq⟩) (fun ω hω _ => hω.2)
    have hI1 : Integrable (fun ω => w (X (stopVal ρg t ω) ω)) (μ.restrict (A_gap ⟨(p, q), x, hx, heq⟩)) := by
      refine Integrable.mono' (integrable_const k)
        ((hw_meas.comp ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hρg_st t).mono (F.le t)).measurable).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hAg_ms] with ω hω hωA
      have hωN : ω ∉ N := not_not.mpr hω
      have hs_u : s ≤ stopVal ρg t ω := by
        have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρg ω) := le_min (WithTop.coe_le_coe.mpr hst) (le_hitClosedAfter hωN)
        have h2 := min_le_left (t : WithTop ℝ≥0) (ρg ω)
        unfold stopVal
        cases h : min (t : WithTop ℝ≥0) (ρg ω) with
        | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
        | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem : X (stopVal ρg t ω) ω ∈ Set.Icc p q := by
        have hu_ρ : (stopVal ρg t ω : WithTop ℝ≥0) ≤ ρg ω := by
          have h2 := min_le_left (t : WithTop ℝ≥0) (ρg ω)
          have hcoe : WithTop.some (stopVal ρg t ω) = min (t : WithTop ℝ≥0) (ρg ω) := by
            unfold stopVal
            cases h : min (t : WithTop ℝ≥0) (ρg ω) with
            | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
            | coe v => rfl
          exact hcoe.trans_le (min_le_right _ _)
        constructor
        · by_contra hlt; push Not at hlt
          obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) hs_u hω.2.continuousOn
            ⟨hlt.le, hωA.2.1.le⟩
          have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
            hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inl (show X r ω ≤ p from hrr.le))
          have hru : r = stopVal ρg t ω := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
          rw [hru] at hrr; linarith
        · by_contra hgt; push Not at hgt
          obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) hs_u hω.2.continuousOn
            ⟨hωA.2.2.le, hgt.le⟩
          have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
            hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inr (show q ≤ X r ω from hrr.ge))
          have hru : r = stopVal ρg t ω := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
          rw [hru] at hrr; linarith
      have hbd := hw_bd _ ⟨ha'a.le.trans (hap.trans hmem.1), (hmem.2.trans hqb).trans hbb'.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
    have hI2 : Integrable (fun ω => w (X s ω)) (μ.restrict (A_gap ⟨(p, q), x, hx, heq⟩)) := by
      refine Integrable.mono' (integrable_const k)
        ((hw_meas.comp ((hX.1 s).mono (F.le s) le_rfl)).stronglyMeasurable.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem hAg_ms] with ω hωA
      have hbd := hw_bd _ ⟨ha'a.le.trans (hap.trans hωA.2.1.le), (hωA.2.2.le.trans hqb).trans hbb'.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
    have hnn1 : 0 ≤ᵐ[μ.restrict (A_gap ⟨(p, q), x, hx, heq⟩)] fun ω => w (X (stopVal ρg t ω) ω) := by
      filter_upwards [ae_restrict_of_ae hX.2.1, ae_restrict_mem hAg_ms] with ω hω hωA
      have hωN : ω ∉ N := not_not.mpr hω
      have hs_u : s ≤ stopVal ρg t ω := by
        have h1 : (s : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρg ω) := le_min (WithTop.coe_le_coe.mpr hst) (le_hitClosedAfter hωN)
        have h2 := min_le_left (t : WithTop ℝ≥0) (ρg ω)
        unfold stopVal
        cases h : min (t : WithTop ℝ≥0) (ρg ω) with
        | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
        | coe v => rw [h] at h1; exact WithTop.coe_le_coe.mp h1
      have hmem : X (stopVal ρg t ω) ω ∈ Set.Icc p q := by
        have hu_ρ : (stopVal ρg t ω : WithTop ℝ≥0) ≤ ρg ω := by
          have h2 := min_le_left (t : WithTop ℝ≥0) (ρg ω)
          have hcoe : WithTop.some (stopVal ρg t ω) = min (t : WithTop ℝ≥0) (ρg ω) := by
            unfold stopVal
            cases h : min (t : WithTop ℝ≥0) (ρg ω) with
            | top => rw [h] at h2; exact (not_le_of_gt (WithTop.coe_lt_top t) h2).elim
            | coe v => rfl
          exact hcoe.trans_le (min_le_right _ _)
        constructor
        · by_contra hlt; push Not at hlt
          obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc' (f := fun v => X v ω) hs_u hω.2.continuousOn
            ⟨hlt.le, hωA.2.1.le⟩
          have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
            hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inl (show X r ω ≤ p from hrr.le))
          have hru : r = stopVal ρg t ω := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
          rw [hru] at hrr; linarith
        · by_contra hgt; push Not at hgt
          obtain ⟨r, ⟨hr1, hr2⟩, hrr⟩ := intermediate_value_Icc (f := fun v => X v ω) hs_u hω.2.continuousOn
            ⟨hωA.2.2.le, hgt.le⟩
          have hρr : ρg ω ≤ (r : WithTop ℝ≥0) :=
            hitClosedAfter_le_of_mem hωN (WithTop.coe_le_coe.mpr hr1) (Or.inr (show q ≤ X r ω from hrr.ge))
          have hru : r = stopVal ρg t ω := le_antisymm hr2 (WithTop.coe_le_coe.mp (hu_ρ.trans hρr))
          rw [hru] at hrr; linarith
      exact (hw_bd _ ⟨ha'a.le.trans (hap.trans hmem.1), (hmem.2.trans hqb).trans hbb'.le⟩).1
    have hnn2 : 0 ≤ᵐ[μ.restrict (A_gap ⟨(p, q), x, hx, heq⟩)] fun ω => w (X s ω) := by
      filter_upwards [ae_restrict_mem hAg_ms] with ω hωA
      exact (hw_bd _ ⟨ha'a.le.trans (hap.trans hωA.2.1.le), (hωA.2.2.le.trans hqb).trans hbb'.le⟩).1
    have hgap_l : ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X (stopVal ρg t ω) ω)) ∂μ ≤
        ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X s ω)) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI1 hnn1, ← ofReal_integral_eq_lintegral_ofReal hI2 hnn2]
      exact ENNReal.ofReal_le_ofReal hgap_int
    have hcongr_s : ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X s ω)) ∂μ =
        ∫⁻ ω in A_gap ⟨(p, q), x, hx, heq⟩, ENNReal.ofReal (w (X (stopVal τ s ω) ω)) ∂μ := by
      refine setLIntegral_congr_fun hAg_ms fun ω hω => ?_
      rw [stopVal_eq_self_of_le τ hω.1.2.le]
    exact hpw_gap.trans (hgap_l.trans_eq hcongr_s)
  -- Sum over the countable disjoint partition
  let parts : Option (Option (Option G)) → Set Ω
    | none => A_stop
    | some none => A_zp
    | some (some none) => A_zm
    | some (some (some g)) => A_gap g
  have hparts_m : ∀ i, MeasurableSet (parts i) := by
    rintro (_ | _ | _ | g)
    · exact hA_stop_m
    · exact hA_zp_m
    · exact hA_zm_m
    · exact F.le s _ (hA_gap_m g)
  have hparts_disj : Pairwise (Function.onFun Disjoint parts) := by
    rintro (_ | _ | _ | g1) (_ | _ | _ | g2) hne
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h2.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h1.2)
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h2.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h1.2)
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h2.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h1.2)
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h1.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h2.2)
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by linarith [h1.2.2, h2.2.2]
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by
        obtain ⟨⟨p, q⟩, x, hx, heq⟩ := g2
        have h1' := Prod.mk.inj heq
        have hmem : X s ω ∈ Set.Ioo (compL x) (compR x) := by rw [h1'.1, h1'.2]; exact h2.2
        exact (hcomp_spec x hx).2.2.2.2.2.2 (X s ω) hmem h1.2.1
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h1.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h2.2)
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by linarith [h1.2.2, h2.2.2]
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by
        obtain ⟨⟨p, q⟩, x, hx, heq⟩ := g2
        have h1' := Prod.mk.inj heq
        have hmem : X s ω ∈ Set.Ioo (compL x) (compR x) := by rw [h1'.1, h1'.2]; exact h2.2
        exact (hcomp_spec x hx).2.2.2.2.2.2 (X s ω) hmem h1.2.1
    · exact Set.disjoint_left.mpr fun ω h1 h2 => not_le_of_gt (show (s : WithTop ℝ≥0) < τ ω from h1.1.2) (show τ ω ≤ (s : WithTop ℝ≥0) from h2.2)
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by
        obtain ⟨⟨p, q⟩, x, hx, heq⟩ := g1
        have h1' := Prod.mk.inj heq
        have hmem : X s ω ∈ Set.Ioo (compL x) (compR x) := by rw [h1'.1, h1'.2]; exact h1.2
        exact (hcomp_spec x hx).2.2.2.2.2.2 (X s ω) hmem h2.2.1
    · exact Set.disjoint_left.mpr fun ω h1 h2 => by
        obtain ⟨⟨p, q⟩, x, hx, heq⟩ := g1
        have h1' := Prod.mk.inj heq
        have hmem : X s ω ∈ Set.Ioo (compL x) (compR x) := by rw [h1'.1, h1'.2]; exact h1.2
        exact (hcomp_spec x hx).2.2.2.2.2.2 (X s ω) hmem h2.2.1
    · have hne' : g1 ≠ g2 := fun h => hne (by subst h; rfl)
      exact Set.disjoint_left.mpr fun ω h1 h2 => Set.disjoint_left.mp (hG_disj hne') h1.2 h2.2
  have hcover : A ∩ Nᶜ ⊆ ⋃ i, parts i := by
    intro ω ⟨hωA, hωN⟩
    by_cases hτs : τ ω ≤ (s : WithTop ℝ≥0)
    · exact Set.mem_iUnion.mpr ⟨none, hωA, hτs⟩
    · push Not at hτs
      have hs_oo : X s ω ∈ Set.Ioo a b_hi := by
        have hmem := hX_in_ab ω hωN s (by rw [stopVal_eq_self_of_le τ hτs.le])
        have hnot := hitClosedAfter_not_mem_of_lt hωN bot_le hτs
        exact ⟨lt_of_le_of_ne hmem.1 (fun heq => hnot (Or.inl heq.symm.le)),
               lt_of_le_of_ne hmem.2 (fun heq => hnot (Or.inr heq.ge))⟩
      by_cases hσs : σ_c (X s ω) = 0
      · have hb_ne : b (X s ω) ≠ 0 := fun hb0 =>
          hno_Z0 (X s ω) ⟨ha'a.le.trans hs_oo.1.le, hs_oo.2.le.trans hbb'.le⟩ ⟨hσs, hb0⟩
        rcases lt_or_gt_of_ne hb_ne with hbn | hbp
        · exact Set.mem_iUnion.mpr ⟨some (some none), ⟨hωA, hτs⟩, hσs, hbn⟩
        · exact Set.mem_iUnion.mpr ⟨some none, ⟨hωA, hτs⟩, hσs, hbp⟩
      · have hxU : X s ω ∈ U := ⟨hs_oo, hσs⟩
        let g : G := ⟨(compL (X s ω), compR (X s ω)), X s ω, hxU, rfl⟩
        have hsp := hcomp_spec (X s ω) hxU
        exact Set.mem_iUnion.mpr ⟨some (some (some g)), ⟨hωA, hτs⟩, hsp.1, hsp.2.1⟩
  have hsub_A : (⋃ i, parts i) ⊆ A := Set.iUnion_subset fun i => by
    cases i with
    | none => exact Set.inter_subset_left
    | some j => cases j with
      | none => exact Set.inter_subset_left.trans Set.inter_subset_left
      | some k => cases k with
        | none => exact Set.inter_subset_left.trans Set.inter_subset_left
        | some g => exact Set.inter_subset_left.trans Set.inter_subset_left
  have hA_ae_eq : (A : Set Ω) =ᵐ[μ] ⋃ i, parts i := by
    have hdiff : μ (A \ ⋃ i, parts i) = 0 :=
      measure_mono_null (fun ω ⟨h1, h2⟩ => by_contra fun hωN => h2 (hcover ⟨h1, hωN⟩)) hN_null
    have hdiff2 : μ ((⋃ i, parts i) \ A) = 0 := by
      rw [Set.sdiff_eq_empty.mpr hsub_A, measure_empty]
    exact measure_symmDiff_eq_zero_iff.mp (by rw [Set.symmDiff_def]; exact measure_union_null hdiff hdiff2)
  rw [Measure.restrict_congr_set hA_ae_eq]
  rw [lintegral_iUnion hparts_m hparts_disj, lintegral_iUnion hparts_m hparts_disj]
  refine ENNReal.tsum_le_tsum fun i => ?_
  cases i with
  | none => exact hI_stop
  | some j => cases j with
    | none => exact hI_zp
    | some k => cases k with
      | none => exact hI_zm
      | some g => exact hI_gap g

/-- Monotone convergence `k → ∞` gives `Supermartingale (stoppedProcess (v ∘ X) τ) F μ`
on any compact interval `[a, b] ⊂ [a', b']` avoiding `Z_0`. -/
lemma supermartingale_on_Icc {Ω : Type*} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 m}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {b σ_c v : ℝ → ℝ} {x₀ a' a b_hi b' : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {Kb Kσ : ℝ≥0} (hb : LipschitzWith Kb b) (hσ : LipschitzWith Kσ σ_c)
    (hX : IsDiffusion μ F b σ_c x₀ X)
    (hv : IsViscositySupersolution b σ_c v)
    (ha'a : a' < a) (hax₀ : a < x₀) (hx₀b : x₀ < b_hi) (hbb' : b_hi < b')
    (hno_Z0 : ∀ y ∈ Set.Icc a' b', ¬(σ_c y = 0 ∧ b y = 0)) :
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun u => X u ω))}
    let τ := hitClosedAfter N X (fun _ => 0) {y | y ≤ a ∨ b_hi ≤ y}
    Supermartingale (stoppedProcess (fun t ω => v (X t ω)) τ) F μ := by
  intro N τ
  have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
  have hcont_N : ∀ ω, ω ∉ N → Continuous (fun u => X u ω) := fun ω hω => (not_not.mp hω).2
  have hcont_X : ∀ᵐ ω ∂μ, Continuous (fun u => X u ω) := by filter_upwards [hX.2.1] with ω h; exact h.2
  have hτ_st : IsStoppingTime F τ :=
    hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N (isStoppingTime_const F 0)
      (isClosed_Iic.union isClosed_Ici) ⟨a, Or.inl le_rfl⟩
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    (hv.1.lowerSemicontinuousOn (Set.Icc a' b')).exists_isMinOn
      (⟨x₀, ha'a.le.trans hax₀.le, hx₀b.le.trans hbb'.le⟩ : (Set.Icc a' b').Nonempty) isCompact_Icc
  set mv : ℝ := v xmin
  have hmv_le : ∀ y ∈ Set.Icc a' b', mv ≤ v y := fun y hy => hxmin_min hy
  have hX_stop_in : ∀ ω, ω ∉ N → ∀ u : ℝ≥0, X (stopVal τ u ω) ω ∈ Set.Icc a' b' := fun ω hωN u => by
    obtain ⟨h0, hcont⟩ := not_not.mp hωN
    set r := stopVal τ u ω
    have hr_τ : (r : WithTop ℝ≥0) ≤ τ ω := by
      have hle := min_le_left (u : WithTop ℝ≥0) (τ ω)
      have hcoe : WithTop.some r = min (u : WithTop ℝ≥0) (τ ω) := by
        show WithTop.some ((min (u : WithTop ℝ≥0) (τ ω)).untopD u) = _
        cases h : min (u : WithTop ℝ≥0) (τ ω) with
        | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top u) hle).elim
        | coe q => rfl
      exact hcoe.trans_le (min_le_right _ _)
    constructor
    · by_contra hlt; push Not at hlt
      have h0ge : a ≤ X 0 ω := by rw [h0]; exact hax₀.le
      obtain ⟨q, ⟨_, hq2⟩, hqq⟩ := intermediate_value_Icc' (f := fun w => X w ω) (bot_le : (0 : ℝ≥0) ≤ r) hcont.continuousOn
        ⟨(hlt.trans ha'a).le, h0ge⟩
      have hτq : τ ω ≤ (q : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inl hqq.le)
      have hqr : q = r := le_antisymm hq2 (WithTop.coe_le_coe.mp (hr_τ.trans hτq))
      rw [hqr] at hqq; linarith
    · by_contra hgt; push Not at hgt
      have h0le : X 0 ω ≤ b_hi := by rw [h0]; exact hx₀b.le
      obtain ⟨q, ⟨_, hq2⟩, hqq⟩ := intermediate_value_Icc (f := fun w => X w ω) (bot_le : (0 : ℝ≥0) ≤ r) hcont.continuousOn
        ⟨h0le, (hbb'.trans hgt).le⟩
      have hτq : τ ω ≤ (q : WithTop ℝ≥0) := hitClosedAfter_le_of_mem hωN bot_le (Or.inr hqq.ge)
      have hqr : q = r := le_antisymm hq2 (WithTop.coe_le_coe.mp (hr_τ.trans hτq))
      rw [hqr] at hqq; linarith
  have hlint_ineq : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      ∫⁻ ω in A, ENNReal.ofReal (v (X (stopVal τ t ω) ω) - mv) ∂μ ≤
        ∫⁻ ω in A, ENNReal.ofReal (v (X (stopVal τ s ω) ω) - mv) ∂μ := by
    intro s t hst A hA_m
    let fk : ℕ → Ω → ENNReal := fun k ω => ENNReal.ofReal (min (v (X (stopVal τ t ω) ω) - mv) (k : ℝ))
    let gk : ℕ → Ω → ENNReal := fun k ω => ENNReal.ofReal (min (v (X (stopVal τ s ω) ω) - mv) (k : ℝ))
    have hfk_m : ∀ k, Measurable (fk k) := fun k =>
      ENNReal.measurable_ofReal.comp ((((hv.1.measurable.sub measurable_const).min measurable_const)).comp
        ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ_st t).mono (F.le t)).measurable)
    have hgk_m : ∀ k, Measurable (gk k) := fun k =>
      ENNReal.measurable_ofReal.comp ((((hv.1.measurable.sub measurable_const).min measurable_const)).comp
        ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ_st s).mono (F.le s)).measurable)
    have hfk_mono : Monotone fk := fun i j hij ω =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))
    have hgk_mono : Monotone gk := fun i j hij ω =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))
    have hsup_eq : ∀ u : ℝ≥0, ∀ ω,
        (⨆ k : ℕ, ENNReal.ofReal (min (v (X (stopVal τ u ω) ω) - mv) (k : ℝ))) =
          ENNReal.ofReal (v (X (stopVal τ u ω) ω) - mv) := fun u ω => by
      apply le_antisymm
      · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · obtain ⟨k, hk⟩ := exists_nat_ge (v (X (stopVal τ u ω) ω) - mv)
        have hmin_eq : min (v (X (stopVal τ u ω) ω) - mv) (k : ℝ) = v (X (stopVal τ u ω) ω) - mv :=
          min_eq_left hk
        exact (ENNReal.ofReal_le_ofReal hmin_eq.ge).trans
          (le_iSup (fun k : ℕ => ENNReal.ofReal (min (v (X (stopVal τ u ω) ω) - mv) (k : ℝ))) k)
    calc ∫⁻ ω in A, ENNReal.ofReal (v (X (stopVal τ t ω) ω) - mv) ∂μ
        = ∫⁻ ω in A, ⨆ k : ℕ, fk k ω ∂μ := by congr 1; ext ω; exact (hsup_eq t ω).symm
      _ = ⨆ k : ℕ, ∫⁻ ω in A, fk k ω ∂μ := lintegral_iSup hfk_m hfk_mono
      _ ≤ ⨆ k : ℕ, ∫⁻ ω in A, gk k ω ∂μ :=
          iSup_mono fun k => bounded_lintegral_supermartingale_on_Icc hcomplete hb hσ hX hv
            ha'a hax₀ hx₀b hbb' hno_Z0 hmv_le (Nat.cast_nonneg k) hst hA_m
      _ = ∫⁻ ω in A, ⨆ k : ℕ, gk k ω ∂μ := (lintegral_iSup hgk_m hgk_mono).symm
      _ = ∫⁻ ω in A, ENNReal.ofReal (v (X (stopVal τ s ω) ω) - mv) ∂μ := by
          congr 1; ext ω; exact hsup_eq s ω
  have hY_eq : ∀ u : ℝ≥0, stoppedProcess (fun t ω => v (X t ω)) τ u = fun ω => v (X (stopVal τ u ω) ω) :=
    fun u => funext fun ω => stoppedProcess_eq_stopVal _ τ u ω
  have hadapt : StronglyAdapted F (stoppedProcess (fun t ω => v (X t ω)) τ) := fun u => by
    rw [hY_eq u]
    exact (hv.1.measurable.comp (stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ_st u).measurable).stronglyMeasurable
  have hint : ∀ u : ℝ≥0, Integrable (stoppedProcess (fun t ω => v (X t ω)) τ u) μ := fun u => by
    rw [hY_eq u]
    have hfin : ∫⁻ ω, ENNReal.ofReal (v (X (stopVal τ u ω) ω) - mv) ∂μ < ⊤ := by
      have h1 := hlint_ineq 0 u bot_le Set.univ MeasurableSet.univ
      simp only [Measure.restrict_univ] at h1
      have h0_eq : ∫⁻ ω, ENNReal.ofReal (v (X (stopVal τ 0 ω) ω) - mv) ∂μ = ENNReal.ofReal (v x₀ - mv) := by
        have hae : (fun ω => ENNReal.ofReal (v (X (stopVal τ 0 ω) ω) - mv)) =ᵐ[μ]
            fun _ => ENNReal.ofReal (v x₀ - mv) := by
          filter_upwards [hX.2.1] with ω ⟨h0, _⟩
          have hs0 : stopVal τ 0 ω = 0 := le_antisymm (by
            have hle := min_le_left (0 : WithTop ℝ≥0) (τ ω)
            unfold stopVal
            cases h : min (0 : WithTop ℝ≥0) (τ ω) with
            | top => rw [h] at hle; exact (not_le_of_gt (WithTop.coe_lt_top 0) hle).elim
            | coe q => rw [h] at hle; exact WithTop.coe_le_coe.mp hle) bot_le
          rw [hs0, h0]
        rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
      exact (h1.trans_eq h0_eq).trans_lt ENNReal.ofReal_lt_top
    have hsub_int : Integrable (fun ω => v (X (stopVal τ u ω) ω) - mv) μ := by
      refine ⟨((hv.1.measurable.sub measurable_const).comp
        ((stronglyMeasurable_stopped_X hcomplete hX.1 hcont_X hτ_st u).mono (F.le u)).measurable).stronglyMeasurable.aestronglyMeasurable, ?_⟩
      refine (lintegral_congr_ae ?_).trans_lt hfin
      filter_upwards [hX.2.1] with ω hω
      have hnn : 0 ≤ v (X (stopVal τ u ω) ω) - mv := sub_nonneg.mpr (hmv_le _ (hX_stop_in ω (not_not.mpr hω) u))
      rw [Real.enorm_eq_ofReal hnn]
    exact (hsub_int.add (integrable_const mv)).congr (ae_of_all _ fun ω => by dsimp; ring)
  refine ⟨hadapt, ?_, hint⟩
  intro s t hst
  -- Show μ[Y t | F s] ≤ᵐ[μ] Y s via E = {Y s < μ[Y t | F s]}
  set Y := stoppedProcess (fun u ω => v (X u ω)) τ
  let E : Set Ω := {ω | Y s ω < μ[Y t | F s] ω}
  have hE_m : MeasurableSet[F s] E :=
    measurableSet_lt (hadapt s).measurable (stronglyMeasurable_condExp).measurable
  have hE_ms : MeasurableSet E := F.le s _ hE_m
  have hset_le : ∫ ω in E, Y t ω ∂μ ≤ ∫ ω in E, Y s ω ∂μ := by
    have h1 := hlint_ineq s t hst E hE_m
    have hnn_t : 0 ≤ᵐ[μ.restrict E] fun ω => v (X (stopVal τ t ω) ω) - mv := by
      filter_upwards [ae_restrict_of_ae hX.2.1] with ω hω
      exact sub_nonneg.mpr (hmv_le _ (hX_stop_in ω (not_not.mpr hω) t))
    have hnn_s : 0 ≤ᵐ[μ.restrict E] fun ω => v (X (stopVal τ s ω) ω) - mv := by
      filter_upwards [ae_restrict_of_ae hX.2.1] with ω hω
      exact sub_nonneg.mpr (hmv_le _ (hX_stop_in ω (not_not.mpr hω) s))
    have hIt : Integrable (fun ω => v (X (stopVal τ t ω) ω) - mv) (μ.restrict E) :=
      ((hY_eq t ▸ hint t).sub (integrable_const mv)).integrableOn
    have hIs : Integrable (fun ω => v (X (stopVal τ s ω) ω) - mv) (μ.restrict E) :=
      ((hY_eq s ▸ hint s).sub (integrable_const mv)).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hIt hnn_t, ← ofReal_integral_eq_lintegral_ofReal hIs hnn_s] at h1
    have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn_s)).mp h1
    rw [integral_sub (hY_eq t ▸ hint t).integrableOn (integrable_const mv),
        integral_sub (hY_eq s ▸ hint s).integrableOn (integrable_const mv)] at hreal
    rw [hY_eq t, hY_eq s]; linarith
  have hce_le : ∫ ω in E, (μ[Y t | F s] ω - Y s ω) ∂μ ≤ 0 := by
    rw [integral_sub integrable_condExp.integrableOn (hint s).integrableOn,
        setIntegral_condExp (F.le s) (hint t) hE_m]
    linarith
  have hnn_diff : 0 ≤ᵐ[μ.restrict E] fun ω => μ[Y t | F s] ω - Y s ω := by
    filter_upwards [ae_restrict_mem hE_ms] with ω hω; exact sub_nonneg.mpr (show Y s ω < μ[Y t | F s] ω from hω).le
  have h0_diff : ∀ᵐ ω ∂(μ.restrict E), μ[Y t | F s] ω - Y s ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn_diff (integrable_condExp.sub (hint s)).integrableOn).mp
      (le_antisymm hce_le (integral_nonneg_of_ae hnn_diff))
  rw [MeasureTheory.ae_restrict_iff' hE_ms] at h0_diff
  filter_upwards [h0_diff] with ω hω
  by_contra hlt; push Not at hlt
  have := hω hlt; linarith

end OMA.Mo150004

theorem OMA.solution : type_of% @OMA.S_mo_150004.main := by
  intro Ω m μ _ F _ hcomplete b σ_c v x₀ X ⟨Kb, hb⟩ ⟨Kσ, hσ⟩ hX hv
  open OMA.Mo150004 Filter MeasureTheory in
  open scoped ENNReal NNReal Topology in
  by_cases hZ0 : σ_c x₀ = 0 ∧ b x₀ = 0
  · -- Equilibrium case: X t = x₀ a.s. for all t; take τ n = ⊤
    have hstay := OMA.Mo150004.equilibrium_stay hcomplete hb hσ hX hZ0.2 hZ0.1
    refine ⟨fun _ _ => ⊤, fun _ t => by
        show MeasurableSet[F t] {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
        have h_empty : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => not_le_of_gt (WithTop.coe_lt_top t) h
        rw [h_empty]; exact @MeasurableSet.empty _ (F t), ?_, ?_⟩
    · exact ae_of_all _ fun ω => ⟨fun _ _ _ => le_rfl, fun t => ⟨0, le_top⟩⟩
    · intro n
      have hY_ae : ∀ t : ℝ≥0, stoppedProcess (fun u ω => v (X u ω)) (fun _ => ⊤) t =ᵐ[μ] fun _ => v x₀ := fun t => by
        filter_upwards [hstay] with ω hω
        rw [OMA.Mo150004.stoppedProcess_eq_stopVal, OMA.Mo150004.stopVal_eq_self_of_le _ le_top, hω t]
      have hadapt : StronglyAdapted F (stoppedProcess (fun u ω => v (X u ω)) (fun _ => ⊤)) := fun t => by
        have h1 : stoppedProcess (fun u ω => v (X u ω)) (fun _ => ⊤) t = fun ω => v (X t ω) := by
          ext ω; rw [OMA.Mo150004.stoppedProcess_eq_stopVal, OMA.Mo150004.stopVal_eq_self_of_le _ le_top]
        rw [h1]; exact (hv.1.measurable.comp (hX.1 t)).stronglyMeasurable
      have hint : ∀ t : ℝ≥0, Integrable (stoppedProcess (fun u ω => v (X u ω)) (fun _ => ⊤) t) μ := fun t =>
        (integrable_const (v x₀)).congr (hY_ae t).symm
      refine ⟨hadapt, fun s t _ => ?_, hint⟩
      have hce : μ[stoppedProcess (fun u ω => v (X u ω)) (fun _ => ⊤) t | F s] =ᵐ[μ] fun _ => v x₀ :=
        (condExp_congr_ae (hY_ae t)).trans (by rw [condExp_const (F.le s)])
      filter_upwards [hce, hY_ae s] with ω h1 h2
      linarith
  · -- Non-equilibrium case: exhaust connected component (L, R) of ℝ \ Z_0 containing x₀
    let N : Set Ω := {ω | ¬(X 0 ω = x₀ ∧ Continuous (fun u => X u ω))}
    have hN_null : μ N = 0 := by simpa [ae_iff, N] using hX.2.1
    have hcont_N : ∀ ω, ω ∉ N → Continuous (fun u => X u ω) := fun ω hω => (not_not.mp hω).2
    let Z0_set : Set ℝ := {y | σ_c y = 0 ∧ b y = 0}
    let Z0L : Set ℝ := Z0_set ∩ Set.Iio x₀
    let Z0R : Set ℝ := Z0_set ∩ Set.Ioi x₀
    have hZ0_cl : IsClosed Z0_set :=
      (isClosed_eq hσ.continuous continuous_const).inter (isClosed_eq hb.continuous continuous_const)
    -- Construct a'_n < a_n < x₀ < b_n < b'_n avoiding Z0_set
    have hseqL : ∃ (a a' : ℕ → ℝ), Antitone a ∧ (∀ n, a' n < a n ∧ a n < x₀) ∧
        (∀ n y, a' n ≤ y → y ≤ x₀ → y ∉ Z0_set) ∧
        (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∃ n : ℕ, ∀ u ≤ t, a n < X u ω) := by
      by_cases hL : Z0L.Nonempty
      · set L := sSup Z0L
        have hL_mem : L ∈ Z0_set := by
          have hbdd : BddAbove Z0L := ⟨x₀, fun _ hy => hy.2.le⟩
          have hcl : L ∈ closure Z0L := by
            by_contra hnot
            obtain ⟨δ, hδ, hδp⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl L hnot
            obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup hL (show L - δ < L by linarith)
            exact hδp (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd hy))]; linarith)) (subset_closure hy)
          exact closure_minimal Set.inter_subset_left hZ0_cl hcl
        have hL_lt : L < x₀ := lt_of_le_of_ne (csSup_le hL fun _ hy => hy.2.le) fun heq => hZ0 (heq ▸ hL_mem)
        let a : ℕ → ℝ := fun n => L + (x₀ - L) / (n + 2 : ℝ)
        let a' : ℕ → ℝ := fun n => L + (x₀ - L) / (2 * (n + 2 : ℝ))
        refine ⟨a, a', fun i j hij => ?_, fun n => ?_, fun n y hy1 hy2 hyZ => ?_, ?_⟩
        · dsimp [a]
          linarith [div_le_div_of_nonneg_left (sub_pos.mpr hL_lt).le (by positivity)
            (show (i + 2 : ℝ) ≤ (j + 2 : ℝ) by exact_mod_cast (by omega : i + 2 ≤ j + 2))]
        · dsimp [a, a']; constructor
          · linarith [div_lt_div_of_pos_left (sub_pos.mpr hL_lt) (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n + 2 : ℝ) < 2 * (n + 2 : ℝ))]
          · linarith [div_lt_self (sub_pos.mpr hL_lt) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)]
        · have hy_lt : y < x₀ := lt_of_le_of_ne hy2 fun heq => hZ0 (heq ▸ hyZ)
          have hle_L : y ≤ L := le_csSup ⟨x₀, fun _ hw => hw.2.le⟩ ⟨hyZ, hy_lt⟩
          dsimp [a'] at hy1; linarith [show 0 < (x₀ - L) / (2 * (n + 2 : ℝ)) by positivity]
        · -- Use non_hitting_equilibrium_left for rational c ∈ (x₀, x₀ + ...) (actually c = x₀ + 1!)
          have hnh := OMA.Mo150004.non_hitting_equilibrium_left hcomplete hb hσ hX hL_mem.2 hL_mem.1 hL_lt
            (c := x₀ + 1) (by linarith)
          filter_upwards [ae_all_iff.mpr fun k : ℕ =>
            OMA.Mo150004.non_hitting_equilibrium_left hcomplete hb hσ hX hL_mem.2 hL_mem.1 hL_lt
              (c := x₀ + (k + 1 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]), hX.2.1]
            with ω hω ⟨h0, hcont⟩ t
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc 0 t))
          obtain ⟨k, hk⟩ := exists_nat_gt (M + |x₀|)
          have hgt_L : ∀ u ≤ t, L < X u ω := fun u hu => by
            by_contra hle; push Not at hle
            have hτL : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ L} ω ≤ (u : WithTop ℝ≥0) :=
              OMA.Mo150004.hitClosedAfter_le_of_mem (by simp [N, h0, hcont]) bot_le hle
            have hlt_c := hω k u hτL
            have hτc_le : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | x₀ + (k + 1 : ℝ) ≤ y} ω ≤ (u : WithTop ℝ≥0) :=
              hlt_c.le.trans hτL
            have hmem_c : x₀ + (k + 1 : ℝ) ≤ X ((OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | x₀ + (k + 1 : ℝ) ≤ y} ω).untopD u) ω :=
              OMA.Mo150004.hitClosedAfter_mem_of_le isClosed_Ici (by simp [N, h0, hcont]) hcont hτc_le
            have hv_le : (OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | x₀ + (k + 1 : ℝ) ≤ y} ω).untopD u ≤ u := by
              cases h : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | x₀ + (k + 1 : ℝ) ≤ y} ω with
              | top => rw [h] at hτc_le; exact (not_le_of_gt (WithTop.coe_lt_top u) hτc_le).elim
              | coe r => rw [h] at hτc_le; exact WithTop.coe_le_coe.mp hτc_le
            have hbd := hM _ ⟨bot_le, hv_le.trans hu⟩
            rw [Real.norm_eq_abs] at hbd
            linarith [abs_le.mp hbd, neg_le_abs x₀]
          obtain ⟨u_min, hu_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn (⟨0, bot_le, bot_le⟩ : (Set.Icc 0 t).Nonempty) hcont.continuousOn
          have hmin_gt : L < X u_min ω := hgt_L u_min hu_mem.2
          obtain ⟨n, hn⟩ := exists_nat_gt ((x₀ - L) / (X u_min ω - L))
          refine ⟨n, fun u hu => ?_⟩
          have hlt_a : a n < X u_min ω := by
            dsimp [a]
            have : (x₀ - L) / (n + 2 : ℝ) < X u_min ω - L := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : x₀ - L < (n : ℝ) * (X u_min ω - L) := by rwa [div_lt_iff₀ (sub_pos.mpr hmin_gt)] at hn
              nlinarith [sub_pos.mpr hmin_gt]
            linarith
          exact hlt_a.trans_le (hu_min ⟨bot_le, hu⟩)
      · let a : ℕ → ℝ := fun n => x₀ - (n + 1 : ℝ)
        let a' : ℕ → ℝ := fun n => x₀ - (n + 2 : ℝ)
        refine ⟨a, a', fun i j hij => by dsimp [a]; linarith [show (i : ℝ) ≤ j by exact_mod_cast hij],
          fun n => by dsimp [a, a']; constructor <;> linarith,
          fun n y _ hy2 hyZ => by
            rcases eq_or_lt_of_le hy2 with rfl | hlt
            · exact hZ0 hyZ
            · exact hL ⟨y, hyZ, hlt⟩,
          ?_⟩
        filter_upwards [hX.2.1] with ω ⟨_, hcont⟩ t
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc 0 t))
        obtain ⟨n, hn⟩ := exists_nat_gt (M + |x₀|)
        refine ⟨n, fun u hu => ?_⟩
        have hbd := hM u ⟨bot_le, hu⟩
        rw [Real.norm_eq_abs] at hbd
        dsimp [a]; linarith [abs_le.mp hbd, le_abs_self x₀]
    have hseqR : ∃ (b_hi b' : ℕ → ℝ), Monotone b_hi ∧ (∀ n, x₀ < b_hi n ∧ b_hi n < b' n) ∧
        (∀ n y, x₀ ≤ y → y ≤ b' n → y ∉ Z0_set) ∧
        (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∃ n : ℕ, ∀ u ≤ t, X u ω < b_hi n) := by
      by_cases hR : Z0R.Nonempty
      · set R := sInf Z0R
        have hR_mem : R ∈ Z0_set := by
          have hbdd : BddBelow Z0R := ⟨x₀, fun _ hy => hy.2.le⟩
          have hcl : R ∈ closure Z0R := by
            by_contra hnot
            obtain ⟨δ, hδ, hδp⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl R hnot
            obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hR (show R < R + δ by linarith)
            exact hδp (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hy))]; linarith)) (subset_closure hy)
          exact closure_minimal Set.inter_subset_left hZ0_cl hcl
        have hR_gt : x₀ < R := lt_of_le_of_ne (le_csInf hR fun _ hy => hy.2.le) fun heq => hZ0 (heq.symm ▸ hR_mem)
        let b_hi : ℕ → ℝ := fun n => R - (R - x₀) / (n + 2 : ℝ)
        let b' : ℕ → ℝ := fun n => R - (R - x₀) / (2 * (n + 2 : ℝ))
        refine ⟨b_hi, b', fun i j hij => ?_, fun n => ?_, fun n y hy1 hy2 hyZ => ?_, ?_⟩
        · dsimp [b_hi]
          linarith [div_le_div_of_nonneg_left (sub_pos.mpr hR_gt).le (by positivity)
            (show (i + 2 : ℝ) ≤ (j + 2 : ℝ) by exact_mod_cast (by omega : i + 2 ≤ j + 2))]
        · dsimp [b_hi, b']; constructor
          · linarith [div_lt_self (sub_pos.mpr hR_gt) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 2)]
          · linarith [div_lt_div_of_pos_left (sub_pos.mpr hR_gt) (by positivity)
              (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n + 2 : ℝ) < 2 * (n + 2 : ℝ))]
        · have hy_gt : x₀ < y := lt_of_le_of_ne hy1 fun heq => hZ0 (heq.symm ▸ hyZ)
          have hR_le : R ≤ y := csInf_le ⟨x₀, fun _ hw => hw.2.le⟩ ⟨hyZ, hy_gt⟩
          dsimp [b'] at hy2; linarith [show 0 < (R - x₀) / (2 * (n + 2 : ℝ)) by positivity]
        · filter_upwards [ae_all_iff.mpr fun k : ℕ =>
            OMA.Mo150004.non_hitting_equilibrium_right hcomplete hb hσ hX hR_mem.2 hR_mem.1
              (a := x₀ - (k + 1 : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hR_gt, hX.2.1]
            with ω hω ⟨h0, hcont⟩ t
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc 0 t))
          obtain ⟨k, hk⟩ := exists_nat_gt (M + |x₀|)
          have hlt_R : ∀ u ≤ t, X u ω < R := fun u hu => by
            by_contra hge; push Not at hge
            have hτR : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | R ≤ y} ω ≤ (u : WithTop ℝ≥0) :=
              OMA.Mo150004.hitClosedAfter_le_of_mem (by simp [N, h0, hcont]) bot_le hge
            have hlt_a := hω k u hτR
            have hτa_le : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (k + 1 : ℝ)} ω ≤ (u : WithTop ℝ≥0) :=
              hlt_a.le.trans hτR
            have hmem_a : X ((OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (k + 1 : ℝ)} ω).untopD u) ω ≤ x₀ - (k + 1 : ℝ) :=
              OMA.Mo150004.hitClosedAfter_mem_of_le isClosed_Iic (by simp [N, h0, hcont]) hcont hτa_le
            have hv_le : (OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (k + 1 : ℝ)} ω).untopD u ≤ u := by
              cases h : OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ x₀ - (k + 1 : ℝ)} ω with
              | top => rw [h] at hτa_le; exact (not_le_of_gt (WithTop.coe_lt_top u) hτa_le).elim
              | coe r => rw [h] at hτa_le; exact WithTop.coe_le_coe.mp hτa_le
            have hbd := hM _ ⟨bot_le, hv_le.trans hu⟩
            rw [Real.norm_eq_abs] at hbd
            linarith [abs_le.mp hbd, le_abs_self x₀]
          obtain ⟨u_max, hu_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn (⟨0, bot_le, bot_le⟩ : (Set.Icc 0 t).Nonempty) hcont.continuousOn
          have hmax_lt : X u_max ω < R := hlt_R u_max hu_mem.2
          obtain ⟨n, hn⟩ := exists_nat_gt ((R - x₀) / (R - X u_max ω))
          refine ⟨n, fun u hu => ?_⟩
          have hgt_b : X u_max ω < b_hi n := by
            dsimp [b_hi]
            have : (R - x₀) / (n + 2 : ℝ) < R - X u_max ω := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : R - x₀ < (n : ℝ) * (R - X u_max ω) := by rwa [div_lt_iff₀ (sub_pos.mpr hmax_lt)] at hn
              nlinarith [sub_pos.mpr hmax_lt]
            linarith
          exact (hu_max ⟨bot_le, hu⟩).trans_lt hgt_b
      · let b_hi : ℕ → ℝ := fun n => x₀ + (n + 1 : ℝ)
        let b' : ℕ → ℝ := fun n => x₀ + (n + 2 : ℝ)
        refine ⟨b_hi, b', fun i j hij => by dsimp [b_hi]; linarith [show (i : ℝ) ≤ j by exact_mod_cast hij],
          fun n => by dsimp [b_hi, b']; constructor <;> linarith,
          fun n y hy1 _ hyZ => by
            rcases eq_or_lt_of_le hy1 with rfl | hgt
            · exact hZ0 hyZ
            · exact hR ⟨y, hyZ, hgt⟩,
          ?_⟩
        filter_upwards [hX.2.1] with ω ⟨_, hcont⟩ t
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc 0 t))
        obtain ⟨n, hn⟩ := exists_nat_gt (M + |x₀|)
        refine ⟨n, fun u hu => ?_⟩
        have hbd := hM u ⟨bot_le, hu⟩
        rw [Real.norm_eq_abs] at hbd
        dsimp [b_hi]; linarith [abs_le.mp hbd, neg_le_abs x₀]
    obtain ⟨a, a', ha_anti, ha_lt, ha_noZ, ha_cov⟩ := hseqL
    obtain ⟨b_hi, b', hb_mono, hb_gt, hb_noZ, hb_cov⟩ := hseqR
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n =>
      OMA.Mo150004.hitClosedAfter N X (fun _ => 0) {y | y ≤ a n ∨ b_hi n ≤ y}
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro n
      exact OMA.Mo150004.hitClosedAfter_isStoppingTime hcomplete hN_null hX.1 hcont_N
        (isStoppingTime_const F 0) (isClosed_Iic.union isClosed_Ici) ⟨a n, Or.inl le_rfl⟩
    · filter_upwards [ha_cov, hb_cov, hX.2.1] with ω hωa hωb ⟨h0, hcont⟩
      refine ⟨fun i j hij => ?_, fun t => ?_⟩
      · have hωN : ω ∉ N := by simp [N, h0, hcont]
        classical
        simp only [τ, OMA.Mo150004.hitClosedAfter, if_neg hωN]
        refine sInf_le_sInf fun r ⟨h0r, u, hu, hmem⟩ => ⟨h0r, u, hu, ?_⟩
        rcases hmem with h1 | h2
        · exact Or.inl (h1.trans (ha_anti hij))
        · exact Or.inr ((hb_mono hij).trans h2)
      · obtain ⟨n₁, hn₁⟩ := hωa t
        obtain ⟨n₂, hn₂⟩ := hωb t
        refine ⟨max n₁ n₂, ?_⟩
        by_contra hlt; push Not at hlt
        have hωN : ω ∉ N := by simp [N, h0, hcont]
        have hmem := OMA.Mo150004.hitClosedAfter_mem_of_le (isClosed_Iic.union isClosed_Ici) hωN hcont hlt.le
        have hu_le : (τ (max n₁ n₂) ω).untopD t ≤ t := by
          cases h : τ (max n₁ n₂) ω with
          | top => rw [h] at hlt; exact (not_top_lt hlt).elim
          | coe r => rw [h] at hlt; exact (WithTop.coe_lt_coe.mp hlt).le
        rcases hmem with h1 | h2
        · have h1' : X ((τ (max n₁ n₂) ω).untopD t) ω ≤ a (max n₁ n₂) := h1
          linarith [hn₁ _ hu_le, ha_anti (le_max_left n₁ n₂)]
        · have h2' : b_hi (max n₁ n₂) ≤ X ((τ (max n₁ n₂) ω).untopD t) ω := h2
          linarith [hn₂ _ hu_le, hb_mono (le_max_right n₁ n₂)]
    · intro n
      refine OMA.Mo150004.supermartingale_on_Icc hcomplete hb hσ hX hv
        (ha_lt n).1 (ha_lt n).2 (hb_gt n).1 (hb_gt n).2 fun y hy => ?_
      rcases le_total y x₀ with hyx | hxy
      · exact ha_noZ n y hy.1 hyx
      · exact hb_noZ n y hxy hy.2


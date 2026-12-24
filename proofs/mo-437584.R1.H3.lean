import OMAReductions.R_mo_437584_R1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

-- Credit: @longvvy

/-!
Equal-volume ordinary Voronoi cells by first variation (step H3).
-/

namespace HeliumH3
open Filter Set Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

/-! ### Section 1: Continuous-map operators and `C¹` Nemytskii composition -/

abbrev UI := unitInterval

def projUI (t : ℝ) : UI := projIcc 0 1 zero_le_one t

@[simp] lemma projUI_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (projUI t : ℝ) = t := by
  simp [projUI, projIcc_of_mem zero_le_one ht]

@[simp] lemma projUI_coe (t : UI) : projUI (t : ℝ) = t := by
  simp [projUI]

lemma continuous_projUI : Continuous projUI := continuous_projIcc (h := zero_le_one)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def constCM : E →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ContinuousMap.const UI v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl)

@[simp] lemma constCM_apply (v : E) (t : UI) : constCM v t = v := rfl

def evalCM (t : UI) : C(UI, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => f t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm f t)

@[simp] lemma evalCM_apply (t : UI) (f : C(UI, E)) : evalCM t f = f t := rfl

def applyCMInner {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : C(UI, X →L[ℝ] Y)) :
    C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩
      map_add' := fun h₁ h₂ => by ext t; simp
      map_smul' := fun c h => by ext t; simp }
    ‖A‖ (fun h =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCMInner_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCMInner A h t = A t (h t) := rfl

def applyCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(UI, X →L[ℝ] Y) →L[ℝ] C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun A : C(UI, X →L[ℝ] Y) => applyCMInner A
      map_add' := fun A₁ A₂ => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (applyCMInner (X := X) (Y := Y) A) (norm_nonneg A) fun h => ?_
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCM_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCM A h t = A t (h t) := rfl

def intFun (f : C(UI, E)) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, f (projUI s)

lemma hasDerivAt_intFun_real [CompleteSpace E] (f : C(UI, E)) (t : ℝ) :
    HasDerivAt (intFun f) (f (projUI t)) t := by
  have hc : Continuous (fun s : ℝ => f (projUI s)) := f.continuous.comp continuous_projUI
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt

lemma hasDerivAt_intFun [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    HasDerivAt (intFun f) (f t) (t : ℝ) := by
  simpa [projUI_coe] using hasDerivAt_intFun_real f (t : ℝ)

lemma continuous_intFun [CompleteSpace E] (f : C(UI, E)) : Continuous (intFun f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_intFun_real f t).continuousAt

def intOp [CompleteSpace E] : C(UI, E) →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => intFun f t, (continuous_intFun f).comp continuous_subtype_val⟩
      map_add' := fun f₁ f₂ => by
        ext t
        have h₁ := (f₁.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        have h₂ := (f₂.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        exact intervalIntegral.integral_add h₁ h₂
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
      change ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖ ≤ ‖f‖
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖
          ≤ ‖f‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
              ContinuousMap.norm_coe_le_norm f (projUI s)
        _ ≤ ‖f‖ * 1 := by
            gcongr
            rw [sub_zero, abs_of_nonneg t.2.1]
            exact t.2.2
        _ = ‖f‖ := mul_one _)

@[simp] lemma intOp_apply [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    intOp f t = ∫ s in (0 : ℝ)..(t : ℝ), f (projUI s) := rfl

lemma intOp_eval_zero [CompleteSpace E] (f : C(UI, E)) : intOp f 0 = 0 := by
  change ∫ s in (0 : ℝ)..(0 : ℝ), f (projUI s) = 0
  exact intervalIntegral.integral_same

open scoped Classical in
def compCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (F : X → Y) (u : C(UI, X)) : C(UI, Y) :=
  if h : (∀ t : UI, u t ∈ U) ∧ ContinuousOn F U then
    ⟨fun t => F (u t), h.2.comp_continuous u.continuous h.1⟩
  else 0

lemma compCM_apply_of_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {F : X → Y} (hFc : ContinuousOn F U) {u : C(UI, X)}
    (hu : ∀ t : UI, u t ∈ U) (t : UI) :
    compCM U F u t = F (u t) := by
  simp [compCM, hu, hFc]

lemma isOpen_mem_forall_UI {X : Type*} [NormedAddCommGroup X] {U : Set X} (hU : IsOpen U) :
    IsOpen {u : C(UI, X) | ∀ t : UI, u t ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have hsub : range u ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hu t
  obtain ⟨r, hr, hball⟩ := (isCompact_range u.continuous).exists_cthickening_subset_open hU hsub
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv t
  apply hball
  exact Metric.mem_cthickening_of_dist_le (v t) (u t) r (range u) (mem_range_self t)
    (by
      rw [dist_eq_norm]
      have hle : ‖v t - u t‖ ≤ ‖v - u‖ := ContinuousMap.norm_coe_le_norm (v - u) t
      have hlt : ‖v - u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      exact hle.trans hlt.le)

lemma exists_uniform_cont_UI {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {U : Set X} (hU : IsOpen U) {G : X → Y} (hG : ContinuousOn G U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : UI, ∀ x, dist x (u₀ t) < δ → x ∈ U ∧ dist (G x) (G (u₀ t)) < ε := by
  have hcov : ∀ t : UI, ∃ d > 0, Metric.ball (u₀ t) (2 * d) ⊆ U ∧
      ∀ x ∈ Metric.ball (u₀ t) (2 * d), ∀ y ∈ Metric.ball (u₀ t) (2 * d),
        dist (G x) (G y) < ε := by
    intro t
    have hcont : ContinuousAt G (u₀ t) := hG.continuousAt (hU.mem_nhds (hu₀ t))
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.isOpen_iff.mp hU (u₀ t) (hu₀ t)
    refine ⟨min d₁ d₂ / 2, by positivity, ?_, ?_⟩
    · intro x hx
      apply h₂
      simp only [Metric.mem_ball] at hx ⊢
      linarith [min_le_right d₁ d₂]
    · intro x hx y hy
      have hx' : dist x (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hx; linarith [min_le_left d₁ d₂]
      have hy' : dist y (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hy; linarith [min_le_left d₁ d₂]
      calc dist (G x) (G y) ≤ dist (G x) (G (u₀ t)) + dist (G (u₀ t)) (G y) := dist_triangle _ _ _
        _ = dist (G x) (G (u₀ t)) + dist (G y) (G (u₀ t)) := by rw [dist_comm (G (u₀ t))]
        _ < ε / 2 + ε / 2 := add_lt_add (h₁ hx') (h₁ hy')
        _ = ε := add_halves ε
  choose d hd hball hdist using hcov
  have hopen_cov : range u₀ ⊆ ⋃ t : UI, Metric.ball (u₀ t) (d t) := by
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hd t)⟩
  obtain ⟨S, hS⟩ := (isCompact_range u₀.continuous).elim_finite_subcover
    (fun t : UI => Metric.ball (u₀ t) (d t)) (fun _ => Metric.isOpen_ball) hopen_cov
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hS (mem_range_self (0 : UI)))
    exact ⟨t, ht⟩
  let δ := S.inf' hne d
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun t _ => hd t
  refine ⟨δ, hδ, fun t x hx => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hS (mem_range_self t))
  have hδs : δ ≤ d s := Finset.inf'_le d hs
  have hxs : x ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [dist_triangle x (u₀ t) (u₀ s)]
  have hts' : u₀ t ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [hd s]
  exact ⟨hball s hxs, hdist s x hxs (u₀ t) hts'⟩

lemma contDiffAt_compCM_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {F : X → Y} (hF : ContDiffOn ℝ 1 F U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) :
    ContDiffAt ℝ 1 (compCM U F) u₀ := by
  have hFc : ContinuousOn F U := hF.continuousOn
  have hDFc : ContinuousOn (fderiv ℝ F) U := by
    intro x hx
    exact ((hF.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let V : Set C(UI, X) := {u : C(UI, X) | ∀ t : UI, u t ∈ U}
  have hopen : V ∈ 𝓝 u₀ := (isOpen_mem_forall_UI hU).mem_nhds hu₀
  have hhas : ∀ u ∈ V,
      HasFDerivAt (compCM U F) (applyCM (compCM U (fderiv ℝ F) u)) u := by
    intro u hu
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu hc
    filter_upwards [Metric.ball_mem_nhds (0 : C(UI, X)) hδ] with h hh
    have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have huh : ∀ t : UI, (u + h) t ∈ U := fun t =>
      (hclose t (u t + h t) (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact (ContinuousMap.norm_coe_le_norm h t).trans_lt hh')).1
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖compCM U F (u + h) t - compCM U F u t - applyCM (compCM U (fderiv ℝ F) u) h t‖
      ≤ c * ‖h‖
    rw [compCM_apply_of_mem hFc huh t, compCM_apply_of_mem hFc hu t,
      applyCM_apply, compCM_apply_of_mem hDFc hu t]
    let g : ℝ → Y := fun s => F (u t + s • h t) - s • fderiv ℝ F (u t) (h t)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)) s := by
      intro s hs
      have hmem : u t + s • h t ∈ U := (hclose t (u t + s • h t) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
              (norm_nonneg _) zero_le_one
          _ = ‖h‖ := one_mul _
          _ < δ := hh')).1
      have hFd : HasFDerivAt F (fderiv ℝ F (u t + s • h t)) (u t + s • h t) :=
        ((hF.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => u t + s • h t) (h t) s := by
        simpa using (hasDerivAt_id s).smul_const (h t) |>.const_add (u t)
      have hlin : HasDerivAt (fun s : ℝ => s • fderiv ℝ F (u t) (h t))
          (fderiv ℝ F (u t) (h t)) s := by
        simpa using (hasDerivAt_id s).smul_const (fderiv ℝ F (u t) (h t))
      change HasDerivAt ((F ∘ fun s : ℝ => u t + s • h t) -
        fun s : ℝ => s • fderiv ℝ F (u t) (h t)) _ s
      simpa using (hFd.comp_hasDerivAt s hline).sub hlin
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖ ≤ c * ‖h‖ := by
      intro s hs
      have hdist_DF : dist (fderiv ℝ F (u t + s • h t)) (fderiv ℝ F (u t)) < c :=
        (hclose t (u t + s • h t) (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
                (norm_nonneg _) zero_le_one
            _ = ‖h‖ := one_mul _
            _ < δ := hh')).2
      calc ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖
          ≤ ‖fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)‖ * ‖h t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖h‖ := mul_le_mul (by rw [← dist_eq_norm]; exact hdist_DF.le)
            (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg _) hc.le
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g)
      (f' := fun s => (fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t))
      (fun s hs => (hseg s hs).hasDerivWithinAt)
      (fun s hs => hbound s hs)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hgeq : g 1 - g 0 = F (u t + h t) - F (u t) - fderiv ℝ F (u t) (h t) := by
      simp only [g, one_smul, zero_smul, add_zero, sub_zero]
      abel
    rw [hgeq] at hmv
    simpa [one_mul, sub_zero] using hmv
  have hcont_fderiv : ContinuousOn (fun u => applyCM (compCM U (fderiv ℝ F) u)) V := by
    intro u₁ hu₁
    refine ContinuousAt.continuousWithinAt ?_
    have hcont_comp : ContinuousAt (compCM U (fderiv ℝ F)) u₁ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu₁ (half_pos hε)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      have hu' : ∀ t : UI, u t ∈ U := fun t =>
        (hclose t (u t) (by
          rw [dist_eq_norm]
          exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).1
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_)
        (half_lt_self hε)
      change ‖compCM U (fderiv ℝ F) u t - compCM U (fderiv ℝ F) u₁ t‖ ≤ ε / 2
      rw [compCM_apply_of_mem hDFc hu' t, compCM_apply_of_mem hDFc hu₁ t, ← dist_eq_norm]
      exact (hclose t (u t) (by
        rw [dist_eq_norm]
        exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).2.le
    exact applyCM.continuous.continuousAt.comp hcont_comp
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_cast]
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun u => applyCM (compCM U (fderiv ℝ F) u), ⟨V, hopen, hhas⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨V, hopen, hcont_fderiv⟩

/-! ### Section 2: Symmetric positive-definite metric operator, Christoffel symbols, exponential map, and Gauss lemma -/

section LocalMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma metricOp_bounds_on_ball {Ω : Set F} {G : F → F →L[ℝ] F}
    {x₀ : F} (hx₀ : x₀ ∈ Ω) (hΩ : IsOpen Ω)
    (hG_c : ContinuousOn G Ω) (hG_pos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ∃ r > 0, ∃ m > 0, ∃ M > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ v : F,
        m * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫ ∧ ⟪G x v, v⟫ ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hcb : Metric.closedBall x₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hsub₁
  by_cases hnt : Nontrivial F
  · let K : Set (F × F) := Metric.closedBall x₀ r ×ˢ Metric.sphere (0 : F) 1
    have hKc : IsCompact K :=
      (isCompact_closedBall x₀ r).prod (isCompact_sphere (0 : F) 1)
    have hKne : K.Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : F)
      exact ⟨(x₀, ‖v‖⁻¹ • v), Metric.mem_closedBall_self hr.le, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    let φ : F × F → ℝ := fun p => ⟪G p.1 p.2, p.2⟫
    have hφc : ContinuousOn φ K := by
      intro p hp
      have hgp : ContinuousAt G p.1 := hG_c.continuousAt (hΩ.mem_nhds (hcb hp.1))
      exact ((hgp.comp continuousAt_fst).clm_apply continuousAt_snd).inner continuousAt_snd
        |>.continuousWithinAt
    obtain ⟨p₁, hp₁, hmin⟩ := hKc.exists_isMinOn hKne hφc
    obtain ⟨p₂, hp₂, hmax⟩ := hKc.exists_isMaxOn hKne hφc
    have hne₁ : p₁.2 ≠ 0 := by intro h; have := hp₁.2; simp [h] at this
    have hm : 0 < φ p₁ := hG_pos p₁.1 (hcb hp₁.1) p₁.2 hne₁
    have hM : 0 < φ p₂ := lt_of_lt_of_le hm (hmin hp₂)
    refine ⟨r, hr, φ p₁, hm, φ p₂, hM, hcb, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have h1 : φ p₁ ≤ ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ := hmin (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have h2 : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ ≤ φ p₂ := hmax (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have heq : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ = (‖v‖ ^ 2)⁻¹ * ⟪G x v, v⟫ := by
        simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
      have hpos : 0 < ‖v‖ ^ 2 := by positivity
      rw [heq] at h1 h2
      constructor
      · have := mul_le_mul_of_nonneg_right h1 hpos.le
        field_simp at this; linarith
      · have := mul_le_mul_of_nonneg_right h2 hpos.le
        field_simp at this; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨r, hr, 1, one_pos, 1, one_pos, hcb, fun x _ v => ?_⟩
    have : v = 0 := Subsingleton.elim v 0
    simp [this]

/-- Convert a continuous bilinear form on `F` to a continuous linear operator via Riesz duality. -/
def metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) : F →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearMap.comp b

def metricOpCLM : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := metricOp
      map_add' := fun b₁ b₂ => by ext v; simp [metricOp]
      map_smul' := fun c b => by ext v; simp [metricOp] }
    1 (fun b => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm (b v)‖ ≤ ‖b‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      exact ContinuousLinearMap.le_opNorm b v)

@[simp] lemma inner_metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    ⟪metricOp b v, w⟫ = b v w := by
  simp [metricOp, InnerProductSpace.toDual_symm_apply]

lemma isInvertible_of_pos_op {T : F →L[ℝ] F} (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪T v, v⟫) :
    T.IsInvertible := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hp := hpos v hne
    rw [hv, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have hbij : Function.Bijective T :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- Swap arguments of a depth-2 operator derivative `D : F →L[ℝ] (F →L[ℝ] F)`. -/
def flipInner (D : F →L[ℝ] F →L[ℝ] F) (v : F) : F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => D u v
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
    (‖D‖ * ‖v‖) (fun u =>
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipOp (D : F →L[ℝ] F →L[ℝ] F) : F →L[ℝ] F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := flipInner D
      map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun u => by simp [flipInner]
      map_smul' := fun c v => ContinuousLinearMap.ext fun u => by simp [flipInner] }
    ‖D‖ (fun v =>
      ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u =>
        calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipCLM : (F →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun D : F →L[ℝ] F →L[ℝ] F => flipOp D
      map_add' := fun D₁ D₂ => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner]
      map_smul' := fun c D => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner] }
    1 (fun D => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (flipOp D) (norm_nonneg D) fun v => ?_
      change ‖flipOp D v‖ ≤ ‖D‖ * ‖v‖
      refine ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u => ?_
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

omit [FiniteDimensional ℝ F] in
@[simp] lemma flipCLM_apply (D : F →L[ℝ] F →L[ℝ] F) (v u : F) :
    flipCLM D v u = D u v := by
  simp [flipCLM, flipOp, flipInner]

/-- Adjoint of `A : F →L[ℝ] F` applied to `v : F`, packaged as a `CLM`! -/
def adjointApply (A : F →L[ℝ] F) (v : F) : F :=
  (InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)

@[simp] lemma inner_adjointApply (A : F →L[ℝ] F) (v u : F) :
    ⟪adjointApply A v, u⟫ = ⟪A u, v⟫ := by
  simp [adjointApply, InnerProductSpace.toDual_symm_apply, real_inner_comm]

def adjointCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  let mk (A : F →L[ℝ] F) : F →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := adjointApply A
        map_add' := fun v₁ v₂ => by
          apply ext_inner_right ℝ; intro u
          simp [inner_add_right, inner_add_left]
        map_smul' := fun c v => by
          apply ext_inner_right ℝ; intro u
          simp [inner_smul_right, inner_smul_left] }
      ‖A‖ (fun v => by
        change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
        rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
        calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)
  LinearMap.mkContinuous
    { toFun := mk
      map_add' := fun A₁ A₂ => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (A₁ + A₂) v, u⟫ = ⟪adjointApply A₁ v + adjointApply A₂ v, u⟫
        simp [inner_add_left]
      map_smul' := fun c A => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (c • A) v, u⟫ = ⟪c • adjointApply A v, u⟫
        simp [inner_smul_left] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (mk A) (norm_nonneg A) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
      calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)

@[simp] lemma adjointCLM_apply (A : F →L[ℝ] F) (v : F) :
    adjointCLM A v = adjointApply A v := by
  simp [adjointCLM]

/-- Christoffel quadratic map `q(x, v) = Γ(x)(v, v)` associated to a metric operator `G`. -/
def christoffelQuad (G : F → F →L[ℝ] F) (x v : F) : F :=
  (G x).inverse (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)

lemma inner_christoffelQuad {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v u : F) :
    ⟪G x (christoffelQuad G x v), u⟫ =
      ⟪fderiv ℝ G x v v, u⟫ - (2 : ℝ)⁻¹ * ⟪fderiv ℝ G x u v, v⟫ := by
  obtain ⟨e, he⟩ := isInvertible_of_pos_op hpos
  have hinv : (G x).inverse = e.symm.toContinuousLinearMap := by
    rw [← he]
    exact ContinuousLinearMap.inverse_equiv e
  rw [christoffelQuad, hinv, ← he]
  have happ : (e : F →L[ℝ] F) ((e.symm : F →L[ℝ] F)
      (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)) =
      fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v :=
    e.apply_symm_apply _
  rw [happ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    adjointCLM_apply, inner_adjointApply, flipCLM_apply]

lemma christoffelQuad_smul (G : F → F →L[ℝ] F) (x : F) (c : ℝ) (v : F) :
    christoffelQuad G x (c • v) = (c ^ 2) • christoffelQuad G x v := by
  have hrhs : fderiv ℝ G x (c • v) (c • v) -
      (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v) =
      (c ^ 2) • (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v) := by
    simp only [map_smul, smul_apply, smul_sub, smul_smul]
    rw [show c * c = c ^ 2 by ring, show (2 : ℝ)⁻¹ * c ^ 2 = c ^ 2 * (2 : ℝ)⁻¹ by ring]
  change (G x).inverse (fderiv ℝ G x (c • v) (c • v) -
    (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v)) = _
  rw [hrhs, map_smul]
  rfl

lemma contDiffOn_christoffelQuad {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ContDiffOn ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (Ω ×ˢ univ) := by
  intro p hp
  have hp1 : p.1 ∈ Ω := hp.1
  have hinv_diff : ContDiffAt ℝ 1 (fun x => (G x).inverse) p.1 := by
    have hM : ContDiffAt ℝ 1 G p.1 := (hG.contDiffAt (hΩ.mem_nhds hp1)).of_le (by norm_cast)
    exact (isInvertible_of_pos_op (hpos p.1 hp1)).contDiffAt_map_inverse.comp p.1 hM
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) p.1 :=
    (hG.contDiffAt (hΩ.mem_nhds hp1)).fderiv_right (m := 1) (by norm_cast)
  have h1 : ContDiffAt ℝ 1 (fun q : F × F => fderiv ℝ G q.1 q.2 q.2) p :=
    ((hDG.comp p contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun q : F × F =>
      adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p := by
    have hflip_cd : ContDiff ℝ 1 (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(flipCLM (F := F)).differentiable, by
        have h : fderiv ℝ (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) =
            fun _ => flipCLM (F := F) :=
          funext fun x => (flipCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    have hflip1 : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1)) p :=
      hflip_cd.contDiffAt.comp p (hDG.comp p contDiffAt_fst)
    have hflip : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1) q.2) p :=
      hflip1.clm_apply contDiffAt_snd
    have hadj_cd : ContDiff ℝ 1 (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(adjointCLM (F := F)).differentiable, by
        have h : fderiv ℝ (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) =
            fun _ => adjointCLM (F := F) :=
          funext fun x => (adjointCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    exact (hadj_cd.contDiffAt.comp p hflip).clm_apply contDiffAt_snd
  have hrhs : ContDiffAt ℝ 1 (fun q : F × F =>
      fderiv ℝ G q.1 q.2 q.2 - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p :=
    h1.sub (h2.const_smul (2 : ℝ)⁻¹)
  exact ((hinv_diff.comp p contDiffAt_fst).clm_apply hrhs).contDiffWithinAt

lemma hasFDerivAt_christoffelQuad_zero {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (x₀ : F) (hx₀ : x₀ ∈ Ω) :
    HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2) (0 : F × F →L[ℝ] F) (x₀, 0) := by
  have hd : ContDiffAt ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) :=
    (contDiffOn_christoffelQuad hΩ hG hpos).contDiffAt
      ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have hzero : ∀ x : F, christoffelQuad G x 0 = 0 := by intro x; simp [christoffelQuad]
  have hf := (hd.differentiableAt one_ne_zero).hasFDerivAt
  suffices fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) = 0 by
    rwa [this] at hf
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  have h1 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (dx, 0) = 0 := by
    have hx_d : HasDerivAt (fun s : ℝ => x₀ + s • dx) dx 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x₀
    have hline : HasDerivAt (fun s : ℝ => (x₀ + s • dx, (0 : F))) (dx, 0) 0 :=
      hx_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : F))
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀ + (0 : ℝ) • dx, (0 : F)) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hconst : (fun p : F × F => christoffelQuad G p.1 p.2) ∘
        (fun s : ℝ => (x₀ + s • dx, (0 : F))) = fun _ => 0 :=
      funext fun s => hzero _
    exact hc.unique (by rw [hconst]; exact hasDerivAt_const 0 0)
  have h2 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (0, dv) = 0 := by
    have hv_d : HasDerivAt (fun s : ℝ => s • dv) dv 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const dv
    have hline : HasDerivAt (fun s : ℝ => (x₀, s • dv)) (0, dv) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).prodMk hv_d
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀, (0 : ℝ) • dv) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hquad : (fun p : F × F => christoffelQuad G p.1 p.2) ∘ (fun s : ℝ => (x₀, s • dv)) =
        fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv :=
      funext fun s => christoffelQuad_smul G x₀ s dv
    have hd_quad : HasDerivAt (fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (christoffelQuad G x₀ dv)
    exact hc.unique (by rw [hquad]; exact hd_quad)
  have hsplit : (dx, dv) = (dx, (0 : F)) + ((0 : F), dv) := by simp
  rw [hsplit, map_add, h1, h2, add_zero]
  rfl

def pairCM : C(UI, F) × C(UI, F) →L[ℝ] C(UI, F × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t =>
        max_le_max (ContinuousMap.norm_coe_le_norm p.1 t) (ContinuousMap.norm_coe_le_norm p.2 t))

omit [FiniteDimensional ℝ F] in
@[simp] lemma pairCM_apply (p : C(UI, F) × C(UI, F)) (t : UI) :
    pairCM p t = (p.1 t, p.2 t) := rfl

/-- Geodesic operator whose zero locus gives geodesics `γ(t) = p + ∫₀ᵗ w`, `w(t) = v - ∫₀ᵗ Γ(γ, w)`. -/
def geodOp [CompleteSpace F] (Ω : Set F) (G : F → F →L[ℝ] F)
    (z : F × F × C(UI, F) × C(UI, F)) : F × F × C(UI, F) × C(UI, F) :=
  (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
    z.2.2.2 - constCM z.2.1 +
      intOp (compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
        (pairCM (z.2.2.1, z.2.2.2))))

/-- Linearization of `geodOp` at `(x₀, 0, const x₀, 0)` as a `ContinuousLinearEquiv`. -/
def geodLinEquiv [CompleteSpace F] :
    (F × F × C(UI, F) × C(UI, F)) ≃L[ℝ] (F × F × C(UI, F) × C(UI, F)) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
        z.2.2.2 - constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_sub]
      cont := by fun_prop }
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 + constCM z.1 + intOp (z.2.2.2 + constCM z.2.1),
        z.2.2.2 + constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_add]
      cont := by fun_prop }
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add, map_sub]; abel
      · ext t; simp)
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add]; abel
      · ext t; simp)

def shearEquiv : (F × F) ≃L[ℝ] (F × F) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun pv : F × F => (pv.1, pv.1 + pv.2)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp
      cont := by fun_prop }
    { toFun := fun pq : F × F => (pq.1, pq.2 - pq.1)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp [smul_sub]
      cont := by fun_prop }
    (fun _ => by ext <;> simp)
    (fun _ => by ext <;> simp)

/-- Main Euclidean local Riemannian geometry package around `x₀ ∈ Ω`. -/
structure LocalExpData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (Ω : Set F) (G : F → F →L[ℝ] F) (x₀ : F) where
  δ : ℝ
  ε : ℝ
  r : ℝ
  hδ : 0 < δ
  hε : 0 < ε
  hr : 0 < r
  hr_le_δ : r ≤ δ
  geod : F × F → C(UI, F)
  vel : F × F → C(UI, F)
  expMap : F × F → F
  invMap : F → F → F
  hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t ∈ Ω
  hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s)
  hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
      christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s))
  hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p
  hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
    geod (p, lam • v) t =
      geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩
  hexp_eq : ∀ p v, expMap (p, v) = geod (p, v) 1
  hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v
  hball_sub_δ : ∀ p ∈ Metric.ball x₀ r, ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 → v ∈ Metric.ball (0 : F) δ
  hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫
  hleft_inv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    invMap p (expMap (p, v)) = v
  hright_inv : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    expMap (p, invMap p q) = q
  hinv_lt : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2
  hopen_V : ∀ p ∈ Metric.ball x₀ r,
    IsOpen (expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}))
  hinv_c1_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ContDiffAt ℝ 1 (invMap p) q
  hr_sub_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ Metric.ball x₀ r,
    q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) ∧
      ⟪G p (invMap p q), invMap p q⟫ < (ε / 2) ^ 2
  hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
    ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
      fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫
  hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v)
  hradial : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    fderiv ℝ (fun v' => expMap (p, v')) v v = vel (p, v) 1
  hexp_c1_joint : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 expMap (p, v)
  hvel_c1_joint : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 vel (p, v)
  hinv_c1_joint : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ContDiffAt ℝ 1 (Function.uncurry invMap) (p, q)
  hDf_zero : ∀ p ∈ Metric.ball x₀ δ,
    fderiv ℝ (fun v' => expMap (p, v')) 0 = ContinuousLinearMap.id ℝ F
  hvel_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, vel (p, 0) t = 0
  hvel_scale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
    vel (p, lam • v) t =
      lam • vel (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩

set_option maxHeartbeats 800000 in
lemma exists_localExpData {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    {x₀ : F} (hx₀ : x₀ ∈ Ω) :
    Nonempty (LocalExpData Ω G x₀) := by
  let Z := F × F × C(UI, F) × C(UI, F)
  let z₀ : Z := (x₀, 0, constCM x₀, 0)
  have hQ_c1 : ContDiffOn ℝ 1 (fun q : F × F => christoffelQuad G q.1 q.2) (Ω ×ˢ univ) :=
    contDiffOn_christoffelQuad hΩ hG hpos
  have hpair_mem : ∀ t : UI, pairCM (constCM x₀, (0 : C(UI, F))) t ∈ Ω ×ˢ (univ : Set F) :=
    fun _ => ⟨hx₀, mem_univ _⟩
  let compQ : C(UI, F × F) → C(UI, F) :=
    compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
  have hcomp_c1 : ContDiffAt ℝ 1 compQ (pairCM (constCM x₀, 0)) :=
    contDiffAt_compCM_one (hΩ.prod isOpen_univ) hQ_c1 hpair_mem
  have hgeodOp_c1 : ContDiffAt ℝ 1 (geodOp Ω G) z₀ := by
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun z : Z => z.2.1) z₀ := contDiffAt_fst.comp z₀ contDiffAt_snd
    have h3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
      contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have h4 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) z₀ :=
      contDiffAt_snd.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have hc3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1 - constCM z.1 - intOp z.2.2.2) z₀ :=
      (h3.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h1)).sub
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ h4)
    have hgw : ContDiffAt ℝ 1 (fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ :=
      (pairCM (F := F)).contDiff.contDiffAt.comp z₀ (h3.prodMk h4)
    have hQgw : ContDiffAt ℝ 1 (fun z : Z => compQ (pairCM (z.2.2.1, z.2.2.2))) z₀ :=
      hcomp_c1.comp (f := fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ hgw
    have hc4 : ContDiffAt ℝ 1 (fun z : Z =>
        z.2.2.2 - constCM z.2.1 + intOp (compQ (pairCM (z.2.2.1, z.2.2.2)))) z₀ :=
      (h4.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h2)).add
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ hQgw)
    exact h1.prodMk (h2.prodMk (hc3.prodMk hc4))
  have hgeodOp_fderiv : HasFDerivAt (geodOp Ω G) (geodLinEquiv (F := F) : Z →L[ℝ] Z) z₀ := by
    have hQ0 := hasFDerivAt_christoffelQuad_zero hΩ hG hpos x₀ hx₀
    have hcomp_fderiv : HasFDerivAt compQ (0 : C(UI, F × F) →L[ℝ] C(UI, F)) (pairCM (constCM x₀, 0)) := by
      have hfd := (hcomp_c1.differentiableAt one_ne_zero).hasFDerivAt
      suffices fderiv ℝ compQ (pairCM (constCM x₀, 0)) = 0 by rwa [this] at hfd
      have hopen : {u : C(UI, F × F) | ∀ t : UI, u t ∈ Ω ×ˢ (univ : Set F)} ∈
          𝓝 (pairCM (constCM x₀, 0)) :=
        (isOpen_mem_forall_UI (hΩ.prod isOpen_univ)).mem_nhds hpair_mem
      ext h t
      have hev : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t)
          (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h t) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (pairCM (constCM x₀, 0))
        have hfd' : HasFDerivAt compQ (fderiv ℝ compQ (pairCM (constCM x₀, 0)))
            (pairCM (constCM x₀, 0) + (0 : ℝ) • h) := by simpa using hfd
        have h2 : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h))
            (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h) 0 := by
          simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 h1
        exact (evalCM (E := F) t).hasFDerivAt.comp_hasDerivAt 0 h2
      have hev2 : HasDerivAt (fun s : ℝ =>
          christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) 0 0 := by
        have hline : HasDerivAt (fun s : ℝ => (x₀, (0 : F)) + s • h t) (h t) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h t)).const_add (x₀, (0 : F))
        have hQ0' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
            (0 : F × F →L[ℝ] F) ((x₀, (0 : F)) + (0 : ℝ) • h t) := by simpa using hQ0
        have hc := hQ0'.comp_hasDerivAt 0 hline
        simpa [Function.comp_def] using hc
      have hEq : (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t) =ᶠ[𝓝 0]
          (fun s : ℝ => christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) := by
        have hcont : ContinuousAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) 0 := by
          fun_prop
        filter_upwards [hcont.preimage_mem_nhds (by simpa using hopen)] with s hs
        have hs' : ∀ τ : UI, (pairCM (constCM x₀, 0) + s • h) τ ∈ Ω ×ˢ (univ : Set F) :=
          fun τ => ⟨hs τ.1 τ.2.1 τ.2.2, mem_univ _⟩
        rw [compCM_apply_of_mem hQ_c1.continuousOn hs' t]
        simp [pairCM]
      exact (hev.congr_of_eventuallyEq hEq.symm).unique hev2
    have h1 : HasFDerivAt (fun z : Z => z.1) (ContinuousLinearMap.fst ℝ F _) z₀ := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : Z => z.2.1)
        ((ContinuousLinearMap.fst ℝ F _).comp (ContinuousLinearMap.snd ℝ F _)) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have h3 : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have h4 : HasFDerivAt (fun z : Z => z.2.2.2)
        ((ContinuousLinearMap.snd ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_snd.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have hgw := (pairCM (F := F)).hasFDerivAt.comp z₀ (h3.prodMk h4)
    have hc3 := (h3.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h1)).sub
      ((intOp (E := F)).hasFDerivAt.comp z₀ h4)
    have hc4 := (h4.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h2)).add
      ((intOp (E := F)).hasFDerivAt.comp z₀ (hcomp_fderiv.comp z₀ hgw))
    refine (h1.prodMk (h2.prodMk (hc3.prodMk hc4))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t; change (z.2.2.1 - constCM z.1 - intOp z.2.2.2) t = _; simp [geodLinEquiv]
    · ext t; change (z.2.2.2 - constCM z.2.1 + intOp (0 : C(UI, F))) t = _; simp [geodLinEquiv]
  let φ : OpenPartialHomeomorph Z Z :=
    hgeodOp_c1.toOpenPartialHomeomorph (geodOp Ω G) hgeodOp_fderiv one_ne_zero
  have hφz₀ : z₀ ∈ φ.source :=
    hgeodOp_c1.mem_toOpenPartialHomeomorph_source hgeodOp_fderiv one_ne_zero
  let w₀ : Z := (x₀, 0, 0, 0)
  have hgeodOp_z₀ : geodOp Ω G z₀ = w₀ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t
      change constCM x₀ t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), (0 : C(UI, F)) (projUI s) = 0
      simp
    · ext t
      have h0 : compQ (pairCM (constCM x₀, 0)) = 0 := by
        ext s
        rw [compCM_apply_of_mem hQ_c1.continuousOn hpair_mem s]
        simp [christoffelQuad]
      change (0 : F) - 0 + ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (constCM x₀, 0)) (projUI s) = 0
      rw [h0]
      simp
  have hw₀ : w₀ ∈ φ.target := by
    rw [← hgeodOp_z₀]
    exact hgeodOp_c1.image_mem_toOpenPartialHomeomorph_target hgeodOp_fderiv one_ne_zero
  have hφsymm_c1 : ContDiffAt ℝ 1 φ.symm w₀ := by
    have := hgeodOp_c1.to_localInverse hgeodOp_fderiv one_ne_zero
    rwa [hgeodOp_z₀] at this
  have hφsymm_w₀ : φ.symm w₀ = z₀ := by
    rw [← hgeodOp_z₀]
    exact φ.left_inv hφz₀
  let geod : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.1
  let vel : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.2
  let expMap : F × F → F := fun pv => geod pv 1
  let Ψ : F × F → F × F := fun pv => (pv.1, expMap pv)
  have hφsymm_fderiv : HasFDerivAt φ.symm ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) w₀ := by
    have h2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm w₀) (geodOp Ω G z₀) := by
      rw [hgeodOp_z₀]
      exact (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : φ.symm ∘ geodOp Ω G =ᶠ[𝓝 z₀] id := by
      filter_upwards [φ.open_source.mem_nhds hφz₀] with z hz
      exact φ.left_inv hz
    have hcomp' : fderiv ℝ φ.symm w₀ ∘L (geodLinEquiv (F := F) : Z →L[ℝ] Z) =
        ContinuousLinearMap.id ℝ Z :=
      ((h2.comp z₀ hgeodOp_fderiv).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z₀)
    have hfd := (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    suffices fderiv ℝ φ.symm w₀ = ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) by rwa [this] at hfd
    apply ContinuousLinearMap.ext; intro y
    have := congrArg (fun L : Z →L[ℝ] Z => L ((geodLinEquiv (F := F)).symm y)) hcomp'
    simpa using this
  have hprojγ : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
    contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ (x₀, 0) := by
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hsym_comp : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.comp (x₀, 0) hemb
    have hγ : ContDiffAt ℝ 1 geod (x₀, 0) := by
      have hz : (φ.symm ((x₀, (0 : F)).1, (x₀, (0 : F)).2, 0, 0)) = z₀ := hφsymm_w₀
      rw [← hz] at hprojγ
      exact hprojγ.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) hsym_comp
    have hexp : ContDiffAt ℝ 1 expMap (x₀, 0) :=
      (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp (f := geod) (x₀, 0) hγ
    exact contDiffAt_fst.prodMk hexp
  have hΨ_fderiv : HasFDerivAt Ψ (shearEquiv (F := F) : F × F →L[ℝ] F × F) (x₀, 0) := by
    have h0c : HasFDerivAt (fun _ : F × F => (0 : C(UI, F))) (0 : F × F →L[ℝ] C(UI, F)) (x₀, 0) :=
      hasFDerivAt_const (0 : C(UI, F)) (x₀, 0)
    have hemb : HasFDerivAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        ((ContinuousLinearMap.fst ℝ F F).prod
          ((ContinuousLinearMap.snd ℝ F F).prod
            ((0 : F × F →L[ℝ] C(UI, F)).prod (0 : F × F →L[ℝ] C(UI, F))))) (x₀, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (h0c.prodMk h0c))
    have hproj_fd : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    rw [← hφsymm_w₀] at hproj_fd
    have hγ := hproj_fd.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0)
      (hφsymm_fderiv.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (x₀, 0) hemb)
    have h := hasFDerivAt_fst.prodMk ((evalCM (E := F) (1 : UI)).hasFDerivAt.comp (x₀, 0) hγ)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun pv => Prod.ext ?_ ?_
    · simp [shearEquiv]
    · dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, evalCM_apply]
      change ((geodLinEquiv (F := F)).symm (pv.1, pv.2, 0, 0)).2.2.1 1 = pv.1 + pv.2
      simp [geodLinEquiv, intOp_apply, intervalIntegral.integral_const]
  let ψ : OpenPartialHomeomorph (F × F) (F × F) :=
    hΨ_c1.toOpenPartialHomeomorph Ψ hΨ_fderiv one_ne_zero
  have hψ_mem : (x₀, (0 : F)) ∈ ψ.source :=
    hΨ_c1.mem_toOpenPartialHomeomorph_source hΨ_fderiv one_ne_zero
  have hΨ_zero : Ψ (x₀, 0) = (x₀, x₀) := by
    change (x₀, (φ.symm w₀).2.2.1 1) = (x₀, x₀)
    rw [hφsymm_w₀]
    rfl
  have hψ_target : (x₀, x₀) ∈ ψ.target := by
    rw [← hΨ_zero]
    exact hΨ_c1.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv one_ne_zero
  have hψsymm_c1 : ContDiffAt ℝ 1 ψ.symm (x₀, x₀) := by
    have := hΨ_c1.to_localInverse hΨ_fderiv one_ne_zero
    rwa [hΨ_zero] at this
  have hψsymm_zero : ψ.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hΨ_zero]
    exact ψ.left_inv hψ_mem
  let invMap : F → F → F := fun p q => (ψ.symm (p, q)).2
  obtain ⟨ρ₁, hρ₁, hφ_ball⟩ := Metric.isOpen_iff.mp φ.open_source z₀ hφz₀
  obtain ⟨ρ₂, hρ₂, hΩ_ball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ρ := min ρ₁ (ρ₂ / 2)
  have hρ : 0 < ρ := by positivity
  have hgood_pv : ∀ᶠ pv : F × F in 𝓝 (x₀, (0 : F)),
      (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (pv.1, pv.2, 0, 0)) z₀ < ρ ∧
      pv ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (pv.1, pv.2, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ pv ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ pv) := by
    have hemb : ContinuousAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) := by fun_prop
    have hcomp_c : ContinuousAt (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.continuousAt.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) hemb
    have hball_mem : Metric.ball z₀ ρ ∈ 𝓝 (φ.symm (x₀, 0, 0, 0)) := by
      change Metric.ball z₀ ρ ∈ 𝓝 (φ.symm w₀)
      rw [hφsymm_w₀]
      exact Metric.ball_mem_nhds z₀ hρ
    filter_upwards
      [hemb.preimage_mem_nhds (φ.open_target.mem_nhds hw₀),
       hcomp_c.preimage_mem_nhds hball_mem,
       ψ.open_source.mem_nhds hψ_mem,
       hemb.preimage_mem_nhds (hφsymm_c1.eventually (by simp)),
       hΨ_c1.eventually (by simp),
       hΨ_c1.continuousAt.preimage_mem_nhds
         (by rw [hΨ_zero]; exact hψsymm_c1.eventually (by simp))] with pv a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pv
  let δ := min δ₀ ρ
  have hδ : 0 < δ := by positivity
  have hpv_prop : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      (p, v, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (p, v, 0, 0)) z₀ < ρ ∧
      (p, v) ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (p, v, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ (p, v) ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ (p, v)) := by
    intro p hp v hv
    apply hδ₀_prop (a := (p, v))
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t ∈ Ω := by
    intro p hp v hv t
    have hdist := (hpv_prop p hp v hv).2.1
    apply hΩ_ball
    rw [Metric.mem_ball]
    have h1 : dist (geod (p, v) t) x₀ ≤ ‖geod (p, v) - constCM x₀‖ := by
      rw [dist_eq_norm]
      exact ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) t
    have h2 : ‖geod (p, v) - constCM x₀‖ ≤ dist (φ.symm (p, v, 0, 0)) z₀ := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith [min_le_right ρ₁ (ρ₂ / 2)]
  have hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h1 : (φ.symm (p, v, 0, 0)).1 = p := by
      have := congrArg Prod.fst hfp; simpa [φ, geodOp] using this
    have h3 : (geod (p, v) - constCM p - intOp (vel (p, v))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.1 t) hfp
      simpa [φ, geodOp, geod, vel, h1] using this
    change geod (p, v) t - p - ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) = 0 at h3
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h3
    exact h3.trans (add_comm _ _)
  have hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
        christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h2 : (φ.symm (p, v, 0, 0)).2.1 = v := by
      have := congrArg (fun z : Z => z.2.1) hfp; simpa [φ, geodOp] using this
    have h4 : (vel (p, v) - constCM v + intOp (compQ (pairCM (geod (p, v), vel (p, v))))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.2 t) hfp
      simpa [φ, geodOp, geod, vel, compQ, h2] using this
    change vel (p, v) t - v + ∫ s in (0 : ℝ)..(t : ℝ),
      compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) = 0 at h4
    have hint : ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
      congr 1; funext s
      rw [compCM_apply_of_mem hQ_c1.continuousOn
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩) (projUI s)]
      rfl
    rw [hint] at h4
    have := eq_neg_of_add_eq_zero_left h4
    rw [sub_eq_iff_eq_add] at this
    simpa [sub_eq_add_neg, add_comm] using this
  have hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p := by
    intro p hp t
    let zp : Z := (p, 0, constCM p, 0)
    have hzp_in : zp ∈ φ.source := by
      apply hφ_ball
      rw [Metric.mem_ball]
      have hd1 : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
      have hd2 : dist (constCM p) (constCM x₀) < ρ := by
        have : ‖constCM p - constCM x₀‖ ≤ ‖p - x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
        rw [dist_eq_norm]; exact lt_of_le_of_lt this (by simpa [dist_eq_norm] using hd1)
      have : dist zp z₀ = max (dist p x₀) (dist (constCM p) (constCM x₀)) := by
        change max (dist p x₀) (max (dist (0 : F) 0) (max (dist (constCM p) (constCM x₀)) (dist (0 : C(UI, F)) 0))) = _
        simp [dist_self]
      rw [this]
      exact (max_lt hd1 hd2).trans_le (min_le_left _ _)
    have hfp : φ zp = (p, 0, 0, 0) := by
      change geodOp Ω G zp = (p, 0, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change constCM p s - p - ∫ u in (0 : ℝ)..(s : ℝ), (0 : C(UI, F)) (projUI u) = 0
        simp
      · ext s
        have hp_Ω : p ∈ Ω := hΩ_ball (by
          rw [Metric.mem_ball]
          have hd : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
          have hρ_le : ρ ≤ ρ₂ / 2 := min_le_right _ _
          linarith)
        have h0 : compQ (pairCM (constCM p, 0)) = 0 := by
          ext τ
          rw [compCM_apply_of_mem hQ_c1.continuousOn (fun _ => ⟨hp_Ω, mem_univ _⟩) τ]
          simp [christoffelQuad]
        change (0 : F) - 0 + ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (constCM p, 0)) (projUI u) = 0
        rw [h0]; simp
    have heq := φ.left_inv hzp_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, zp] using this

  have hgeod_hasDeriv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      HasDerivAt (fun s : ℝ => p + intFun (vel (p, v)) s) (vel (p, v) t) (t : ℝ) := by
    intro p hp v hv t
    simpa using (hasDerivAt_intFun (vel (p, v)) t).const_add p
  have hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫ := by
    intro p hp v hv t
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Efun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), we s⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hderiv_zero : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Efun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := (h1.clm_apply hwd).inner ℝ hwd
      have hval : ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we s⟫ +
          ⟪G (γe s) (we s), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0 := by
        change ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we τ⟫ +
          ⟪G (γe τ) (we τ), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, inner_add_left, map_neg, inner_neg_left, inner_neg_right,
          hsym (geod (p, v) τ) (hgeod_mem p hp v hv τ) (vel (p, v) τ)
            (christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)),
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        ring
      have h2' : HasDerivAt Efun 0 s :=
        h2.congr_deriv (by rw [← hval]; ring)
      exact h2'.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Efun)
      (fun s hs => (hderiv_zero s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv_zero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      t.2 (left_mem_Icc.mpr zero_le_one)
    have h0 : Efun 0 = ⟪G p v, v⟫ := by
      change ⟪G (γe (0 : UI)) (we (0 : UI)), we (0 : UI)⟫ = ⟪G p v, v⟫
      rw [hγe_eq 0, hwe_eq 0, hgeod_eq p hp v hv 0, hvel_eq p hp v hv 0]
      simp
    have ht : Efun t = ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ := by
      simp [Efun, hγe_eq t, hwe_eq t]
    exact ht.symm.trans (hconst.trans h0)
  have hvel_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, vel (p, 0) t = 0 := by
    intro p hp t
    have hsp := hspeed p hp 0 (Metric.mem_ball_self hδ) t
    simp only [map_zero, inner_zero_left] at hsp
    have hmem := hgeod_mem p hp 0 (Metric.mem_ball_self hδ) t
    by_contra hne
    exact (hpos _ hmem _ hne).ne' hsp
  have hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
      geod (p, lam • v) t =
        geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩ := by
    intro p hp v hv lam hlam t
    let sc (s : UI) : UI :=
      ⟨lam * s, ⟨mul_nonneg hlam.1 s.2.1, by nlinarith [hlam.1, hlam.2, s.2.1, s.2.2]⟩⟩
    have hsc_cont : Continuous sc :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ₁ : C(UI, F) := ⟨fun s => geod (p, v) (sc s), (geod (p, v)).continuous.comp hsc_cont⟩
    let w₁ : C(UI, F) := ⟨fun s => lam • vel (p, v) (sc s),
      continuous_const.smul ((vel (p, v)).continuous.comp hsc_cont)⟩
    let z₁ : Z := (p, lam • v, γ₁, w₁)
    have hz₁_in : z₁ ∈ φ.source := by
      apply hφ_ball
      have hdist := (hpv_prop p hp v hv).2.1
      rw [Metric.mem_ball]
      have hd_p : dist p x₀ < ρ := by
        have := Metric.mem_ball.mp hp
        exact lt_of_lt_of_le this (min_le_right _ _)
      have hd_v : dist (lam • v) 0 < ρ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
        have hv_lt : ‖v‖ < ρ := by
          have hv1 : dist v 0 < δ := Metric.mem_ball.mp hv
          rw [dist_zero_right] at hv1
          exact lt_of_lt_of_le hv1 (min_le_right _ _)
        calc lam * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < ρ := hv_lt
      have hd_γ : dist γ₁ (constCM x₀) < ρ := by
        have hle : ‖γ₁ - constCM x₀‖ ≤ ‖geod (p, v) - constCM x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
            ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) (sc s)
        have hlt : ‖geod (p, v) - constCM x₀‖ < ρ := by
          simpa [z₀, geod, dist_eq_norm] using
            lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_eq_norm]; exact lt_of_le_of_lt hle hlt
      have hd_w : dist w₁ 0 < ρ := by
        have hle : ‖w₁‖ ≤ ‖vel (p, v)‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => by
            change ‖lam • vel (p, v) (sc s)‖ ≤ ‖vel (p, v)‖
            rw [norm_smul, Real.norm_of_nonneg hlam.1]
            calc lam * ‖vel (p, v) (sc s)‖ ≤ 1 * ‖vel (p, v)‖ :=
                  mul_le_mul hlam.2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
              _ = ‖vel (p, v)‖ := one_mul _
        have hlt : ‖vel (p, v)‖ < ρ := by
          simpa [z₀, vel, dist_zero_right] using
            lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_zero_right]; exact lt_of_le_of_lt hle hlt
      have : dist z₁ z₀ = max (dist p x₀) (max (dist (lam • v) 0)
          (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) := by
        change max (dist p x₀) (max (dist (lam • v) 0) (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) = _
        rfl
      rw [this]
      exact (max_lt hd_p (max_lt hd_v (max_lt hd_γ hd_w))).trans_le (min_le_left _ _)
    have hfp : φ z₁ = (p, lam • v, 0, 0) := by
      change geodOp Ω G z₁ = (p, lam • v, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change geod (p, v) (sc s) - p - ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) = 0
        rw [hgeod_eq p hp v hv (sc s)]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) =
            ∫ r in (0 : ℝ)..(lam * (s : ℝ)), vel (p, v) (projUI r) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              w₁ (projUI u) = lam • vel (p, v) (projUI (lam * u)) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            simp only [w₁, ContinuousMap.coe_mk, sc, projUI_of_mem ⟨hu.1, hle1⟩]
            congr 2
            exact Subtype.ext (by simp [projUI_of_mem hlu])
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => vel (p, v) (projUI r)) (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub, add_sub_cancel_left, sub_self]
      · ext s
        change lam • vel (p, v) (sc s) - lam • v + ∫ u in (0 : ℝ)..(s : ℝ),
          compQ (pairCM (γ₁, w₁)) (projUI u) = 0
        rw [hvel_eq p hp v hv (sc s), smul_sub]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (γ₁, w₁)) (projUI u) =
            lam • ∫ r in (0 : ℝ)..(lam * (s : ℝ)),
              christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              compQ (pairCM (γ₁, w₁)) (projUI u) =
              lam • (lam • christoffelQuad G (geod (p, v) (projUI (lam * u)))
                (vel (p, v) (projUI (lam * u)))) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            rw [compCM_apply_of_mem hQ_c1.continuousOn
              (fun τ => ⟨hgeod_mem p hp v hv (sc τ), mem_univ _⟩) (projUI u)]
            change christoffelQuad G (geod (p, v) (sc (projUI u)))
              (lam • vel (p, v) (sc (projUI u))) = _
            rw [christoffelQuad_smul, sq, mul_smul]
            have hsc_eq : sc (projUI u) = projUI (lam * u) :=
              Subtype.ext (by simp [sc, projUI_of_mem ⟨hu.1, hle1⟩, projUI_of_mem hlu])
            rw [hsc_eq]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul,
            intervalIntegral.integral_smul]
          congr 1
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)))
            (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub]
        abel
    have heq := φ.left_inv hz₁_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, z₁, γ₁, sc] using this
  have hvel_scale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
      vel (p, lam • v) t =
        lam • vel (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩ := by
    intro p hp v hv lam hlam t
    let sc (s : UI) : UI :=
      ⟨lam * s, ⟨mul_nonneg hlam.1 s.2.1, by nlinarith [hlam.1, hlam.2, s.2.1, s.2.2]⟩⟩
    have hsc_cont : Continuous sc :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ₁ : C(UI, F) := ⟨fun s => geod (p, v) (sc s), (geod (p, v)).continuous.comp hsc_cont⟩
    let w₁ : C(UI, F) := ⟨fun s => lam • vel (p, v) (sc s),
      continuous_const.smul ((vel (p, v)).continuous.comp hsc_cont)⟩
    let z₁ : Z := (p, lam • v, γ₁, w₁)
    have hz₁_in : z₁ ∈ φ.source := by
      apply hφ_ball
      have hdist := (hpv_prop p hp v hv).2.1
      rw [Metric.mem_ball]
      have hd_p : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
      have hd_v : dist (lam • v) 0 < ρ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
        have hv_lt : ‖v‖ < ρ := lt_of_lt_of_le (by rw [← dist_zero_right]; exact Metric.mem_ball.mp hv) (min_le_right _ _)
        calc lam * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < ρ := hv_lt
      have hd_γ : dist γ₁ (constCM x₀) < ρ := by
        have hle : ‖γ₁ - constCM x₀‖ ≤ ‖geod (p, v) - constCM x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
            ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) (sc s)
        have hlt : ‖geod (p, v) - constCM x₀‖ < ρ := by
          simpa [z₀, geod, dist_eq_norm] using
            lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_eq_norm]; exact lt_of_le_of_lt hle hlt
      have hd_w : dist w₁ 0 < ρ := by
        have hle : ‖w₁‖ ≤ ‖vel (p, v)‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => by
            change ‖lam • vel (p, v) (sc s)‖ ≤ ‖vel (p, v)‖
            rw [norm_smul, Real.norm_of_nonneg hlam.1]
            calc lam * ‖vel (p, v) (sc s)‖ ≤ 1 * ‖vel (p, v)‖ :=
                  mul_le_mul hlam.2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
              _ = ‖vel (p, v)‖ := one_mul _
        have hlt : ‖vel (p, v)‖ < ρ := by
          simpa [z₀, vel, dist_zero_right] using
            lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_zero_right]; exact lt_of_le_of_lt hle hlt
      have : dist z₁ z₀ = max (dist p x₀) (max (dist (lam • v) 0)
          (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) := rfl
      rw [this]
      exact (max_lt hd_p (max_lt hd_v (max_lt hd_γ hd_w))).trans_le (min_le_left _ _)
    have hfp : φ z₁ = (p, lam • v, 0, 0) := by
      change geodOp Ω G z₁ = (p, lam • v, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change geod (p, v) (sc s) - p - ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) = 0
        rw [hgeod_eq p hp v hv (sc s)]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) =
            ∫ r in (0 : ℝ)..(lam * (s : ℝ)), vel (p, v) (projUI r) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              w₁ (projUI u) = lam • vel (p, v) (projUI (lam * u)) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            simp only [w₁, ContinuousMap.coe_mk, sc, projUI_of_mem ⟨hu.1, hle1⟩]
            congr 2
            exact Subtype.ext (by simp [projUI_of_mem hlu])
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
          simpa [mul_zero] using intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => vel (p, v) (projUI r)) (a := (0 : ℝ)) (b := (s : ℝ)) lam
        rw [hsub, add_sub_cancel_left, sub_self]
      · ext s
        change lam • vel (p, v) (sc s) - lam • v + ∫ u in (0 : ℝ)..(s : ℝ),
          compQ (pairCM (γ₁, w₁)) (projUI u) = 0
        rw [hvel_eq p hp v hv (sc s), smul_sub]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (γ₁, w₁)) (projUI u) =
            lam • ∫ r in (0 : ℝ)..(lam * (s : ℝ)),
              christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              compQ (pairCM (γ₁, w₁)) (projUI u) =
              lam • (lam • christoffelQuad G (geod (p, v) (projUI (lam * u)))
                (vel (p, v) (projUI (lam * u)))) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            rw [compCM_apply_of_mem hQ_c1.continuousOn
              (fun τ => ⟨hgeod_mem p hp v hv (sc τ), mem_univ _⟩) (projUI u)]
            change christoffelQuad G (geod (p, v) (sc (projUI u)))
              (lam • vel (p, v) (sc (projUI u))) = _
            rw [christoffelQuad_smul, sq, mul_smul]
            have hsc_eq : sc (projUI u) = projUI (lam * u) :=
              Subtype.ext (by simp [sc, projUI_of_mem ⟨hu.1, hle1⟩, projUI_of_mem hlu])
            rw [hsc_eq]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul,
            intervalIntegral.integral_smul]
          congr 1
          simpa [mul_zero] using intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)))
            (a := (0 : ℝ)) (b := (s : ℝ)) lam
        rw [hsub]
        abel
    have heq := φ.left_inv hz₁_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.2 t) heq
    simpa [vel, z₁, w₁, sc] using this
  have hgeod_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 geod (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hvel_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 vel (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v := by
    intro p hp v hv
    exact (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp v
      ((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id))
  have hradial : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      fderiv ℝ (fun v' => expMap (p, v')) v v = vel (p, v) 1 := by
    intro p hp v hv
    have hfd := ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => s • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hfd' : HasFDerivAt (fun v' => expMap (p, v')) (fderiv ℝ (fun v' => expMap (p, v')) v) ((1 : ℝ) • v) := by
      simpa [one_smul] using hfd
    have hlhs : HasDerivWithinAt (fun s : ℝ => expMap (p, s • v))
        (fderiv ℝ (fun v' => expMap (p, v')) v v) (Icc (0 : ℝ) 1) 1 := by
      have hc : HasDerivAt ((fun v' => expMap (p, v')) ∘ fun s : ℝ => s • v)
          (fderiv ℝ (fun v' => expMap (p, v')) v v) 1 := hfd'.comp_hasDerivAt 1 hline
      exact hc.hasDerivWithinAt
    have hrhs : HasDerivWithinAt (fun s : ℝ => p + intFun (vel (p, v)) s)
        (vel (p, v) 1) (Icc (0 : ℝ) 1) 1 :=
      (hgeod_hasDeriv p hp v hv 1).hasDerivWithinAt
    have heq : EqOn (fun s : ℝ => expMap (p, s • v))
        (fun s : ℝ => p + intFun (vel (p, v)) s) (Icc 0 1) := by
      intro s hs
      have hsc := hscale p hp v hv s hs 1
      change geod (p, s • v) 1 = p + intFun (vel (p, v)) s
      rw [hsc]
      have hge := hgeod_eq p hp v hv
        ⟨s * (1 : ℝ), ⟨mul_nonneg hs.1 zero_le_one, by nlinarith [hs.1, hs.2]⟩⟩
      simpa [intFun, mul_one] using hge
    have h1 := (hlhs.congr heq.symm (heq.symm (right_mem_Icc.mpr zero_le_one))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have h2 := hrhs.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    exact h1.symm.trans h2
  have hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
      ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
        fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫ := by
    intro p hp v hv w
    rw [hradial p hp v hv]
    let γ_v : F → C(UI, F) := fun v' => geod (p, v')
    let w_v : F → C(UI, F) := fun v' => vel (p, v')
    have hγ_fd : HasFDerivAt γ_v (fderiv ℝ γ_v v) v :=
      (((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hw_fd : HasFDerivAt w_v (fderiv ℝ w_v v) v :=
      (((hvel_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    let J : C(UI, F) := fderiv ℝ γ_v v w
    let K : C(UI, F) := fderiv ℝ w_v v w
    have hJ_int : J = intOp K := by
      have hev : γ_v =ᶠ[𝓝 v] fun v' => constCM p + intOp (w_v v') := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        ext t
        simpa [γ_v, w_v, intOp_apply] using hgeod_eq p hp v' hv' t
      have hfd2 : HasFDerivAt (fun v' => constCM p + intOp (w_v v'))
          (intOp.comp (fderiv ℝ w_v v)) v := by
        simpa using ((intOp (E := F)).hasFDerivAt.comp v hw_fd).const_add (constCM p)
      have := (hγ_fd.congr_of_eventuallyEq hev.symm).unique hfd2
      exact congrArg (fun L : F →L[ℝ] C(UI, F) => L w) this
    have hvar_speed : ∀ t : UI,
        ⟪fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ +
          2 * ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ = 2 * ⟪G p v, w⟫ := by
      intro t
      have hγt : HasFDerivAt (fun v' => γ_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ γ_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hγ_fd
      have hwt : HasFDerivAt (fun v' => w_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ w_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hw_fd
      have hGd : HasFDerivAt G (fderiv ℝ G (γ_v v t)) (γ_v v t) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv t))).differentiableAt (by norm_cast)).hasFDerivAt
      have hlhs_fd := ((hGd.comp v hγt).clm_apply hwt).inner ℝ hwt
      have hrhs_fd := ((G p).hasFDerivAt).inner ℝ (hasFDerivAt_id v)
      have hev : (fun v' => ⟪G (γ_v v' t) (w_v v' t), w_v v' t⟫) =ᶠ[𝓝 v]
          (fun v' => ⟪G p v', v'⟫) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        exact hspeed p hp v' hv' t
      have heq := congrArg (fun L : F →L[ℝ] ℝ => L w)
        ((hlhs_fd.congr_of_eventuallyEq hev.symm).unique hrhs_fd)
      have hp_Ω : p ∈ Ω := by
        have := hgeod_mem p hp v hv 0
        rw [hgeod_eq p hp v hv 0] at this; simpa using this
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.flip_apply, evalCM_apply, ContinuousLinearMap.id_apply,
        Function.comp_apply] at heq
      have hsym_t := hsym (geod (p, v) t) (hgeod_mem p hp v hv t)
      have hsym_p := hsym p hp_Ω
      change ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ +
        ⟪G (geod (p, v) t) (K t) + fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ =
        ⟪G p v, w⟫ + ⟪G p w, v⟫ at heq
      rw [inner_add_left,
        hsym_t (K t) (vel (p, v) t),
        hsym_p w v] at heq
      linarith
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Je : ℝ → F := intFun K
    let Hfun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), Je s⟫ - s * ⟪G p v, w⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hJe_eq : ∀ τ : UI, Je τ = J τ := fun τ => by
      change intOp K τ = J τ; rw [← hJ_int]
    have hH_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Hfun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hJd : HasDerivAt Je (K τ) s := hasDerivAt_intFun K τ
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := ((h1.clm_apply hwd).inner ℝ hJd).sub
        (by simpa using (hasDerivAt_id s).mul_const ⟪G p v, w⟫)
      have hval : ⟪G (γe s) (we s), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je s⟫ -
          ⟪G p v, w⟫ = 0 := by
        change ⟪G (γe τ) (we τ), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je τ⟫ -
          ⟪G p v, w⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, hJe_eq τ, inner_add_left, map_neg, inner_neg_left,
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        linarith [hvar_speed τ]
      rw [hval] at h2
      exact h2.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Hfun)
      (fun s hs => (hH_deriv s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hH_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hH0 : Hfun 0 = 0 := by
      have hJ0 : Je (0 : ℝ) = 0 := by
        change intOp K (0 : UI) = 0; rw [intOp_eval_zero]
      change ⟪G (γe 0) (we 0), Je 0⟫ - 0 * ⟪G p v, w⟫ = 0
      rw [hJ0, inner_zero_right, zero_mul, sub_self]
    have hH1 : Hfun 1 =
        ⟪G (expMap (p, v)) (vel (p, v) 1), fderiv ℝ (fun v' => expMap (p, v')) v w⟫ - ⟪G p v, w⟫ := by
      have hJ1 : J 1 = fderiv ℝ (fun v' => expMap (p, v')) v w := by
        have hfd := (evalCM (1 : UI)).hasFDerivAt.comp v hγ_fd
        exact congrArg (fun L : F →L[ℝ] F => L w) hfd.fderiv.symm
      change ⟪G (γe (1 : UI)) (we (1 : UI)), Je (1 : UI)⟫ - 1 * ⟪G p v, w⟫ = _
      rw [hγe_eq 1, hwe_eq 1, hJe_eq 1, hJ1, one_mul]
    linarith [hconst.trans hH0]
  have hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v) := by
    intro p hp v hv
    have hpv := hpv_prop p hp v hv
    have hcomp := (hpv.2.2.2.2.2.differentiableAt one_ne_zero).hasFDerivAt.comp (p, v)
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : ψ.symm ∘ Ψ =ᶠ[𝓝 (p, v)] id := by
      filter_upwards [ψ.open_source.mem_nhds hpv.2.2.1] with pv' hpv'
      exact ψ.left_inv hpv'
    have hleft : fderiv ℝ ψ.symm (Ψ (p, v)) ∘L fderiv ℝ Ψ (p, v) =
        ContinuousLinearMap.id ℝ (F × F) :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (p, v))
    have hinjΨ : Function.Injective (fderiv ℝ Ψ (p, v)) := by
      intro a b hab
      have ha := congrArg (fun L : F × F →L[ℝ] F × F => L a) hleft
      have hb := congrArg (fun L : F × F →L[ℝ] F × F => L b) hleft
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    have hslice : HasFDerivAt (fun v' => Ψ (p, v'))
        ((fderiv ℝ Ψ (p, v)).comp (ContinuousLinearMap.inr ℝ F F)) v :=
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp v
        ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
    have hslice2 : HasFDerivAt (fun v' => (p, expMap (p, v')))
        ((0 : F →L[ℝ] F).prod (fderiv ℝ (fun v' => expMap (p, v')) v)) v :=
      (hasFDerivAt_const p v).prodMk ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hEq := hslice.unique hslice2
    intro w₁ w₂ hw
    have : fderiv ℝ Ψ (p, v) (0, w₁) = fderiv ℝ Ψ (p, v) (0, w₂) := by
      have h1 := congrArg (fun L : F →L[ℝ] F × F => L w₁) hEq
      have h2 := congrArg (fun L : F →L[ℝ] F × F => L w₂) hEq
      simpa [hw] using h1.trans (by simpa [hw] using h2.symm)
    exact congrArg Prod.snd (hinjΨ this)
  obtain ⟨r_m, hr_m, m, hm, M, hM, hcb_m, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ hΩ hG.continuousOn hpos
  let δ' := min δ r_m
  have hδ' : 0 < δ' := by positivity
  let ε := √m * (δ' / 2)
  have hε : 0 < ε := by positivity
  have hball_sub_δ' : ∀ p ∈ Metric.ball x₀ δ', ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 →
      v ∈ Metric.ball (0 : F) δ' := by
    intro p hp v hv
    have hp_cb : p ∈ Metric.closedBall x₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hp)
    have hlow := (hbounds p hp_cb v).1
    have hε2 : ε ^ 2 = m * (δ' / 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm.le]
    have hsq : ‖v‖ ^ 2 ≤ (δ' / 2) ^ 2 := by nlinarith
    have hnorm : ‖v‖ ≤ δ' / 2 := by nlinarith [norm_nonneg v]
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hgood_pq : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀),
      pq ∈ ψ.target ∧
      pq.1 ∈ Metric.ball x₀ δ' ∧
      pq.2 ∈ Metric.ball x₀ δ' ∧
      (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' ∧
      ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 ∧
      ContDiffAt ℝ 1 ψ.symm pq := by
    have h5 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 := by
      have hc : ContinuousAt (fun pq : F × F => ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫) (x₀, x₀) :=
        (((hG.continuousOn.continuousAt (hΩ.mem_nhds hx₀)).comp continuousAt_fst).clm_apply
          (continuousAt_snd.comp hψsymm_c1.continuousAt)).inner
          (continuousAt_snd.comp hψsymm_c1.continuousAt)
      exact hc.preimage_mem_nhds (by
        have hpos_r : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
        have h0 : ⟪G x₀ (ψ.symm (x₀, x₀)).2, (ψ.symm (x₀, x₀)).2⟫ = 0 := by
          rw [hψsymm_zero]; simp
        exact Iio_mem_nhds (h0.symm ▸ hpos_r))
    have h4 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' := by
      have hc : ContinuousAt (fun pq : F × F => (ψ.symm pq).2) (x₀, x₀) :=
        continuousAt_snd.comp hψsymm_c1.continuousAt
      have hb : Metric.ball (0 : F) δ' ∈ 𝓝 (ψ.symm (x₀, x₀)).2 := by
        rw [hψsymm_zero]; exact Metric.ball_mem_nhds 0 hδ'
      exact hc.preimage_mem_nhds hb
    filter_upwards
      [ψ.open_target.mem_nhds hψ_target,
       continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       h4,
       h5,
       hψsymm_c1.eventually (by simp)] with pq a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pq
  let r := min r₀ δ'
  have hr : 0 < r := by positivity
  have hψ_fst : ∀ p q, (p, q) ∈ ψ.target → (ψ.symm (p, q)).1 = p := by
    intro p q h
    have := congrArg Prod.fst (ψ.right_inv h)
    simpa [ψ, Ψ] using this
  have hright_inv_all : ∀ p q, (p, q) ∈ ψ.target → expMap (p, invMap p q) = q := by
    intro p q h
    have hr' := ψ.right_inv h
    have h1 := hψ_fst p q h
    have h2 : expMap (ψ.symm (p, q)) = q := congrArg Prod.snd hr'
    rwa [show ψ.symm (p, q) = (p, invMap p q) from Prod.ext h1 rfl] at h2
  have hleft_inv_all : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      invMap p (expMap (p, v)) = v := by
    intro p hp v hv
    have := congrArg Prod.snd (ψ.left_inv (hpv_prop p hp v hv).2.2.1)
    simpa [ψ, Ψ, invMap] using this
  have hopen_V_aux : ∀ p ∈ Metric.ball x₀ r,
      expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) =
        {q : F | (p, q) ∈ ψ.target ∧ ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2} := by
    intro p hp
    have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
    have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
    ext q
    constructor
    · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      simp only [mem_singleton_iff] at hp_eq
      subst hp_eq
      have hvδ : v ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p' hp' v hv.le)
      refine ⟨ψ.map_source (hpv_prop p' hpδ v hvδ).2.2.1, ?_⟩
      rwa [hleft_inv_all p' hpδ v hvδ]
    · rintro ⟨ht, hlt⟩
      exact ⟨(p, invMap p q), ⟨rfl, hlt⟩, hright_inv_all p q ht⟩
  refine ⟨{
    δ := δ
    ε := ε
    r := r
    hδ := hδ
    hε := hε
    hr := hr
    hr_le_δ := (min_le_right _ _).trans (min_le_left _ _)
    geod := geod
    vel := vel
    expMap := expMap
    invMap := invMap
    hgeod_mem := hgeod_mem
    hgeod_eq := hgeod_eq
    hvel_eq := hvel_eq
    hgeod_zero := hgeod_zero
    hscale := hscale
    hexp_eq := fun _ _ => rfl
    hexp_c1 := hexp_c1
    hball_sub_δ := fun p hp v hv =>
      Metric.ball_subset_ball (min_le_left _ _)
        (hball_sub_δ' p (Metric.ball_subset_ball (min_le_right _ _) hp) v hv)
    hspeed := hspeed
    hleft_inv := hleft_inv_all
    hright_inv := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hright_inv_all p q hq.1
    hinv_lt := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hq.2
    hopen_V := fun p hp => by
      rw [hopen_V_aux p hp]
      refine isOpen_iff_mem_nhds.mpr fun q ⟨ht, hlt⟩ => ?_
      have hc_pair : ContinuousAt (fun q' : F => (p, q')) q := continuousAt_const.prodMk continuousAt_id
      have hcs : ContinuousAt (fun q' : F => invMap p q') q :=
        continuousAt_snd.comp ((ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds ht)).comp hc_pair)
      have hcg : ContinuousAt (fun q' : F => ⟪G p (invMap p q'), invMap p q'⟫) q :=
        (continuousAt_const.clm_apply hcs).inner hcs
      filter_upwards [hc_pair.preimage_mem_nhds (ψ.open_target.mem_nhds ht),
        hcg.preimage_mem_nhds (Iio_mem_nhds hlt)] with q' a1 a2
      exact ⟨a1, a2⟩
    hinv_c1_V := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
      have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
      have hvδ : invMap p q ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p hp' (invMap p q) hq.2.le)
      have hc1_symm : ContDiffAt ℝ 1 ψ.symm (p, q) := by
        have heq : Ψ (p, invMap p q) = (p, q) := by simp [Ψ, hright_inv_all p q hq.1]
        rw [← heq]
        exact (hpv_prop p hpδ (invMap p q) hvδ).2.2.2.2.2
      exact contDiffAt_snd.comp q (hc1_symm.comp q (contDiffAt_const.prodMk contDiffAt_id))
    hr_sub_V := fun p hp q hq => by
      have hpq : (p, q) ∈ Metric.ball (x₀, x₀) r₀ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
          (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
      have hpr := hr₀_prop hpq
      refine ⟨?_, hpr.2.2.2.2.1⟩
      rw [hopen_V_aux p hp]
      exact ⟨hpr.1, hpr.2.2.2.2.1.trans (by nlinarith)⟩
    hgauss := hgauss
    hDf_inj := hDf_inj
    hradial := hradial
    hexp_c1_joint := fun p hp v hv =>
      (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp (p, v) (hgeod_c1 p hp v hv)
    hvel_c1_joint := hvel_c1
    hinv_c1_joint := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
      have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
      have hvδ : invMap p q ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p hp' (invMap p q) hq.2.le)
      have hc1_symm : ContDiffAt ℝ 1 ψ.symm (p, q) := by
        have heq : Ψ (p, invMap p q) = (p, q) := by simp [Ψ, hright_inv_all p q hq.1]
        rw [← heq]
        exact (hpv_prop p hpδ (invMap p q) hvδ).2.2.2.2.2
      exact contDiffAt_snd.comp (p, q) hc1_symm
    hDf_zero := fun p hp => by
      apply ContinuousLinearMap.ext; intro w
      have hfd := ((hexp_c1 p hp 0 (Metric.mem_ball_self hδ)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hfd' : HasFDerivAt (fun v' => expMap (p, v')) (fderiv ℝ (fun v' => expMap (p, v')) 0)
          ((0 : ℝ) • w) := by simpa [zero_smul] using hfd
      have hlhs : HasDerivWithinAt (fun s : ℝ => expMap (p, s • w))
          (fderiv ℝ (fun v' => expMap (p, v')) 0 w) (Icc (0 : ℝ) 1) 0 := by
        simpa [Function.comp_def] using (hfd'.comp_hasDerivAt 0 hline).hasDerivWithinAt
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let t₀ : ℝ := min 1 (δ / (2 * ‖w‖))
      have ht₀ : 0 < t₀ := by positivity
      have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
      let w₀ : F := t₀ • w
      have hw₀_δ : w₀ ∈ Metric.ball (0 : F) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₀.le]
        have : t₀ ≤ δ / (2 * ‖w‖) := min_le_right _ _
        have hle : t₀ * ‖w‖ ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right this hw_pos.le
          field_simp at this
          linarith
        linarith
      have hsub : Icc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht₀_le1
      have heq_on : EqOn (fun s : ℝ => expMap (p, s • w))
          (fun s : ℝ => p + intFun (vel (p, w₀)) (s / t₀)) (Icc 0 t₀) := by
        intro s hs
        have hlam : s / t₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht₀.le, (div_le_one ht₀).mpr hs.2⟩
        have hsw : s • w = (s / t₀) • w₀ := by
          simp only [w₀, smul_smul]; congr 1; field_simp [ht₀.ne']
        change expMap (p, s • w) = _
        rw [hsw]
        change geod (p, (s / t₀) • w₀) 1 = _
        rw [hscale p hp w₀ hw₀_δ (s / t₀) hlam 1]
        have hge := hgeod_eq p hp w₀ hw₀_δ
          ⟨(s / t₀) * (1 : ℝ), ⟨mul_nonneg hlam.1 zero_le_one, by nlinarith [hlam.1, hlam.2]⟩⟩
        simpa [intFun, mul_one] using hge
      have hdiv : HasDerivAt (fun s : ℝ => s / t₀) t₀⁻¹ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const t₀
      have hrhs0 : HasDerivAt (fun s : ℝ => p + intFun (vel (p, w₀)) (s / t₀))
          (t₀⁻¹ • vel (p, w₀) 0) 0 := by
        have hint : HasDerivAt (intFun (vel (p, w₀))) (vel (p, w₀) 0) (0 / t₀) := by
          rw [zero_div]; exact hasDerivAt_intFun (vel (p, w₀)) 0
        exact ((hint.scomp 0 hdiv).const_add p)
      have hv0 : vel (p, w₀) 0 = w₀ := by
        have := hvel_eq p hp w₀ hw₀_δ 0; simpa using this
      rw [hv0] at hrhs0
      have hwt : t₀⁻¹ • w₀ = w := by simp [w₀, smul_smul, inv_mul_cancel₀ ht₀.ne']
      rw [hwt] at hrhs0
      have h1 := ((hlhs.mono hsub).congr heq_on.symm (heq_on.symm (left_mem_Icc.mpr ht₀.le))).derivWithin
        (uniqueDiffOn_Icc ht₀ 0 (left_mem_Icc.mpr ht₀.le))
      have h2 := hrhs0.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc ht₀ 0 (left_mem_Icc.mpr ht₀.le))
      exact h1.symm.trans h2
    hvel_zero := hvel_zero
    hvel_scale := hvel_scale
  }⟩

end LocalMetric

/-! ### Section 3: Gauss's lemma curve inequality and rigidity -/

section CurveGauss

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def gNorm (G : F → F →L[ℝ] F) (x v : F) : ℝ := √⟪G x v, v⟫

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg (G : F → F →L[ℝ] F) (x v : F) : 0 ≤ gNorm G x v := Real.sqrt_nonneg _

omit [FiniteDimensional ℝ F] in
lemma gNorm_pos {G : F → F →L[ℝ] F} {x v : F} (hpos : 0 < ⟪G x v, v⟫) : 0 < gNorm G x v :=
  Real.sqrt_pos.mpr hpos

omit [FiniteDimensional ℝ F] in
lemma gNorm_sq {G : F → F →L[ℝ] F} {x v : F} (hnn : 0 ≤ ⟪G x v, v⟫) :
    gNorm G x v ^ 2 = ⟪G x v, v⟫ :=
  Real.sq_sqrt hnn

omit [FiniteDimensional ℝ F] in
lemma gNorm_smul {G : F → F →L[ℝ] F} {x v : F} {c : ℝ} :
    gNorm G x (c • v) = |c| * gNorm G x v := by
  unfold gNorm
  have heq : ⟪G x (c • v), c • v⟫ = c ^ 2 * ⟪G x v, v⟫ := by
    simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ F] in
lemma gNorm_zero (G : F → F →L[ℝ] F) (x : F) : gNorm G x 0 = 0 := by
  simp [gNorm]

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg_of_pos {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) : 0 ≤ ⟪G x v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hpos v hv).le

omit [FiniteDimensional ℝ F] in
lemma gNorm_eq_zero_iff {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) :
    gNorm G x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (gNorm_pos (hpos v hne)).ne' h
  · rintro rfl; exact gNorm_zero G x

lemma curve_gauss_pointwise {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {σ : ℝ → F} {σ' : F} {s : Set ℝ} {t : ℝ}
    (hσd : HasDerivWithinAt σ σ' s t)
    (hσV : σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hσ_ne : σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ∃ (ρ' : ℝ) (u' : F),
      HasDerivWithinAt ρ ρ' s t ∧
      HasDerivWithinAt u u' s t ∧
      ρ' ≤ gNorm G (σ t) σ' ∧
      (ρ' = gNorm G (σ t) σ' → u' = 0) := by
  intro ξ ρ u
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hpΩ : p ∈ Ω := by
    have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
    rwa [data.hgeod_zero p hpδ 0] at this
  have hξ_lt : ⟪G p (ξ t), ξ t⟫ < data.ε ^ 2 := data.hinv_lt p hp (σ t) hσV
  have hξ_δ : ξ t ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp (ξ t) hξ_lt.le
  have hexp_ξ : data.expMap (p, ξ t) = σ t := data.hright_inv p hp (σ t) hσV
  have hσΩ : σ t ∈ Ω := by
    have := data.hgeod_mem p hpδ (ξ t) hξ_δ 1
    rwa [← data.hexp_eq, hexp_ξ] at this
  have hξ_ne : ξ t ≠ 0 := by
    intro h0
    apply hσ_ne
    rw [← hexp_ξ, h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
  have hρ_pos : 0 < ρ t := gNorm_pos (hpos p hpΩ (ξ t) hξ_ne)
  have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
    ((data.hinv_c1_V p hp (σ t) hσV).differentiableAt one_ne_zero).hasFDerivAt
  let ξ' : F := fderiv ℝ (data.invMap p) (σ t) σ'
  have hξd : HasDerivWithinAt ξ ξ' s t := hinv_fd.comp_hasDerivWithinAt t hσd
  let D : F →L[ℝ] F := fderiv ℝ (fun v' => data.expMap (p, v')) (ξ t)
  have hD_ξ' : D ξ' = σ' := by
    have hexp_fd : HasFDerivAt (fun v' => data.expMap (p, v')) D (ξ t) :=
      ((data.hexp_c1 p hpδ (ξ t) hξ_δ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_id : (fun v' => data.invMap p (data.expMap (p, v'))) =ᶠ[𝓝 (ξ t)] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ_δ] with v' hv'
      exact data.hleft_inv p hpδ v' hv'
    have hcomp_id2 : (fun q => data.expMap (p, data.invMap p q)) =ᶠ[𝓝 (σ t)] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hσV] with q hq
      exact data.hright_inv p hp q hq
    have hexp_fd' : HasFDerivAt (fun v' => data.expMap (p, v')) D (data.invMap p (σ t)) := hexp_fd
    have hcomp_fd2 : HasFDerivAt (fun q => data.expMap (p, data.invMap p q))
        (D ∘L fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
      hexp_fd'.comp (σ t) hinv_fd
    have hright_id : D ∘L fderiv ℝ (data.invMap p) (σ t) = ContinuousLinearMap.id ℝ F :=
      (hcomp_fd2.congr_of_eventuallyEq hcomp_id2.symm).unique (hasFDerivAt_id (σ t))
    have := congrArg (fun L : F →L[ℝ] F => L σ') hright_id
    simpa [ξ'] using this
  have hsq_d : HasDerivWithinAt (fun τ => ⟪G p (ξ τ), ξ τ⟫) (2 * ⟪G p (ξ t), ξ'⟫) s t := by
    have hGξ : HasDerivWithinAt (fun τ => G p (ξ τ)) (G p ξ') s t :=
      (G p).hasFDerivAt.comp_hasDerivWithinAt t hξd
    have h := hGξ.inner ℝ hξd
    have hval : ⟪G p (ξ t), ξ'⟫ + ⟪G p ξ', ξ t⟫ = 2 * ⟪G p (ξ t), ξ'⟫ := by
      rw [hsym p hpΩ ξ' (ξ t)]; ring
    rwa [hval] at h
  let ρ' : ℝ := (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
  have hρd : HasDerivWithinAt ρ ρ' s t := by
    have h := hsq_d.sqrt (hpos p hpΩ (ξ t) hξ_ne).ne'
    have hval : 2 * ⟪G p (ξ t), ξ'⟫ / (2 * √⟪G p (ξ t), ξ t⟫) = ρ' := by
      change 2 * ⟪G p (ξ t), ξ'⟫ / (2 * ρ t) = (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
      field_simp [hρ_ne]
    rwa [hval] at h
  have hinv_ρd : HasDerivWithinAt (fun τ => (ρ τ)⁻¹) (-(ρ t ^ 2)⁻¹ * ρ') s t := by
    have h := hρd.inv hρ_ne
    have hval : -ρ' / ρ t ^ 2 = -(ρ t ^ 2)⁻¹ * ρ' := by ring
    rwa [hval] at h
  let u' : F := (ρ t)⁻¹ • (ξ' - ρ' • u t)
  have hud : HasDerivWithinAt u u' s t := by
    have h := hinv_ρd.smul hξd
    have hval : (ρ t)⁻¹ • ξ' + (-(ρ t ^ 2)⁻¹ * ρ') • ξ t = u' := by
      simp only [u', u, smul_sub, smul_smul]
      have : (ρ t)⁻¹ * (ρ' * (ρ t)⁻¹) = (ρ t ^ 2)⁻¹ * ρ' := by field_simp [hρ_ne]
      rw [sub_eq_add_neg, ← neg_smul, neg_mul, this]
    rwa [hval] at h
  have horth : ⟪G p (ξ t), u'⟫ = 0 := by
    have hsq : ⟪G p (ξ t), ξ t⟫ = ρ t ^ 2 := (gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le).symm
    simp only [u', u, inner_smul_right, inner_sub_right, hsq, ρ']
    field_simp [hρ_ne]
    ring
  have hξ'_split : ξ' = ((ρ t)⁻¹ * ρ') • ξ t + (ρ t) • u' := by
    simp only [u', u, smul_sub, smul_smul]
    rw [show ρ t * ((ρ t)⁻¹ * (ρ' * (ρ t)⁻¹)) = (ρ t)⁻¹ * ρ' by field_simp [hρ_ne]]
    rw [show ρ t * (ρ t)⁻¹ = (1 : ℝ) by field_simp [hρ_ne], one_smul]
    abel
  have hσ'_split : σ' = ((ρ t)⁻¹ * ρ') • D (ξ t) + D ((ρ t) • u') := by
    rw [← hD_ξ', hξ'_split, map_add, map_smul]
  have hcross : ⟪G (σ t) (D (ξ t)), D ((ρ t) • u')⟫ = 0 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ ((ρ t) • u')
    rw [hexp_ξ] at hg
    rw [hg, inner_smul_right, horth, mul_zero]
  have hrad_sq : ⟪G (σ t) (D (ξ t)), D (ξ t)⟫ = ρ t ^ 2 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ (ξ t)
    rw [hexp_ξ] at hg
    rw [hg, gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le]
  have hpyth : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 + ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ := by
    rw [hσ'_split, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsym (σ t) hσΩ (D ((ρ t) • u')) (D (ξ t)), hcross, hrad_sq]
    simp only [RCLike.conj_to_real]
    field_simp [hρ_ne]
    ring
  have htang_nn : 0 ≤ ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ :=
    gNorm_nonneg_of_pos (hpos (σ t) hσΩ) _
  have hρ'_le : ρ' ≤ gNorm G (σ t) σ' := by
    have h1 : ρ' ^ 2 ≤ ⟪G (σ t) σ', σ'⟫ := by linarith
    calc ρ' ≤ |ρ'| := le_abs_self _
      _ = √(ρ' ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √⟪G (σ t) σ', σ'⟫ := Real.sqrt_le_sqrt h1
  refine ⟨ρ', u', hρd, hud, hρ'_le, fun heq => ?_⟩
  have hsq_eq : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 := by
    have hnn := gNorm_nonneg_of_pos (hpos (σ t) hσΩ) σ'
    rw [← gNorm_sq hnn, ← heq]
  have htang_zero : ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ = 0 := by linarith
  have hD_zero : D ((ρ t) • u') = 0 := by
    by_contra hne
    exact (hpos (σ t) hσΩ _ hne).ne' htang_zero
  have hru_zero : (ρ t) • u' = 0 :=
    data.hDf_inj p hpδ (ξ t) hξ_δ (by rwa [map_zero])
  exact (smul_eq_zero.mp hru_zero).resolve_left hρ_ne

omit [FiniteDimensional ℝ F] in
lemma continuousOn_speed {Ω : Set F} {G : F → F →L[ℝ] F} (hG : ContinuousOn G Ω)
    {a b : ℝ} {σ : ℝ → F} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω)
    (hab : a < b) :
    ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) := by
  have hd : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    (hσ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := σ) (s := Icc a b) (x := t)).symm
  have hGc : ContinuousOn (fun t => G (σ t)) (Icc a b) := hG.comp hσ.continuousOn hσΩ
  exact Real.continuous_sqrt.comp_continuousOn ((hGc.clm_apply hd).inner hd)

lemma eq_zero_of_nonneg_continuousOn_integral_eq_zero {a b : ℝ} (hlt : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  have hab : a ≤ b := hlt.le
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, f t / 2 < f s :=
    (hf t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub : Icc l r ⊆ Icc a b := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hlow : ∀ s ∈ Icc l r, f t / 2 ≤ f s := by
    intro s hs
    apply le_of_lt
    apply hδ_sub
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, le_max_right a (t - δ / 2)],
           by linarith [hs.2, min_le_right b (t + δ / 2)]⟩
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have h1 : ∫ s in l..r, f t / 2 ≤ ∫ s in l..r, f s :=
    intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub)) hlow
  have h2 : ∫ s in l..r, f s ≤ ∫ s in a..b, f s := by
    have ha_l : a ≤ l := le_max_left _ _
    have hr_b : r ≤ b := min_le_left _ _
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le ha_l, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (hlr.le.trans hr_b)))
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ha_l.trans hlr.le), uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hr_b))
      (hfi.mono_set (by rw [uIcc_of_le hr_b, uIcc_of_le hab]; exact Icc_subset_Icc (ha_l.trans hlr.le) le_rfl))
    have hnn1 : 0 ≤ ∫ s in a..l, f s :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs => hnn s ⟨hs.1, hs.2.trans (hlr.le.trans (min_le_left _ _))⟩
    have hnn2 : 0 ≤ ∫ s in r..b, f s :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs => hnn s ⟨((le_max_left _ _).trans hlr.le).trans hs.1, hs.2⟩
    linarith
  have hpos_int : 0 < ∫ s in l..r, f t / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  linarith

lemma curve_gauss_integral {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (hσV : ∀ t ∈ Icc a b, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}) ∧ σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
    ((∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t)) = ρ b - ρ a → u b = u a) := by
  intro ξ ρ u
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (ξ t) (data.hinv_lt p hp (σ t) (hσV t ht).1).le
    have := data.hgeod_mem p hpδ (ξ t) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht).1] at this
  have hpt : ∀ t ∈ Icc a b,
      HasDerivWithinAt ρ (derivWithin ρ (Icc a b) t) (Icc a b) t ∧
      HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t ∧
      derivWithin ρ (Icc a b) t ≤ gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
      (derivWithin ρ (Icc a b) t = gNorm G (σ t) (derivWithin σ (Icc a b) t) →
        derivWithin u (Icc a b) t = 0) := by
    intro t ht
    have hσd : HasDerivWithinAt σ (derivWithin σ (Icc a b) t) (Icc a b) t :=
      (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    obtain ⟨ρ', u', hρd, hud, hle, hrig⟩ :=
      curve_gauss_pointwise hpos hsym data hp hσd (hσV t ht).1 (hσV t ht).2
    have hρeq : derivWithin ρ (Icc a b) t = ρ' :=
      hρd.derivWithin (uniqueDiffOn_Icc hlt t ht)
    have hueq : derivWithin u (Icc a b) t = u' :=
      hud.derivWithin (uniqueDiffOn_Icc hlt t ht)
    rw [hρeq, hueq]
    exact ⟨hρeq.symm ▸ hρd, hueq.symm ▸ hud, hle, hrig⟩
  have hρ_cont : ContinuousOn (derivWithin ρ (Icc a b)) (Icc a b) := by
    have hξ_c1 : ContDiffOn ℝ 1 ξ (Icc a b) := fun t ht =>
      (data.hinv_c1_V p hp (σ t) (hσV t ht).1).contDiffWithinAt.comp t (hσ t ht)
        (fun _ _ => mem_univ _)
    have hρ_c1 : ContDiffOn ℝ 1 ρ (Icc a b) := by
      intro t ht
      have hξ_ne : ξ t ≠ 0 := by
        intro h0; apply (hσV t ht).2
        have hr := data.hright_inv p hp (σ t) (hσV t ht).1
        rw [show data.invMap p (σ t) = 0 from h0, data.hexp_eq, data.hgeod_zero p hpδ 1] at hr
        exact hr.symm
      have hpΩ : p ∈ Ω := by
        have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
        rwa [data.hgeod_zero p hpδ 0] at this
      have hsq_c1 : ContDiffWithinAt ℝ 1 (fun τ => ⟪G p (ξ τ), ξ τ⟫) (Icc a b) t :=
        ((G p).contDiff.contDiffAt.comp_contDiffWithinAt t (hξ_c1 t ht)).inner ℝ (hξ_c1 t ht)
      exact (Real.contDiffAt_sqrt (hpos p hpΩ (ξ t) hξ_ne).ne').comp_contDiffWithinAt t hsq_c1
    exact (hρ_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := ρ) (s := Icc a b) (x := t)).symm
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) :=
    continuousOn_speed hG hσ hσΩ hlt
  have hftc : ∫ t in a..b, derivWithin ρ (Icc a b) t = ρ b - ρ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hpt t ht).1.continuousWithinAt)
      (fun t ht => by
        have hd := (hpt t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        exact hd)
      (hρ_cont.intervalIntegrable_of_Icc hab)
  have hle_int : ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hab
      (hρ_cont.intervalIntegrable_of_Icc hab)
      (hsp_cont.intervalIntegrable_of_Icc hab)
      fun t ht => (hpt t ht).2.2.1
  refine ⟨hle_int, fun heq => ?_⟩
  let diff : ℝ → ℝ := fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t) - derivWithin ρ (Icc a b) t
  have hdiff_zero : ∀ t ∈ Icc a b, diff t = 0 :=
    eq_zero_of_nonneg_continuousOn_integral_eq_zero hlt (hsp_cont.sub hρ_cont)
      (fun t ht => sub_nonneg.mpr (hpt t ht).2.2.1)
      (by
        rw [intervalIntegral.integral_sub (hsp_cont.intervalIntegrable_of_Icc hab)
          (hρ_cont.intervalIntegrable_of_Icc hab), hftc, heq, sub_self])
  have hu_zero : ∀ t ∈ Icc a b, derivWithin u (Icc a b) t = 0 := fun t ht =>
    (hpt t ht).2.2.2 (sub_eq_zero.mp (hdiff_zero t ht)).symm
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (f := u)
    (fun t ht => (hpt t ht).2.1.differentiableWithinAt)
    (fun t ht => by
      apply ContinuousLinearMap.ext; intro s
      have h0 : fderivWithin ℝ u (Icc a b) t 1 = 0 := by
        rw [fderivWithin_derivWithin]
        exact hu_zero t ht
      have := congrArg (fun v => s • v) h0
      rw [← map_smul, smul_eq_mul, mul_one, smul_zero] at this
      exact this)
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)

lemma curve_gauss_from_center {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc 0 t₁))
    (hσ0 : σ 0 = p)
    (hσV : ∀ t ∈ Icc 0 t₁, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})) :
    gNorm G p (data.invMap p (σ t₁)) ≤
      ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc 0 t₁, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (data.invMap p (σ t)) (data.hinv_lt p hp (σ t) (hσV t ht)).le
    have := data.hgeod_mem p hpδ (data.invMap p (σ t)) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht)] at this
  have hinv_p : data.invMap p p = 0 := by
    have := data.hleft_inv p hpδ 0 (Metric.mem_ball_self data.hδ)
    rwa [data.hexp_eq, data.hgeod_zero p hpδ 1] at this
  rcases ht₁.eq_or_lt with rfl | hlt
  · simp [hσ0, hinv_p, gNorm_zero]
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) (Icc 0 t₁) :=
    continuousOn_speed hG hσ hσΩ hlt
  by_cases hend : σ t₁ = p
  · rw [hend, hinv_p, gNorm_zero]
    exact intervalIntegral.integral_nonneg ht₁ fun t _ => gNorm_nonneg _ _ _
  let S : Set ℝ := {t ∈ Icc 0 t₁ | σ t = p}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht₁, hσ0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ h => h.1.2⟩
  have hS_closed : IsClosed S :=
    hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := IsClosed.csSup_mem hS_closed hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h => hend (h ▸ ht₀_mem.2)
  have hne_after : ∀ t ∈ Ioc t₀ t₁, σ t ≠ p := fun t ht h =>
    (not_le_of_gt ht.1) (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, h⟩)
  let ρ : ℝ → ℝ := fun τ => gNorm G p (data.invMap p (σ τ))
  have hρ_bound : ∀ s ∈ Ioo t₀ t₁,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    intro s hs
    have hs_in : Icc s t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc (ht₀_mem.1.1.trans hs.1.le) le_rfl
    have hgi := (curve_gauss_integral hG hpos hsym data hp hs.2.le
      (hσ.mono hs_in) (fun t ht => ⟨hσV t (hs_in ht), hne_after t ⟨hs.1.trans_le ht.1, ht.2⟩⟩)).1
    have hcongr : ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc s t₁) t) =
        ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
      refine intervalIntegral.integral_congr_ae (μ := volume) ?_
      filter_upwards [compl_mem_ae_iff.mpr (show (volume : Measure ℝ) ({t₁} : Set ℝ) = 0 by simp)]
        with t ht hmem
      rw [uIoc_of_le hs.2.le] at hmem
      have ht_lt : t < t₁ := lt_of_le_of_ne hmem.2 (by simpa using ht)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 ht_lt),
        derivWithin_of_mem_nhds (Icc_mem_nhds ((ht₀_mem.1.1.trans hs.1.le).trans_lt hmem.1) ht_lt)]
    rw [hcongr] at hgi
    have hfi : IntervalIntegrable (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) volume 0 t₁ :=
      hsp_cont.intervalIntegrable_of_Icc ht₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ht₀_mem.1.1.trans hs.1.le), uIcc_of_le ht₁]; exact Icc_subset_Icc le_rfl hs.2.le))
      (hfi.mono_set (by rw [uIcc_of_le hs.2.le, uIcc_of_le ht₁]; exact hs_in))
    have hnn0 : 0 ≤ ∫ t in (0 : ℝ)..s, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) :=
      intervalIntegral.integral_nonneg (ht₀_mem.1.1.trans hs.1.le) fun t _ => gNorm_nonneg _ _ _
    linarith
  have hρ_tend : Tendsto (fun s => ρ t₁ - ρ s) (𝓝[>] t₀) (𝓝 (ρ t₁)) := by
    have hρc : ContinuousWithinAt ρ (Icc 0 t₁) t₀ := by
      have h1 : ContinuousWithinAt (fun τ => data.invMap p (σ τ)) (Icc 0 t₁) t₀ :=
        (data.hinv_c1_V p hp (σ t₀) (hσV t₀ ht₀_mem.1)).continuousAt.comp_continuousWithinAt
          (hσ.continuousOn t₀ ht₀_mem.1)
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (((continuousAt_const.clm_apply continuousAt_id).inner continuousAt_id).comp_continuousWithinAt h1)
    have hρ_t0 : ρ t₀ = 0 := by simp [ρ, ht₀_mem.2, hinv_p, gNorm_zero]
    have hmem_Icc : Icc 0 t₁ ∈ 𝓝[>] t₀ := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    have ht_ρ : Tendsto ρ (𝓝[>] t₀) (𝓝 0) := by
      rw [← hρ_t0]
      exact hρc.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_Icc)
    simpa [sub_zero] using tendsto_const_nhds.sub ht_ρ
  have hev : ∀ᶠ s in 𝓝[>] t₀,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    exact hρ_bound s hs
  exact le_of_tendsto hρ_tend hev

end CurveGauss

end

end HeliumH3

/-! ### Section 4: Manifold pullback, exact local distance formula, and main theorem -/

section ManifoldH3

open Bundle Manifold Filter Set MeasureTheory HeliumH3
open scoped ContDiff Topology ENNReal NNReal RealInnerProductSpace
noncomputable section

section H3Geometry

open Manifold Bundle
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Exact Fréchet derivative of the local radial distance function `q ↦ gNorm G p (invMap p q)`. -/
lemma hasFDerivAt_gNorm_invMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p q : F} (hp : p ∈ Metric.ball x₀ data.r)
    (hqV : q ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hq_ne : q ≠ p) :
    HasFDerivAt (fun q' => gNorm G p (data.invMap p q'))
      (innerSL ℝ (G q ((gNorm G p (data.invMap p q))⁻¹ • data.vel (p, data.invMap p q) 1))) q := by
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hpΩ : p ∈ Ω := by
    have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
    rwa [data.hgeod_zero p hpδ 0] at this
  let ξ := data.invMap p q
  let ρ := gNorm G p ξ
  have hξ_lt : ⟪G p ξ, ξ⟫ < data.ε ^ 2 := data.hinv_lt p hp q hqV
  have hξ_δ : ξ ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp ξ hξ_lt.le
  have hexp_ξ : data.expMap (p, ξ) = q := data.hright_inv p hp q hqV
  have hξ_ne : ξ ≠ 0 := by
    intro h0; apply hq_ne
    rw [← hexp_ξ, h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
  have hρ_pos : 0 < ρ := gNorm_pos (hpos p hpΩ ξ hξ_ne)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) q) q :=
    ((data.hinv_c1_V p hp q hqV).differentiableAt one_ne_zero).hasFDerivAt
  have hsq_fd : HasFDerivAt (fun q' => ⟪G p (data.invMap p q'), data.invMap p q'⟫)
      ((innerSL ℝ (G p ξ)).comp (fderiv ℝ (data.invMap p) q) +
        (innerSL ℝ ξ).comp ((G p).comp (fderiv ℝ (data.invMap p) q))) q := by
    have h1 := ((G p).hasFDerivAt.comp q hinv_fd).inner ℝ hinv_fd
    refine h1.congr_fderiv ?_
    ext w
    simp [fderivInnerCLM_apply, innerSL_apply_apply]
    rw [real_inner_comm ξ]
  have hgn_fd := hsq_fd.sqrt (hpos p hpΩ ξ hξ_ne).ne'
  refine hgn_fd.congr_fderiv ?_
  ext w
  let ξ' := fderiv ℝ (data.invMap p) q w
  let D : F →L[ℝ] F := fderiv ℝ (fun v' => data.expMap (p, v')) ξ
  have hD_ξ' : D ξ' = w := by
    have hexp_fd : HasFDerivAt (fun v' => data.expMap (p, v')) D (data.invMap p q) :=
      ((data.hexp_c1 p hpδ ξ hξ_δ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_id : (fun q' => data.expMap (p, data.invMap p q')) =ᶠ[𝓝 q] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hqV] with q' hq'
      exact data.hright_inv p hp q' hq'
    have hright_id : D ∘L fderiv ℝ (data.invMap p) q = ContinuousLinearMap.id ℝ F :=
      ((hexp_fd.comp q hinv_fd).congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id q)
    exact congrArg (fun L : F →L[ℝ] F => L w) hright_id
  have hgauss := data.hgauss p hpδ ξ hξ_δ ξ'
  rw [hexp_ξ, data.hradial p hpδ ξ hξ_δ, hD_ξ'] at hgauss
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, one_div]
  change (2 * ρ)⁻¹ * (⟪G p ξ, ξ'⟫ + ⟪ξ, G p ξ'⟫) = ⟪G q (ρ⁻¹ • data.vel (p, ξ) 1), w⟫
  rw [real_inner_comm (G p ξ') ξ, hsym p hpΩ ξ' ξ, map_smul, inner_smul_left]
  simp only [RCLike.conj_to_real]
  rw [hgauss]
  field_simp [hρ_ne]
  ring

/-- Local Riemannian chart package around a point `z : M`. -/
structure ChartPkg (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (z : M) where
  G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)
  hG_smooth : ContDiffOn ℝ 2 G (chartAt (EuclideanSpace ℝ (Fin m)) z).target
  hG_sym : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).target,
    ∀ v w, ⟪G x v, w⟫ = ⟪G x w, v⟫
  hG_pos : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).target,
    ∀ v, v ≠ 0 → 0 < ⟪G x v, v⟫
  data : LocalExpData (chartAt (EuclideanSpace ℝ (Fin m)) z).target G
    ((chartAt (EuclideanSpace ℝ (Fin m)) z) z)
  hU_open : IsOpen ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  hz_U : z ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  hnorm_chart : ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).source,
    ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y,
    ‖v‖ = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (chartAt (EuclideanSpace ℝ (Fin m)) z) y v)
  hVp_sub_Ω : ∀ p ∈ Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r,
    data.expMap '' (({p} : Set _) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}) ⊆
      (chartAt (EuclideanSpace ℝ (Fin m)) z).target
  hrad_dist : ∀ p ∈ Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r,
    ∀ v, ⟪G p v, v⟫ < data.ε ^ 2 → ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.geod (p, v) (projUI t))) ≤
          t * gNorm G p v ∧
      dist ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.geod (p, v) (projUI t)))
        ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.expMap (p, v))) ≤
          (1 - t) * gNorm G p v
  hed_of_lt : ∀ p ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ y : M, dist p y < data.ε →
    y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).source ∧
    (chartAt (EuclideanSpace ℝ (Fin m)) z) y ∈
      data.expMap '' (({(chartAt (EuclideanSpace ℝ (Fin m)) z) p} : Set _) ×ˢ
        {v | ⟪G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p) v, v⟫ < data.ε ^ 2}) ∧
    dist p y = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
      (data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z) y))
  hdist_of_U : ∀ p ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ q ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r),
    dist p q = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
      (data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z) q)) ∧
    dist p q < data.ε / 2
  hunique_radial : ∀ {a b : M}, a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → a ≠ b →
    ∀ {γ : ℝ → M}, γ 0 = a → γ (dist a b) = b →
      (∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|) →
      (∀ t ∈ Icc 0 (dist a b), γ t ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)) →
      ∀ t ∈ Icc 0 (dist a b),
        γ t = (chartAt (EuclideanSpace ℝ (Fin m)) z).symm
          (data.geod ((chartAt (EuclideanSpace ℝ (Fin m)) z) a,
            data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) a)
              ((chartAt (EuclideanSpace ℝ (Fin m)) z) b)) (projUI (t / dist a b)))
  hlocal_nonbranching : ∀ a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ c ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ d ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), a ≠ b →
    dist b c = dist b d → dist a c = dist a b + dist b c →
    dist a d = dist a b + dist b d → c = d
  hrev_vel : ∀ {a b : M}, a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → a ≠ b →
    let e := chartAt (EuclideanSpace ℝ (Fin m)) z
    let v := data.invMap (e a) (e b)
    let w := data.invMap (e b) (e a)
    data.vel (e b, w) 1 = -v ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t)))
  W : Set M
  hW_open : IsOpen W
  hz_W : z ∈ W
  hW_sub_U : W ⊆ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  C_lip : ℝ≥0
  hC_pos : 0 < (C_lip : ℝ)
  hlip_symm : LipschitzOnWith C_lip (chartAt (EuclideanSpace ℝ (Fin m)) z).symm
    ((chartAt (EuclideanSpace ℝ (Fin m)) z) '' W)
  hlip_chart : LipschitzOnWith C_lip (chartAt (EuclideanSpace ℝ (Fin m)) z) W

abbrev ChartPkg.U {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    {z : M} (P : ChartPkg m M z) : Set M :=
  (chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) P.data.r

set_option maxHeartbeats 1200000 in
lemma exists_chartPkg (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (z : M) : Nonempty (ChartPkg m M z) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := chartAt E z
  let x₀ : E := e z
  let Ω : Set E := e.target
  have hΩ : IsOpen Ω := e.open_target
  have hx₀ : x₀ ∈ Ω := e.map_source (mem_chart_source E z)
  have he_symm_md : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x := fun x hx =>
    ((contMDiffOn_extChartAt_symm z).mdifferentiableOn one_ne_zero x
      (by simpa [extChartAt_target] using hx)).mdifferentiableAt
      (by simpa [extChartAt_target] using hΩ.mem_nhds hx)
  have he_md : ∀ y ∈ e.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e y := fun y hy =>
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := z) (y := y) hy
  let basisV (i : Fin m) : E := EuclideanSpace.single i (1 : ℝ)
  let gEntry (i j : Fin m) (x : E) : ℝ :=
    ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV i),
     mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV j)⟫
  let G (x : E) : E →L[ℝ] E :=
    ∑ i : Fin m, ∑ j : Fin m, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)
  have hG_smooth : ContDiffOn ℝ 2 G Ω := by
    have hentry_smooth : ∀ i j : Fin m, ContDiffOn ℝ 2 (gEntry i j) Ω := by
      intro i j x hx
      have hsec_v : ∀ v : E,
          ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E (e.symm x')
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x' v)) x := by
        intro v
        have he_s : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) z).symm
            (extChartAt 𝓘(ℝ, E) z).target :=
          contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) z
        have htm : ContMDiffOn (𝓘(ℝ, E).tangent) (𝓘(ℝ, E).tangent) ∞
            (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z).target)
            (π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          ContMDiffOn.contMDiffOn_tangentMapWithin he_s (by simp)
            (by simpa [extChartAt_target] using hΩ.uniqueMDiffOn)
        let constSec : (x' : E) → TangentSpace 𝓘(ℝ, E) x' := fun _ => v
        have hconst : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E x' (constSec x')) x := by
          rw [contMDiffAt_section]
          simp only [trivializationAt_model_space_apply, constSec]
          exact contMDiffAt_const
        have hmem_t : TotalSpace.mk' E x (constSec x) ∈
            π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target :=
          by simpa [extChartAt_target] using hx
        have hopen_t : IsOpen (π E (TangentSpace 𝓘(ℝ, E) (M := E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          (by simpa [extChartAt_target] using hΩ : IsOpen (extChartAt 𝓘(ℝ, E) z).target).preimage
            (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := E)))
        have hcomp := (htm.contMDiffAt (hopen_t.mem_nhds hmem_t)).comp x hconst
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hΩ.mem_nhds hx] with x' hx'
        simp only [Function.comp_apply, tangentMapWithin, constSec, TotalSpace.mk']
        have htarget : (extChartAt 𝓘(ℝ, E) z).target = Ω := by simp [Ω, e]
        have hsymm : (↑(extChartAt 𝓘(ℝ, E) z).symm : E → M) = e.symm := rfl
        rw [htarget, hsymm, mfderivWithin_of_isOpen hΩ hx']
      have hinner : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gEntry i j) x :=
        (hsec_v (basisV i)).inner_bundle (hsec_v (basisV j))
      have h2_le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
      exact ((contMDiffAt_iff_contDiffAt.mp hinner).of_le h2_le).contDiffWithinAt
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hentry_smooth i j).smul contDiffOn_const
  have hG_inner : ∀ x ∈ Ω, ∀ v w : E,
      ⟪G x v, w⟫ = ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ := by
    intro x hx v w
    have hbasis_exp : ∀ u : E, u = ∑ i : Fin m, ⟪u, basisV i⟫ • basisV i := fun u => by
      have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u
      exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [EuclideanSpace.inner_single_right]
        simp [basisV, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
    have hlhs : ⟪G x v, w⟫ =
        ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      have hG_app : G x v =
          ∑ i : Fin m, ∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j := by
        change (∑ i : Fin m, ∑ j : Fin m, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)) v = _
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [hG_app]
      calc ⟪∑ i : Fin m, ∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫
          = ∑ i : Fin m, ⟪∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ := sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, ⟪(gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            Finset.sum_congr rfl fun i _ => sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_comm (basisV i) v, real_inner_comm (basisV j) w]
              ring
    have hrhs : ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ =
        ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      let L : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.symm x) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x
      have hL_sum : ∀ u : E, L u = ∑ i : Fin m, ⟪u, basisV i⟫ • L (basisV i) := fun u => by
        conv_lhs => rw [hbasis_exp u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul L _ _
      change ⟪L v, L w⟫ = _
      rw [hL_sum v, hL_sum w]
      calc ⟪∑ i : Fin m, ⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin m, ⟪w, basisV j⟫ • L (basisV j)⟫
          = ∑ i : Fin m, ⟪⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin m, ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, ⟪⟪v, basisV i⟫ • L (basisV i), ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            Finset.sum_congr rfl fun i _ => inner_sum ..
        _ = ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_smul_right]
              change ⟪v, basisV i⟫ * (⟪w, basisV j⟫ * gEntry i j x) = _
              ring
    exact hlhs.trans hrhs.symm
  have hG_sym : ∀ x ∈ Ω, ∀ v w : E, ⟪G x v, w⟫ = ⟪G x w, v⟫ := fun x hx v w => by
    rw [hG_inner x hx v w, hG_inner x hx w v, real_inner_comm]
  have hG_pos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪G x v, v⟫ := by
    intro x hx v hv
    rw [hG_inner x hx v v]
    refine real_inner_self_pos.mpr fun h0 => hv ?_
    have hy : e.symm x ∈ e.source := e.map_target hx
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      have h1 := mfderiv_comp x (he_md (e.symm x) hy) (he_symm_md x hx)
      have hid : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
        filter_upwards [hΩ.mem_nhds hx] with x' hx'; exact e.right_inv hx'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hvv := congrArg (fun L => L v) hcomp
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v) = v at hvv
    rw [h0, map_zero] at hvv
    exact hvv.symm
  have hnorm_chart : ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖v‖ = gNorm G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v : E) := by
    intro y hy v
    have hx : e y ∈ Ω := e.map_source hy
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) := by
      have h1 := mfderiv_comp y (he_symm_md (e y) hx) (he_md y hy)
      have hid : (e.symm ∘ e) =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_source.mem_nhds hy] with y' hy'; exact e.left_inv hy'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hrec : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) = v :=
      congrArg (fun L => L v) hcomp
    unfold gNorm
    change ‖v‖ = √⟪G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v⟫
    rw [hG_inner (e y) hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v), hrec, norm_eq_sqrt_real_inner]
    have hinner_eq : ∀ (y₁ : M) (_ : y₁ = y) (w : E),
        @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ w w = @inner ℝ (TangentSpace 𝓘(ℝ, E) y₁) _ w w := by
      rintro y₁ rfl w; rfl
    congr 1
    exact hinner_eq (e.symm (e y)) (e.left_inv hy) v
  have hlen_chart : ∀ {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M},
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) → (∀ t ∈ Icc a b, γ t ∈ e.source) →
      pathELength 𝓘(ℝ, E) γ a b =
        ENNReal.ofReal (∫ t in a..b, gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) := by
    intro a b hab γ hγ hγs
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hη_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc a b) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ hγs
    have hsp_cont : ContinuousOn (fun t => gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) (Icc a b) :=
      continuousOn_speed hG_smooth.continuousOn hη_c1 (fun t ht => e.map_source (hγs t ht)) hlt
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hsp_cont.integrableOn_Icc (ae_of_all _ fun _ => gNorm_nonneg _ _ _)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) =
        derivWithin (e ∘ γ) (Icc a b) t := by
      have hc := mfderiv_comp_mfderivWithin t (he_md (γ t) (hγs t ht))
        (hγ.mdifferentiableOn one_ne_zero t ht)
        (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
      have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) :=
        congrArg (fun L => L 1) hc
      rw [← hcomp2, show mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
        (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 by simp [mfderivWithin_eq_fderivWithin]; rfl]
      exact (fderivWithin_derivWithin (f := e ∘ γ) (s := Icc a b) (x := t)).symm
    have hnorm := hnorm_chart (γ t) (hγs t ht) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)
    rw [hd] at hnorm
    rw [← ofReal_norm, hnorm]
  obtain ⟨data⟩ := exists_localExpData hΩ hG_smooth hG_pos hG_sym hx₀
  let Vp (p : E) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})
  let Kp (p : E) (L : ℝ) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ ≤ L ^ 2})
  have hVp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, Vp p ⊆ Ω := by
    intro p hp q hq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp (data.invMap p q) (data.hinv_lt p hp q hq).le
    have := data.hgeod_mem p hpδ (data.invMap p q) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp q hq] at this
  have hKp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L ≤ data.ε → Kp p L ⊆ Ω := by
    intro p hp L hL0 hLε
    rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
    simp only [mem_singleton_iff] at hp_eq; subst hp_eq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p' hp v (hv.trans (by nlinarith))
    have := data.hgeod_mem p' hpδ v hvδ 1
    rwa [← data.hexp_eq] at this
  have hKp_compact : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L < data.ε →
      IsCompact (e.symm '' Kp p L) := by
    intro p hp L hL0 hLε
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    let B : Set E := {v : E | ⟪G p v, v⟫ ≤ L ^ 2}
    have hB_closed : IsClosed B := isClosed_le
      ((continuous_const.clm_apply continuous_id).inner continuous_id) continuous_const
    have hB_sub : B ⊆ Metric.ball (0 : E) data.δ :=
      fun v hv => data.hball_sub_δ p hp v (hv.trans (by nlinarith))
    have hB_compact : IsCompact B :=
      (isCompact_closedBall (0 : E) data.δ).of_isClosed_subset hB_closed
        (hB_sub.trans Metric.ball_subset_closedBall)
    have hcont_exp : ContinuousOn (fun v => data.expMap (p, v)) B :=
      fun v hv => (data.hexp_c1 p hpδ v (hB_sub hv)).continuousAt.continuousWithinAt
    have hK_eq : Kp p L = (fun v => data.expMap (p, v)) '' B := by
      ext q; constructor
      · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩; simp at hp_eq; subst hp_eq; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨(p, v), ⟨rfl, hv⟩, rfl⟩
    exact (hK_eq ▸ hB_compact.image_of_continuousOn hcont_exp).image_of_continuousOn
      (e.continuousOn_symm.mono (hKp_sub_Ω p hp L hL0 hLε.le))
  have hrad_edist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        edist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ ENNReal.ofReal (t * gNorm G p v) ∧
        edist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          ENNReal.ofReal ((1 - t) * gNorm G p v) := by
    intro p hp v hv t ht
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp v hv.le
    let γe : ℝ → E := fun s => p + intFun (data.vel (p, v)) s
    have hγe_eq : ∀ s ∈ Icc (0 : ℝ) 1, γe s = data.geod (p, v) (projUI s) := fun s hs => by
      have := data.hgeod_eq p hpδ v hvδ (projUI s)
      rw [projUI_of_mem hs] at this; exact this.symm
    have hγe_c1 : ContDiffOn ℝ 1 γe (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).differentiableAt,
         ((data.vel (p, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).deriv.symm⟩).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ γe) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm z).comp (by rwa [contMDiffOn_iff_contDiffOn]) fun s hs => ?_
      change γe s ∈ (extChartAt 𝓘(ℝ, E) z).target
      rw [hγe_eq s hs]; simpa [extChartAt_target] using data.hgeod_mem p hpδ v hvδ (projUI s)
    have hγ_speed : ∀ s ∈ Icc (0 : ℝ) 1,
        gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s) = gNorm G p v := by
      intro s hs
      have hmem : γe s ∈ Ω := by rw [hγe_eq s hs]; exact data.hgeod_mem p hpδ v hvδ (projUI s)
      have heq_on : EqOn (e ∘ (e.symm ∘ γe)) γe (Icc 0 1) := fun r hr =>
        e.right_inv (by rw [hγe_eq r hr]; exact data.hgeod_mem p hpδ v hvδ (projUI r))
      rw [Function.comp_apply, e.right_inv hmem, derivWithin_congr heq_on (heq_on hs),
        (((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs), hγe_eq s hs]
      unfold gNorm; rw [data.hspeed p hpδ v hvδ (projUI s)]
    have hlen_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        pathELength 𝓘(ℝ, E) (e.symm ∘ γe) a b = ENNReal.ofReal ((b - a) * gNorm G p v) := by
      intro a b ha hab hb
      have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
      rw [hlen_chart hab (hγ_c1.mono hsub) (fun s hs =>
        e.map_target (by rw [hγe_eq s (hsub hs)]; exact data.hgeod_mem p hpδ v hvδ (projUI s)))]
      congr 1
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      have hc : ∫ s in a..b, gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s) =
          ∫ s in a..b, gNorm G p v := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({b} : Set ℝ) = 0 by simp)] with s hs hmem
        rw [uIoc_of_le hlt.le] at hmem
        have hs_lt : s < b := lt_of_le_of_ne hmem.2 (by simpa using hs)
        have h1 : derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s =
            derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hs_lt),
            derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt hmem.1) (hs_lt.trans_le hb))]
        rw [h1, hγ_speed s ⟨ha.trans hmem.1.le, hs_lt.le.trans hb⟩]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    have h0_eq : (e.symm ∘ γe) 0 = e.symm p := by change e.symm (p + intFun (data.vel (p, v)) 0) = _; simp [intFun]
    have ht_eq : (e.symm ∘ γe) t = e.symm (data.geod (p, v) (projUI t)) := by
      change e.symm (γe t) = _; rw [hγe_eq t ht]
    have h1_eq : (e.symm ∘ γe) 1 = e.symm (data.expMap (p, v)) := by
      change e.symm (γe 1) = _
      rw [hγe_eq 1 (right_mem_Icc.mpr zero_le_one), data.hexp_eq]
      congr 2; exact Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
    constructor
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact (riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc le_rfl ht.2)) h0_eq ht_eq ht.1).trans_eq
        (by simpa [sub_zero] using hlen_sub 0 t le_rfl ht.1 ht.2)
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact (riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) ht_eq h1_eq ht.2).trans_eq
        (hlen_sub t 1 ht.1 ht.2 le_rfl)
  have hrad_dist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        dist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ t * gNorm G p v ∧
        dist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          (1 - t) * gNorm G p v := by
    intro p hp v hv t ht
    obtain ⟨h1, h2⟩ := hrad_edist p hp v hv t ht
    rw [edist_dist] at h1 h2
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.1 (gNorm_nonneg _ _ _))).mp h1,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr ht.2) (gNorm_nonneg _ _ _))).mp h2⟩
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ data.r
  have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hz_U : z ∈ U := ⟨mem_chart_source E z, Metric.mem_ball_self data.hr⟩
  have hescape : ∀ {p : M} (hp : p ∈ U) {L : ℝ} (hL : 0 < L) (hLε : L < data.ε)
      {γ : ℝ → M}, γ 0 = p → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ →
      pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal L →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source ∩ e ⁻¹' Kp (e p) L) ∧
      gNorm G (e p) (data.invMap (e p) (e (γ 1))) < L := by
    intro p hp L hL hLε γ hγ0 hγ hlen
    have hp_r : e p ∈ Metric.ball x₀ data.r := hp.2
    have hpδ : e p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp_r
    have hpΩ : e p ∈ Ω := e.map_source hp.1
    have hK_eq : e.source ∩ e ⁻¹' Kp (e p) L = e.symm '' Kp (e p) L := by
      ext y; constructor
      · rintro ⟨hy, hK⟩; exact ⟨e y, hK, e.left_inv hy⟩
      · rintro ⟨x, hK, rfl⟩
        have hxΩ := hKp_sub_Ω (e p) hp_r L hL.le hLε.le hK
        exact ⟨e.map_target hxΩ, by simpa [e.right_inv hxΩ] using hK⟩
    have hK_closed : IsClosed (e.source ∩ e ⁻¹' Kp (e p) L) :=
      hK_eq ▸ (hKp_compact (e p) hp_r L hL.le hLε).isClosed
    have hK_sub_V : Kp (e p) L ⊆ Vp (e p) := by
      rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hLε hL.le two_ne_zero)⟩, rfl⟩
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      rw [mem_preimage, hγ0]
      exact ⟨hp.1, ⟨(e p, 0), ⟨rfl, by simp; positivity⟩, by rw [data.hexp_eq, data.hgeod_zero (e p) hpδ 1]⟩⟩
    have hA_closed : IsClosed (γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) ∩ Icc 0 1) :=
      (hK_closed.preimage hγ.continuous).inter isClosed_Icc
    have hall : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      refine hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem ?_
      rintro t₁ ⟨ht₁0, ht₁1⟩ ht₁_mem
      have hγs : ∀ t ∈ Icc 0 t₁, γ t ∈ e.source := fun t ht => (ht₁_mem ht).1
      have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 t₁) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
      have hdist_lt : gNorm G (e p) (data.invMap (e p) (e (γ t₁))) < L := by
        have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r ht₁0
          hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (ht₁_mem ht).2)
        have hle1 : pathELength 𝓘(ℝ, E) γ 0 t₁ < ENNReal.ofReal L :=
          (pathELength_mono le_rfl ht₁1.le).trans_lt hlen
        rw [hlen_chart ht₁0 hγ.contMDiffOn hγs] at hle1
        exact hgi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL).mp hle1)
      have hin_open : γ t₁ ∈ e.source ∩ e ⁻¹' Vp (e p) :=
        ⟨(ht₁_mem (right_mem_Icc.mpr ht₁0)).1, hK_sub_V (ht₁_mem (right_mem_Icc.mpr ht₁0)).2⟩
      have hlt_sq : ⟪G (e p) (data.invMap (e p) (e (γ t₁))), data.invMap (e p) (e (γ t₁))⟫ < L ^ 2 := by
        rw [← gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) hpΩ) _)]
        exact pow_lt_pow_left₀ hdist_lt (gNorm_nonneg _ _ _) two_ne_zero
      let W' : Set M := e.source ∩ e ⁻¹' (Vp (e p) ∩ {q | ⟪G (e p) (data.invMap (e p) q), data.invMap (e p) q⟫ < L ^ 2})
      have hW'_open : IsOpen W' := by
        refine e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqL⟩ => ?_)
        have hcs := (data.hinv_c1_V (e p) hp_r q hqV).continuousAt
        have hcg : ContinuousAt (fun q' => ⟪G (e p) (data.invMap (e p) q'), data.invMap (e p) q'⟫) q :=
          ((continuousAt_const (y := G (e p))).clm_apply hcs).inner hcs
        exact inter_mem ((data.hopen_V (e p) hp_r).mem_nhds hqV) (hcg.preimage_mem_nhds (Iio_mem_nhds hqL))
      have hW'_sub : W' ⊆ e.source ∩ e ⁻¹' Kp (e p) L := fun y ⟨hy, hqV, hqL⟩ =>
        ⟨hy, ⟨(e p, data.invMap (e p) (e y)), ⟨rfl, by
          change ⟪G (e p) (data.invMap (e p) (e y)), data.invMap (e p) (e y)⟫ ≤ L ^ 2
          exact le_of_lt hqL⟩, data.hright_inv (e p) hp_r (e y) hqV⟩⟩
      exact hγ.continuous.continuousWithinAt
        (mem_of_superset (hW'_open.mem_nhds ⟨hin_open.1, hin_open.2, hlt_sq⟩) hW'_sub)
    refine ⟨hall, ?_⟩
    have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source := fun t ht => (hall ht).1
    have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
    have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r zero_le_one
      hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (hall ht).2)
    rw [hlen_chart zero_le_one hγ.contMDiffOn hγs] at hlen
    exact hgi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL).mp hlen)
  have hed_of_lt : ∀ p ∈ U, ∀ y : M, edist p y < ENNReal.ofReal data.ε →
      y ∈ e.source ∧ e y ∈ Vp (e p) ∧ edist p y = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e y))) := by
    intro p hp y hlt
    have hlt_r : riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal data.ε := by
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    obtain ⟨L_e, hLe_gt, hLe_lt⟩ := exists_between hlt_r
    let L := L_e.toReal
    have hL_pos : 0 < L := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hLe_gt)) (ne_top_of_lt hLe_lt)
    have hL_lt : L < data.ε := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hLe_lt
      rwa [ENNReal.toReal_ofReal data.hε.le] at this
    have hLe_eq : ENNReal.ofReal L = L_e := ENNReal.ofReal_toReal (ne_top_of_lt hLe_lt)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    rw [← hLe_eq] at hlen
    obtain ⟨hall, _⟩ := hescape hp hL_pos hL_lt hγ0 hγ hlen
    have hyK := hall 1 (right_mem_Icc.mpr zero_le_one); rw [hγ1] at hyK
    have hyV : e y ∈ Vp (e p) := by
      obtain ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, hq⟩ := hyK.2
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hL_lt hL_pos.le two_ne_zero)⟩, hq⟩
    refine ⟨hyK.1, hyV, le_antisymm ?_ ?_⟩
    · have hrad := (hrad_edist (e p) hp.2 (data.invMap (e p) (e y))
        (data.hinv_lt (e p) hp.2 (e y) hyV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e y) hyV,
        e.left_inv hyK.1, one_mul] at hrad
      exact hrad
    · apply le_of_forall_gt; intro r hr
      have hr' : riemannianEDist 𝓘(ℝ, E) p y < min r (ENNReal.ofReal data.ε) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]; exact lt_min hr hlt
      obtain ⟨M_e, hMe_gt, hMe_lt⟩ := exists_between hr'
      let Mv := M_e.toReal
      have hM_pos : 0 < Mv := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hMe_gt))
        (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      have hM_lt : Mv < data.ε := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hMe_lt.trans_le (min_le_right _ _))
        rwa [ENNReal.toReal_ofReal data.hε.le] at this
      have hMe_eq : ENNReal.ofReal Mv = M_e := ENNReal.ofReal_toReal (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      obtain ⟨γ', hγ0', hγ1', hγ', hlen', -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hMe_gt zero_lt_one
      rw [← hMe_eq] at hlen'
      have hlt_M := (hescape hp hM_pos hM_lt hγ0' hγ' hlen').2
      rw [hγ1'] at hlt_M
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hlt_M |>.trans
        (by rw [hMe_eq]; exact hMe_lt.trans_le (min_le_left _ _))
  have hdist_of_lt : ∀ p ∈ U, ∀ y : M, dist p y < data.ε →
      y ∈ e.source ∧ e y ∈ Vp (e p) ∧ dist p y = gNorm G (e p) (data.invMap (e p) (e y)) := by
    intro p hp y hlt
    have hed := hed_of_lt p hp y (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff data.hε).mpr hlt)
    refine ⟨hed.1, hed.2.1, ?_⟩
    have := hed.2.2; rw [edist_dist] at this
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp this
  have hed_of_U : ∀ p ∈ U, ∀ q ∈ U,
      edist p q = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) ∧
      edist p q < ENNReal.ofReal (data.ε / 2) := by
    intro p hp q hq
    obtain ⟨hqV, hlt_sq⟩ := data.hr_sub_V (e p) hp.2 (e q) hq.2
    have hgn_lt : gNorm G (e p) (data.invMap (e p) (e q)) < data.ε / 2 := by
      have hpos_e : 0 < data.ε / 2 := half_pos data.hε
      rw [← Real.sqrt_sq hpos_e.le]
      exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (hG_pos (e p) (e.map_source hp.1)) _) hlt_sq
    have hle : edist p q ≤ ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) := by
      have hrad := (hrad_edist (e p) hp.2 (data.invMap (e p) (e q))
        (data.hinv_lt (e p) hp.2 (e q) hqV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e q) hqV,
        e.left_inv hq.1, one_mul] at hrad
      exact hrad
    have hlt_ε : edist p q < ENNReal.ofReal data.ε :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (by linarith [data.hε]))
    exact ⟨(hed_of_lt p hp q hlt_ε).2.2,
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mpr hgn_lt)⟩
  have hdist_of_U : ∀ p ∈ U, ∀ q ∈ U,
      dist p q = gNorm G (e p) (data.invMap (e p) (e q)) ∧ dist p q < data.ε / 2 := by
    intro p hp q hq
    obtain ⟨h1, h2⟩ := hed_of_U p hp q hq
    rw [edist_dist] at h1 h2
    exact ⟨(ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1,
      (ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mp h2⟩
  have hsame_ray : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, a ≠ b → x ≠ b →
      dist a x = dist a b + dist b x →
      (gNorm G (e a) (data.invMap (e a) (e x)))⁻¹ • data.invMap (e a) (e x) =
      (gNorm G (e a) (data.invMap (e a) (e b)))⁻¹ • data.invMap (e a) (e b) := by
    intro a ha b hb x hx hab hxb hax
    have hbx_d := (hdist_of_U b hb x hx).1
    have hbx_lt := (hdist_of_U b hb x hx).2
    have hax_lt : dist a x < data.ε := by rw [hax]; linarith [(hdist_of_U a ha b hb).2]
    let v : E := data.invMap (e b) (e x)
    have hv_lt : ⟪G (e b) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 v hv_lt.le
    let σ : ℝ → E := fun t => e b + intFun (data.vel (e b, v)) t
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e b, v) (projUI t) := fun t ht => by
      have := data.hgeod_eq (e b) hbδ v hvδ (projUI t)
      rw [projUI_of_mem ht] at this; exact this.symm
    have hσ_0 : σ 0 = e b := by simp [σ, intFun]
    have hσ_1 : σ 1 = e x := by
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [hσ_eq 1 (right_mem_Icc.mpr zero_le_one), hproj1, ← data.hexp_eq]
      exact data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).differentiableAt,
         ((data.vel (e b, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).deriv.symm⟩).contDiffOn
    have hσ_in_Va : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vp (e a) ∧ σ t ≠ e a := by
      intro t ht
      have hrad := hrad_dist (e b) hb.2 v hv_lt t ht
      rw [e.left_inv hb.1, ← hσ_eq t ht,
        data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1,
        e.left_inv hx.1] at hrad
      have hd_bt : dist b (e.symm (σ t)) ≤ dist b x := by
        rw [hbx_d]; exact hrad.1.trans (by nlinarith [ht.2, gNorm_nonneg G (e b) v])
      have hd_at : dist a (e.symm (σ t)) < data.ε :=
        calc dist a (e.symm (σ t)) ≤ dist a b + dist b (e.symm (σ t)) := dist_triangle _ _ _
          _ ≤ dist a b + dist b x := add_le_add_right hd_bt _
          _ = dist a x := hax.symm
          _ < data.ε := hax_lt
      have hmem := hdist_of_lt a ha (e.symm (σ t)) hd_at
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e b) hbδ v hvδ (projUI t)
      rw [e.right_inv hσΩ] at hmem
      refine ⟨hmem.2.1, fun h_eq => ?_⟩
      have hd_tc : dist (e.symm (σ t)) x ≤ dist b x := by
        rw [hbx_d]; exact hrad.2.trans (by nlinarith [ht.1, gNorm_nonneg G (e b) v])
      rw [h_eq, e.left_inv ha.1] at hd_tc
      exact hab (dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg))
    have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data ha.2 zero_le_one
      hσ_c1 hσ_in_Va).2
    have hspeed_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
          gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
        intro t ht; rw [uIcc_of_le zero_le_one] at ht
        rw [(((hasDerivAt_intFun_real (data.vel (e b, v)) t).const_add (e b)).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht), hσ_eq t ht]
        unfold gNorm; rw [data.hspeed (e b) hbδ v hvδ (projUI t)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have heq_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) =
        gNorm G (e a) (data.invMap (e a) (σ 1)) - gNorm G (e a) (data.invMap (e a) (σ 0)) := by
      rw [hspeed_int, hσ_0, hσ_1, ← (hdist_of_U a ha b hb).1, ← (hdist_of_U a ha x hx).1, ← hbx_d, hax]; ring
    have := hgi heq_int; dsimp only at this; rwa [hσ_0, hσ_1] at this
  have hlocal_nonbranching : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b →
      dist b c = dist b d → dist a c = dist a b + dist b c →
      dist a d = dist a b + dist b d → c = d := by
    intro a ha b hb c hc d hd hab hbc_eq hac_eq had_eq
    by_cases hcb : c = b
    · subst hcb; rw [dist_self] at hbc_eq; exact dist_eq_zero.mp hbc_eq.symm
    have hdb : d ≠ b := by intro h; subst h; rw [dist_self] at hbc_eq; exact hcb (dist_eq_zero.mp hbc_eq).symm
    have huc := hsame_ray a ha b hb c hc hab hcb hac_eq
    have hud := hsame_ray a ha b hb d hd hab hdb had_eq
    have hρ_eq : gNorm G (e a) (data.invMap (e a) (e c)) = gNorm G (e a) (data.invMap (e a) (e d)) := by
      rw [← (hdist_of_U a ha c hc).1, ← (hdist_of_U a ha d hd).1, hac_eq, hbc_eq, had_eq]
    have hρ_c_ne : gNorm G (e a) (data.invMap (e a) (e c)) ≠ 0 := by
      intro h0
      have hac0 : dist a c = 0 := by rw [(hdist_of_U a ha c hc).1, h0]
      exact hab (dist_eq_zero.mp (le_antisymm (by linarith [dist_nonneg (x := b) (y := c)]) dist_nonneg))
    have hinv_eq : data.invMap (e a) (e c) = data.invMap (e a) (e d) := by
      have hu_eq : (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e c) =
          (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e d) := by
        rw [huc, ← hud, hρ_eq]
      exact smul_right_injective E (inv_ne_zero hρ_c_ne) hu_eq
    have hec_eq_ed : e c = e d := by
      rw [← data.hright_inv (e a) ha.2 (e c) (data.hr_sub_V (e a) ha.2 (e c) hc.2).1,
        ← data.hright_inv (e a) ha.2 (e d) (data.hr_sub_V (e a) ha.2 (e d) hd.2).1, hinv_eq]
    exact e.injOn hc.1 hd.1 hec_eq_ed
  have hunique_radial : ∀ {a b : M}, a ∈ U → b ∈ U → a ≠ b →
      ∀ {γ : ℝ → M}, γ 0 = a → γ (dist a b) = b →
        (∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|) →
        (∀ t ∈ Icc 0 (dist a b), γ t ∈ U) →
        ∀ t ∈ Icc 0 (dist a b),
          γ t = e.symm (data.geod (e a, data.invMap (e a) (e b)) (projUI (t / dist a b))) := by
    intro a b ha hb hab γ hγ0 hγ1 hγd hγU t ht
    set L := dist a b with hL_def
    have hL_pos : 0 < L := dist_pos.mpr hab
    have haδ : e a ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ ha.2
    let v := data.invMap (e a) (e b)
    have hv_lt : ⟪G (e a) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e a) ha.2 v hv_lt.le
    have hgn_v : gNorm G (e a) v = L := (hdist_of_U a ha b hb).1.symm
    have hinv_t : data.invMap (e a) (e (γ t)) = (t / L) • v := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [zero_div, zero_smul, hγ0]
        have := data.hleft_inv (e a) haδ 0 (Metric.mem_ball_self data.hδ)
        rwa [data.hexp_eq, data.hgeod_zero (e a) haδ 1] at this
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [div_self hL_pos.ne', one_smul, hγ1]
      have hat : dist a (γ t) = t := by
        rw [← hγ0, hγd 0 (left_mem_Icc.mpr hL_pos.le) t ht, zero_sub, abs_neg, abs_of_pos ht_pos]
      have htb : dist (γ t) b = L - t := by
        rw [← hγ1, hγd t ht L (right_mem_Icc.mpr hL_pos.le), abs_of_neg (by linarith)]; ring
      have hγt_ne_a : a ≠ γ t := fun h => ht_pos.ne' (by rw [← hat, h, dist_self])
      have hb_ne_γt : b ≠ γ t := fun h => (sub_pos.mpr ht_lt).ne' (by rw [← htb, h, dist_self])
      have hray := hsame_ray a ha (γ t) (hγU t ht) b hb hγt_ne_a hb_ne_γt (by linarith)
      have hgn_t : gNorm G (e a) (data.invMap (e a) (e (γ t))) = t := by
        rw [← (hdist_of_U a ha (γ t) (hγU t ht)).1, hat]
      rw [hgn_v, hgn_t] at hray
      have := congrArg (fun u : E => t • u) hray
      simp only [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul] at this
      exact this.symm.trans (by rw [div_eq_mul_inv])
    have hlam : t / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hL_pos.le, (div_le_one hL_pos).mpr ht.2⟩
    have hexp_t : data.expMap (e a, (t / L) • v) = data.geod (e a, v) (projUI (t / L)) := by
      rw [data.hexp_eq, data.hscale (e a) haδ v hvδ (t / L) hlam 1]
      congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
    have hrt := data.hright_inv (e a) ha.2 (e (γ t)) (data.hr_sub_V (e a) ha.2 (e (γ t)) (hγU t ht).2).1
    rw [hinv_t, hexp_t] at hrt
    rw [hrt, e.left_inv (hγU t ht).1]
  have hrev_vel : ∀ {a b : M}, a ∈ U → b ∈ U → a ≠ b →
      let v := data.invMap (e a) (e b)
      let w := data.invMap (e b) (e a)
      data.vel (e b, w) 1 = -v ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t))) := by
    intro a b ha hb hab v w
    have haδ : e a ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ ha.2
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hv_lt : ⟪G (e a) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e a) ha.2 v hv_lt.le
    have hw_lt : ⟪G (e b) w, w⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e a) (data.hr_sub_V (e b) hb.2 (e a) ha.2).1
    have hwδ : w ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 w hw_lt.le
    have hL_pos : 0 < dist a b := dist_pos.mpr hab
    have hgn_v : gNorm G (e a) v = dist a b := (hdist_of_U a ha b hb).1.symm
    have hgn_w : gNorm G (e b) w = dist a b := by rw [dist_comm]; exact (hdist_of_U b hb a ha).1.symm
    let σ : ℝ → E := fun t => e a + intFun (data.vel (e a, v)) (1 - t)
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e a, v) (projUI (1 - t)) := fun t ht => by
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := data.hgeod_eq (e a) haδ v hvδ (projUI (1 - t))
      rw [projUI_of_mem h1t] at this; exact this.symm
    have hσ_0 : σ 0 = e b := by
      have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [hσ_eq 0 (left_mem_Icc.mpr zero_le_one), sub_zero, hp1, ← data.hexp_eq]
      exact data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hσ_1 : σ 1 = e a := by simp [σ, intFun]
    have hσ_in_Vb : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vp (e b) ∧ (t ≠ 0 → σ t ≠ e b) := by
      intro t ht
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hrad := hrad_dist (e a) ha.2 v hv_lt (1 - t) h1t
      rw [e.left_inv ha.1, ← hσ_eq t ht,
        data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1,
        e.left_inv hb.1, hgn_v] at hrad
      have hdt_lt : dist b (e.symm (σ t)) < data.ε := by
        rw [dist_comm]
        have h1 : dist (e.symm (σ t)) b ≤ t * dist a b := by linarith [hrad.2]
        calc dist (e.symm (σ t)) b ≤ t * dist a b := h1
          _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
          _ = dist a b := one_mul _
          _ < data.ε := (hdist_of_U a ha b hb).2.trans (half_lt_self data.hε)
      have hmem := hdist_of_lt b hb (e.symm (σ t)) hdt_lt
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e a) haδ v hvδ (projUI (1 - t))
      rw [e.right_inv hσΩ] at hmem
      refine ⟨hmem.2.1, fun ht0 h_eq => ?_⟩
      have h1 : dist a (e.symm (σ t)) ≤ (1 - t) * dist a b := hrad.1
      rw [h_eq, e.left_inv hb.1] at h1
      have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith
    have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) := by
      have hsub : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
      have hint : ContDiff ℝ 1 (intFun (data.vel (e a, v))) :=
        contDiff_one_iff_deriv.mpr
          ⟨fun s => (hasDerivAt_intFun_real (data.vel (e a, v)) s).differentiableAt,
           ((data.vel (e a, v)).continuous.comp continuous_projUI).congr fun s =>
             (hasDerivAt_intFun_real (data.vel (e a, v)) s).deriv.symm⟩
      exact (contDiff_const.add (hint.comp hsub)).contDiffOn
    have hσ_inv : ∀ t ∈ Icc (0 : ℝ) 1, data.invMap (e b) (σ t) = t • w := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [zero_smul, hσ_0]
        have := data.hleft_inv (e b) hbδ 0 (Metric.mem_ball_self data.hδ)
        rwa [data.hexp_eq, data.hgeod_zero (e b) hbδ 1] at this
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [one_smul, hσ_1]
      have hσ_sub : ∀ s ∈ Icc t 1, σ s ∈ Vp (e b) ∧ σ s ≠ e b := fun s hs =>
        ⟨(hσ_in_Vb s ⟨ht.1.trans hs.1, hs.2⟩).1,
         (hσ_in_Vb s ⟨ht.1.trans hs.1, hs.2⟩).2 (ht_pos.trans_le hs.1).ne'⟩
      have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data hb.2 ht.2
        (hσ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) hσ_sub).2
      have hsp_int : ∫ s in t..1, gNorm G (σ s) (derivWithin σ (Icc t 1) s) = (1 - t) * dist a b := by
        have hcongr : ∀ s ∈ uIcc t 1, gNorm G (σ s) (derivWithin σ (Icc t 1) s) = dist a b := by
          intro s hs; rw [uIcc_of_le ht.2] at hs
          have hhd : HasDerivAt σ (-data.vel (e a, v) (projUI (1 - s))) s := by
            have h1 := hasDerivAt_intFun_real (data.vel (e a, v)) (1 - s)
            have h2 := h1.scomp s ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
            exact (h2.const_add (e a)).congr_deriv (by simp)
          rw [hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht_lt s hs), hσ_eq s ⟨ht.1.trans hs.1, hs.2⟩]
          unfold gNorm; rw [map_neg, inner_neg_left, inner_neg_right, neg_neg,
            data.hspeed (e a) haδ v hvδ (projUI (1 - s))]
          exact hgn_v
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hdt_le : gNorm G (e b) (data.invMap (e b) (σ t)) ≤ t * dist a b := by
        have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hrad := (hrad_dist (e a) ha.2 v hv_lt (1 - t) h1t).2
        rw [← hσ_eq t ht, data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1,
          e.left_inv hb.1, hgn_v, dist_comm] at hrad
        have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e a) haδ v hvδ (projUI (1 - t))
        have hmem := hdist_of_lt b hb (e.symm (σ t)) (by
          calc dist b (e.symm (σ t)) ≤ t * dist a b := by linarith
            _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
            _ = dist a b := one_mul _
            _ < data.ε := (hdist_of_U a ha b hb).2.trans (half_lt_self data.hε))
        rw [e.right_inv hσΩ] at hmem
        rw [← hmem.2.2]; linarith
      have hdt_ge : t * dist a b ≤ gNorm G (e b) (data.invMap (e b) (σ t)) := by
        have hgl := curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data hb.2 ht.2
          (hσ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) hσ_sub
        have := hgl.1; dsimp only at this; rw [hsp_int, hσ_1, hgn_w] at this; linarith
      have hdt_eq : gNorm G (e b) (data.invMap (e b) (σ t)) = t * dist a b := le_antisymm hdt_le hdt_ge
      have hray := hgi (by dsimp only; rw [hsp_int, hσ_1, hgn_w, hdt_eq]; ring)
      dsimp only at hray; rw [hσ_1, hgn_w, hdt_eq] at hray
      have := congrArg (fun u : E => (t * dist a b) • u) hray
      simp only [smul_smul, mul_inv_cancel₀ (mul_pos ht_pos hL_pos).ne', one_smul] at this
      exact this.symm.trans (by congr 1; field_simp [hL_pos.ne'])
    have hgeod_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t)) := by
      intro t ht
      have hrt := data.hright_inv (e b) hb.2 (σ t) (hσ_in_Vb t ht).1
      rw [hσ_inv t ht, data.hexp_eq, data.hscale (e b) hbδ w hwδ t ht 1] at hrt
      have hproj_eq : (⟨t * ((1 : UI) : ℝ), ⟨mul_nonneg ht.1 zero_le_one, by change t * 1 ≤ 1; linarith [ht.2]⟩⟩ : UI) =
          projUI t := Subtype.ext (by simp [projUI_of_mem ht])
      rw [hproj_eq, hσ_eq t ht] at hrt
      exact hrt
    refine ⟨?_, hgeod_eq⟩
    have h1 : HasDerivWithinAt (fun t : ℝ => e b + intFun (data.vel (e b, w)) t)
        (data.vel (e b, w) 1) (Icc 0 1) 1 :=
      ((hasDerivAt_intFun (data.vel (e b, w)) 1).const_add (e b)).hasDerivWithinAt
    have h2 : HasDerivWithinAt σ (-data.vel (e a, v) 0) (Icc 0 1) 1 := by
      have ha1 := hasDerivAt_intFun_real (data.vel (e a, v)) (1 - (1 : ℝ))
      have ha2 := ha1.scomp (1 : ℝ) ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ)))
      have hp0 : projUI (1 - (1 : ℝ)) = (0 : UI) := Subtype.ext (by simp [projUI])
      rw [hp0] at ha2
      exact ((ha2.const_add (e a)).congr_deriv (by simp)).hasDerivWithinAt
    have heq_on : EqOn (fun t : ℝ => e b + intFun (data.vel (e b, w)) t) σ (Icc 0 1) := by
      intro t ht
      have := data.hgeod_eq (e b) hbδ w hwδ (projUI t)
      rw [projUI_of_mem ht] at this
      exact this.symm.trans ((hgeod_eq t ht).trans (hσ_eq t ht).symm)
    have hdw := (h1.congr heq_on.symm (heq_on.symm (right_mem_Icc.mpr zero_le_one))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have hdw2 := h2.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have hv0 : data.vel (e a, v) 0 = v := by have := data.hvel_eq (e a) haδ v hvδ 0; simpa using this
    exact (hdw.symm.trans hdw2).trans (by rw [hv0])
  obtain ⟨r_m, hr_m, m_lo, hm_lo, M_hi, hM_hi, hcb_m, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ hΩ hG_smooth.continuousOn hG_pos
  have hexp_joint : ContDiffAt ℝ 1 data.expMap (x₀, 0) :=
    data.hexp_c1_joint x₀ (Metric.mem_ball_self data.hδ) 0 (Metric.mem_ball_self data.hδ)
  have hDF_cont := hexp_joint.continuousAt_fderiv one_ne_zero
  obtain ⟨δ_lip, hδ_lip, hDF_bd⟩ := Metric.continuousAt_iff.mp hDF_cont 1 one_pos
  let K_exp : ℝ := ‖fderiv ℝ data.expMap (x₀, 0)‖ + 1
  have hK_exp_pos : 0 < K_exp := by positivity
  let δ₁ := min (min data.δ δ_lip) (data.ε / 2)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min data.hδ hδ_lip) (half_pos data.hε)
  let r₁ := min (min data.r (min r_m δ₁)) (√m_lo * δ₁ / (4 * √M_hi))
  have hr₁ : 0 < r₁ := lt_min (lt_min data.hr (lt_min hr_m hδ₁)) (by positivity)
  let W : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ r₁
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hz_W : z ∈ W := ⟨mem_chart_source E z, Metric.mem_ball_self hr₁⟩
  have hW_sub_U : W ⊆ U := fun y hy =>
    ⟨hy.1, Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy.2⟩
  have hsymm_lip : ∀ x ∈ Metric.ball x₀ r₁, ∀ y ∈ Metric.ball x₀ r₁,
      dist (e.symm x) (e.symm y) ≤ √M_hi * ‖x - y‖ := by
    intro x hx y hy
    let seg : ℝ → E := fun t => x + t • (y - x)
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Metric.ball x₀ r₁ := fun t ht =>
      (convex_ball x₀ r₁).add_smul_sub_mem hx hy ht
    have hseg_Ω : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Ω := fun t ht =>
      hcb_m (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hseg_mem t ht)))
    have hseg_c1 : ContDiffOn ℝ 1 seg (Icc 0 1) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ seg) (Icc 0 1) :=
      (contMDiffOn_extChartAt_symm z).comp (by rwa [contMDiffOn_iff_contDiffOn]) fun t ht =>
        by simpa [extChartAt_target] using hseg_Ω t ht
    have hed : edist (e.symm x) (e.symm y) ≤ ENNReal.ofReal (√M_hi * ‖x - y‖) := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      refine (riemannianEDist_le_pathELength hγ_c1 (by simp [seg]) (by simp [seg]) zero_le_one).trans ?_
      rw [hlen_chart zero_le_one hγ_c1 (fun t ht => e.map_target (hseg_Ω t ht))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
          gNorm G (e ((e.symm ∘ seg) t)) (derivWithin (e ∘ (e.symm ∘ seg)) (Icc 0 1) t) ≤ √M_hi * ‖x - y‖ := by
        intro t ht
        have heq_on : EqOn (e ∘ (e.symm ∘ seg)) seg (Icc 0 1) := fun s hs => e.right_inv (hseg_Ω s hs)
        have hhd : HasDerivAt seg (y - x) t :=
          (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (by simp)
        rw [Function.comp_apply, e.right_inv (hseg_Ω t ht), derivWithin_congr heq_on (heq_on ht),
          hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        have hcb_t : seg t ∈ Metric.closedBall x₀ r_m :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball
            ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hseg_mem t ht))
        calc gNorm G (seg t) (y - x) = √⟪G (seg t) (y - x), y - x⟫ := rfl
          _ ≤ √(M_hi * ‖y - x‖ ^ 2) := Real.sqrt_le_sqrt (hbounds (seg t) hcb_t (y - x)).2
          _ = √M_hi * ‖y - x‖ := by rw [Real.sqrt_mul hM_hi.le, Real.sqrt_sq (norm_nonneg _)]
          _ = √M_hi * ‖x - y‖ := by rw [norm_sub_rev]
      have hsp_int : IntervalIntegrable
          (fun t => gNorm G (e ((e.symm ∘ seg) t)) (derivWithin (e ∘ (e.symm ∘ seg)) (Icc 0 1) t))
          volume 0 1 :=
        (continuousOn_speed hG_smooth.continuousOn
          (by rw [← contMDiffOn_iff_contDiffOn]
              exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ_c1
                (fun t ht => e.map_target (hseg_Ω t ht)))
          (fun t ht => e.map_source (e.map_target (hseg_Ω t ht))) zero_lt_one).intervalIntegrable_of_Icc zero_le_one
      have hle := intervalIntegral.integral_mono_on zero_le_one hsp_int intervalIntegrable_const hbd
      simpa using hle
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hchart_lip : ∀ p ∈ W, ∀ q ∈ W,
      ‖e q - e p‖ ≤ (K_exp / √m_lo) * dist p q := by
    intro p hp q hq
    have hpU := hW_sub_U hp; have hqU := hW_sub_U hq
    have hpδ : e p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hpU.2
    have hqV := (data.hr_sub_V (e p) hpU.2 (e q) hqU.2).1
    let v := data.invMap (e p) (e q)
    have hgn : gNorm G (e p) v = dist p q := (hdist_of_U p hpU q hqU).1.symm
    have hdpq : dist p q < 2 * √M_hi * r₁ := by
      have h1 : dist (e.symm (e p)) (e.symm (e q)) ≤ √M_hi * ‖e p - e q‖ := hsymm_lip (e p) hp.2 (e q) hq.2
      rw [e.left_inv hp.1, e.left_inv hq.1] at h1
      have h2 : ‖e p - e q‖ < 2 * r₁ := by
        calc ‖e p - e q‖ = dist (e p) (e q) := (dist_eq_norm _ _).symm
          _ ≤ dist (e p) x₀ + dist x₀ (e q) := dist_triangle _ _ _
          _ = dist (e p) x₀ + dist (e q) x₀ := by rw [dist_comm x₀]
          _ < r₁ + r₁ := add_lt_add (Metric.mem_ball.mp hp.2) (Metric.mem_ball.mp hq.2)
          _ = 2 * r₁ := by ring
      nlinarith [Real.sqrt_pos.mpr hM_hi]
    have hv_norm : ‖v‖ ≤ (√m_lo)⁻¹ * dist p q := by
      have hcb_p : e p ∈ Metric.closedBall x₀ r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp.2)
      have hlow := (hbounds (e p) hcb_p v).1
      have hsq : m_lo * ‖v‖ ^ 2 ≤ dist p q ^ 2 := by
        calc m_lo * ‖v‖ ^ 2 ≤ ⟪G (e p) v, v⟫ := hlow
          _ = gNorm G (e p) v ^ 2 := (gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) (e.map_source hp.1)) v)).symm
          _ = dist p q ^ 2 := by rw [hgn]
      have h1 : √m_lo * ‖v‖ ≤ dist p q := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq dist_nonneg] at this
      have hm_pos : 0 < √m_lo := Real.sqrt_pos.mpr hm_lo
      exact (le_inv_mul_iff₀ hm_pos).mpr h1
    have hv_δ1 : ‖v‖ < δ₁ := by
      have hr1_le : r₁ ≤ √m_lo * δ₁ / (4 * √M_hi) := min_le_right _ _
      have h1 : dist p q < √m_lo * δ₁ / 2 := by
        have hM_pos : 0 < √M_hi := Real.sqrt_pos.mpr hM_hi
        have : 2 * √M_hi * r₁ ≤ √m_lo * δ₁ / 2 := by
          have := mul_le_mul_of_nonneg_left hr1_le (show 0 ≤ 2 * √M_hi by positivity)
          field_simp at this
          linarith
        linarith
      have hm_pos : 0 < √m_lo := Real.sqrt_pos.mpr hm_lo
      calc ‖v‖ ≤ (√m_lo)⁻¹ * dist p q := hv_norm
        _ < (√m_lo)⁻¹ * (√m_lo * δ₁ / 2) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hm_pos)
        _ = δ₁ / 2 := by field_simp [hm_pos.ne']
        _ < δ₁ := half_lt_self hδ₁
    have hseg_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => data.expMap (e p, s • v))
          (fderiv ℝ data.expMap (e p, t • v) (0, v)) (Icc 0 1) t := by
      intro t ht
      have htv : t • v ∈ Metric.ball (0 : E) data.δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
          _ = ‖v‖ := one_mul _
          _ < δ₁ := hv_δ1
          _ ≤ data.δ := (min_le_left _ _).trans (min_le_left _ _)
      have hfd := ((data.hexp_c1_joint (e p) hpδ (t • v) htv).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (e p, s • v)) (0, v) t :=
        (hasDerivAt_const t (e p)).prodMk (by simpa using (hasDerivAt_id t).smul_const v)
      exact (hfd.comp_hasDerivAt t hline).hasDerivWithinAt
    have hseg_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ data.expMap (e p, t • v) (0, v)‖ ≤ K_exp * ‖v‖ := by
      intro t ht
      have hdist_pt : dist (e p, t • v) (x₀, (0 : E)) < δ_lip := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact (Metric.mem_ball.mp hp.2).trans_le
            (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
              ((min_le_left _ _).trans (min_le_right _ _)))
        · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
            _ = ‖v‖ := one_mul _
            _ < δ₁ := hv_δ1
            _ ≤ δ_lip := (min_le_left _ _).trans (min_le_right _ _)
      have hnorm_op : ‖fderiv ℝ data.expMap (e p, t • v)‖ ≤ K_exp := by
        have h1 : dist (fderiv ℝ data.expMap (e p, t • v)) (fderiv ℝ data.expMap (x₀, 0)) < 1 :=
          hDF_bd hdist_pt
        rw [dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (fderiv ℝ data.expMap (e p, t • v)) (fderiv ℝ data.expMap (x₀, 0))
        linarith
      calc ‖fderiv ℝ data.expMap (e p, t • v) (0, v)‖
          ≤ ‖fderiv ℝ data.expMap (e p, t • v)‖ * ‖((0 : E), v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ data.expMap (e p, t • v)‖ * ‖v‖ := by simp [Prod.norm_def]
        _ ≤ K_exp * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg v)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hseg_d hseg_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have heq1 : data.expMap (e p, (1 : ℝ) • v) = e q := by
      rw [one_smul]; exact data.hright_inv (e p) hpU.2 (e q) hqV
    have heq0 : data.expMap (e p, (0 : ℝ) • v) = e p := by
      rw [zero_smul, data.hexp_eq, data.hgeod_zero (e p) hpδ 1]
    rw [heq1, heq0] at hmv
    have hmv' : ‖e q - e p‖ ≤ K_exp * ‖v‖ := by simpa using hmv
    calc ‖e q - e p‖ ≤ K_exp * ‖v‖ := hmv'
      _ ≤ K_exp * ((√m_lo)⁻¹ * dist p q) := mul_le_mul_of_nonneg_left hv_norm hK_exp_pos.le
      _ = (K_exp / √m_lo) * dist p q := by ring
  let C_val : ℝ := max √M_hi (K_exp / √m_lo)
  have hC_val_pos : 0 < C_val := lt_of_lt_of_le (Real.sqrt_pos.mpr hM_hi) (le_max_left _ _)
  let C_lip : ℝ≥0 := ⟨C_val, hC_val_pos.le⟩
  refine ⟨{
    G := G
    hG_smooth := hG_smooth
    hG_sym := hG_sym
    hG_pos := hG_pos
    data := data
    hU_open := hU_open
    hz_U := hz_U
    hnorm_chart := hnorm_chart
    hVp_sub_Ω := hVp_sub_Ω
    hrad_dist := hrad_dist
    hed_of_lt := fun p hp y hlt => by
      obtain ⟨h1, h2, h3⟩ := hdist_of_lt p hp y hlt
      exact ⟨h1, h2, h3⟩
    hdist_of_U := hdist_of_U
    hunique_radial := hunique_radial
    hlocal_nonbranching := hlocal_nonbranching
    hrev_vel := hrev_vel
    W := W
    hW_open := hW_open
    hz_W := hz_W
    hW_sub_U := hW_sub_U
    C_lip := C_lip
    hC_pos := hC_val_pos
    hlip_symm := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      obtain ⟨p, hp, rfl⟩ := hx; obtain ⟨q, hq, rfl⟩ := hy
      calc dist (e.symm (e p)) (e.symm (e q))
          ≤ √M_hi * ‖e p - e q‖ := hsymm_lip (e p) hp.2 (e q) hq.2
        _ ≤ (C_lip : ℝ) * dist (e p) (e q) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    hlip_chart := LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rw [dist_eq_norm]
      calc ‖e p - e q‖ = ‖e q - e p‖ := norm_sub_rev _ _
        _ ≤ (K_exp / √m_lo) * dist p q := hchart_lip p hp q hq
        _ ≤ (C_lip : ℝ) * dist p q := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  }⟩

end H3Geometry

section H3Global

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Existence of an exact metric midpoint in a compact connected Riemannian manifold. -/
lemma exists_midpoint {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] (a b : M) :
    ∃ c : M, dist a c = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let E := EuclideanSpace ℝ (Fin m)
  have happrox : ∀ n : ℕ, ∃ c : M,
      dist a c = dist a b / 2 ∧ dist c b ≤ dist a b / 2 + 1 / (n + 1 : ℝ) := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt_e : riemannianEDist 𝓘(ℝ, E) a b < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := a) (y := b)])).mpr (by linarith)
    obtain ⟨L_e, hLe_gt, hLe_lt⟩ := exists_between hlt_e
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    have hlen_lt : pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) :=
      hlen.trans hLe_lt
    have hcont : ContinuousOn (fun t : ℝ => dist a (γ t)) (Icc 0 1) :=
      (continuous_const.dist hγ.continuous).continuousOn
    have hmem : dist a b / 2 ∈ Icc (dist a (γ 0)) (dist a (γ 1)) := by
      rw [hγ0, hγ1, dist_self]; exact ⟨by positivity, by linarith [dist_nonneg (x := a) (y := b)]⟩
    obtain ⟨t₀, ht₀, hdt₀⟩ := intermediate_value_Icc zero_le_one hcont hmem
    have h0t : ENNReal.ofReal (dist a (γ t₀)) ≤ pathELength 𝓘(ℝ, E) γ 0 t₀ := by
      rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht₀.1
    have ht1 : ENNReal.ofReal (dist (γ t₀) b) ≤ pathELength 𝓘(ℝ, E) γ t₀ 1 := by
      rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact riemannianEDist_le_pathELength hγ.contMDiffOn rfl hγ1 ht₀.2
    have hsum : ENNReal.ofReal (dist a (γ t₀)) + ENNReal.ofReal (dist (γ t₀) b) <
        ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) :=
      calc ENNReal.ofReal (dist a (γ t₀)) + ENNReal.ofReal (dist (γ t₀) b)
          ≤ pathELength 𝓘(ℝ, E) γ 0 t₀ + pathELength 𝓘(ℝ, E) γ t₀ 1 := add_le_add h0t ht1
        _ = pathELength 𝓘(ℝ, E) γ 0 1 := pathELength_add ht₀.1 ht₀.2
        _ < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) := hlen_lt
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum
    have hreal : dist a (γ t₀) + dist (γ t₀) b < dist a b + 1 / (n + 1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := a) (y := b)])).mp hsum
    exact ⟨γ t₀, hdt₀, by linarith⟩
  choose seq h1 h2 using happrox
  obtain ⟨c, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (seq n))
  have hc1 : dist a c = dist a b / 2 :=
    tendsto_nhds_unique (tendsto_const_nhds.dist hφ_tend)
      (by exact tendsto_const_nhds.congr fun n => (h1 (φ n)).symm)
  have hc2 : dist c b ≤ dist a b / 2 := by
    have hinv : Tendsto (fun k : ℕ => dist a b / 2 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (dist a b / 2)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto (hφ_tend.dist tendsto_const_nhds) hinv
      (Eventually.of_forall fun k => h2 (φ k))
  exact ⟨c, hc1, le_antisymm hc2 (by linarith [dist_triangle a c b])⟩

/-- Existence of a unit-speed minimizing curve between any two points of a compact connected Riemannian manifold. -/
lemma exists_min_curve {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] (a b : M) :
    ∃ γ : ℝ → M, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t| := by
  by_cases hab : a = b
  · subst hab
    refine ⟨fun _ => a, rfl, rfl, fun s hs t ht => ?_⟩
    rw [dist_self] at hs ht ⊢
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  let mid : M → M → M := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose
  have hmid_l : ∀ x y, dist x (mid x y) = dist x y / 2 := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose_spec.1
  have hmid_r : ∀ x y, dist (mid x y) y = dist x y / 2 := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose_spec.2
  let f : ℕ → ℕ → M := Nat.rec (fun k => if k = 0 then a else b)
    (fun _ prev k => if k % 2 = 0 then prev (k / 2) else mid (prev (k / 2)) (prev (k / 2 + 1)))
  have hf_even : ∀ n k, f (n + 1) (2 * k) = f n k := fun n k => by
    change (if (2 * k) % 2 = 0 then f n ((2 * k) / 2) else _) = f n k
    simp
  have hf_odd : ∀ n k, f (n + 1) (2 * k + 1) = mid (f n k) (f n (k + 1)) := fun n k => by
    change (if (2 * k + 1) % 2 = 0 then _ else mid (f n ((2 * k + 1) / 2)) (f n ((2 * k + 1) / 2 + 1))) = _
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]
  have hf_zero : ∀ n, f n 0 = a := by
    intro n; induction n with
    | zero => simp [f]
    | succ n ih => simpa using (hf_even n 0).trans ih
  have hf_end : ∀ n, f n (2 ^ n) = b := by
    intro n; induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ, mul_comm, hf_even, ih]
  have hf_step : ∀ n k, k < 2 ^ n → dist (f n k) (f n (k + 1)) = dist a b / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      intro k hk; have : k = 0 := by omega
      subst this; simp [f]
    | succ n ih =>
      intro k hk
      by_cases he : k % 2 = 0
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero he
        have hq : q < 2 ^ n := by rw [pow_succ] at hk; omega
        rw [hf_even, hf_odd, hmid_l, ih q hq, pow_succ]; ring
      · have hq_eq : k = 2 * (k / 2) + 1 := by omega
        have hq : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
        rw [hq_eq, hf_odd, show 2 * (k / 2) + 1 + 1 = 2 * (k / 2 + 1) by omega,
          hf_even, hmid_r, ih (k / 2) hq, pow_succ]; ring
  have hf_dist_le : ∀ n j k, j ≤ 2 ^ n → k ≤ 2 ^ n →
      dist (f n j) (f n k) ≤ dist a b * |((j : ℝ) - k)| / (2 : ℝ) ^ n := by
    intro n j k hj hk
    have hle_ord : ∀ p q, p ≤ q → q ≤ 2 ^ n →
        dist (f n p) (f n q) ≤ dist a b * ((q : ℝ) - p) / (2 : ℝ) ^ n := by
      intro p q hpq hq
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 := ih (by omega) (by omega)
        have h2 := hf_step n (p + r) (by omega)
        calc dist (f n p) (f n (p + (r + 1)))
            ≤ dist (f n p) (f n (p + r)) + dist (f n (p + r)) (f n (p + r + 1)) := by
              simpa [add_assoc] using dist_triangle _ _ _
          _ ≤ dist a b * (((p + r : ℕ) : ℝ) - p) / (2 : ℝ) ^ n + dist a b / (2 : ℝ) ^ n := add_le_add h1 h2.le
          _ = dist a b * (((p + (r + 1) : ℕ) : ℝ) - p) / (2 : ℝ) ^ n := by push_cast; ring
    rcases le_total j k with h | h
    · simpa [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h : (j : ℝ) ≤ k))] using hle_ord j k h hk
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (k : ℝ) ≤ j))]
      exact hle_ord k j h hj
  let idx (n : ℕ) (t : ℝ) : ℕ := min (2 ^ n) ⌊(2 : ℝ) ^ n * t⌋₊
  have hidx_le : ∀ n t, idx n t ≤ 2 ^ n := fun n t => min_le_left _ _
  have hidx_step : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      dist (f n (idx n t)) (f (n + 1) (idx (n + 1) t)) ≤ dist a b / (2 : ℝ) ^ (n + 1) := by
    intro n t ht
    have hfl_le : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := by
      exact Nat.floor_le_of_le (by
        have h1 : (2 : ℝ) ^ n * t ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        simpa using h1)
    have hfl_le' : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ ≤ 2 ^ (n + 1) := by
      exact Nat.floor_le_of_le (by
        have h1 : (2 : ℝ) ^ (n + 1) * t ≤ (2 : ℝ) ^ (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        simpa using h1)
    change dist (f n (min (2 ^ n) ⌊(2 : ℝ) ^ n * t⌋₊)) (f (n + 1) (min (2 ^ (n + 1)) ⌊(2 : ℝ) ^ (n + 1) * t⌋₊)) ≤ _
    rw [min_eq_right hfl_le, min_eq_right hfl_le']
    set j := ⌊(2 : ℝ) ^ n * t⌋₊
    set k := ⌊(2 : ℝ) ^ (n + 1) * t⌋₊
    have hmul : (2 : ℝ) ^ (n + 1) * t = 2 * ((2 : ℝ) ^ n * t) := by rw [pow_succ]; ring
    have hj_lo : (j : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.floor_le (mul_nonneg (by positivity) ht.1)
    have hj_hi : (2 : ℝ) ^ n * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lo : (k : ℝ) ≤ 2 * ((2 : ℝ) ^ n * t) := by rw [← hmul]; exact Nat.floor_le (mul_nonneg (by positivity) ht.1)
    have hk_hi : 2 * ((2 : ℝ) ^ n * t) < (k : ℝ) + 1 := by rw [← hmul]; exact Nat.lt_floor_add_one _
    have h2j_le : 2 * j ≤ k := by
      by_contra hlt; push Not at hlt
      have : (k : ℝ) + 1 ≤ 2 * (j : ℝ) := by exact_mod_cast hlt
      linarith
    have hk_le : k ≤ 2 * j + 1 := by
      by_contra hlt; push Not at hlt
      have : 2 * (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    have hdiff : k = 2 * j ∨ k = 2 * j + 1 := by omega
    rcases hdiff with hk_eq | hk_eq
    · rw [hk_eq, hf_even, dist_self]; positivity
    · rw [hk_eq]
      have hj_lt : j < 2 ^ n := by
        by_contra hge; push Not at hge
        have hj_eq : j = 2 ^ n := le_antisymm hfl_le hge
        have : 2 * j + 1 ≤ 2 ^ (n + 1) := hk_eq ▸ hfl_le'
        rw [hj_eq, pow_succ] at this; omega
      rw [hf_odd, hmid_l, hf_step n j hj_lt, pow_succ]; ring_nf; exact le_rfl
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (fun n => f n (idx n t)) := fun t ht =>
    cauchySeq_of_dist_le_of_summable (fun n => dist a b / (2 : ℝ) ^ (n + 1))
      (fun n => hidx_step n t ht)
      (by
        have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        exact (hgeom.mul_left (dist a b / 2)).congr fun n => by
          rw [pow_succ, one_div, inv_pow]; ring)
  let gT : ℝ → M := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose else a
  have htend : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n (idx n t)) atTop (𝓝 (gT t)) := fun t ht => by
    simp only [gT, ht, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  have hgT0 : gT 0 = a := by
    have h1 : ∀ n, f n (idx n 0) = a := fun n => by simp [idx, hf_zero]
    exact tendsto_nhds_unique (htend 0 (left_mem_Icc.mpr zero_le_one))
      (by simp [h1])
  have hgT1 : gT 1 = b := by
    have h1 : ∀ n, f n (idx n 1) = b := fun n => by
      have : idx n 1 = 2 ^ n := by
        have hfl : ⌊(2 : ℝ) ^ n * 1⌋₊ = 2 ^ n := by rw [mul_one, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        exact (min_eq_right (le_of_eq hfl)) |>.trans hfl
      rw [this, hf_end]
    exact tendsto_nhds_unique (htend 1 (right_mem_Icc.mpr zero_le_one))
      (by simp [h1])
  have hgT_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT s) (gT t) ≤ dist a b * |s - t| := by
    intro s hs t ht
    have hbd : ∀ n : ℕ, dist (f n (idx n s)) (f n (idx n t)) ≤
        dist a b * |s - t| + dist a b / (2 : ℝ) ^ n := by
      intro n
      have hs_fl : ⌊(2 : ℝ) ^ n * s⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n); simpa using this)
      have ht_fl : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n); simpa using this)
      have hidx_s : idx n s = ⌊(2 : ℝ) ^ n * s⌋₊ := min_eq_right hs_fl
      have hidx_t : idx n t = ⌊(2 : ℝ) ^ n * t⌋₊ := min_eq_right ht_fl
      have h1 := hf_dist_le n (idx n s) (idx n t) (hidx_le n s) (hidx_le n t)
      have hdiff : |(idx n s : ℝ) - (idx n t : ℝ)| ≤ (2 : ℝ) ^ n * |s - t| + 1 := by
        rw [hidx_s, hidx_t]
        have hs1 : (⌊(2 : ℝ) ^ n * s⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * s := Nat.floor_le (mul_nonneg (by positivity) hs.1)
        have hs2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * s)
        have ht1 : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.floor_le (mul_nonneg (by positivity) ht.1)
        have ht2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
        rw [abs_le]
        constructor <;> cases le_total s t with
        | inl h =>
          rw [abs_of_nonpos (sub_nonpos.mpr h)]
          have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          linarith
        | inr h =>
          rw [abs_of_nonneg (sub_nonneg.mpr h)]
          have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          linarith
      calc dist (f n (idx n s)) (f n (idx n t))
          ≤ dist a b * |(idx n s : ℝ) - (idx n t : ℝ)| / (2 : ℝ) ^ n := h1
        _ ≤ dist a b * ((2 : ℝ) ^ n * |s - t| + 1) / (2 : ℝ) ^ n := by gcongr
        _ = dist a b * |s - t| + dist a b / (2 : ℝ) ^ n := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2ne]
    have hlim : Tendsto (fun n : ℕ => dist a b * |s - t| + dist a b / (2 : ℝ) ^ n) atTop
        (𝓝 (dist a b * |s - t|)) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h0' : Tendsto (fun n : ℕ => dist a b / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow, div_eq_mul_inv] using h0.const_mul (dist a b)
      simpa using tendsto_const_nhds.add h0'
    exact le_of_tendsto_of_tendsto ((htend s hs).dist (htend t ht)) hlim (Eventually.of_forall hbd)
  have hgT_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT s) (gT t) = dist a b * |s - t| := by
    intro s hs t ht
    have hord : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, p ≤ q → dist (gT p) (gT q) = dist a b * (q - p) := by
      intro p hp q hq hpq
      have h1 := hgT_le 0 (left_mem_Icc.mpr zero_le_one) p hp
      have h2 := hgT_le p hp q hq
      have h3 := hgT_le q hq 1 (right_mem_Icc.mpr zero_le_one)
      rw [hgT0, zero_sub, abs_neg, abs_of_nonneg hp.1] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub] at h2
      rw [hgT1, abs_of_nonpos (sub_nonpos.mpr hq.2), neg_sub] at h3
      have htri : dist a b ≤ dist a (gT p) + dist (gT p) (gT q) + dist (gT q) b :=
        by linarith [dist_triangle a (gT q) b, dist_triangle a (gT p) (gT q)]
      linarith
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hord s hs t ht h
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord t ht s hs h
  refine ⟨fun t => gT (t / dist a b), by simp [hgT0], by simp [div_self hd_pos.ne', hgT1], ?_⟩
  intro s hs t ht
  have hs' : s / dist a b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
  have ht' : t / dist a b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).mpr ht.2⟩
  rw [hgT_eq _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hd_pos, mul_div_cancel₀ _ hd_pos.ne']

/-- Cantor diagonalization: every sequence of `L`-Lipschitz maps `[0, 1] → M` into a compact metric space
has a subsequence converging pointwise on `[0, 1]` to an `L`-Lipschitz map. -/
lemma exists_subseq_lipschitz {M : Type} [MetricSpace M] [CompactSpace M]
    {L : ℝ} (hL : 0 ≤ L) (γ : ℕ → ℝ → M)
    (hlip : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n s) (γ n t) ≤ L * |s - t|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ_lim : ℝ → M,
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γ_lim t))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ_lim s) (γ_lim t) ≤ L * |s - t|) := by
  let q : ℕ → ℝ := fun n => projIcc (0 : ℝ) 1 zero_le_one ((Encodable.decode (α := ℚ) n).getD 0 : ℝ)
  have hq_mem : ∀ n, q n ∈ Icc (0 : ℝ) 1 := fun n => (projIcc (0 : ℝ) 1 zero_le_one _).2
  have hq_dense : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ n, |t - q n| < ε := by
    intro t ht ε hε
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show max (0 : ℝ) (t - ε / 2) < min 1 (t + ε / 2) by
      refine max_lt (lt_min zero_lt_one (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)))
    have hr_mem : (r : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans hr_gt.le, hr_lt.le.trans (min_le_left _ _)⟩
    refine ⟨Encodable.encode r, ?_⟩
    have hqr : q (Encodable.encode r) = (r : ℝ) := by
      simp [q, Encodable.encodek, projIcc_of_mem zero_le_one hr_mem]
    rw [hqr, abs_lt]
    have hlo : t - ε / 2 < (r : ℝ) := (le_max_right 0 (t - ε / 2)).trans_lt hr_gt
    have hhi : (r : ℝ) < t + ε / 2 := hr_lt.trans_le (min_le_right 1 (t + ε / 2))
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ j : ℕ,
      ∃ (ψ' : ℕ → ℕ), StrictMono ψ' ∧ (∃ c : M, Tendsto (fun k => γ (ψ (ψ' k)) (q j)) atTop (𝓝 c)) := by
    intro ψ _ j
    obtain ⟨c, -, ψ', hψ', ht⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (γ (ψ k) (q j)))
    exact ⟨ψ', hψ', c, ht⟩
  classical
  let nextSub (j : ℕ) (ψ : ℕ → ℕ) : ℕ → ℕ :=
    if h : StrictMono ψ then ψ ∘ (hstep ψ h j).choose else id
  let seqSub : ℕ → (ℕ → ℕ) := Nat.rec id nextSub
  have hseq_mono : ∀ j, StrictMono (seqSub j) := by
    intro j; induction j with
    | zero => exact strictMono_id
    | succ j ih =>
      simp only [seqSub, nextSub, ih, ↓reduceDIte]
      exact ih.comp (hstep (seqSub j) ih j).choose_spec.1
  have hseq_conv : ∀ j, ∃ c : M, Tendsto (fun k => γ (seqSub (j + 1) k) (q j)) atTop (𝓝 c) := by
    intro j
    have ih := hseq_mono j
    simp only [seqSub, nextSub, ih, ↓reduceDIte]
    exact (hstep (seqSub j) ih j).choose_spec.2
  have hseq_factor : ∀ i j, i ≤ j → ∃ σ : ℕ → ℕ, StrictMono σ ∧ seqSub j = seqSub i ∘ σ := by
    intro i j hij
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction r with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ r ih =>
      obtain ⟨σ, hσ, hEq⟩ := ih
      have hm := hseq_mono (i + r)
      refine ⟨σ ∘ (hstep (seqSub (i + r)) hm (i + r)).choose,
        hσ.comp (hstep (seqSub (i + r)) hm (i + r)).choose_spec.1, ?_⟩
      change nextSub (i + r) (seqSub (i + r)) = seqSub i ∘ (σ ∘ (hstep (seqSub (i + r)) hm (i + r)).choose)
      ext k
      have hm' : StrictMono (seqSub i ∘ σ) := hEq ▸ hm
      simp only [nextSub, hm, ↓reduceDIte, Function.comp_apply]
      have hheq := congrFun hEq ((hstep (seqSub (i + r)) hm (i + r)).choose k)
      exact hheq
  let φ : ℕ → ℕ := fun k => seqSub k k
  have hseq_step_le : ∀ j k, seqSub j k ≤ seqSub (j + 1) k := by
    intro j k
    have hm := hseq_mono j
    simp only [seqSub, nextSub, hm, ↓reduceDIte, Function.comp_apply]
    exact hm.monotone ((hstep (seqSub j) hm j).choose_spec.1.id_le k)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (hseq_mono k (Nat.lt_succ_self k)) (hseq_step_le k (k + 1))
  have hφ_conv_q : ∀ j, ∃ c : M, Tendsto (fun k => γ (φ k) (q j)) atTop (𝓝 c) := by
    intro j
    obtain ⟨c, hc⟩ := hseq_conv j
    refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc ε hε
    refine ⟨max (j + 1) N, fun k hk => ?_⟩
    have hj_le_k : j + 1 ≤ k := (le_max_left _ _).trans hk
    obtain ⟨σ, hσ, hEq⟩ := hseq_factor (j + 1) k hj_le_k
    have hidx : N ≤ σ k := (le_max_right _ _).trans (hk.trans (hσ.id_le k))
    have h := hN (σ k) hidx
    change dist (γ (seqSub k k) (q j)) c < ε
    rw [hEq]; exact h
  have hφ_cauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (fun k => γ (φ k) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * (L + 1)) := by positivity
    obtain ⟨j, hj⟩ := hq_dense t ht (ε / (3 * (L + 1))) hδ
    obtain ⟨c, hc⟩ := hφ_conv_q j
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 := hlip (φ k) t ht (q j) (hq_mem j)
    have h2 := hN k hk l hl
    have h3 := hlip (φ l) (q j) (hq_mem j) t ht
    rw [abs_sub_comm (q j) t] at h3
    have hL_bd : L * |t - q j| < ε / 3 := by
      have hL1 : L < L + 1 := by linarith
      calc L * |t - q j| ≤ (L + 1) * |t - q j| := mul_le_mul_of_nonneg_right hL1.le (abs_nonneg _)
        _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_left hj (by linarith)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by linarith]
    have htri1 := dist_triangle (γ (φ k) t) (γ (φ k) (q j)) (γ (φ l) t)
    have htri2 := dist_triangle (γ (φ k) (q j)) (γ (φ l) (q j)) (γ (φ l) t)
    linarith
  let γ_lim : ℝ → M := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hφ_cauchy t ht)).choose else γ 0 0
  have htend : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γ_lim t)) := fun t ht => by
    simp only [γ_lim, ht, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hφ_cauchy t ht)).choose_spec
  refine ⟨φ, hφ_mono, γ_lim, htend, fun s hs t ht => ?_⟩
  exact le_of_tendsto_of_tendsto ((htend s hs).dist (htend t ht)) tendsto_const_nhds
    (Eventually.of_forall fun k => hlip (φ k) s hs t ht)

/-- Global nonbranching for two unit-speed minimizing curves agreeing on a final subinterval. -/
lemma global_nonbranching {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    {d δ : ℝ} (_hd : 0 < d) (hδ : 0 < δ) (hδd : δ ≤ d)
    {γ η : ℝ → M}
    (hγ : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (γ s) (γ t) = |s - t|)
    (hη : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (η s) (η t) = |s - t|)
    (hagree : ∀ r ∈ Icc (d - δ) d, γ r = η r) :
    ∀ r ∈ Icc 0 d, γ r = η r := by
  let S : Set ℝ := {t ∈ Icc 0 d | ∀ r ∈ Icc t d, γ r = η r}
  have hS_ne : S.Nonempty := ⟨d - δ, ⟨by linarith, by linarith⟩, hagree⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hγ_cont : ContinuousOn γ (Icc 0 d) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
      simp [hγ s hs t ht, Real.dist_eq]).continuousOn
  have hη_cont : ContinuousOn η (Icc 0 d) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
      simp [hη s hs t ht, Real.dist_eq]).continuousOn
  set t₀ := sInf S with ht₀_def
  have ht₀_mem : t₀ ∈ Icc 0 d :=
    ⟨le_csInf hS_ne fun t ht => ht.1.1,
     (csInf_le hS_bdd (show d - δ ∈ S from ⟨⟨by linarith, by linarith⟩, hagree⟩)).trans (by linarith)⟩
  have ht₀_in_S : t₀ ∈ S := by
    refine ⟨ht₀_mem, fun r hr => ?_⟩
    rcases hr.1.eq_or_lt with rfl | hgt
    · have hcl : ∀ ε > 0, ∃ t ∈ S, t < t₀ + ε := fun ε hε =>
        exists_lt_of_csInf_lt hS_ne (show sInf S < t₀ + ε by rw [← ht₀_def]; linarith)
      have hsub : t₀ < d := lt_of_le_of_lt
        (csInf_le hS_bdd ⟨⟨by linarith, by linarith⟩, hagree⟩) (by linarith)
      have hseq : ∀ n : ℕ, ∃ r_n ∈ Icc t₀ d, r_n < t₀ + 1 / (n + 1 : ℝ) ∧ γ r_n = η r_n := by
        intro n
        obtain ⟨t, ht, hlt⟩ := hcl (1 / (n + 1 : ℝ)) (by positivity)
        have htr : t₀ ≤ t := csInf_le hS_bdd ht
        exact ⟨t, ⟨htr, ht.1.2⟩, hlt, ht.2 t ⟨le_rfl, ht.1.2⟩⟩
      choose rn hrn_mem hrn_lt hrn_eq using hseq
      have hrn_tend : Tendsto rn atTop (𝓝 t₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [add_zero] using (tendsto_const_nhds (x := t₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n => (hrn_mem n).1) (fun n => (hrn_lt n).le)
      have h1 : Tendsto (fun n => γ (rn n)) atTop (𝓝 (γ t₀)) :=
        (hγ_cont.continuousWithinAt ht₀_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
            (Eventually.of_forall fun n => ⟨ht₀_mem.1.trans (hrn_mem n).1, (hrn_mem n).2⟩))
      have h2 : Tendsto (fun n => η (rn n)) atTop (𝓝 (η t₀)) :=
        (hη_cont.continuousWithinAt ht₀_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
            (Eventually.of_forall fun n => ⟨ht₀_mem.1.trans (hrn_mem n).1, (hrn_mem n).2⟩))
      exact tendsto_nhds_unique h1 (by simpa only [hrn_eq] using h2)
    · obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hS_ne hgt
      exact ht.2 r ⟨hlt.le, hr.2⟩
  have ht₀_zero : t₀ = 0 := by
    by_contra hne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hne)
    have ht₀_lt_d : t₀ < d :=
      lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨by linarith, by linarith⟩, hagree⟩) (by linarith)
    obtain ⟨P⟩ := exists_chartPkg m M (γ t₀)
    obtain ⟨ρ, hρ, hball_U⟩ := Metric.isOpen_iff.mp P.hU_open (γ t₀) P.hz_U
    let r₀ : ℝ := min (min t₀ (d - t₀)) (ρ / 2)
    have hr₀ : 0 < r₀ := lt_min (lt_min ht₀_pos (sub_pos.mpr ht₀_lt_d)) (half_pos hρ)
    have hnew : t₀ - r₀ ∈ S := by
      refine ⟨⟨by linarith [min_le_left t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)],
        by linarith⟩, fun r hr => ?_⟩
      by_cases hge : t₀ ≤ r
      · exact ht₀_in_S.2 r ⟨hge, hr.2⟩
      push Not at hge
      set s := t₀ - r
      have hs_pos : 0 < s := by linarith
      have hs_le : s ≤ r₀ := by linarith [hr.1]
      have hsr : r ∈ Icc 0 d := ⟨by linarith [min_le_left t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)], hr.2⟩
      have hta : t₀ + r₀ ∈ Icc 0 d :=
        ⟨by linarith, by linarith [min_le_right t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)]⟩
      have ha_eq : γ (t₀ + r₀) = η (t₀ + r₀) := ht₀_in_S.2 (t₀ + r₀) ⟨by linarith, hta.2⟩
      have hb_eq : γ t₀ = η t₀ := ht₀_in_S.2 t₀ ⟨le_rfl, ht₀_mem.2⟩
      have haU : γ (t₀ + r₀) ∈ P.U := hball_U (by
        rw [Metric.mem_ball, dist_comm, hγ t₀ ht₀_mem (t₀ + r₀) hta,
          abs_of_neg (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hbU : γ t₀ ∈ P.U := P.hz_U
      have hcU : γ r ∈ P.U := hball_U (by
        rw [Metric.mem_ball, dist_comm, hγ t₀ ht₀_mem r hsr,
          abs_of_pos (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hdU : η r ∈ P.U := hball_U (by
        rw [Metric.mem_ball, hb_eq, dist_comm, hη t₀ ht₀_mem r hsr,
          abs_of_pos (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hab_ne : γ (t₀ + r₀) ≠ γ t₀ := fun he => hr₀.ne' (by
        have := hγ (t₀ + r₀) hta t₀ ht₀_mem; rw [he, dist_self, abs_of_pos (by linarith)] at this; linarith)
      exact P.hlocal_nonbranching (γ (t₀ + r₀)) haU (γ t₀) hbU (γ r) hcU (η r) hdU hab_ne
        (by rw [hγ t₀ ht₀_mem r hsr, hb_eq, hη t₀ ht₀_mem r hsr])
        (by rw [hγ (t₀ + r₀) hta t₀ ht₀_mem, hγ t₀ ht₀_mem r hsr, hγ (t₀ + r₀) hta r hsr,
              abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
        (by rw [ha_eq, hb_eq, hη (t₀ + r₀) hta t₀ ht₀_mem, hη t₀ ht₀_mem r hsr, hη (t₀ + r₀) hta r hsr,
              abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
    linarith [csInf_le hS_bdd hnew]
  rw [ht₀_zero] at ht₀_in_S
  exact ht₀_in_S.2

/-- Finiteness of the `m`-dimensional Hausdorff measure on a compact `m`-manifold. -/
lemma isFiniteMeasure_hausdorff_manifold {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  let E := EuclideanSpace ℝ (Fin m)
  let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
    (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
  refine ⟨lt_of_le_of_lt (measure_mono hS) ?_⟩
  refine lt_of_le_of_lt (measure_biUnion_finset_le S (fun z => (pkg z).W)) ?_
  refine ENNReal.sum_lt_top.mpr fun z _ => ?_
  let e := chartAt E z
  have hW_eq : (pkg z).W = e.symm '' (e '' (pkg z).W) := by
    ext y; constructor
    · intro hy
      have hyU := (pkg z).hW_sub_U hy
      exact ⟨e y, ⟨y, hy, rfl⟩, e.left_inv hyU.1⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyU := (pkg z).hW_sub_U hy
      rwa [e.left_inv hyU.1]
  rw [hW_eq]
  have hbd : Measure.hausdorffMeasure (m : ℝ) (e.symm '' (e '' (pkg z).W)) ≤
      ((pkg z).C_lip : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) (e '' (pkg z).W) :=
    (pkg z).hlip_symm.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  refine lt_of_le_of_lt hbd (ENNReal.mul_lt_top ?_ ?_)
  · rw [ENNReal.rpow_natCast]; exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  · have hsub : e '' (pkg z).W ⊆ Metric.closedBall (e z) (2 * (pkg z).data.r) := by
      rintro _ ⟨y, hy, rfl⟩
      have hU := (pkg z).hW_sub_U hy
      have hUb : e y ∈ Metric.ball (e z) (pkg z).data.r := hU.2
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [(pkg z).data.hr]) hUb)
    have hfin : Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) (Metric.closedBall (e z) (2 * (pkg z).data.r)) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    rw [finrank_euclideanSpace_fin] at hfin
    exact lt_of_le_of_lt (measure_mono hsub) hfin

/-- The `m`-Hausdorff measure of the image of a compact subset of `Space k` (`k < m`)
under a locally Lipschitz map into `M` is zero. -/
lemma hausdorffMeasure_image_eq_zero_of_lt {k m : ℕ} (hkm : k < m)
    {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {D : Set (EuclideanSpace ℝ (Fin k))} (_hD : IsOpen D)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K) (hKD : K ⊆ D)
    {f : EuclideanSpace ℝ (Fin k) → M}
    (hf : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C f U) :
    Measure.hausdorffMeasure (m : ℝ) (f '' K) = 0 := by
  let Ek := EuclideanSpace ℝ (Fin k)
  have hK_zero : Measure.hausdorffMeasure (m : ℝ) K = 0 := by
    have hfin : Measure.hausdorffMeasure (Module.finrank ℝ Ek : ℝ) K < ⊤ := hK.measure_lt_top
    rw [finrank_euclideanSpace_fin] at hfin
    exact (Measure.hausdorffMeasure_zero_or_top (by exact_mod_cast hkm : (k : ℝ) < m) K).resolve_right hfin.ne
  have hcov : ∀ x : K, ∃ U : Set Ek, IsOpen U ∧ (x : Ek) ∈ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C f U := by
    intro ⟨x, hx⟩
    obtain ⟨V, hV_nhds, C, hC⟩ := hf x (hKD hx)
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV_nhds
    exact ⟨U, hU_open, hxU, C, hC.mono hUV⟩
  choose U hU_open hxU C hC using hcov
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU_open (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have himg_sub : f '' K ⊆ ⋃ x ∈ S, f '' (K ∩ U x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp (hS hy)
    exact mem_iUnion₂.mpr ⟨x, hxS, y, ⟨hy, hyU⟩, rfl⟩
  refine le_antisymm ?_ bot_le
  calc Measure.hausdorffMeasure (m : ℝ) (f '' K)
      ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ x ∈ S, f '' (K ∩ U x)) := measure_mono himg_sub
    _ ≤ ∑ x ∈ S, Measure.hausdorffMeasure (m : ℝ) (f '' (K ∩ U x)) := measure_biUnion_finset_le S _
    _ = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (by
        calc Measure.hausdorffMeasure (m : ℝ) (f '' (K ∩ U x))
            ≤ (C x : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) (K ∩ U x) :=
              ((hC x).mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg m)
          _ ≤ (C x : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) K :=
              mul_le_mul_right (measure_mono inter_subset_left) _
          _ = 0 := by rw [hK_zero, mul_zero]) bot_le

end H3Global

section H3Main

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- A `C¹` map between normed spaces is locally Lipschitz. -/
lemma contDiffAt_locally_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ 1 f x) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C f U := by
  have hcont : ContinuousAt (fderiv ℝ f) x := hf.continuousAt_fderiv one_ne_zero
  obtain ⟨r₁, hr₁, hbd⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨r₂, hr₂, hd⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let Kval : ℝ := ‖fderiv ℝ f x‖ + 1
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ⟨Kval, by positivity⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hnorm_bd : ∀ y ∈ Metric.ball x r, ‖fderiv ℝ f y‖ ≤ Kval := by
    intro y hy
    have h1 : ‖fderiv ℝ f y - fderiv ℝ f x‖ < 1 := by
      rw [← dist_eq_norm]
      exact hbd (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    have h2 := norm_sub_norm_le (fderiv ℝ f y) (fderiv ℝ f x)
    linarith
  have hdiff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ f y := fun y hy =>
    (show ContDiffAt ℝ 1 f y from hd (Metric.ball_subset_ball (min_le_right _ _) hy)).differentiableAt one_ne_zero
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_bd hb ha

/-- Unit-direction predicate for a minimizing geodesic starting at `p₀` with step scale `δ₀`. -/
def MinDir {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (p₀ : M) (P₀ : ChartPkg m M p₀) (δ₀ : ℝ) (x : M) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ≠ p₀ ∧ gNorm P₀.G ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀) u = 1 ∧
    ∃ γ : ℝ → M, γ 0 = p₀ ∧ γ (dist p₀ x) = x ∧
      (∀ s ∈ Icc 0 (dist p₀ x), ∀ t ∈ Icc 0 (dist p₀ x), dist (γ s) (γ t) = |s - t|) ∧
      ∀ t ∈ Icc 0 (min δ₀ (dist p₀ x)),
        γ t = (chartAt (EuclideanSpace ℝ (Fin m)) p₀).symm
          (P₀.data.geod ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀, δ₀ • u) (projUI (t / δ₀)))

/-- Coordinate insertion map `Space (d) → Space (d + 1)` putting `sgn` at coordinate `i`. -/
def insertCoordCM (d : ℕ) (i : Fin (d + 1)) (sgn : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (i.insertNth sgn (fun j => y j))

lemma contDiff_insertCoordCM (d : ℕ) (i : Fin (d + 1)) (sgn : ℝ) :
    ContDiff ℝ 1 (insertCoordCM d i sgn) := by
  have hpi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) =>
      (i.insertNth sgn (fun j => y j) : Fin (d + 1) → ℝ)) := by
    rw [contDiff_pi]
    intro k
    refine i.succAboveCases ?_ ?_ k
    · simpa [Fin.insertNth_apply_same] using contDiff_const (c := sgn)
    · intro j
      have : (fun y : EuclideanSpace ℝ (Fin d) => (Fin.insertNth (α := fun _ => ℝ) i sgn (fun j' => y j') : Fin (d + 1) → ℝ) (i.succAbove j)) = (fun y => y j) := by funext y; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i sgn _ j
      rw [this]; exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp hpi

/-- Cover the `G`-unit sphere inside a hyperplane `{v | ⟪G v, a⟫ = 0}` by `2(m-1)` smooth face maps
from the compact cube `[-1, 1]^{m-2}`. -/
lemma hyperplane_unit_sphere_covered {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪G v, v⟫)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    let E := EuclideanSpace ℝ (Fin m)
    let d := m - 2
    let K_cube : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| ≤ 1}
    IsCompact K_cube ∧
    ∃ face : Fin (d + 1) → Bool → EuclideanSpace ℝ (Fin d) → E,
      (∀ i b, ContDiff ℝ 1 (face i b)) ∧
      (∀ u : E, 0 < ⟪G u, u⟫ → √⟪G u, u⟫ = 1 → ⟪G a, u⟫ = 0 →
        ∃ i b, ∃ y ∈ K_cube, face i b y = u) := by
  intro E d K_cube
  have hK_compact : IsCompact K_cube := by
    have hclosed : IsClosed K_cube := by
      have : K_cube = ⋂ j : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y j| ≤ 1} := by
        ext y; simp [K_cube]
      rw [this]
      exact isClosed_iInter fun j => isClosed_le ((EuclideanSpace.proj j).continuous.abs) continuous_const
    have hsub : K_cube ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin d, ‖y j‖ ^ 2
          ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hy j; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y j)]
        _ = (d : ℝ) := by simp
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hGa_ne : G a ≠ 0 := by
    intro h0; exact (hpos a ha).ne' (by rw [h0, inner_zero_left])
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (G a)).toLinearMap
  have hφ_surj : Function.Surjective φ := fun r =>
    ⟨(r / ⟪G a, G a⟫) • G a, by
      change ⟪G a, (r / ⟪G a, G a⟫) • G a⟫ = r
      rw [inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.mpr hGa_ne).ne']⟩
  let H : Submodule ℝ E := LinearMap.ker φ
  have hfin_H : Module.finrank ℝ H = d + 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
    have hE : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
    have hd2 : d + 2 = m := by dsimp [d]; omega
    change Module.finrank ℝ (LinearMap.ker φ) = d + 1
    omega
  have hfin_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Module.finrank ℝ H := by
    rw [finrank_euclideanSpace_fin, hfin_H]
  let L_lin : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] H := LinearEquiv.ofFinrankEq _ _ hfin_eq
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E :=
    (H.subtype.comp L_lin.toLinearMap).toContinuousLinearMap
  have hL_inj : Function.Injective L := Subtype.val_injective.comp L_lin.injective
  let face (i : Fin (d + 1)) (b : Bool) (y : EuclideanSpace ℝ (Fin d)) : E :=
    let w := L (insertCoordCM d i (if b then 1 else -1) y)
    (√⟪G w, w⟫)⁻¹ • w
  refine ⟨hK_compact, face, ?_, ?_⟩
  · intro i b
    rw [contDiff_iff_contDiffAt]
    have hw_cd : ContDiff ℝ 1 (fun y => L (insertCoordCM d i (if b then 1 else -1) y)) :=
      (L.contDiff.of_le (by norm_cast)).comp (contDiff_insertCoordCM d i _)
    have hw_ne : ∀ y, L (insertCoordCM d i (if b then 1 else -1) y) ≠ 0 := by
      intro y h0
      have hins : insertCoordCM d i (if b then 1 else -1) y = 0 := hL_inj (by simpa using h0)
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hins
      simp [insertCoordCM, Fin.insertNth_apply_same] at hcoord
      cases b <;> norm_num at hcoord
    intro y
    have hpos_y : 0 < ⟪G (L (insertCoordCM d i (if b then 1 else -1) y)),
        L (insertCoordCM d i (if b then 1 else -1) y)⟫ := hpos _ (hw_ne y)
    have hinner_cd : ContDiffAt ℝ 1 (fun y' =>
        ⟪G (L (insertCoordCM d i (if b then 1 else -1) y')),
         L (insertCoordCM d i (if b then 1 else -1) y')⟫) y :=
      (((G.contDiff.of_le le_top).comp hw_cd).contDiffAt).inner ℝ hw_cd.contDiffAt
    have hsqrt_cd : ContDiffAt ℝ 1 (fun y' =>
        √⟪G (L (insertCoordCM d i (if b then 1 else -1) y')),
          L (insertCoordCM d i (if b then 1 else -1) y')⟫) y :=
      (Real.contDiffAt_sqrt hpos_y.ne').comp y hinner_cd
    exact (hsqrt_cd.inv (Real.sqrt_pos.mpr hpos_y).ne').smul hw_cd.contDiffAt
  · intro u _ hgn_u horth
    have huH : u ∈ H := horth
    let w : EuclideanSpace ℝ (Fin (d + 1)) := L_lin.symm ⟨u, huH⟩
    have hLw : L w = u := by change (L_lin (L_lin.symm ⟨u, huH⟩)).val = u; simp
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hLw
      rw [← hLw, map_zero, inner_zero_left, Real.sqrt_zero] at hgn_u
      norm_num at hgn_u
    obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun k => |w k|) ⟨0, Finset.mem_univ 0⟩
    have hwi_pos : 0 < |w i| := by
      by_contra hle; push Not at hle
      apply hw_ne; ext k
      have hk := hi_max k (Finset.mem_univ k)
      exact abs_eq_zero.mp (le_antisymm (hk.trans hle) (abs_nonneg _))
    let b : Bool := decide (0 ≤ w i)
    let y : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => |w i|⁻¹ * w (i.succAbove j))
    refine ⟨i, b, y, ?_, ?_⟩
    · intro j
      change |(|w i|⁻¹ * w (i.succAbove j))| ≤ 1
      rw [abs_mul, abs_inv, abs_abs]
      exact (inv_mul_le_iff₀ hwi_pos).mpr (by simpa using hi_max (i.succAbove j) (Finset.mem_univ _))
    · have hins_eq : insertCoordCM d i (if b then 1 else -1) y = |w i|⁻¹ • w := by
        ext k
        refine i.succAboveCases ?_ ?_ k
        · change (Fin.insertNth (α := fun _ => ℝ) i (if b then 1 else -1) (fun j => |w i|⁻¹ * w (i.succAbove j))) i = |w i|⁻¹ * w i
          rw [Fin.insertNth_apply_same]
          by_cases h0 : 0 ≤ w i
          · simp [b, h0, abs_of_nonneg h0, inv_mul_cancel₀ (by linarith [abs_of_nonneg h0] : w i ≠ 0)]
          · push Not at h0
            simp [b, not_le_of_gt h0, abs_of_neg h0, inv_mul_cancel₀ h0.ne]
        · intro j
          change (Fin.insertNth (α := fun _ => ℝ) i (if b then 1 else -1) (fun j' => |w i|⁻¹ * w (i.succAbove j'))) (i.succAbove j) =
            |w i|⁻¹ * w (i.succAbove j)
          rw [Fin.insertNth_apply_succAbove]
      change (√⟪G (L (insertCoordCM d i (if b then 1 else -1) y)),
        L (insertCoordCM d i (if b then 1 else -1) y)⟫)⁻¹ •
        L (insertCoordCM d i (if b then 1 else -1) y) = u
      rw [hins_eq, map_smul, hLw, map_smul, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hsq : |w i|⁻¹ * (|w i|⁻¹ * ⟪G u, u⟫) = (|w i|⁻¹) ^ 2 * ⟪G u, u⟫ := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hgn_u, mul_one,
        inv_inv, smul_smul, mul_inv_cancel₀ hwi_pos.ne', one_smul]

def flowFnAux {N : ℕ} {E : Type*} (step : Fin N → E × E → E × E)
    (trans : Fin N → Fin N → E × E → E × E) : Fin N → List (Fin N) → E × E → Fin N × E × E
  | i, [], pv => (i, pv)
  | i, j :: rest, pv => flowFnAux step trans j rest (trans i j (step i pv))

def flowDomAux {N : ℕ} {E : Type*} (step : Fin N → E × E → E × E)
    (trans : Fin N → Fin N → E × E → E × E)
    (okStep : Fin N → E × E → Prop)
    (okTrans : Fin N → Fin N → E × E → Prop) : Fin N → List (Fin N) → E × E → Prop
  | _, [], _ => True
  | i, j :: rest, pv =>
    okStep i pv ∧ okTrans i j (step i pv) ∧
      flowDomAux step trans okStep okTrans j rest (trans i j (step i pv))

set_option maxHeartbeats 800000 in
/-- For a finite cover of compact `M` by chart packages `P i`, every codimension-1 family of
unit-speed minimizing geodesics leaving `p₀` orthogonal to `G₀(a)` (`a ≠ 0`) has zero `m`-Hausdorff measure. -/
lemma null_minDir_hyperplane {m : ℕ} (hm : 2 ≤ m) {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (p₀ : M) (P₀ : ChartPkg m M p₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_W : ∀ y : M, dist p₀ y ≤ δ₀ → y ∈ P₀.W)
    (hδ₀_ε : δ₀ < P₀.data.ε / 2)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    Measure.hausdorffMeasure (m : ℝ)
      {x : M | ∃ u : EuclideanSpace ℝ (Fin m),
        MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀) a, u⟫ = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let e₀ := chartAt E p₀
  let x₀ := e₀ p₀
  let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
  obtain ⟨S_cov, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
    (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
  let N_cov : ℕ := S_cov.card
  have hN_pos : 0 < N_cov := by
    have hne : S_cov.Nonempty := by
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ p₀))
      exact ⟨z, hz⟩
    exact hne.card_pos
  let z_cov : Fin N_cov → M := fun i => (S_cov.equivFin.symm i).val
  let P (i : Fin N_cov) : ChartPkg m M (z_cov i) := pkg (z_cov i)
  let eC (i : Fin N_cov) := chartAt E (z_cov i)
  have hcov_W : (Set.univ : Set M) ⊆ ⋃ i : Fin N_cov, (P i).W := by
    intro y hy
    obtain ⟨z, hz, hyW⟩ := mem_iUnion₂.mp (hS_cov hy)
    refine mem_iUnion.mpr ⟨S_cov.equivFin ⟨z, hz⟩, ?_⟩
    change y ∈ (pkg (S_cov.equivFin.symm (S_cov.equivFin ⟨z, hz⟩)).val).W
    rw [Equiv.symm_apply_apply]; exact hyW
  obtain ⟨r_leb, hr_leb, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : Fin N_cov => (P i).hW_open) hcov_W
  have hfin_ne : (Finset.univ : Finset (Fin N_cov)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let ε_min : ℝ := (Finset.univ.inf' hfin_ne (fun i => (P i).data.ε))
  have hε_min : 0 < ε_min := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ => (P i).data.hε
  let h : ℝ := min (r_leb / 4) (min (ε_min / 4) (min (P₀.data.ε / 4) (δ₀ / 2)))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith [P₀.data.hε]) (by positivity)))
  have hh_leb : 2 * h < r_leb := by linarith [min_le_left (r_leb / 4) (min (ε_min / 4) (min (P₀.data.ε / 4) (δ₀ / 2)))]
  have hh_ε : ∀ i : Fin N_cov, h < (P i).data.ε / 2 := fun i => by
    have h1 : h ≤ ε_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε_min ≤ (P i).data.ε := Finset.inf'_le (fun j => (P j).data.ε) (Finset.mem_univ i)
    linarith [(P i).data.hε]
  have hh_δ0 : h < δ₀ := by
    have : h ≤ δ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hh_ε0 : h < P₀.data.ε / 2 := by
    have : h ≤ P₀.data.ε / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [P₀.data.hε]
  let K_steps : ℕ := ⌈Metric.diam (Set.univ : Set M) / h⌉₊ + 1
  let stepP (z : M) (Pz : ChartPkg m M z) (pv : E × E) : E × E :=
    (Pz.data.expMap (pv.1, h • pv.2), h⁻¹ • Pz.data.vel (pv.1, h • pv.2) 1)
  let transP (z₁ z₂ : M) (pv : E × E) : E × E :=
    (chartAt E z₂ ((chartAt E z₁).symm pv.1),
     fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 pv.2)
  have hstepP_cd : ∀ {z : M} (Pz : ChartPkg m M z) {pv : E × E},
      pv.1 ∈ Metric.ball (chartAt E z z) Pz.data.r →
      h • pv.2 ∈ Metric.ball (0 : E) Pz.data.δ →
      ContDiffAt ℝ 1 (stepP z Pz) pv := by
    intro z Pz pv hp hv
    have hpδ := Metric.ball_subset_ball Pz.data.hr_le_δ hp
    have hsm : ContDiffAt ℝ 1 (fun q : E × E => (q.1, h • q.2)) pv :=
      contDiffAt_fst.prodMk (contDiffAt_snd.const_smul h)
    have hexp : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.expMap (q.1, h • q.2)) pv :=
      (Pz.data.hexp_c1_joint pv.1 hpδ (h • pv.2) hv).comp pv hsm
    have hvel1 : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.vel q 1) (pv.1, h • pv.2) :=
      ((evalCM (E := E) (1 : UI)).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
        (f := Pz.data.vel) (pv.1, h • pv.2) (Pz.data.hvel_c1_joint pv.1 hpδ (h • pv.2) hv)
    have hvel : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.vel (q.1, h • q.2) 1) pv :=
      ContDiffAt.comp (g := fun q : E × E => Pz.data.vel q 1) (f := fun q : E × E => (q.1, h • q.2)) pv hvel1 hsm
    exact hexp.prodMk (hvel.const_smul h⁻¹)
  have htransP_cd : ∀ {z₁ z₂ : M} {pv : E × E},
      pv.1 ∈ (chartAt E z₁).target →
      (chartAt E z₁).symm pv.1 ∈ (chartAt E z₂).source →
      ContDiffAt ℝ 1 (transP z₁ z₂) pv := by
    intro z₁ z₂ pv h1 h2
    have htr : ContDiffAt ℝ 2 (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 := by
      have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) h2).comp pv.1
          ((contMDiffOn_extChartAt_symm z₁).contMDiffAt
            (by simpa [extChartAt_target] using (chartAt E z₁).open_target.mem_nhds h1))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hc1 : ContDiffAt ℝ 1 (fun q : E × E => chartAt E z₂ ((chartAt E z₁).symm q.1)) pv :=
      (htr.of_le (by norm_num)).comp pv contDiffAt_fst
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm)) pv.1 :=
      htr.fderiv_right (by norm_num)
    have hc2 : ContDiffAt ℝ 1 (fun q : E × E => fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm) q.1 q.2) pv :=
      (hfd_c1.comp pv contDiffAt_fst).clm_apply contDiffAt_snd
    exact hc1.prodMk hc2
  let stepF (i : Fin N_cov) : E × E → E × E := stepP (z_cov i) (P i)
  let transF (i j : Fin N_cov) : E × E → E × E := transP (z_cov i) (z_cov j)
  let okStepF (i : Fin N_cov) (pv : E × E) : Prop :=
    pv.1 ∈ Metric.ball (eC i (z_cov i)) (P i).data.r ∧ h • pv.2 ∈ Metric.ball (0 : E) (P i).data.δ
  let okTransF (i j : Fin N_cov) (pv : E × E) : Prop :=
    pv.1 ∈ (eC i).target ∧ (eC i).symm pv.1 ∈ (eC j).source
  let flowFn := flowFnAux stepF transF
  let flowDom := flowDomAux stepF transF okStepF okTransF
  have hflow_open : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)), IsOpen {pv | flowDom i seq pv} := by
    intro i seq
    induction seq generalizing i with
    | nil => exact isOpen_univ
    | cons j rest ih =>
      refine isOpen_iff_mem_nhds.mpr fun pv hpv => ?_
      change okStepF i pv ∧ okTransF i j (stepF i pv) ∧ flowDom j rest (transF i j (stepF i pv)) at hpv
      have hst_c : ContinuousAt (stepF i) pv := (hstepP_cd (P i) hpv.1.1 hpv.1.2).continuousAt
      have hst1_c : ContinuousAt (fun q => (stepF i q).1) pv :=
        ContinuousAt.comp (g := Prod.fst) (f := stepF i) continuousAt_fst hst_c
      have hsym_c : ContinuousAt (fun q => (eC i).symm (stepF i q).1) pv :=
        ContinuousAt.comp (g := (eC i).symm) (f := fun q => (stepF i q).1)
          ((eC i).continuousOn_symm.continuousAt ((eC i).open_target.mem_nhds hpv.2.1.1)) hst1_c
      have htr_c : ContinuousAt (fun q => transF i j (stepF i q)) pv :=
        ContinuousAt.comp (g := transF i j) (f := stepF i)
          (htransP_cd hpv.2.1.1 hpv.2.1.2).continuousAt hst_c
      have h1 : ∀ᶠ q in 𝓝 pv, q.1 ∈ Metric.ball (eC i (z_cov i)) (P i).data.r :=
        continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hpv.1.1)
      have h2 : ∀ᶠ q in 𝓝 pv, h • q.2 ∈ Metric.ball (0 : E) (P i).data.δ :=
        (continuousAt_snd.const_smul h).eventually (Metric.isOpen_ball.mem_nhds hpv.1.2)
      have h3 : ∀ᶠ q in 𝓝 pv, (stepF i q).1 ∈ (eC i).target :=
        hst1_c.eventually ((eC i).open_target.mem_nhds hpv.2.1.1)
      have h4 : ∀ᶠ q in 𝓝 pv, (eC i).symm (stepF i q).1 ∈ (eC j).source :=
        hsym_c.eventually ((eC j).open_source.mem_nhds hpv.2.1.2)
      have h5 : ∀ᶠ q in 𝓝 pv, flowDom j rest (transF i j (stepF i q)) :=
        htr_c.eventually ((ih j).mem_nhds hpv.2.2)
      filter_upwards [h1, h2, h3, h4, h5] with q a1 a2 a3 a4 a5
      exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
  have hflow_cd : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)) (pv : E × E),
      flowDom i seq pv → ContDiffAt ℝ 1 (fun q => (flowFn i seq q).2) pv := by
    intro i seq
    induction seq generalizing i with
    | nil => intro pv _; exact contDiffAt_id
    | cons j rest ih =>
      intro pv hpv
      change okStepF i pv ∧ okTransF i j (stepF i pv) ∧ flowDom j rest (transF i j (stepF i pv)) at hpv
      have hst := hstepP_cd (P i) hpv.1.1 hpv.1.2
      have htr := (htransP_cd hpv.2.1.1 hpv.2.1.2).comp pv hst
      exact (ih j _ hpv.2.2).comp (f := fun q => transF i j (stepF i q)) pv htr
  have hflow_fst : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)) (pv : E × E),
      (flowFn i seq pv).1 = seq.getLastD i := by
    intro i seq
    induction seq generalizing i with
    | nil => intro pv; rfl
    | cons j rest ih =>
      intro pv
      change (flowFn j rest (transF i j (stepF i pv))).1 = (j :: rest).getLastD i
      rw [ih j]; cases rest <;> rfl
  have hx₀Ω : x₀ ∈ e₀.target := e₀.map_source (mem_chart_source E p₀)
  obtain ⟨hK_compact, face, hface_cd, hface_cov⟩ :=
    hyperplane_unit_sphere_covered hm (P₀.hG_pos x₀ hx₀Ω) ha
  let d := m - 2
  let K_cube : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| ≤ 1}
  let K_prod : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {z | (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc) ∈ K_cube ∧
         z (Fin.last d) ∈ Icc 0 h}
  have hsplit_c : Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc), z (Fin.last d))) := by
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (fun j : Fin d => z j.castSucc)) :=
      continuous_pi fun j => (EuclideanSpace.proj j.castSucc).continuous
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1).prodMk
      (EuclideanSpace.proj (Fin.last d)).continuous
  have hK_prod_compact : IsCompact K_prod := by
    have hclosed : IsClosed K_prod :=
      (hK_compact.isClosed.preimage (continuous_fst.comp hsplit_c)).inter
        (isClosed_Icc.preimage (continuous_snd.comp hsplit_c))
    have hsub : K_prod ⊆ Metric.closedBall 0 (√((d : ℝ) + h ^ 2)) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ j : Fin d, ‖z j.castSucc‖ ^ 2 ≤ (d : ℝ) :=
        calc ∑ j : Fin d, ‖z j.castSucc‖ ^ 2
            ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
              have hj : |z j.castSucc| ≤ 1 := hz.1 j; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z j.castSucc)]
          _ = (d : ℝ) := by simp
      have h2 : ‖z (Fin.last d)‖ ^ 2 ≤ h ^ 2 := by
        have h0 : 0 ≤ z (Fin.last d) := hz.2.1; have h1 : z (Fin.last d) ≤ h := hz.2.2
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
      linarith
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hd_lt : d + 1 < m := by omega
  have hpiece_zero : ∀ (i₀ : Fin N_cov) (seq : List (Fin N_cov)) (i : Fin (d + 1)) (b : Bool),
      let j_last := seq.getLastD i₀
      let param (z : EuclideanSpace ℝ (Fin (d + 1))) : E × ℝ :=
        (face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)), z (Fin.last d))
      let dom (z : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
        let u := (param z).1
        let s := (param z).2
        (x₀, u).1 ∈ Metric.ball x₀ P₀.data.r ∧
        h • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
        (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target ∧
        e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source ∧
        flowDom i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u))) ∧
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)))).2
        pv_end.1 ∈ Metric.ball (eC j_last (z_cov j_last)) (P j_last).data.r ∧
        s • pv_end.2 ∈ Metric.ball (0 : E) (P j_last).data.δ ∧
        (P j_last).data.expMap (pv_end.1, s • pv_end.2) ∈ (eC j_last) '' (P j_last).W
      let f_map (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z).1)))).2
        (eC j_last).symm ((P j_last).data.expMap (pv_end.1, (param z).2 • pv_end.2))
      Measure.hausdorffMeasure (m : ℝ) (f_map '' {z ∈ K_prod | dom z}) = 0 := by
    intro i₀ seq i b j_last param dom f_map
    have hparam_cd : ContDiff ℝ 1 param := by
      have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
          (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) := by
        refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
        rw [contDiff_pi]; intro j
        exact (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((hface_cd i b).comp h1).prodMk ((EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    have hW_img_open : IsOpen ((eC j_last) '' (P j_last).W) := by
      have hEq : (eC j_last) '' (P j_last).W = (eC j_last).target ∩ (eC j_last).symm ⁻¹' (P j_last).W := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(eC j_last).map_source ((P j_last).hW_sub_U hy).1, by change (eC j_last).symm ((eC j_last) y) ∈ (P j_last).W; rwa [(eC j_last).left_inv ((P j_last).hW_sub_U hy).1]⟩
        · rintro ⟨hx, hy⟩; exact ⟨(eC j_last).symm x, hy, (eC j_last).right_inv hx⟩
      rw [hEq]
      exact (eC j_last).continuousOn_symm.isOpen_inter_preimage (eC j_last).open_target (P j_last).hW_open
    have hdom_open : IsOpen {z | dom z} := by
      refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
      have hp_c : ContinuousAt param z := hparam_cd.continuous.continuousAt
      have huc : ContinuousAt (fun z' => (x₀, (param z').1)) z :=
        continuousAt_const.prodMk (continuousAt_fst.comp hp_c)
      have hsc : ContinuousAt (fun z' => (param z').2) z := continuousAt_snd.comp hp_c
      have hst_c : ContinuousAt (fun z' => stepP p₀ P₀ (x₀, (param z').1)) z :=
        (hstepP_cd P₀ hz.1 hz.2.1).continuousAt.comp (f := fun z' => (x₀, (param z').1)) huc
      have htr_c : ContinuousAt (fun z' => transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1))) z :=
        (htransP_cd hz.2.2.1 hz.2.2.2.1).continuousAt.comp (f := fun z' => stepP p₀ P₀ (x₀, (param z').1)) hst_c
      have hfl_c : ContinuousAt (fun z' => (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2) z :=
        (hflow_cd i₀ seq _ hz.2.2.2.2.1).continuousAt.comp (f := fun z' => transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1))) htr_c
      have hsm_c : ContinuousAt (fun z' =>
          ((flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.1,
           (param z').2 • (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.2)) z :=
        (continuousAt_fst.comp hfl_c).prodMk (hsc.smul (continuousAt_snd.comp hfl_c))
      have hexp_c : ContinuousAt (fun z' =>
          (P j_last).data.expMap
            ((flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.1,
             (param z').2 • (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.2)) z :=
        ContinuousAt.comp (g := (P j_last).data.expMap)
          ((P j_last).data.hexp_c1_joint _
            (Metric.ball_subset_ball (P j_last).data.hr_le_δ hz.2.2.2.2.2.1) _ hz.2.2.2.2.2.2.1).continuousAt hsm_c
      have hhu_c : ContinuousAt (fun z' => h • (param z').1) z :=
        (continuousAt_const (y := h)).smul (continuousAt_fst.comp hp_c)
      have ha1 := (continuousAt_fst.comp huc).eventually (Metric.isOpen_ball.mem_nhds hz.1)
      have ha2 := hhu_c.eventually (Metric.isOpen_ball.mem_nhds hz.2.1)
      have ha3 := (continuousAt_fst.comp hst_c).eventually (e₀.open_target.mem_nhds hz.2.2.1)
      have ha4 := ((e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hz.2.2.1)).comp
        (f := fun z' => (stepP p₀ P₀ (x₀, (param z').1)).1) (continuousAt_fst.comp hst_c)).eventually
        ((eC i₀).open_source.mem_nhds hz.2.2.2.1)
      have ha5 := htr_c.eventually ((hflow_open i₀ seq).mem_nhds hz.2.2.2.2.1)
      have ha6 := (continuousAt_fst.comp hfl_c).eventually (Metric.isOpen_ball.mem_nhds hz.2.2.2.2.2.1)
      have ha7 := (hsc.smul (continuousAt_snd.comp hfl_c)).eventually (Metric.isOpen_ball.mem_nhds hz.2.2.2.2.2.2.1)
      have ha8 := hexp_c.eventually (hW_img_open.mem_nhds hz.2.2.2.2.2.2.2)
      filter_upwards [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8] with z' a1 a2 a3 a4 a5 a6 a7 a8
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    have hf_lip : ∀ z ∈ {z | dom z}, ∃ U ∈ 𝓝 z, ∃ C : ℝ≥0, LipschitzOnWith C f_map U := by
      intro z hz
      have huc : ContDiffAt ℝ 1 (fun z' => (x₀, (param z').1)) z :=
        contDiffAt_const.prodMk (contDiffAt_fst.comp z hparam_cd.contDiffAt)
      have hsc : ContDiffAt ℝ 1 (fun z' => (param z').2) z := contDiffAt_snd.comp z hparam_cd.contDiffAt
      have hst := (hstepP_cd P₀ hz.1 hz.2.1).comp z huc
      have htr := (htransP_cd hz.2.2.1 hz.2.2.2.1).comp z hst
      have hfl := (hflow_cd i₀ seq _ hz.2.2.2.2.1).comp z htr
      let g_euc (z' : EuclideanSpace ℝ (Fin (d + 1))) : E :=
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2
        (P j_last).data.expMap (pv_end.1, (param z').2 • pv_end.2)
      have hg_cd : ContDiffAt ℝ 1 g_euc z :=
        ((P j_last).data.hexp_c1_joint _
          (Metric.ball_subset_ball (P j_last).data.hr_le_δ hz.2.2.2.2.2.1) _ hz.2.2.2.2.2.2.1).comp z
          ((contDiffAt_fst.comp z hfl).prodMk (hsc.smul (contDiffAt_snd.comp z hfl)))
      obtain ⟨U₁, hU₁, C₁, hC₁⟩ := contDiffAt_locally_lipschitz hg_cd
      have hU₂ : g_euc ⁻¹' ((eC j_last) '' (P j_last).W) ∈ 𝓝 z :=
        hg_cd.continuousAt.preimage_mem_nhds (hW_img_open.mem_nhds hz.2.2.2.2.2.2.2)
      refine ⟨U₁ ∩ g_euc ⁻¹' ((eC j_last) '' (P j_last).W), inter_mem hU₁ hU₂,
        (P j_last).C_lip * C₁, ?_⟩
      exact (P j_last).hlip_symm.comp (hC₁.mono inter_subset_left) inter_subset_right
    let D : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | dom z}
    let K_n (n : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      K_prod ∩ {z | (1 / (n + 1 : ℝ)) ≤ Metric.infDist z Dᶜ}
    have hK_n_sub : ∀ n, K_n n ⊆ D := by
      intro n z hz
      by_contra hnot
      have h0 : Metric.infDist z Dᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have : (1 / (n + 1 : ℝ)) ≤ 0 := h0 ▸ hz.2
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hK_n_compact : ∀ n, IsCompact (K_n n) := fun n =>
      hK_prod_compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ))
    by_cases hne : Dᶜ.Nonempty
    · have hcov_n' : {z ∈ K_prod | dom z} ⊆ ⋃ n : ℕ, K_n n := by
        intro z ⟨hzK, hzD⟩
        have hpos : 0 < Metric.infDist z Dᶜ :=
          (hdom_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hzD)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact mem_iUnion.mpr ⟨n, hzK, hn.le⟩
      refine le_antisymm ?_ bot_le
      calc Measure.hausdorffMeasure (m : ℝ) (f_map '' {z ∈ K_prod | dom z})
          ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ n : ℕ, f_map '' K_n n) :=
            measure_mono (by rw [← image_iUnion]; exact image_mono hcov_n')
        _ ≤ ∑' n : ℕ, Measure.hausdorffMeasure (m : ℝ) (f_map '' K_n n) := measure_iUnion_le _
        _ = 0 := by simp [fun n => hausdorffMeasure_image_eq_zero_of_lt hd_lt hdom_open (hK_n_compact n) (hK_n_sub n) hf_lip]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hsub : {z ∈ K_prod | dom z} ⊆ K_prod := fun z hz => hz.1
      have hKD : K_prod ⊆ D := fun z _ => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hne) z hnot
      exact le_antisymm ((measure_mono (image_mono hsub)).trans_eq
        (hausdorffMeasure_image_eq_zero_of_lt hd_lt hdom_open hK_prod_compact hKD hf_lip)) bot_le
  have hbase_zero : Measure.hausdorffMeasure (m : ℝ)
      {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} = 0 := by
    let g_base (i : Fin (d + 1)) (b : Bool) (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
      e₀.symm (P₀.data.expMap (x₀, z (Fin.last d) •
        face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))))
    have hcov_base : {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
        ⋃ (i : Fin (d + 1)) (b : Bool), g_base i b '' {z ∈ K_prod |
          let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
          z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
          P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W} := by
      rintro x ⟨hdx, u, hmd, horth⟩
      have hu_pos : 0 < ⟪P₀.G x₀ u, u⟫ := by
        by_contra hle; push Not at hle
        have : gNorm P₀.G x₀ u = 0 := by unfold gNorm; exact Real.sqrt_eq_zero_of_nonpos hle
        linarith [hmd.2.1]
      have hu_sq : ⟪P₀.G x₀ u, u⟫ = 1 := by
        have := gNorm_sq hu_pos.le; rw [hmd.2.1] at this; linarith
      obtain ⟨i, b, y, hyK, hface_eq⟩ := hface_cov u hu_pos hmd.2.1 horth
      let z : EuclideanSpace ℝ (Fin (d + 1)) :=
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun j => y j) (dist p₀ x))
      have hzK : z ∈ K_prod :=
        ⟨fun j => by
          have : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => z k.castSucc)) j = y j := by
            simp [z, Fin.snoc_castSucc]
          rw [this]; exact hyK j,
         by rw [show z (Fin.last d) = dist p₀ x by simp [z, Fin.snoc_last]]; exact ⟨dist_nonneg, hdx⟩⟩
      have hzu : face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) = u := by
        simpa [z, Fin.snoc_castSucc] using hface_eq
      have hzs : z (Fin.last d) = dist p₀ x := by simp [z, Fin.snoc_last]
      have hδ0u_δ : δ₀ • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hδ₀_ε, P₀.data.hε])
      have hdu_δ : dist p₀ x • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hdx, hh_δ0, hδ₀_ε, P₀.data.hε, dist_nonneg (x := p₀) (y := x)])
      have hlam : dist p₀ x / δ₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg dist_nonneg hδ₀.le, (div_le_one hδ₀).mpr (hdx.trans hh_δ0.le)⟩
      have hexp_eq : P₀.data.expMap (x₀, dist p₀ x • u) =
          P₀.data.geod (x₀, δ₀ • u) (projUI (dist p₀ x / δ₀)) := by
        have hsm : dist p₀ x • u = (dist p₀ x / δ₀) • (δ₀ • u) := by
          rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne']
        rw [hsm, P₀.data.hexp_eq, P₀.data.hscale x₀ (Metric.mem_ball_self P₀.data.hr |> Metric.ball_subset_ball P₀.data.hr_le_δ)
          (δ₀ • u) hδ0u_δ (dist p₀ x / δ₀) hlam 1]
        congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
      obtain ⟨γ, _, hγ1, _, hγ_init⟩ := hmd.2.2
      have hgx : e₀.symm (P₀.data.expMap (x₀, dist p₀ x • u)) = x := by
        rw [hexp_eq]
        have := hγ_init (dist p₀ x) ⟨dist_nonneg, le_min (hdx.trans hh_δ0.le) le_rfl⟩
        rw [hγ1] at this; exact this.symm
      have hxW : x ∈ P₀.W := hδ₀_W x (hdx.trans hh_δ0.le)
      have hexp_W : P₀.data.expMap (x₀, dist p₀ x • u) ∈ e₀ '' P₀.W := by
        have hmemΩ : P₀.data.expMap (x₀, dist p₀ x • u) ∈ e₀.target := by
          rw [P₀.data.hexp_eq]
          exact P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
            (dist p₀ x • u) hdu_δ 1
        refine ⟨x, hxW, ?_⟩
        calc e₀ x
            = e₀ (e₀.symm (P₀.data.expMap (x₀, dist p₀ x • u))) := by rw [hgx]
          _ = P₀.data.expMap (x₀, dist p₀ x • u) := e₀.right_inv hmemΩ
      exact mem_iUnion₂.mpr ⟨i, b, z, ⟨hzK, by dsimp only; rw [hzu, hzs]; exact hdu_δ,
        by dsimp only; rw [hzu, hzs]; exact hexp_W⟩, by dsimp only [g_base]; rw [hzu, hzs]; exact hgx⟩
    have hbase_piece_zero : ∀ (i : Fin (d + 1)) (b : Bool),
        Measure.hausdorffMeasure (m : ℝ) (g_base i b '' {z ∈ K_prod |
          let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
          z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
          P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W}) = 0 := by
      intro i b
      let D : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
        {z | let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
             z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
             P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W}
      have harg_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
          z (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))) := by
        have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
            (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) := by
          refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
          rw [contDiff_pi]; intro j; exact (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).smul ((hface_cd i b).comp h1)
      have hW_img_open : IsOpen (e₀ '' P₀.W) := by
        have hEq : e₀ '' P₀.W = e₀.target ∩ e₀.symm ⁻¹' P₀.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨e₀.map_source (P₀.hW_sub_U hw).1, by change e₀.symm (e₀ w) ∈ P₀.W; rwa [e₀.left_inv (P₀.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨e₀.symm y, hw, e₀.right_inv hy⟩
        rw [hEq]; exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target P₀.hW_open
      have hD_open : IsOpen D := isOpen_iff_mem_nhds.mpr fun z hz => by
        have hpair_c : ContinuousAt (fun z' => (x₀, z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          continuousAt_const.prodMk harg_cd.continuous.continuousAt
        have hexp_c : ContinuousAt (fun z' => P₀.data.expMap (x₀, z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          ContinuousAt.comp (g := P₀.data.expMap)
            (P₀.data.hexp_c1_joint x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hz.1).continuousAt hpair_c
        filter_upwards [harg_cd.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hz.1),
          hexp_c.eventually (hW_img_open.mem_nhds hz.2)] with z' a1 a2
        exact ⟨a1, a2⟩
      have hlip_D : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∃ C : ℝ≥0, LipschitzOnWith C (g_base i b) U := by
        intro z hz
        have hg_cd : ContDiffAt ℝ 1 (fun z' => P₀.data.expMap (x₀,
            z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          (P₀.data.hexp_c1_joint x₀
            (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hz.1).comp z
            (contDiffAt_const.prodMk harg_cd.contDiffAt)
        obtain ⟨U₁, hU₁, C₁, hC₁⟩ := contDiffAt_locally_lipschitz hg_cd
        have hU₂ := hg_cd.continuousAt.preimage_mem_nhds (hW_img_open.mem_nhds hz.2)
        exact ⟨U₁ ∩ _, inter_mem hU₁ hU₂, P₀.C_lip * C₁,
          P₀.hlip_symm.comp (hC₁.mono inter_subset_left) inter_subset_right⟩
      by_cases hne : Dᶜ.Nonempty
      · let Kn (n : ℕ) := K_prod ∩ {z | (1 / (n + 1 : ℝ)) ≤ Metric.infDist z Dᶜ}
        have hcov_n : K_prod ∩ D ⊆ ⋃ n : ℕ, Kn n := fun z ⟨hzK, hzD⟩ => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt
            ((hD_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hzD))
          exact mem_iUnion.mpr ⟨n, hzK, hn.le⟩
        have hsub_n : ∀ n, Kn n ⊆ D := fun n z hz => by
          by_contra hnot
          have hmem_c : z ∈ Dᶜ := hnot
          have h0 := Metric.infDist_zero_of_mem hmem_c
          have hle : 1 / (n + 1 : ℝ) ≤ Metric.infDist z Dᶜ := hz.2
          rw [h0] at hle
          linarith [hle, show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        refine le_antisymm ?_ bot_le
        calc Measure.hausdorffMeasure (m : ℝ) (g_base i b '' (K_prod ∩ D))
            ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ n : ℕ, g_base i b '' Kn n) :=
              measure_mono (by rw [← image_iUnion]; exact image_mono hcov_n)
          _ ≤ ∑' n : ℕ, Measure.hausdorffMeasure (m : ℝ) (g_base i b '' Kn n) := measure_iUnion_le _
          _ = 0 := ENNReal.tsum_eq_zero.mpr fun n => hausdorffMeasure_image_eq_zero_of_lt hd_lt hD_open
              (hK_prod_compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ)))
              (hsub_n n) hlip_D
      · rw [not_nonempty_iff_eq_empty] at hne
        have hKD : K_prod ⊆ D := fun z _ => by by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hne) z hnot
        exact le_antisymm ((measure_mono (image_mono inter_subset_left)).trans_eq
          (hausdorffMeasure_image_eq_zero_of_lt hd_lt hD_open hK_prod_compact hKD hlip_D)) bot_le
    refine le_antisymm ?_ bot_le
    calc Measure.hausdorffMeasure (m : ℝ) _
        ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, g_base i b '' _) := measure_mono hcov_base
      _ ≤ ∑' i : Fin (d + 1), Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, g_base i b '' _) := measure_iUnion_le _
      _ = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun i => le_antisymm ?_ bot_le
          calc Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, g_base i b '' _)
              ≤ ∑' b : Bool, Measure.hausdorffMeasure (m : ℝ) (g_base i b '' _) := measure_iUnion_le _
            _ = 0 := ENNReal.tsum_eq_zero.mpr fun b => hbase_piece_zero i b
  have hstep_match : ∀ {z₁ z₂ : M} (P₁ : ChartPkg m M z₁) (P₂ : ChartPkg m M z₂)
      {d t η : ℝ} {γ : ℝ → M},
      (∀ s₁ ∈ Icc 0 d, ∀ s₂ ∈ Icc 0 d, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
      0 ≤ t → t + h ≤ d → 0 < η → η ≤ h → t + h + η ≤ d →
      Metric.ball (γ t) r_leb ⊆ P₁.W → Metric.ball (γ (t + h)) r_leb ⊆ P₂.W →
      h < P₁.data.ε / 2 → h < P₂.data.ε / 2 →
      let e₁ := chartAt E z₁; let e₂ := chartAt E z₂
      let p₁ := e₁ (γ t); let v₁ := h⁻¹ • P₁.data.invMap p₁ (e₁ (γ (t + h)))
      let p₂ := e₂ (γ (t + h)); let v₂ := η⁻¹ • P₂.data.invMap p₂ (e₂ (γ (t + h + η)))
      p₁ ∈ Metric.ball (e₁ z₁) P₁.data.r ∧
      h • v₁ ∈ Metric.ball (0 : E) P₁.data.δ ∧
      (stepP z₁ P₁ (p₁, v₁)).1 = e₁ (γ (t + h)) ∧
      (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₁.target ∧
      e₁.symm (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₂.source ∧
      transP z₁ z₂ (stepP z₁ P₁ (p₁, v₁)) = (p₂, v₂) := by
    intro z₁ z₂ P₁ P₂ d t η γ hγ ht hth hη_pos hη_le hthη hB₁ hB₂ hε₁ hε₂ e₁ e₂ p₁ v₁ p₂ v₂
    have ht_m : t ∈ Icc 0 d := ⟨ht, by linarith⟩
    have hth_m : t + h ∈ Icc 0 d := ⟨by linarith, hth⟩
    have hthη_m : t + h + η ∈ Icc 0 d := ⟨by linarith, hthη⟩
    have hball_U₁ : ∀ r ∈ Icc t (t + h + η), γ r ∈ P₁.U := fun r hr =>
      P₁.hW_sub_U (hB₁ (by
        rw [Metric.mem_ball, dist_comm, hγ t ht_m r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2]))
    have hball_U₂ : ∀ r ∈ Icc (t + h) (t + h + η), γ r ∈ P₂.U := fun r hr =>
      P₂.hW_sub_U (hB₂ (by
        rw [Metric.mem_ball, dist_comm, hγ (t + h) hth_m r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2]))
    have haU : γ t ∈ P₁.U := hball_U₁ t ⟨le_rfl, by linarith⟩
    have hbU : γ (t + h) ∈ P₁.U := hball_U₁ (t + h) ⟨by linarith, by linarith⟩
    have hcU : γ (t + h + η) ∈ P₁.U := hball_U₁ (t + h + η) ⟨by linarith, le_rfl⟩
    have hbU₂ : γ (t + h) ∈ P₂.U := hball_U₂ (t + h) ⟨le_rfl, by linarith⟩
    have hcU₂ : γ (t + h + η) ∈ P₂.U := hball_U₂ (t + h + η) ⟨by linarith, le_rfl⟩
    have hp₁δ : p₁ ∈ Metric.ball (e₁ z₁) P₁.data.δ := Metric.ball_subset_ball P₁.data.hr_le_δ haU.2
    have hhv₁ : h • v₁ = P₁.data.invMap p₁ (e₁ (γ (t + h))) := by
      simp [v₁, smul_smul, mul_inv_cancel₀ hh_pos.ne']
    have hhv₁_lt : ⟪P₁.G p₁ (h • v₁), h • v₁⟫ < P₁.data.ε ^ 2 := by
      rw [hhv₁]; exact P₁.data.hinv_lt p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hbU.2).1
    have hhv₁_δ : h • v₁ ∈ Metric.ball (0 : E) P₁.data.δ := P₁.data.hball_sub_δ p₁ haU.2 _ hhv₁_lt.le
    have hstep1 : (stepP z₁ P₁ (p₁, v₁)).1 = e₁ (γ (t + h)) := by
      change P₁.data.expMap (p₁, h • v₁) = e₁ (γ (t + h))
      rw [hhv₁]; exact P₁.data.hright_inv p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hbU.2).1
    have hstep1_t : (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₁.target := by rw [hstep1]; exact e₁.map_source hbU.1
    have hstep1_s : e₁.symm (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₂.source := by
      rw [hstep1, e₁.left_inv hbU.1]; exact hbU₂.1
    refine ⟨haU.2, hhv₁_δ, hstep1, hstep1_t, hstep1_s, ?_⟩
    apply Prod.ext
    · change e₂ (e₁.symm (stepP z₁ P₁ (p₁, v₁)).1) = p₂
      rw [hstep1, e₁.left_inv hbU.1]
    · change fderiv ℝ (e₂ ∘ e₁.symm) (stepP z₁ P₁ (p₁, v₁)).1 (stepP z₁ P₁ (p₁, v₁)).2 = v₂
      rw [hstep1]
      have hdist_ac : dist (γ t) (γ (t + h + η)) = h + η := by
        rw [hγ t ht_m (t + h + η) hthη_m, abs_of_neg (by linarith)]; ring
      have hdist_bc : dist (γ (t + h)) (γ (t + h + η)) = η := by
        rw [hγ (t + h) hth_m (t + h + η) hthη_m, abs_of_neg (by linarith)]; ring
      have hdist_ab : dist (γ t) (γ (t + h)) = h := by
        rw [hγ t ht_m (t + h) hth_m, abs_of_neg (by linarith)]; ring
      have hac_ne : γ t ≠ γ (t + h + η) := fun he => by rw [he, dist_self] at hdist_ac; linarith
      have hbc_ne : γ (t + h) ≠ γ (t + h + η) := fun he => by rw [he, dist_self] at hdist_bc; linarith
      let w₁_full : E := P₁.data.invMap p₁ (e₁ (γ (t + h + η)))
      let w₂_full : E := P₂.data.invMap p₂ (e₂ (γ (t + h + η)))
      have hw₁_δ : w₁_full ∈ Metric.ball (0 : E) P₁.data.δ :=
        P₁.data.hball_sub_δ p₁ haU.2 _ (P₁.data.hinv_lt p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hcU.2).1).le
      have hw₂_δ : w₂_full ∈ Metric.ball (0 : E) P₂.data.δ :=
        P₂.data.hball_sub_δ p₂ hbU₂.2 _ (P₂.data.hinv_lt p₂ hbU₂.2 _ (P₂.data.hr_sub_V p₂ hbU₂.2 _ hcU₂.2).1).le
      have hγ₁_eq : ∀ s ∈ Icc 0 η,
          e₁ (γ (t + h + s)) = P₁.data.geod (p₁, w₁_full) (projUI ((h + s) / (h + η))) := by
        intro s hs
        have hrad := P₁.hunique_radial haU hcU hac_ne (γ := fun r => γ (t + r))
          (by simp) (by rw [hdist_ac]; ring_nf)
          (fun r₁ hr₁ r₂ hr₂ => by
            rw [hdist_ac] at hr₁ hr₂
            rw [hγ (t + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
              (t + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
          (fun r hr => by rw [hdist_ac] at hr; exact hball_U₁ (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          (h + s) ⟨by linarith [hs.1], by rw [hdist_ac]; linarith [hs.2]⟩
        rw [hdist_ac] at hrad
        have hmem := hball_U₁ (t + h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have heq_t : γ (t + (h + s)) = γ (t + h + s) := by ring_nf
        rw [heq_t] at hrad
        rw [hrad, e₁.right_inv (by
          exact P₁.data.hgeod_mem p₁ hp₁δ w₁_full hw₁_δ _)]
      have hγ₂_eq : ∀ s ∈ Icc 0 η,
          e₂ (γ (t + h + s)) = P₂.data.geod (p₂, w₂_full) (projUI (s / η)) := by
        intro s hs
        have hrad := P₂.hunique_radial hbU₂ hcU₂ hbc_ne (γ := fun r => γ (t + h + r))
          (by simp) (by rw [hdist_bc])
          (fun r₁ hr₁ r₂ hr₂ => by
            rw [hdist_bc] at hr₁ hr₂
            rw [hγ (t + h + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
              (t + h + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
          (fun r hr => by rw [hdist_bc] at hr; exact hball_U₂ (t + h + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          s ⟨hs.1, by rw [hdist_bc]; exact hs.2⟩
        rw [hdist_bc] at hrad
        rw [hrad, e₂.right_inv (P₂.data.hgeod_mem p₂ (Metric.ball_subset_ball P₂.data.hr_le_δ hbU₂.2) w₂_full hw₂_δ _)]
      have hd₁ : HasDerivWithinAt (fun s : ℝ => e₁ (γ (t + h + s)))
          ((h + η)⁻¹ • P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η)))) (Icc 0 η) 0 := by
        have hdiv : HasDerivAt (fun s : ℝ => (h + s) / (h + η)) (h + η)⁻¹ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add h).div_const (h + η)
        have hint : HasDerivAt (intFun (P₁.data.vel (p₁, w₁_full)))
            (P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η)))) ((h + 0) / (h + η)) := by
          simpa using hasDerivAt_intFun_real (P₁.data.vel (p₁, w₁_full)) (h / (h + η))
        have hsm := (hint.scomp 0 hdiv).const_add p₁
        have heq_on : EqOn (fun s : ℝ => e₁ (γ (t + h + s)))
            (fun s : ℝ => p₁ + intFun (P₁.data.vel (p₁, w₁_full)) ((h + s) / (h + η))) (Icc 0 η) := by
          intro s hs
          have hm : (h + s) / (h + η) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hs.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hs.2])⟩
          dsimp only; rw [hγ₁_eq s hs, P₁.data.hgeod_eq p₁ hp₁δ w₁_full hw₁_δ _, projUI_of_mem hm]; rfl
        exact hsm.hasDerivWithinAt.congr heq_on (heq_on (left_mem_Icc.mpr hη_pos.le))
      have hd₂ : HasDerivWithinAt (fun s : ℝ => e₂ (γ (t + h + s))) v₂ (Icc 0 η) 0 := by
        have hdiv : HasDerivAt (fun s : ℝ => s / η) η⁻¹ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).div_const η
        have hp₂δ := Metric.ball_subset_ball P₂.data.hr_le_δ hbU₂.2
        have hint : HasDerivAt (intFun (P₂.data.vel (p₂, w₂_full)))
            (P₂.data.vel (p₂, w₂_full) 0) (0 / η) := by
          rw [zero_div]; exact hasDerivAt_intFun (P₂.data.vel (p₂, w₂_full)) 0
        have hv0 : P₂.data.vel (p₂, w₂_full) 0 = w₂_full := by
          have := P₂.data.hvel_eq p₂ hp₂δ w₂_full hw₂_δ 0; simpa using this
        rw [hv0] at hint
        have hsm := (hint.scomp 0 hdiv).const_add p₂
        have heq_on : EqOn (fun s : ℝ => e₂ (γ (t + h + s)))
            (fun s : ℝ => p₂ + intFun (P₂.data.vel (p₂, w₂_full)) (s / η)) (Icc 0 η) := by
          intro s hs
          have hm : s / η ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hη_pos.le, (div_le_one hη_pos).mpr hs.2⟩
          dsimp only; rw [hγ₂_eq s hs, P₂.data.hgeod_eq p₂ hp₂δ w₂_full hw₂_δ _, projUI_of_mem hm]; rfl
        exact hsm.hasDerivWithinAt.congr heq_on (heq_on (left_mem_Icc.mpr hη_pos.le))
      have hw₁_eq : (h + η)⁻¹ • P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η))) =
          (stepP z₁ P₁ (p₁, v₁)).2 := by
        have hhv₁_scale : h • v₁ = (h / (h + η)) • w₁_full := by
          have h1 := P₁.hunique_radial haU hcU hac_ne (γ := fun r => γ (t + r))
            (by simp) (by rw [hdist_ac]; ring_nf)
            (fun r₁ hr₁ r₂ hr₂ => by
              rw [hdist_ac] at hr₁ hr₂
              rw [hγ (t + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
                (t + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
            (fun r hr => by rw [hdist_ac] at hr; exact hball_U₁ (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            h ⟨hh_pos.le, by rw [hdist_ac]; linarith⟩
          rw [hdist_ac] at h1
          have hlam : h / (h + η) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hh_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          have hexp_s : P₁.data.expMap (p₁, (h / (h + η)) • w₁_full) = e₁ (γ (t + h)) := by
            rw [P₁.data.hexp_eq, P₁.data.hscale p₁ hp₁δ w₁_full hw₁_δ (h / (h + η)) hlam 1]
            have hpeq : (⟨h / (h + η) * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / (h + η)) :=
              Subtype.ext (by simp [projUI_of_mem hlam])
            rw [hpeq, ← e₁.right_inv (P₁.data.hgeod_mem p₁ hp₁δ w₁_full hw₁_δ _), ← h1]
          have hsm_δ : (h / (h + η)) • w₁_full ∈ Metric.ball (0 : E) P₁.data.δ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
            have hw_lt : ‖w₁_full‖ < P₁.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hw₁_δ
            exact (mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)).trans_lt (by simpa using hw_lt)
          rw [hhv₁, ← hexp_s, P₁.data.hleft_inv p₁ hp₁δ _ hsm_δ]
        have hlam : h / (h + η) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hh_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        change _ = h⁻¹ • P₁.data.vel (p₁, h • v₁) 1
        rw [hhv₁_scale, P₁.data.hvel_scale p₁ hp₁δ w₁_full hw₁_δ (h / (h + η)) hlam 1]
        have hpeq : (⟨h / (h + η) * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / (h + η)) :=
          Subtype.ext (by simp [projUI_of_mem hlam])
        rw [hpeq, smul_smul]; congr 1; field_simp [hh_pos.ne', (show h + η ≠ 0 by linarith)]
      rw [hw₁_eq] at hd₁
      have htr_d : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) := by
        have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) :=
          (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := z₂) (x' := e₁.symm (e₁ (γ (t + h))))
            (by rw [e₁.left_inv hbU.1]; exact hbU₂.1)).comp (e₁ (γ (t + h)))
            ((contMDiffOn_extChartAt_symm z₁).contMDiffAt
              (by simpa [extChartAt_target] using e₁.open_target.mem_nhds (e₁.map_source hbU.1)))
        exact ((contMDiffAt_iff_contDiffAt.mp hmd).of_le
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiableAt one_ne_zero
      have hchain : HasDerivWithinAt (fun s : ℝ => (e₂ ∘ e₁.symm) (e₁ (γ (t + h + s))))
          (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) (stepP z₁ P₁ (p₁, v₁)).2) (Icc 0 η) 0 := by
        have htr_fd : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h)))) (e₁ (γ (t + h + 0))) := by
          rw [add_zero]; exact htr_d.hasFDerivAt
        exact htr_fd.comp_hasDerivWithinAt 0 hd₁
      have heq_c : EqOn (fun s : ℝ => (e₂ ∘ e₁.symm) (e₁ (γ (t + h + s))))
          (fun s : ℝ => e₂ (γ (t + h + s))) (Icc 0 η) := fun s hs => by
        simp [e₁.left_inv (hball_U₁ (t + h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1]
      have h1 := (hchain.congr heq_c.symm (heq_c.symm (left_mem_Icc.mpr hη_pos.le))).derivWithin
        (uniqueDiffOn_Icc hη_pos 0 (left_mem_Icc.mpr hη_pos.le))
      have h2 := hd₂.derivWithin (uniqueDiffOn_Icc hη_pos 0 (left_mem_Icc.mpr hη_pos.le))
      exact h1.symm.trans h2
  have hflow_ind : ∀ (k : ℕ) (i : Fin N_cov) {d t : ℝ} {γ : ℝ → M},
      (∀ s₁ ∈ Icc 0 d, ∀ s₂ ∈ Icc 0 d, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
      0 ≤ t → t ≤ d → d - t ≤ (k + 1 : ℝ) * h →
      Metric.ball (γ t) r_leb ⊆ (P i).W →
      let η₀ := min h (d - t)
      0 < η₀ →
      let pv := (eC i (γ t), η₀⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + η₀))))
      ∃ seq : List (Fin N_cov), seq.length ≤ k ∧ flowDom i seq pv ∧
        let res := flowFn i seq pv
        let s_end := d - (t + seq.length * h)
        0 ≤ s_end ∧ s_end ≤ h ∧
        res.2.1 ∈ Metric.ball (eC res.1 (z_cov res.1)) (P res.1).data.r ∧
        s_end • res.2.2 ∈ Metric.ball (0 : E) (P res.1).data.δ ∧
        (P res.1).data.expMap (res.2.1, s_end • res.2.2) ∈ eC res.1 '' (P res.1).W ∧
        (eC res.1).symm ((P res.1).data.expMap (res.2.1, s_end • res.2.2)) = γ d := by
    intro k
    induction k with
    | zero =>
      intro i d t γ hγ ht htd hrem hB η₀ hη₀_pos pv
      have hdt_le : d - t ≤ h := by simpa using hrem
      have hη₀_eq : η₀ = d - t := min_eq_right hdt_le
      have h_end_eq : t + η₀ = d := by linarith
      have ht_m : t ∈ Icc 0 d := ⟨ht, htd⟩
      have hd_m : d ∈ Icc 0 d := ⟨by linarith, le_rfl⟩
      have haU : γ t ∈ (P i).U := (P i).hW_sub_U (hB (Metric.mem_ball_self hr_leb))
      have hdW : γ d ∈ (P i).W := hB (by
        rw [Metric.mem_ball, dist_comm, hγ t ht_m d hd_m, abs_of_nonpos (by linarith)]; linarith)
      have hdU : γ d ∈ (P i).U := (P i).hW_sub_U hdW
      have hsm_eq : (d - t) • pv.2 = (P i).data.invMap pv.1 (eC i (γ d)) := by
        dsimp only [pv]; rw [hη₀_eq, show t + (d - t) = d by ring, smul_smul, mul_inv_cancel₀ (by linarith [hη₀_pos] : d - t ≠ 0), one_smul]
      have hsm_lt : ⟪(P i).G pv.1 ((d - t) • pv.2), (d - t) • pv.2⟫ < (P i).data.ε ^ 2 := by
        rw [hsm_eq]; exact (P i).data.hinv_lt pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
      have hsm_δ := (P i).data.hball_sub_δ pv.1 haU.2 _ hsm_lt.le
      have hexp : (P i).data.expMap (pv.1, (d - t) • pv.2) = eC i (γ d) := by
        rw [hsm_eq]; exact (P i).data.hright_inv pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
      refine ⟨[], by simp, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [flowFn, flowFnAux, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      · exact sub_nonneg.mpr htd
      · exact hdt_le
      · exact haU.2
      · exact hsm_δ
      · rw [hexp]; exact mem_image_of_mem (eC i) hdW
      · rw [hexp, (eC i).left_inv hdU.1]
    | succ k ih =>
      intro i d t γ hγ ht htd hrem hB η₀ hη₀_pos pv
      by_cases hle : d - t ≤ h
      · have hη₀_eq : η₀ = d - t := min_eq_right hle
        have h_end_eq : t + η₀ = d := by linarith
        have ht_m : t ∈ Icc 0 d := ⟨ht, htd⟩
        have hd_m : d ∈ Icc 0 d := ⟨by linarith, le_rfl⟩
        have haU : γ t ∈ (P i).U := (P i).hW_sub_U (hB (Metric.mem_ball_self hr_leb))
        have hdW : γ d ∈ (P i).W := hB (by
          rw [Metric.mem_ball, dist_comm, hγ t ht_m d hd_m, abs_of_nonpos (by linarith)]; linarith)
        have hdU : γ d ∈ (P i).U := (P i).hW_sub_U hdW
        have hsm_eq : (d - t) • pv.2 = (P i).data.invMap pv.1 (eC i (γ d)) := by
          dsimp only [pv]; rw [hη₀_eq, show t + (d - t) = d by ring, smul_smul, mul_inv_cancel₀ (by linarith [hη₀_pos] : d - t ≠ 0), one_smul]
        have hsm_lt : ⟪(P i).G pv.1 ((d - t) • pv.2), (d - t) • pv.2⟫ < (P i).data.ε ^ 2 := by
          rw [hsm_eq]; exact (P i).data.hinv_lt pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
        have hsm_δ := (P i).data.hball_sub_δ pv.1 haU.2 _ hsm_lt.le
        have hexp : (P i).data.expMap (pv.1, (d - t) • pv.2) = eC i (γ d) := by
          rw [hsm_eq]; exact (P i).data.hright_inv pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
        refine ⟨[], by simp, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [flowFn, flowFnAux, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
        · exact sub_nonneg.mpr htd
        · exact hle
        · exact haU.2
        · exact hsm_δ
        · rw [hexp]; exact mem_image_of_mem (eC i) hdW
        · rw [hexp, (eC i).left_inv hdU.1]
      · push Not at hle
        have hη₀_eq : η₀ = h := min_eq_left hle.le
        obtain ⟨j, hjB⟩ := hleb (γ (t + h)) (mem_univ _)
        let η₁ := min h (d - (t + h))
        have hη₁_pos : 0 < η₁ := lt_min hh_pos (by linarith)
        have hsm := hstep_match (P i) (P j) hγ ht (by linarith) hη₁_pos (min_le_left _ _)
          (by linarith [min_le_right h (d - (t + h))]) hB hjB (hh_ε i) (hh_ε j)
        have hrem' : d - (t + h) ≤ (k + 1 : ℝ) * h := by push_cast at hrem; linarith
        obtain ⟨seq, hlen, hdom, hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩ :=
          ih j hγ (by linarith) (by linarith) hrem' hjB hη₁_pos
        have hpv_eq : pv = (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h)))) := by
          simp [pv, hη₀_eq]
        refine ⟨j :: seq, by simpa using Nat.succ_le_succ hlen, ?_, ?_⟩
        · rw [hpv_eq]
          refine ⟨⟨hsm.1, hsm.2.1⟩, ⟨hsm.2.2.2.1, hsm.2.2.2.2.1⟩, ?_⟩
          change flowDom j seq (transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i) _))
          rw [hsm.2.2.2.2.2]; exact hdom
        · rw [hpv_eq]
          have htr_eq : transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i)
              (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h))))) =
              (eC j (γ (t + h)), η₁⁻¹ • (P j).data.invMap (eC j (γ (t + h))) (eC j (γ (t + h + η₁)))) := hsm.2.2.2.2.2
          change (let res := flowFn j seq (transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i) (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h))))));
            let s_end := d - (t + ((j :: seq).length : ℝ) * h);
            0 ≤ s_end ∧ s_end ≤ h ∧ res.2.1 ∈ Metric.ball (eC res.1 (z_cov res.1)) (P res.1).data.r ∧ s_end • res.2.2 ∈ Metric.ball (0 : E) (P res.1).data.δ ∧ (P res.1).data.expMap (res.2.1, s_end • res.2.2) ∈ eC res.1 '' (P res.1).W ∧ (eC res.1).symm ((P res.1).data.expMap (res.2.1, s_end • res.2.2)) = γ d)
          dsimp only
          rw [htr_eq]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          have hs_eq : d - (t + ((seq.length : ℝ) + 1) * h) = d - (t + h + (seq.length : ℝ) * h) := by ring
          rw [hs_eq]
          exact ⟨hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩
  let allSeqs : Finset (List (Fin N_cov)) :=
    (Finset.range (K_steps + 1)).biUnion fun len =>
      (Fintype.piFinset fun _ : Fin len => (Finset.univ : Finset (Fin N_cov))).image List.ofFn
  have hmem_allSeqs : ∀ seq : List (Fin N_cov), seq.length ≤ K_steps → seq ∈ allSeqs := by
    intro seq hlen
    refine Finset.mem_biUnion.mpr ⟨seq.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
    exact Finset.mem_image.mpr ⟨fun k => seq.get k, Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _,
      List.ofFn_get seq⟩
  have htail_zero : Measure.hausdorffMeasure (m : ℝ)
      {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} = 0 := by
    have hcov_tail : {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
        ⋃ (i₀ : Fin N_cov), ⋃ (seq ∈ allSeqs), ⋃ (i : Fin (d + 1)), ⋃ (b : Bool),
          let j_last := seq.getLastD i₀
          let param (z : EuclideanSpace ℝ (Fin (d + 1))) : E × ℝ :=
            (face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)), z (Fin.last d))
          let dom (z : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
            let u := (param z).1; let s := (param z).2
            (x₀, u).1 ∈ Metric.ball x₀ P₀.data.r ∧
            h • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
            (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target ∧
            e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source ∧
            flowDom i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u))) ∧
            let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)))).2
            pv_end.1 ∈ Metric.ball (eC j_last (z_cov j_last)) (P j_last).data.r ∧
            s • pv_end.2 ∈ Metric.ball (0 : E) (P j_last).data.δ ∧
            (P j_last).data.expMap (pv_end.1, s • pv_end.2) ∈ eC j_last '' (P j_last).W
          let f_map (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
            let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z).1)))).2
            (eC j_last).symm ((P j_last).data.expMap (pv_end.1, (param z).2 • pv_end.2))
          f_map '' {z ∈ K_prod | dom z} := by
      rintro x ⟨hdx, u, hmd, horth⟩
      obtain ⟨γ, hγ0, hγ1, hγd, hγ_init⟩ := hmd.2.2
      have hu_pos : 0 < ⟪P₀.G x₀ u, u⟫ := by
        by_contra hle; push Not at hle
        have : gNorm P₀.G x₀ u = 0 := by unfold gNorm; exact Real.sqrt_eq_zero_of_nonpos hle
        linarith [hmd.2.1]
      have hu_sq : ⟪P₀.G x₀ u, u⟫ = 1 := by
        have := gNorm_sq hu_pos.le; rw [hmd.2.1] at this; linarith
      obtain ⟨i₀, hi₀B⟩ := hleb (γ h) (mem_univ _)
      have hη₀_pos : 0 < min h (dist p₀ x - h) := lt_min hh_pos (by linarith)
      have hδ0u_δ : δ₀ • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hδ₀_ε, P₀.data.hε])
      have hhu_δ : h • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hh_δ0, hδ₀_ε, P₀.data.hε])
      have hgh_eq : e₀ (γ h) = P₀.data.expMap (x₀, h • u) := by
        have h1 := hγ_init h ⟨hh_pos.le, le_min hh_δ0.le hdx.le⟩
        have hlam : h / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh_pos.le hδ₀.le, (div_le_one hδ₀).mpr hh_δ0.le⟩
        have hexp : P₀.data.expMap (x₀, h • u) = P₀.data.geod (x₀, δ₀ • u) (projUI (h / δ₀)) := by
          rw [show h • u = (h / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
              (δ₀ • u) hδ0u_δ (h / δ₀) hlam 1]
          congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
        rw [h1, e₀.right_inv (P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) (δ₀ • u) hδ0u_δ _), hexp]
      have hinv_h : h⁻¹ • P₀.data.invMap x₀ (e₀ (γ h)) = u := by
        rw [hgh_eq, P₀.data.hleft_inv x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hhu_δ,
          smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
      let η₀ := min h (dist p₀ x - h)
      have hstep0_1 : (stepP p₀ P₀ (x₀, u)).1 = e₀ (γ h) := hgh_eq.symm
      have hγh_W0 : γ h ∈ P₀.W := hδ₀_W (γ h) (by
        rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ h ⟨hh_pos.le, hdx.le⟩, zero_sub, abs_neg, abs_of_pos hh_pos]
        exact hh_δ0.le)
      have hstep0_t : (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target := by rw [hstep0_1]; exact e₀.map_source (P₀.hW_sub_U hγh_W0).1
      have hstep0_s : e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source := by
        rw [hstep0_1, e₀.left_inv (P₀.hW_sub_U hγh_W0).1]; exact ((P i₀).hW_sub_U (hi₀B (Metric.mem_ball_self hr_leb))).1
      let pv₀ := (eC i₀ (γ h), η₀⁻¹ • (P i₀).data.invMap (eC i₀ (γ h)) (eC i₀ (γ (h + η₀))))
      have htr0_eq : transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)) = pv₀ := by
        apply Prod.ext
        · change eC i₀ (e₀.symm (stepP p₀ P₀ (x₀, u)).1) = eC i₀ (γ h)
          rw [hstep0_1, e₀.left_inv (P₀.hW_sub_U hγh_W0).1]
        · change fderiv ℝ (eC i₀ ∘ e₀.symm) (stepP p₀ P₀ (x₀, u)).1 (stepP p₀ P₀ (x₀, u)).2 = pv₀.2
          rw [hstep0_1]
          let η' := min (δ₀ - h) η₀
          have hη'_pos : 0 < η' := lt_min (by linarith) hη₀_pos
          have hη'_le : η' ≤ η₀ := min_le_right _ _
          have hd_e0 : HasDerivWithinAt (fun s : ℝ => e₀ (γ (h + s))) (stepP p₀ P₀ (x₀, u)).2 (Icc 0 η') 0 := by
            have heq_on : EqOn (fun s : ℝ => e₀ (γ (h + s)))
                (fun s : ℝ => x₀ + intFun (P₀.data.vel (x₀, δ₀ • u)) ((h + s) / δ₀)) (Icc 0 η') := by
              intro s hs
              have hhs_le : h + s ≤ δ₀ := by linarith [hs.2, min_le_left (δ₀ - h) η₀]
              have hhs_d : h + s ≤ dist p₀ x := by linarith [hs.2, min_le_right h (dist p₀ x - h)]
              have hm : (h + s) / δ₀ ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (by linarith [hs.1]) hδ₀.le, (div_le_one hδ₀).mpr hhs_le⟩
              dsimp only; rw [hγ_init (h + s) ⟨by linarith [hs.1], le_min hhs_le hhs_d⟩,
                e₀.right_inv (P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ _),
                P₀.data.hgeod_eq x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ _, projUI_of_mem hm]; rfl
            have hdiv : HasDerivAt (fun s : ℝ => (h + s) / δ₀) δ₀⁻¹ 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add h).div_const δ₀
            have hint : HasDerivAt (intFun (P₀.data.vel (x₀, δ₀ • u))) (P₀.data.vel (x₀, δ₀ • u) (projUI (h / δ₀))) ((h + 0) / δ₀) := by
              simpa using hasDerivAt_intFun_real (P₀.data.vel (x₀, δ₀ • u)) (h / δ₀)
            have hsm := (hint.scomp 0 hdiv).const_add x₀
            have hvel_eq : δ₀⁻¹ • P₀.data.vel (x₀, δ₀ • u) (projUI (h / δ₀)) = (stepP p₀ P₀ (x₀, u)).2 := by
              have hlam : h / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh_pos.le hδ₀.le, (div_le_one hδ₀).mpr hh_δ0.le⟩
              change _ = h⁻¹ • P₀.data.vel (x₀, h • u) 1
              rw [show h • u = (h / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
                P₀.data.hvel_scale x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ (h / δ₀) hlam 1]
              have hpeq : (⟨h / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / δ₀) :=
                Subtype.ext (by simp [projUI_of_mem hlam])
              rw [hpeq, smul_smul]; congr 1; field_simp [hh_pos.ne', hδ₀.ne']
            rw [hvel_eq] at hsm
            exact (by simpa using hsm.hasDerivWithinAt : HasDerivWithinAt _ _ (Icc 0 η') 0).congr
              heq_on (heq_on (left_mem_Icc.mpr hη'_pos.le))
          have hd_ei : HasDerivWithinAt (fun s : ℝ => eC i₀ (γ (h + s))) pv₀.2 (Icc 0 η') 0 := by
            have hball_U_i : ∀ r ∈ Icc h (h + η₀), γ r ∈ (P i₀).U := fun r hr =>
              (P i₀).hW_sub_U (hi₀B (by
                rw [Metric.mem_ball, dist_comm, hγd h ⟨hh_pos.le, hdx.le⟩ r
                  ⟨by linarith [hr.1], by linarith [hr.2, min_le_right h (dist p₀ x - h)]⟩,
                  abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2, min_le_left h (dist p₀ x - h)]))
            have hbU_i := hball_U_i h ⟨le_rfl, by linarith⟩
            have hcU_i := hball_U_i (h + η₀) ⟨by linarith, le_rfl⟩
            have hdist_bc : dist (γ h) (γ (h + η₀)) = η₀ := by
              rw [hγd h ⟨hh_pos.le, hdx.le⟩ (h + η₀) ⟨by linarith, by linarith [min_le_right h (dist p₀ x - h)]⟩,
                abs_of_neg (by linarith)]; ring
            have hbc_ne : γ h ≠ γ (h + η₀) := fun he => by rw [he, dist_self] at hdist_bc; linarith
            let w_i := (P i₀).data.invMap (eC i₀ (γ h)) (eC i₀ (γ (h + η₀)))
            have hpδ_i := Metric.ball_subset_ball (P i₀).data.hr_le_δ hbU_i.2
            have hwδ_i := (P i₀).data.hball_sub_δ _ hbU_i.2 _
              ((P i₀).data.hinv_lt _ hbU_i.2 _ ((P i₀).data.hr_sub_V _ hbU_i.2 _ hcU_i.2).1).le
            have heq_on : EqOn (fun s : ℝ => eC i₀ (γ (h + s)))
                (fun s : ℝ => eC i₀ (γ h) + intFun ((P i₀).data.vel (eC i₀ (γ h), w_i)) (s / η₀)) (Icc 0 η') := by
              intro s hs
              have hs_m : s ∈ Icc 0 η₀ := ⟨hs.1, hs.2.trans hη'_le⟩
              have hrad := (P i₀).hunique_radial hbU_i hcU_i hbc_ne (γ := fun r => γ (h + r))
                (by simp) (by rw [hdist_bc])
                (fun r₁ hr₁ r₂ hr₂ => by
                  rw [hdist_bc] at hr₁ hr₂
                  rw [hγd (h + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2, min_le_right h (dist p₀ x - h)]⟩
                    (h + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2, min_le_right h (dist p₀ x - h)]⟩]; ring_nf)
                (fun r hr => by rw [hdist_bc] at hr; exact hball_U_i (h + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
                s ⟨hs_m.1, by rw [hdist_bc]; exact hs_m.2⟩
              rw [hdist_bc] at hrad
              have hm : s / η₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs_m.1 hη₀_pos.le, (div_le_one hη₀_pos).mpr hs_m.2⟩
              dsimp only; rw [hrad, (eC i₀).right_inv ((P i₀).data.hgeod_mem _ hpδ_i w_i hwδ_i _),
                (P i₀).data.hgeod_eq _ hpδ_i w_i hwδ_i _, projUI_of_mem hm]; rfl
            have hdiv : HasDerivAt (fun s : ℝ => s / η₀) η₀⁻¹ 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).div_const η₀
            have hint : HasDerivAt (intFun ((P i₀).data.vel (eC i₀ (γ h), w_i)))
                ((P i₀).data.vel (eC i₀ (γ h), w_i) 0) (0 / η₀) := by
              rw [zero_div]; exact hasDerivAt_intFun _ 0
            have hv0 : (P i₀).data.vel (eC i₀ (γ h), w_i) 0 = w_i := by
              have := (P i₀).data.hvel_eq _ hpδ_i w_i hwδ_i 0; simpa using this
            rw [hv0] at hint
            exact ((hint.scomp 0 hdiv).const_add _).hasDerivWithinAt.congr
              (fun s hs => by simpa [Function.comp_def] using heq_on hs) (by simpa [Function.comp_def] using heq_on (left_mem_Icc.mpr hη'_pos.le))
          have htr_d : DifferentiableAt ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) := by
            have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) :=
              (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := z_cov i₀) (x' := e₀.symm (e₀ (γ h)))
                (by rw [e₀.left_inv (P₀.hW_sub_U hγh_W0).1]; exact ((P i₀).hW_sub_U (hi₀B (Metric.mem_ball_self hr_leb))).1)).comp (e₀ (γ h))
                ((contMDiffOn_extChartAt_symm p₀).contMDiffAt
                  (by simpa [extChartAt_target] using e₀.open_target.mem_nhds (e₀.map_source (P₀.hW_sub_U hγh_W0).1)))
            exact ((contMDiffAt_iff_contDiffAt.mp hmd).of_le
              (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiableAt one_ne_zero
          have hchain : HasDerivWithinAt (fun s : ℝ => (eC i₀ ∘ e₀.symm) (e₀ (γ (h + s))))
              (fderiv ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) (stepP p₀ P₀ (x₀, u)).2) (Icc 0 η') 0 := by
            have htr_fd : HasFDerivAt (eC i₀ ∘ e₀.symm) (fderiv ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h))) (e₀ (γ (h + 0))) := by
              rw [add_zero]; exact htr_d.hasFDerivAt
            exact htr_fd.comp_hasDerivWithinAt 0 hd_e0
          have heq_c : EqOn (fun s : ℝ => (eC i₀ ∘ e₀.symm) (e₀ (γ (h + s))))
              (fun s : ℝ => eC i₀ (γ (h + s))) (Icc 0 η') := fun s hs => by
            have hhs_le : h + s ≤ δ₀ := by linarith [hs.2, min_le_left (δ₀ - h) η₀]
            have hhs_d : h + s ≤ dist p₀ x := by linarith [hs.2, min_le_right h (dist p₀ x - h)]
            simp [e₀.left_inv (P₀.hW_sub_U (hδ₀_W (γ (h + s)) (by
              rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ (h + s) ⟨by linarith [hs.1], hhs_d⟩,
                zero_sub, abs_neg, abs_of_pos (by linarith [hs.1])]; exact hhs_le))).1]
          exact ((hchain.congr heq_c.symm (heq_c.symm (left_mem_Icc.mpr hη'_pos.le))).derivWithin
            (uniqueDiffOn_Icc hη'_pos 0 (left_mem_Icc.mpr hη'_pos.le))).symm.trans
            (hd_ei.derivWithin (uniqueDiffOn_Icc hη'_pos 0 (left_mem_Icc.mpr hη'_pos.le)))
      have hrem_K : dist p₀ x - h ≤ (K_steps + 1 : ℝ) * h := by
        have hd_le : dist p₀ x ≤ Metric.diam (Set.univ : Set M) :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
        have hceil : Metric.diam (Set.univ : Set M) / h ≤ ⌈Metric.diam (Set.univ : Set M) / h⌉₊ := Nat.le_ceil _
        have hmul : Metric.diam (Set.univ : Set M) ≤ (K_steps : ℝ) * h := by
          have := mul_le_mul_of_nonneg_right hceil hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at this
          exact this.trans (by push_cast [K_steps]; linarith)
        linarith
      obtain ⟨seq, hlen, hdom, hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩ :=
        hflow_ind K_steps i₀ hγd hh_pos.le hdx.le hrem_K hi₀B hη₀_pos
      obtain ⟨i, b, y, hyK, hface_eq⟩ := hface_cov u hu_pos hmd.2.1 horth
      let s_end := dist p₀ x - (h + (seq.length : ℝ) * h)
      let z : EuclideanSpace ℝ (Fin (d + 1)) :=
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun j => y j) s_end)
      have hzK : z ∈ K_prod :=
        ⟨fun j => by
          have : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => z k.castSucc)) j = y j := by
            simp [z, Fin.snoc_castSucc]
          rw [this]; exact hyK j,
         by rw [show z (Fin.last d) = s_end by simp [z, Fin.snoc_last]]; exact ⟨hs0, hsh⟩⟩
      have hzu : face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) = u := by
        simpa [z, Fin.snoc_castSucc] using hface_eq
      have hzs : z (Fin.last d) = s_end := by simp [z, Fin.snoc_last]
      have hfst_eq : (flowFn i₀ seq pv₀).1 = seq.getLastD i₀ := hflow_fst i₀ seq pv₀
      refine mem_iUnion.mpr ⟨i₀, mem_iUnion₂.mpr ⟨seq, hmem_allSeqs seq hlen,
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, z, ⟨hzK, ?_⟩, ?_⟩⟩⟩⟩
      · simp only [hzu, hzs, htr0_eq]
        refine ⟨Metric.mem_ball_self P₀.data.hr, hhu_δ, hstep0_t, hstep0_s, hdom, ?_⟩
        rw [← hfst_eq]
        exact ⟨hr_m, hδ_m, hW_m⟩
      · simp only [hzu, hzs, htr0_eq]
        rw [← hfst_eq, heq_m, hγ1]
    refine le_antisymm ?_ bot_le
    calc Measure.hausdorffMeasure (m : ℝ) _
        ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ i₀ : Fin N_cov, ⋃ seq ∈ allSeqs,
            ⋃ i : Fin (d + 1), ⋃ b : Bool, _) := measure_mono hcov_tail
      _ ≤ ∑' i₀ : Fin N_cov, Measure.hausdorffMeasure (m : ℝ) (⋃ seq ∈ allSeqs,
            ⋃ i : Fin (d + 1), ⋃ b : Bool, _) := measure_iUnion_le _
      _ = 0 := ENNReal.tsum_eq_zero.mpr fun i₀ => le_antisymm (by
          calc Measure.hausdorffMeasure (m : ℝ) (⋃ seq ∈ allSeqs, ⋃ i : Fin (d + 1), ⋃ b : Bool, _)
              ≤ ∑ seq ∈ allSeqs, Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, _) :=
                measure_biUnion_finset_le allSeqs _
            _ = 0 := Finset.sum_eq_zero fun seq _ => le_antisymm (by
                calc Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, _)
                    ≤ ∑' i : Fin (d + 1), Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, _) :=
                      measure_iUnion_le _
                  _ = 0 := ENNReal.tsum_eq_zero.mpr fun i => le_antisymm (by
                      calc Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, _)
                          ≤ ∑' b : Bool, Measure.hausdorffMeasure (m : ℝ) _ := measure_iUnion_le _
                        _ = 0 := ENNReal.tsum_eq_zero.mpr fun b => hpiece_zero i₀ seq i b) bot_le) bot_le) bot_le
  have hsplit : {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
      {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ∪
      {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} := by
    intro x hx; rcases le_or_gt (dist p₀ x) h with h1 | h2
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨h2, hx⟩
  exact le_antisymm ((measure_mono hsplit).trans ((measure_union_le _ _).trans_eq
    (by rw [hbase_zero, htail_zero, add_zero]))) bot_le

end H3Main



section H3Solution

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Two `G`-orthonormal vectors in `Space m` for `m ≥ 2` and a symmetric positive-definite `G`. -/
lemma exists_g_orthonormal_pair {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hsym : ∀ v w, ⟪G v, w⟫ = ⟪G w, v⟫)
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪G v, v⟫) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin m),
      ⟪G u₁, u₁⟫ = 1 ∧ ⟪G u₂, u₂⟫ = 1 ∧ ⟪G u₁, u₂⟫ = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e1 : E := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h0; have := congrArg (fun v : E => v ⟨0, by omega⟩) h0; simp [e0] at this
  have hn1_pos : 0 < √⟪G e0, e0⟫ := Real.sqrt_pos.mpr (hpos e0 he0_ne)
  let u₁ : E := (√⟪G e0, e0⟫)⁻¹ • e0
  have hu1_sq : ⟪G u₁, u₁⟫ = 1 := by
    simp only [u₁, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hnn := (hpos e0 he0_ne).le
    rw [show (√⟪G e0, e0⟫)⁻¹ * ((√⟪G e0, e0⟫)⁻¹ * ⟪G e0, e0⟫) =
      ⟪G e0, e0⟫ / (√⟪G e0, e0⟫) ^ 2 by ring, Real.sq_sqrt hnn, div_self (hpos e0 he0_ne).ne']
  let w : E := e1 - ⟪G e1, u₁⟫ • u₁
  have hw_orth : ⟪G u₁, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hu1_sq, mul_one]
    rw [hsym u₁ e1]; ring
  have hw_ne : w ≠ 0 := by
    intro h0
    have he1_eq : e1 = ⟪G e1, u₁⟫ • u₁ := sub_eq_zero.mp h0
    have h1 := congrArg (fun v : E => v ⟨1, by omega⟩) he1_eq
    have h1' : (1 : ℝ) = 0 := by
      have he : e1.ofLp ⟨1, by omega⟩ = 1 := by simp [e1]
      have h0' : u₁.ofLp ⟨1, by omega⟩ = 0 := by
        change (√⟪G e0, e0⟫)⁻¹ * e0.ofLp ⟨1, by omega⟩ = 0
        have : e0.ofLp ⟨1, by omega⟩ = 0 := by simp [e0]
        rw [this, mul_zero]
      rw [he, PiLp.smul_apply, smul_eq_mul, h0', mul_zero] at h1
      exact h1
    norm_num at h1'
  have hn2_pos : 0 < √⟪G w, w⟫ := Real.sqrt_pos.mpr (hpos w hw_ne)
  let u₂ : E := (√⟪G w, w⟫)⁻¹ • w
  have hu2_sq : ⟪G u₂, u₂⟫ = 1 := by
    simp only [u₂, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hnn := (hpos w hw_ne).le
    rw [show (√⟪G w, w⟫)⁻¹ * ((√⟪G w, w⟫)⁻¹ * ⟪G w, w⟫) =
      ⟪G w, w⟫ / (√⟪G w, w⟫) ^ 2 by ring, Real.sq_sqrt hnn, div_self (hpos w hw_ne).ne']
  have hu12 : ⟪G u₁, u₂⟫ = 0 := by simp [u₂, inner_smul_right, hw_orth]
  exact ⟨u₁, u₂, hu1_sq, hu2_sq, hu12⟩

set_option maxHeartbeats 1200000 in
/-- Main proof of `OMA.R_mo_437584_R1.H3`. -/
theorem H3_proof : OMA.R_mo_437584_R1.H3 := by
  intro m M _ _ _ _ _ _ _ _ _ _ hm μ InArc score
  let E := EuclideanSpace ℝ (Fin m)
  have : Nonempty M := inferInstance
  have : IsFiniteMeasure μ := isFiniteMeasure_hausdorff_manifold
  have hμ_sing : ∀ x : M, μ {x} = 0 := fun x =>
    (Measure.hausdorffMeasure_zero_or_top (by positivity : (0 : ℝ) < m) {x}).resolve_right
      (by simp [Measure.hausdorffMeasure_zero_singleton])
  let p₀ : M := Classical.arbitrary M
  let P₀ : ChartPkg m M p₀ := (exists_chartPkg m M p₀).some
  let e₀ := chartAt E p₀
  let x₀ : E := e₀ p₀
  have hx₀Ω : x₀ ∈ e₀.target := e₀.map_source (mem_chart_source E p₀)
  let G₀ : E →L[ℝ] E := P₀.G x₀
  have hG₀_sym : ∀ v w : E, ⟪G₀ v, w⟫ = ⟪G₀ w, v⟫ := P₀.hG_sym x₀ hx₀Ω
  have hG₀_pos : ∀ v : E, v ≠ 0 → 0 < ⟪G₀ v, v⟫ := P₀.hG_pos x₀ hx₀Ω
  obtain ⟨r_w, hr_w, hball_W₀⟩ := Metric.isOpen_iff.mp P₀.hW_open p₀ P₀.hz_W
  let δ₀ : ℝ := min (r_w / 2) (P₀.data.ε / 4)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr_w) (by linarith [P₀.data.hε])
  have hδ₀_W : ∀ y : M, dist p₀ y ≤ δ₀ → y ∈ P₀.W := fun y hy =>
    hball_W₀ (by rw [Metric.mem_ball, dist_comm]; linarith [min_le_left (r_w / 2) (P₀.data.ε / 4)])
  have hδ₀_ε : δ₀ < P₀.data.ε / 2 :=
    (min_le_right _ _).trans_lt (by linarith [P₀.data.hε])
  have hx₀_r : x₀ ∈ Metric.ball x₀ P₀.data.r := Metric.mem_ball_self P₀.data.hr
  have hx₀_δ : x₀ ∈ Metric.ball x₀ P₀.data.δ := Metric.ball_subset_ball P₀.data.hr_le_δ hx₀_r
  have hunit_δ : ∀ u : E, gNorm P₀.G x₀ u ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ δ₀ →
      t • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
      ⟪G₀ (t • u), t • u⟫ < (P₀.data.ε / 2) ^ 2 := by
    intro u hu t ht0 htδ
    have hsq : ⟪G₀ u, u⟫ ≤ 1 := by
      have hnn := gNorm_nonneg_of_pos hG₀_pos u
      have := gNorm_sq hnn; have hg0 := gNorm_nonneg P₀.G x₀ u; nlinarith
    have hlt : ⟪G₀ (t • u), t • u⟫ < (P₀.data.ε / 2) ^ 2 := by
      rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
      have : t * (t * ⟪G₀ u, u⟫) ≤ t ^ 2 := by nlinarith
      nlinarith
    exact ⟨P₀.data.hball_sub_δ x₀ hx₀_r _ (hlt.le.trans (by nlinarith [P₀.data.hε])), hlt⟩
  have hmin_has_dir : ∀ {x : M} (hx : x ≠ p₀) {γ : ℝ → M},
      γ 0 = p₀ → γ (dist p₀ x) = x →
      (∀ s ∈ Icc 0 (dist p₀ x), ∀ t ∈ Icc 0 (dist p₀ x), dist (γ s) (γ t) = |s - t|) →
      ∃ u : E, gNorm P₀.G x₀ u = 1 ∧
        ∀ t ∈ Icc 0 (min δ₀ (dist p₀ x)),
          γ t = e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (t / δ₀))) := by
    intro x hx γ hγ0 hγ1 hγd
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx.symm
    let t₁ := min δ₀ (dist p₀ x)
    have ht₁_pos : 0 < t₁ := lt_min hδ₀ hd_pos
    have ht₁_le_d : t₁ ≤ dist p₀ x := min_le_right _ _
    have ht₁_le_δ : t₁ ≤ δ₀ := min_le_left _ _
    have hγ_U : ∀ t ∈ Icc 0 t₁, γ t ∈ P₀.U := fun t ht =>
      P₀.hW_sub_U (hδ₀_W (γ t) (by
        rw [← hγ0, hγd 0 ⟨le_rfl, hd_pos.le⟩ t ⟨ht.1, ht.2.trans ht₁_le_d⟩,
          zero_sub, abs_neg, abs_of_nonneg ht.1]
        exact ht.2.trans ht₁_le_δ))
    have hd_b1 : dist p₀ (γ t₁) = t₁ := by
      rw [← hγ0, hγd 0 ⟨le_rfl, hd_pos.le⟩ t₁ ⟨ht₁_pos.le, ht₁_le_d⟩,
        zero_sub, abs_neg, abs_of_pos ht₁_pos]
    have hb1_ne : p₀ ≠ γ t₁ := fun he => ht₁_pos.ne' (by rw [← hd_b1, he, dist_self])
    let w₁ := P₀.data.invMap x₀ (e₀ (γ t₁))
    have hgn_w1 : gNorm P₀.G x₀ w₁ = t₁ := by
      rw [← hd_b1]; exact (P₀.hdist_of_U p₀ P₀.hz_U (γ t₁) (hγ_U t₁ ⟨ht₁_pos.le, le_rfl⟩)).1.symm
    let u : E := t₁⁻¹ • w₁
    have hgn_u : gNorm P₀.G x₀ u = 1 := by
      simp only [u, gNorm_smul, abs_of_pos (inv_pos.mpr ht₁_pos), hgn_w1, inv_mul_cancel₀ ht₁_pos.ne']
    have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
    refine ⟨u, hgn_u, fun t ht => ?_⟩
    have hrad := P₀.hunique_radial P₀.hz_U (hγ_U t₁ ⟨ht₁_pos.le, le_rfl⟩) hb1_ne
      hγ0 (by rw [hd_b1])
      (fun s hs r hr => by rw [hd_b1] at hs hr; exact hγd s ⟨hs.1, hs.2.trans ht₁_le_d⟩ r ⟨hr.1, hr.2.trans ht₁_le_d⟩)
      (fun s hs => by rw [hd_b1] at hs; exact hγ_U s hs)
      t (by rw [hd_b1]; exact ht)
    rw [hd_b1] at hrad
    have hlam : t₁ / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₁_pos.le hδ₀.le, (div_le_one hδ₀).mpr ht₁_le_δ⟩
    have hsm : w₁ = (t₁ / δ₀) • (δ₀ • u) := by
      simp only [u, smul_smul, show t₁ / δ₀ * (δ₀ * t₁⁻¹) = 1 by field_simp [hδ₀.ne', ht₁_pos.ne'], one_smul]
    have ht_lam : t / t₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 ht₁_pos.le, (div_le_one ht₁_pos).mpr ht.2⟩
    have ht_δ : t / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hδ₀.le, (div_le_one hδ₀).mpr (ht.2.trans ht₁_le_δ)⟩
    have hgeod_sc : P₀.data.geod (x₀, w₁) (projUI (t / t₁)) = P₀.data.geod (x₀, δ₀ • u) (projUI (t / δ₀)) := by
      rw [hsm, P₀.data.hscale x₀ hx₀_δ (δ₀ • u) hδu_δ (t₁ / δ₀) hlam (projUI (t / t₁))]
      congr 1; exact Subtype.ext (by
        simp [projUI_of_mem ht_lam, projUI_of_mem ht_δ]; field_simp [hδ₀.ne', ht₁_pos.ne'])
    rw [hrad, hgeod_sc]
  have hminDir_closed : ∀ {r : ℝ} (hr : 0 < r) {xn : ℕ → M} {un : ℕ → E} {x : M} {u : E},
      (∀ n, r ≤ dist p₀ (xn n)) → (∀ n, MinDir p₀ P₀ δ₀ (xn n) (un n)) →
      Tendsto xn atTop (𝓝 x) → Tendsto un atTop (𝓝 u) →
      MinDir p₀ P₀ δ₀ x u := by
    intro r hr xn un x u hrx hmd hxn hun
    have hx_ge : r ≤ dist p₀ x :=
      ge_of_tendsto (tendsto_const_nhds.dist hxn) (Eventually.of_forall hrx)
    have hx_ne : x ≠ p₀ := fun he => by rw [he, dist_self] at hx_ge; linarith
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx_ne.symm
    have hgn_u : gNorm P₀.G x₀ u = 1 := by
      have hc : Continuous (fun v : E => gNorm P₀.G x₀ v) := by
        unfold gNorm; exact Real.continuous_sqrt.comp ((G₀.continuous).inner continuous_id)
      exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hun)
        (by exact tendsto_const_nhds.congr fun n => ((hmd n).2.1).symm)
    choose γn hγn0 hγn1 hγnd hγni using fun n => (hmd n).2.2
    let L : ℝ := Metric.diam (Set.univ : Set M)
    have hL_nn : 0 ≤ L := Metric.diam_nonneg
    have hdn_le : ∀ n, dist p₀ (xn n) ≤ L := fun n =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    let gT (n : ℕ) (s : ℝ) : M := γn n (s * dist p₀ (xn n))
    have hgT_lip : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT n s) (gT n t) ≤ L * |s - t| := by
      intro n s hs t ht
      have hdn := dist_nonneg (x := p₀) (y := xn n)
      have h1 := hγnd n (s * dist p₀ (xn n)) ⟨mul_nonneg hs.1 hdn, by nlinarith [hs.2]⟩
        (t * dist p₀ (xn n)) ⟨mul_nonneg ht.1 hdn, by nlinarith [ht.2]⟩
      rw [h1, ← sub_mul, abs_mul, abs_of_nonneg hdn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdn_le n) (abs_nonneg _)
    obtain ⟨φ, hφ_mono, gT_lim, hgT_tend, _⟩ := exists_subseq_lipschitz hL_nn gT hgT_lip
    have hdn_tend : Tendsto (fun k => dist p₀ (xn (φ k))) atTop (𝓝 (dist p₀ x)) :=
      (tendsto_const_nhds.dist hxn).comp hφ_mono.tendsto_atTop
    let γ_lim : ℝ → M := fun t => gT_lim (t / dist p₀ x)
    refine ⟨hx_ne, hgn_u, γ_lim, ?_, ?_, ?_, ?_⟩
    · have h0 := hgT_tend 0 (left_mem_Icc.mpr zero_le_one)
      have h0eq : ∀ k, gT (φ k) 0 = p₀ := fun k => by simp [gT, hγn0]
      simpa [γ_lim, zero_div] using tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun k => (h0eq k).symm)
    · have h1 := hgT_tend 1 (right_mem_Icc.mpr zero_le_one)
      have h1eq : ∀ k, gT (φ k) 1 = xn (φ k) := fun k => by simp [gT, hγn1]
      simpa [γ_lim, div_self hd_pos.ne'] using tendsto_nhds_unique h1 ((hxn.comp hφ_mono.tendsto_atTop).congr fun k => (h1eq k).symm)
    · intro s hs t ht
      have hs' : s / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
      have ht' : t / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).mpr ht.2⟩
      have hlhs := (hgT_tend (s / dist p₀ x) hs').dist (hgT_tend (t / dist p₀ x) ht')
      have hrhs : Tendsto (fun k => dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (t / dist p₀ x)))
          atTop (𝓝 |s - t|) := by
        have hEq : ∀ k, dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (t / dist p₀ x)) =
            |(s - t) / dist p₀ x| * dist p₀ (xn (φ k)) := fun k => by
          have hdn := dist_nonneg (x := p₀) (y := xn (φ k))
          rw [hγnd (φ k) _ ⟨mul_nonneg hs'.1 hdn, by nlinarith [hs'.2]⟩ _ ⟨mul_nonneg ht'.1 hdn, by nlinarith [ht'.2]⟩,
            ← sub_mul, abs_mul, abs_of_nonneg hdn, ← sub_div]
        have hh := hdn_tend.const_mul |(s - t) / dist p₀ x|
        rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hh
        exact hh.congr fun k => by rw [hEq k, abs_div, abs_of_pos hd_pos]
      exact tendsto_nhds_unique hlhs hrhs
    · intro t ht
      have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
      have hgeod_cont : ContinuousAt (fun v : E => P₀.data.geod (x₀, v)) (δ₀ • u) := by
        have hvc := (P₀.data.hvel_c1_joint x₀ hx₀_δ (δ₀ • u) hδu_δ).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
        refine Metric.continuousAt_iff.mpr fun ε hε => ?_
        obtain ⟨δv, hδv, hbd⟩ := Metric.continuousAt_iff.mp hvc (ε / 2) (half_pos hε)
        have hrem_δ : 0 < P₀.data.δ - ‖δ₀ • u‖ := by
          have : ‖δ₀ • u‖ < P₀.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hδu_δ
          linarith
        refine ⟨min δv (P₀.data.δ - ‖δ₀ • u‖), lt_min hδv hrem_δ, fun v hv => ?_⟩
        have hv_δ : v ∈ Metric.ball (0 : E) P₀.data.δ := by
          rw [Metric.mem_ball, dist_zero_right]
          have hlt : ‖v - δ₀ • u‖ < P₀.data.δ - ‖δ₀ • u‖ := by
            rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hv).trans_le (min_le_right _ _)
          linarith [norm_sub_norm_le v (δ₀ • u)]
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun τ => ?_) (half_lt_self hε)
        change ‖P₀.data.geod (x₀, v) τ - P₀.data.geod (x₀, δ₀ • u) τ‖ ≤ ε / 2
        rw [P₀.data.hgeod_eq x₀ hx₀_δ v hv_δ τ, P₀.data.hgeod_eq x₀ hx₀_δ (δ₀ • u) hδu_δ τ,
          add_sub_add_left_eq_sub]
        have hsub_i := (intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (τ : ℝ)) (μ := MeasureTheory.volume)
            (f := fun s : ℝ => P₀.data.vel (x₀, v) (projUI s))
            (g := fun s : ℝ => P₀.data.vel (x₀, δ₀ • u) (projUI s))
            ((P₀.data.vel (x₀, v)).continuous.comp continuous_projUI |>.intervalIntegrable _ _)
            ((P₀.data.vel (x₀, δ₀ • u)).continuous.comp continuous_projUI |>.intervalIntegrable _ _)).symm
        rw [hsub_i]
        have hvn : ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ < ε / 2 := by
          rw [← dist_eq_norm]; exact hbd (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
        calc ‖∫ s in (0 : ℝ)..(τ : ℝ), (P₀.data.vel (x₀, v) (projUI s) - P₀.data.vel (x₀, δ₀ • u) (projUI s))‖
            ≤ ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ * |(τ : ℝ) - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
                ContinuousMap.norm_coe_le_norm (P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)) (projUI s)
          _ ≤ ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ * 1 := by
              gcongr; rw [sub_zero, abs_of_nonneg τ.2.1]; exact τ.2.2
          _ ≤ ε / 2 := by linarith
      have hfor_lt : ∀ s ∈ Ico 0 (min δ₀ (dist p₀ x)),
          γ_lim s = e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀))) := by
        intro s hs
        have hs_lt_d : s < dist p₀ x := hs.2.trans_le (min_le_right _ _)
        have hs_le_δ : s ≤ δ₀ := hs.2.le.trans (min_le_left _ _)
        have h1 := hgT_tend (s / dist p₀ x) ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs_lt_d.le⟩
        have hev_le : ∀ᶠ k in atTop, s ≤ dist p₀ (xn (φ k)) :=
          hdn_tend.eventually (Ici_mem_nhds hs_lt_d)
        have hdiff : Tendsto (fun k => dist (γn (φ k) s) (gT (φ k) (s / dist p₀ x))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa [div_mul_cancel₀ _ hd_pos.ne'] using ((tendsto_const_nhds (x := s)).sub (hdn_tend.const_mul (s / dist p₀ x))).abs)
            (Eventually.of_forall fun _ => dist_nonneg) ?_
          filter_upwards [hev_le] with k hk
          exact (hγnd (φ k) s ⟨hs.1, hk⟩ _ ⟨mul_nonneg (div_nonneg hs.1 hd_pos.le) dist_nonneg,
            by exact mul_le_of_le_one_left dist_nonneg ((div_le_one hd_pos).mpr hs_lt_d.le)⟩).le
        have hlim_γs : Tendsto (fun k => γn (φ k) s) atTop (𝓝 (γ_lim s)) :=
          tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
            tendsto_const_nhds (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp h1))
            (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun k => dist_triangle _ _ _))
        have hlim_rhs : Tendsto (fun k => e₀.symm (P₀.data.geod (x₀, δ₀ • un (φ k)) (projUI (s / δ₀))))
            atTop (𝓝 (e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀))))) := by
          have hev_ev := (evalCM (E := E) (projUI (s / δ₀))).continuous.continuousAt.tendsto.comp
            (hgeod_cont.tendsto.comp ((hun.comp hφ_mono.tendsto_atTop).const_smul δ₀))
          exact (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
            (P₀.data.hgeod_mem x₀ hx₀_δ (δ₀ • u) hδu_δ _))).tendsto.comp hev_ev
        have heq_ev : (fun k => γn (φ k) s) =ᶠ[atTop]
            (fun k => e₀.symm (P₀.data.geod (x₀, δ₀ • un (φ k)) (projUI (s / δ₀)))) := by
          filter_upwards [hev_le] with k hk
          exact hγni (φ k) s ⟨hs.1, le_min hs_le_δ hk⟩
        exact tendsto_nhds_unique hlim_γs (hlim_rhs.congr' heq_ev.symm)
      rcases ht.2.eq_or_lt with hteq | htlt
      · let tm : ℕ → ℝ := fun k => t * (1 - 1 / ((k : ℝ) + 2))
        have htm_mem : ∀ k, tm k ∈ Ico 0 (min δ₀ (dist p₀ x)) := fun k => by
          have hpos_m : 0 < min δ₀ (dist p₀ x) := lt_min hδ₀ hd_pos
          have hf1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            linarith
          have hf2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
          dsimp only [tm]; rw [hteq]
          exact ⟨by nlinarith, by nlinarith⟩
        have htm_tend : Tendsto tm atTop (𝓝 t) := by
          have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
              change 1 / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2); push_cast; ring
          simpa [tm] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul t
        have hγ_c : ContinuousOn γ_lim (Icc 0 (dist p₀ x)) :=
          (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs r hr => by
            have hs' : s / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
            have hr' : r / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hd_pos.le, (div_le_one hd_pos).mpr hr.2⟩
            have hlhs := (hgT_tend (s / dist p₀ x) hs').dist (hgT_tend (r / dist p₀ x) hr')
            have hrhs : Tendsto (fun k => dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (r / dist p₀ x)))
                atTop (𝓝 |s - r|) := by
              have hEq : ∀ k, dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (r / dist p₀ x)) =
                  |(s - r) / dist p₀ x| * dist p₀ (xn (φ k)) := fun k => by
                have hdn := dist_nonneg (x := p₀) (y := xn (φ k))
                rw [hγnd (φ k) _ ⟨mul_nonneg hs'.1 hdn, by nlinarith [hs'.2]⟩ _ ⟨mul_nonneg hr'.1 hdn, by nlinarith [hr'.2]⟩,
                  ← sub_mul, abs_mul, abs_of_nonneg hdn, ← sub_div]
              have hh := hdn_tend.const_mul |(s - r) / dist p₀ x|
              rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hh
              exact hh.congr fun k => by rw [hEq k, abs_div, abs_of_pos hd_pos]
            simp [γ_lim, tendsto_nhds_unique hlhs hrhs, Real.dist_eq]).continuousOn
        have hl := (hγ_c.continuousWithinAt ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htm_tend
            (Eventually.of_forall fun k => ⟨(htm_mem k).1, (htm_mem k).2.le.trans (min_le_right _ _)⟩))
        have hr_c : ContinuousAt (fun s : ℝ => e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀)))) t :=
          (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
            (P₀.data.hgeod_mem x₀ hx₀_δ (δ₀ • u) hδu_δ _))).comp
            (f := fun s : ℝ => P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀)))
            (((P₀.data.geod (x₀, δ₀ • u)).continuous.comp
              (continuous_projUI.comp (continuous_id.div_const δ₀))).continuousAt)
        exact tendsto_nhds_unique hl ((hr_c.tendsto.comp htm_tend).congr fun k => (hfor_lt (tm k) (htm_mem k)).symm)
      · exact hfor_lt t ⟨ht.1, htlt⟩
  classical
  let U_uniq : Set M := {x : M | x ≠ p₀ ∧ ∃! u : E, MinDir p₀ P₀ δ₀ x u}
  let v₀ : M → E := fun x =>
    if h : x ∈ U_uniq then h.2.choose else 0
  have hv₀_spec : ∀ {x : M}, x ∈ U_uniq → MinDir p₀ P₀ δ₀ x (v₀ x) := fun hx => by
    simp only [v₀, hx, ↓reduceDIte]; exact hx.2.choose_spec.1
  have hv₀_uniq : ∀ {x : M} {u : E}, x ∈ U_uniq → MinDir p₀ P₀ δ₀ x u → u = v₀ x := fun {x} {u} hx hu => by
    simp only [v₀, hx, ↓reduceDIte]; exact hx.2.choose_spec.2 u hu
  have hU_uniq_meas : MeasurableSet U_uniq := by
    let B (n : ℕ) : Set M := {x : M | (1 / (n + 1 : ℝ)) ≤ dist p₀ x ∧
      ∃ u₁ u₂ : E, MinDir p₀ P₀ δ₀ x u₁ ∧ MinDir p₀ P₀ δ₀ x u₂ ∧ (1 / (n + 1 : ℝ)) ≤ ‖u₁ - u₂‖}
    have hB_closed : ∀ n, IsClosed (B n) := by
      intro n
      refine isSeqClosed_iff_isClosed.mp fun xn x hxn hxt => ?_
      have hx_ge : (1 / (n + 1 : ℝ)) ≤ dist p₀ x :=
        ge_of_tendsto (tendsto_const_nhds.dist hxt) (Eventually.of_forall fun k => (hxn k).1)
      choose u1 u2 hmd1 hmd2 hsep using fun k => (hxn k).2
      have hS_compact : IsCompact {u : E | gNorm P₀.G x₀ u = 1} := by
        obtain ⟨r_m, hr_m, m_lo, hm_lo, _, _, hcb_m, hbounds⟩ :=
          metricOp_bounds_on_ball hx₀Ω e₀.open_target P₀.hG_smooth.continuousOn P₀.hG_pos
        have hcl : IsClosed {u : E | gNorm P₀.G x₀ u = 1} :=
          isClosed_eq (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)) continuous_const
        have hsub : {u : E | gNorm P₀.G x₀ u = 1} ⊆ Metric.closedBall (0 : E) (√m_lo)⁻¹ := by
          intro u hu
          rw [Metric.mem_closedBall, dist_zero_right]
          have hlow := (hbounds x₀ (Metric.mem_closedBall_self hr_m.le) u).1
          have hsq : ⟪G₀ u, u⟫ = 1 := by
            have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos u); rw [hu] at this; linarith
          have h1 : m_lo * ‖u‖ ^ 2 ≤ 1 := by have hG_eq : G₀ u = P₀.G x₀ u := rfl; rw [← hG_eq] at hlow; linarith
          have h2 : √m_lo * ‖u‖ ≤ 1 := by
            have := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg u), Real.sqrt_one] at this
          exact le_of_mul_le_mul_left (by simpa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_lo).ne'] using h2) (Real.sqrt_pos.mpr hm_lo)
        exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
      obtain ⟨v1, -, φ1, hφ1, hv1⟩ := hS_compact.tendsto_subseq (fun k => (hmd1 k).2.1)
      obtain ⟨v2, -, φ2, hφ2, hv2⟩ := hS_compact.tendsto_subseq (fun k => (hmd2 (φ1 k)).2.1)
      have hmd1_lim := hminDir_closed (by positivity) (fun k => (hxn (φ1 (φ2 k))).1)
        (fun k => hmd1 (φ1 (φ2 k))) (hxt.comp (hφ1.comp hφ2).tendsto_atTop) (hv1.comp hφ2.tendsto_atTop)
      have hmd2_lim := hminDir_closed (by positivity) (fun k => (hxn (φ1 (φ2 k))).1)
        (fun k => hmd2 (φ1 (φ2 k))) (hxt.comp (hφ1.comp hφ2).tendsto_atTop) hv2
      have hsep_lim : (1 / (n + 1 : ℝ)) ≤ ‖v1 - v2‖ :=
        ge_of_tendsto ((hv1.comp hφ2.tendsto_atTop).sub hv2 |>.norm)
          (Eventually.of_forall fun k => hsep (φ1 (φ2 k)))
      exact ⟨hx_ge, v1, v2, hmd1_lim, hmd2_lim, hsep_lim⟩
    have hEq : U_uniq = {p₀}ᶜ \ ⋃ n : ℕ, B n := by
      ext x; constructor
      · rintro ⟨hxne, u, _, hu_uniq⟩
        refine ⟨hxne, ?_⟩
        simp only [mem_iUnion, B, mem_ofPred_eq, not_exists, not_and, not_le]
        intro n _ u1 u2 h1 h2
        rw [hu_uniq u1 h1, hu_uniq u2 h2, sub_self, norm_zero]; positivity
      · rintro ⟨hxne, hnotB⟩
        refine ⟨hxne, ?_⟩
        obtain ⟨γ, hγ0, hγ1, hγd⟩ := exists_min_curve (m := m) p₀ x
        obtain ⟨u, hgn_u, hinit⟩ := hmin_has_dir hxne hγ0 hγ1 hγd
        refine ⟨u, ⟨hxne, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, fun u' hu' => ?_⟩
        by_contra hne
        have hpos1 : 0 < dist p₀ x := dist_pos.mpr (Ne.symm hxne)
        have hpos2 : 0 < ‖u' - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hpos1 hpos2)
        apply hnotB
        exact mem_iUnion.mpr ⟨n, (hn.trans_le (min_le_left _ _)).le, u', u, hu',
          ⟨hxne, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, (hn.trans_le (min_le_right _ _)).le⟩
    rw [hEq]
    exact (isClosed_singleton.measurableSet.compl).diff (MeasurableSet.iUnion fun n => (hB_closed n).measurableSet)
  have hv₀_contOn : ContinuousOn v₀ U_uniq := by
    intro x hx
    rw [ContinuousWithinAt, Filter.tendsto_def]
    intro s hs
    by_contra hnot
    have hseq : ∃ xn : ℕ → M, (∀ n, xn n ∈ U_uniq) ∧ Tendsto xn atTop (𝓝 x) ∧ (∀ n, v₀ (xn n) ∉ s) := by
      have : ∀ n : ℕ, ∃ y ∈ U_uniq, dist y x < 1 / (n + 1 : ℝ) ∧ v₀ y ∉ s := fun n => by
        by_contra h; push Not at h
        apply hnot
        exact mem_nhdsWithin.mpr ⟨Metric.ball x (1 / (n + 1 : ℝ)), Metric.isOpen_ball,
          Metric.mem_ball_self (by positivity), fun y hy => h y hy.2 hy.1⟩
      choose xn hxnU hxnd hxns using this
      exact ⟨xn, hxnU, Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun k hk => (hxnd k).trans_le (by
          have : (N : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
          exact (one_div_le_one_div (by positivity) (by positivity)).mpr this |>.trans hN.le)⟩, hxns⟩
    obtain ⟨xn, hxnU, hxt, hxns⟩ := hseq
    have hS_compact : IsCompact {u : E | gNorm P₀.G x₀ u = 1} := by
      obtain ⟨r_m, hr_m, m_lo, hm_lo, _, _, _, hbounds⟩ :=
        metricOp_bounds_on_ball hx₀Ω e₀.open_target P₀.hG_smooth.continuousOn P₀.hG_pos
      have hcl : IsClosed {u : E | gNorm P₀.G x₀ u = 1} :=
        isClosed_eq (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)) continuous_const
      have hsub : {u : E | gNorm P₀.G x₀ u = 1} ⊆ Metric.closedBall (0 : E) (√m_lo)⁻¹ := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        have hlow := (hbounds x₀ (Metric.mem_closedBall_self hr_m.le) u).1
        have hsq : ⟪G₀ u, u⟫ = 1 := by
          have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos u); rw [hu] at this; linarith
        have h2 : √m_lo * ‖u‖ ≤ 1 := by
          have := Real.sqrt_le_sqrt (show m_lo * ‖u‖ ^ 2 ≤ 1 by have hG_eq : G₀ u = P₀.G x₀ u := rfl; rw [← hG_eq] at hlow; linarith)
          rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg u), Real.sqrt_one] at this
        exact le_of_mul_le_mul_left (by simpa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_lo).ne'] using h2) (Real.sqrt_pos.mpr hm_lo)
      exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
    obtain ⟨u, -, φ, hφ, hu_tend⟩ := hS_compact.tendsto_subseq (fun k => (hv₀_spec (hxnU k)).2.1)
    have hdx_pos : 0 < dist p₀ x := dist_pos.mpr hx.1.symm
    have hev_ge : ∀ᶠ k in atTop, dist p₀ x / 2 ≤ dist p₀ (xn (φ k)) :=
      ((tendsto_const_nhds.dist hxt).comp hφ.tendsto_atTop).eventually
        (Ici_mem_nhds (by linarith))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_ge
    have hmd_u := hminDir_closed (half_pos hdx_pos) (fun k => hK (k + K) (by omega))
      (fun k => hv₀_spec (hxnU (φ (k + K))))
      ((hxt.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat K))
      (hu_tend.comp (tendsto_add_atTop_nat K))
    have hu_eq : u = v₀ x := hv₀_uniq hx hmd_u
    rw [hu_eq] at hu_tend
    obtain ⟨k, hk⟩ := (hu_tend.eventually hs).exists
    exact hxns (φ k) hk
  have hv₀_meas : Measurable v₀ := by
    refine measurable_of_isOpen fun s hs => ?_
    have hsplit : v₀ ⁻¹' s = (U_uniq ∩ v₀ ⁻¹' s) ∪ (U_uniqᶜ ∩ v₀ ⁻¹' s) := by
      ext x; by_cases hx : x ∈ U_uniq <;> simp [hx]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.mp (hs.preimage (continuousOn_iff_continuous_domRestrict.mp hv₀_contOn))
      have hEq' : U_uniq ∩ v₀ ⁻¹' s = U_uniq ∩ O := by
        ext x; constructor
        · rintro ⟨hx, hxs⟩
          have : (⟨x, hx⟩ : U_uniq) ∈ Subtype.val ⁻¹' O := by rwa [hEq]
          exact ⟨hx, this⟩
        · rintro ⟨hx, hxO⟩
          have : (⟨x, hx⟩ : U_uniq) ∈ (U_uniq.domRestrict v₀) ⁻¹' s := by rw [← hEq]; exact hxO
          exact ⟨hx, this⟩
      rw [hEq']; exact hU_uniq_meas.inter hO.measurableSet
    · by_cases h0 : (0 : E) ∈ s
      · have hEq : U_uniqᶜ ∩ v₀ ⁻¹' s = U_uniqᶜ := by
          ext x; constructor
          · exact And.left
          · intro hx; refine ⟨hx, ?_⟩; change (if h : x ∈ U_uniq then _ else (0 : E)) ∈ s; rw [dif_neg hx]; exact h0
        rw [hEq]; exact hU_uniq_meas.compl
      · have hEq : U_uniqᶜ ∩ v₀ ⁻¹' s = ∅ := by
          ext x; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨hx, hxs⟩; simp [v₀, hx] at hxs; exact h0 hxs
        rw [hEq]; exact MeasurableSet.empty
  have hμ_U_uniq_compl : μ U_uniqᶜ = 0 := by
    let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
    obtain ⟨S_cov, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
      (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
    have hlocal_uniq : ∀ z : M, μ ((pkg z).W ∩ U_uniqᶜ) = 0 := by
      intro z
      let Pz := pkg z
      let ez := chartAt E z
      let g_z : E → ℝ := fun y => dist p₀ (ez.symm y)
      have hlip_g : LipschitzOnWith Pz.C_lip g_z (ez '' Pz.W) :=
        LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
          change |dist p₀ (ez.symm a) - dist p₀ (ez.symm b)| ≤ (Pz.C_lip : ℝ) * dist a b
          have h1 : |dist p₀ (ez.symm a) - dist p₀ (ez.symm b)| ≤ dist (ez.symm a) (ez.symm b) := by
            rw [dist_comm p₀, dist_comm p₀]; exact abs_dist_sub_le _ _ _
          exact h1.trans (Pz.hlip_symm.dist_le_mul a ha b hb)
      obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ := hlip_g.extend_real
      have hdiff_ae : ∀ᵐ y ∂(Measure.hausdorffMeasure (m : ℝ) : Measure E), DifferentiableAt ℝ g_ext y := by
        have hq : ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E),
            DifferentiableAt ℝ g_ext y := hg_ext_lip.ae_differentiableAt
        rwa [finrank_euclideanSpace_fin] at hq
      have hW_img_open : IsOpen (ez '' Pz.W) := by
        have hEq : ez '' Pz.W = ez.target ∩ ez.symm ⁻¹' Pz.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨ez.map_source (Pz.hW_sub_U hw).1, by change ez.symm (ez w) ∈ Pz.W; rwa [ez.left_inv (Pz.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨ez.symm y, hw, ez.right_inv hy⟩
        rw [hEq]; exact ez.continuousOn_symm.isOpen_inter_preimage ez.open_target Pz.hW_open
      let N_euc : Set E := ez '' Pz.W ∩ {y : E | ¬ DifferentiableAt ℝ g_ext y}
      have hN_zero : Measure.hausdorffMeasure (m : ℝ) N_euc = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans_eq (ae_iff.mp hdiff_ae)) bot_le
      have hsub : Pz.W ∩ U_uniqᶜ ⊆ {p₀} ∪ ez.symm '' N_euc := by
        intro x ⟨hxW, hxnot⟩
        by_cases hxp : x = p₀
        · exact Or.inl hxp
        right
        refine ⟨ez x, ⟨mem_image_of_mem ez hxW, ?_⟩, ez.left_inv (Pz.hW_sub_U hxW).1⟩
        intro hdiff_ext
        have hxU : x ∈ Pz.U := Pz.hW_sub_U hxW
        have hgz_diff : DifferentiableAt ℝ g_z (ez x) := by
          refine hdiff_ext.congr_of_eventuallyEq ?_
          filter_upwards [hW_img_open.mem_nhds (mem_image_of_mem ez hxW)] with y hy
          exact hg_ext_eq hy
        apply hxnot
        refine ⟨hxp, ?_⟩
        obtain ⟨γ, hγ0, hγ1, hγd⟩ := exists_min_curve (m := m) p₀ x
        obtain ⟨u, hgn_u, hinit⟩ := hmin_has_dir hxp hγ0 hγ1 hγd
        refine ⟨u, ⟨hxp, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, fun u' hu' => ?_⟩
        obtain ⟨_, hgn_u', η, hη0, hη1, hηd, hηi⟩ := hu'
        have hd_pos : 0 < dist p₀ x := dist_pos.mpr (Ne.symm hxp)
        obtain ⟨ρ_x, hρ_x, hball_x⟩ := Metric.isOpen_iff.mp Pz.hU_open x hxU
        let δ_x : ℝ := min (dist p₀ x / 2) (ρ_x / 2)
        have hδ_x : 0 < δ_x := lt_min (half_pos hd_pos) (half_pos hρ_x)
        have hagree_on : ∀ δ ∈ Ioc (0 : ℝ) δ_x, γ (dist p₀ x - δ) = η (dist p₀ x - δ) := by
          intro δ hδ
          have hδ_lt_d : δ < dist p₀ x := by linarith [hδ.2, min_le_left (dist p₀ x / 2) (ρ_x / 2)]
          let p := γ (dist p₀ x - δ)
          let q := η (dist p₀ x - δ)
          have hpU : p ∈ Pz.U := hball_x (by
            rw [Metric.mem_ball, ← hγ1, hγd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; linarith [hδ.2, min_le_right (dist p₀ x / 2) (ρ_x / 2)])
          have hqU : q ∈ Pz.U := hball_x (by
            rw [Metric.mem_ball, ← hη1, hηd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; linarith [hδ.2, min_le_right (dist p₀ x / 2) (ρ_x / 2)])
          have hpx : dist p x = δ := by
            rw [← hγ1, hγd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; ring
          have hqx : dist q x = δ := by
            rw [← hη1, hηd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; ring
          have hp_ne : p ≠ x := fun he => hδ.1.ne' (by rw [← hpx, he, dist_self])
          have hq_ne : q ≠ x := fun he => hδ.1.ne' (by rw [← hqx, he, dist_self])
          have hgrad_eq : ∀ {a : M} (haU : a ∈ Pz.U) (hax_ne : a ≠ x) (hax : dist a x = δ),
              dist p₀ a + dist a x = dist p₀ x →
              fderiv ℝ g_z (ez x) =
                innerSL ℝ (Pz.G (ez x) (δ⁻¹ • Pz.data.vel (ez a, Pz.data.invMap (ez a) (ez x)) 1)) := by
            intro a haU hax_ne hax hsum
            let φ_a : E → ℝ := fun y => dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) y)
            have hle_ev : g_z ≤ᶠ[𝓝 (ez x)] φ_a := by
              filter_upwards [hW_img_open.mem_nhds (mem_image_of_mem ez hxW)] with y hy
              have hyU : ez.symm y ∈ Pz.U := Pz.hW_sub_U (by
                obtain ⟨w, hw, rfl⟩ := hy; rwa [ez.left_inv (Pz.hW_sub_U hw).1])
              have hda := (Pz.hdist_of_U a haU (ez.symm y) hyU).1
              rw [ez.right_inv (by obtain ⟨w, hw, rfl⟩ := hy; exact ez.map_source (Pz.hW_sub_U hw).1)] at hda
              change dist p₀ (ez.symm y) ≤ dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) y)
              rw [← hda]; exact dist_triangle p₀ a (ez.symm y)
            have heq_x : g_z (ez x) = φ_a (ez x) := by
              change dist p₀ (ez.symm (ez x)) = dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) (ez x))
              rw [ez.left_inv hxU.1, ← (Pz.hdist_of_U a haU x hxU).1, hsum]
            have hφ_fd : HasFDerivAt φ_a
                (innerSL ℝ (Pz.G (ez x) (δ⁻¹ • Pz.data.vel (ez a, Pz.data.invMap (ez a) (ez x)) 1))) (ez x) := by
              have h1 := hasFDerivAt_gNorm_invMap Pz.hG_pos Pz.hG_sym Pz.data haU.2
                (Pz.data.hr_sub_V (ez a) haU.2 (ez x) hxU.2).1 (fun he => hax_ne (ez.injOn haU.1 hxU.1 he.symm))
              have hgn_a : gNorm Pz.G (ez a) (Pz.data.invMap (ez a) (ez x)) = δ := by
                rw [← (Pz.hdist_of_U a haU x hxU).1, hax]
              rw [hgn_a] at h1
              exact h1.const_add (dist p₀ a)
            have hmin : IsLocalMin (fun y => φ_a y - g_z y) (ez x) := by
              filter_upwards [hle_ev] with y hy
              change φ_a (ez x) - g_z (ez x) ≤ φ_a y - g_z y
              rw [heq_x, sub_self]; linarith
            have h0 := hmin.fderiv_eq_zero
            have hsub_fd := hφ_fd.sub hgz_diff.hasFDerivAt
            change fderiv ℝ (φ_a - g_z) (ez x) = 0 at h0
            rw [hsub_fd.fderiv] at h0
            exact (sub_eq_zero.mp h0).symm
          have hfp := hgrad_eq hpU hp_ne hpx (by
            have h0p := hγd 0 ⟨le_rfl, hd_pos.le⟩ (dist p₀ x - δ) ⟨by linarith, by linarith [hδ.1]⟩
            rw [hγ0, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hδ_lt_d.le)] at h0p
            rw [h0p, hpx]; ring)
          have hfq := hgrad_eq hqU hq_ne hqx (by
            have h0q := hηd 0 ⟨le_rfl, hd_pos.le⟩ (dist p₀ x - δ) ⟨by linarith, by linarith [hδ.1]⟩
            rw [hη0, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hδ_lt_d.le)] at h0q
            rw [h0q, hqx]; ring)
          have hrev_p := (Pz.hrev_vel hxU hpU hp_ne.symm).1
          have hrev_q := (Pz.hrev_vel hxU hqU hq_ne.symm).1
          have hdiff_eq := hfp.symm.trans hfq
          rw [hrev_p, hrev_q] at hdiff_eq
          have hv_eq : Pz.data.invMap (ez x) (ez p) = Pz.data.invMap (ez x) (ez q) := by
            let dv := Pz.data.invMap (ez x) (ez p) - Pz.data.invMap (ez x) (ez q)
            have h0 : ⟪Pz.G (ez x) dv, dv⟫ = 0 := by
              have hval := congrArg (fun L : E →L[ℝ] ℝ => L dv) hdiff_eq
              simp only [map_smul, map_neg] at hval
              have hneg : ⟪Pz.G (ez x) (Pz.data.invMap (ez x) (ez p)), dv⟫ =
                  ⟪Pz.G (ez x) (Pz.data.invMap (ez x) (ez q)), dv⟫ := by
                have := mul_left_cancel₀ (inv_ne_zero hδ.1.ne') (neg_injective (by simpa [neg_mul] using hval))
                exact this
              simp only [dv, map_sub, inner_sub_left]; linarith
            by_contra hne
            exact (Pz.hG_pos (ez x) (ez.map_source hxU.1) dv (sub_ne_zero.mpr hne)).ne' h0
          have hez_eq : ez p = ez q := by
            rw [← Pz.data.hright_inv (ez x) hxU.2 (ez p) (Pz.data.hr_sub_V (ez x) hxU.2 (ez p) hpU.2).1,
              ← Pz.data.hright_inv (ez x) hxU.2 (ez q) (Pz.data.hr_sub_V (ez x) hxU.2 (ez q) hqU.2).1,
              hv_eq]
          exact ez.injOn hpU.1 hqU.1 hez_eq
        have hall_eq : ∀ r ∈ Icc 0 (dist p₀ x), γ r = η r :=
          global_nonbranching (m := m) hd_pos hδ_x (by linarith [min_le_left (dist p₀ x / 2) (ρ_x / 2)]) hγd hηd
            fun r hr => by
              by_cases hre : r = dist p₀ x
              · rw [hre, hγ1, hη1]
              · have := hagree_on (dist p₀ x - r) ⟨by linarith [lt_of_le_of_ne hr.2 hre], by linarith [hr.1]⟩
                simpa [sub_sub_cancel] using this
        have ht₁_pos : 0 < min δ₀ (dist p₀ x) := lt_min hδ₀ hd_pos
        have h1 := hinit (min δ₀ (dist p₀ x)) ⟨ht₁_pos.le, le_rfl⟩
        have h2 := hηi (min δ₀ (dist p₀ x)) ⟨ht₁_pos.le, le_rfl⟩
        rw [hall_eq _ ⟨ht₁_pos.le, min_le_right _ _⟩] at h1
        have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
        have hδu'_δ := (hunit_δ u' hgn_u'.le δ₀ hδ₀.le le_rfl).1
        have heq_g : P₀.data.geod (x₀, δ₀ • u) (projUI (min δ₀ (dist p₀ x) / δ₀)) =
            P₀.data.geod (x₀, δ₀ • u') (projUI (min δ₀ (dist p₀ x) / δ₀)) :=
          e₀.symm.injOn (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu_δ _) (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu'_δ _)
            (h1.symm.trans h2)
        have hlam : min δ₀ (dist p₀ x) / δ₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht₁_pos.le hδ₀.le, (div_le_one hδ₀).mpr (min_le_left _ _)⟩
        have hexp_eq : P₀.data.expMap (x₀, min δ₀ (dist p₀ x) • u) =
            P₀.data.expMap (x₀, min δ₀ (dist p₀ x) • u') := by
          rw [show min δ₀ (dist p₀ x) • u = (min δ₀ (dist p₀ x) / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            show min δ₀ (dist p₀ x) • u' = (min δ₀ (dist p₀ x) / δ₀) • (δ₀ • u') by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hexp_eq,
            P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam 1, P₀.data.hscale x₀ hx₀_δ _ hδu'_δ _ hlam 1]
          have hpeq : (⟨min δ₀ (dist p₀ x) / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) =
              projUI (min δ₀ (dist p₀ x) / δ₀) := Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq]; exact heq_g
        have hsm_eq : min δ₀ (dist p₀ x) • u = min δ₀ (dist p₀ x) • u' := by
          have h1' := P₀.data.hleft_inv x₀ hx₀_δ _ (hunit_δ u hgn_u.le _ ht₁_pos.le (min_le_left _ _)).1
          have h2' := P₀.data.hleft_inv x₀ hx₀_δ _ (hunit_δ u' hgn_u'.le _ ht₁_pos.le (min_le_left _ _)).1
          rw [← h1', hexp_eq, h2']
        exact smul_right_injective E ht₁_pos.ne' hsm_eq.symm
      refine le_antisymm ?_ bot_le
      calc μ (Pz.W ∩ U_uniqᶜ)
          ≤ μ ({p₀} ∪ ez.symm '' N_euc) := measure_mono hsub
        _ ≤ μ {p₀} + μ (ez.symm '' N_euc) := measure_union_le _ _
        _ = 0 + μ (ez.symm '' N_euc) := by rw [hμ_sing]
        _ ≤ 0 + (Pz.C_lip : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) N_euc :=
            add_le_add_right ((Pz.hlip_symm.mono inter_subset_left).hausdorffMeasure_image_le (Nat.cast_nonneg m)) _
        _ = 0 := by rw [hN_zero, mul_zero, add_zero]
    have hcov : U_uniqᶜ ⊆ ⋃ z ∈ S_cov, (pkg z).W ∩ U_uniqᶜ := fun x hx => by
      obtain ⟨z, hz, hxW⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x))
      exact mem_iUnion₂.mpr ⟨z, hz, hxW, hx⟩
    exact le_antisymm ((measure_mono hcov).trans ((measure_biUnion_finset_le S_cov _).trans_eq
      (Finset.sum_eq_zero fun z _ => hlocal_uniq z))) bot_le
  obtain ⟨u₁, u₂, hu1_sq, hu2_sq, hu12⟩ := exists_g_orthonormal_pair hm hG₀_sym hG₀_pos
  have hu21 : ⟪G₀ u₂, u₁⟫ = 0 := by rw [hG₀_sym]; exact hu12
  let ι : ℂ → E := fun z => z.re • u₁ + z.im • u₂
  have hι_inner : ∀ z w : ℂ, ⟪G₀ (ι z), ι w⟫ = z.re * w.re + z.im * w.im := fun z w => by
    simp only [ι, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu1_sq, hu2_sq, hu12, hu21]
    ring
  have hι_gnorm : ∀ z : ℂ, gNorm P₀.G x₀ (ι z) = ‖z‖ := fun z => by
    unfold gNorm; rw [hι_inner z z, Complex.norm_eq_sqrt_sq_add_sq]; simp [sq]
  have hι_inj : Function.Injective ι := fun z w h => by
    have hsub : ι (z - w) = 0 := by
      change (z.re - w.re) • u₁ + (z.im - w.im) • u₂ = 0
      rw [sub_smul, sub_smul]
      have : (z.re • u₁ + z.im • u₂) - (w.re • u₁ + w.im • u₂) = 0 := sub_eq_zero.mpr h
      rw [← this]; abel
    have h0 := hι_inner (z - w) (z - w)
    rw [hsub, map_zero, inner_zero_left] at h0
    change 0 = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) at h0
    exact Complex.ext (by nlinarith) (by nlinarith)
  let ρ_d : ℝ := δ₀ / 2
  have hρ_d : 0 < ρ_d := half_pos hδ₀
  let s : ℕ → ℝ := fun k => ρ_d / (k + 1 : ℝ)
  have hs_pos : ∀ k, 0 < s k := fun k => by positivity
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    simpa [s, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ_d)
  let ψ : ℕ → ℂ → E := fun k z => (ρ_d * s k / (ρ_d + s k * ‖z‖)) • ι z
  let e_map : ℕ → ℂ → M := fun k z => e₀.symm (P₀.data.expMap (x₀, ψ k z))
  have hψ_gnorm : ∀ k z, gNorm P₀.G x₀ (ψ k z) < ρ_d := fun k z => by
    have hden : 0 < ρ_d + s k * ‖z‖ := by positivity
    simp only [ψ, gNorm_smul, abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hden), hι_gnorm]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [hs_pos k, norm_nonneg z]
  have hψ_δ : ∀ k z, ψ k z ∈ Metric.ball (0 : E) P₀.data.δ := fun k z => by
    have hgn : gNorm P₀.G x₀ (ψ k z) ≤ ρ_d := (hψ_gnorm k z).le
    have hsm : ψ k z = ρ_d • (ρ_d⁻¹ • ψ k z) := by simp [smul_smul, mul_inv_cancel₀ hρ_d.ne']
    rw [hsm]
    refine (hunit_δ (ρ_d⁻¹ • ψ k z) ?_ ρ_d hρ_d.le (by change δ₀ / 2 ≤ δ₀; linarith)).1
    simp only [gNorm_smul, abs_of_pos (inv_pos.mpr hρ_d)]
    exact (inv_mul_le_iff₀ hρ_d).mpr (by simpa using hgn)
  have he_cont : ∀ k, Continuous (e_map k) := fun k => by
    have hι_c : Continuous ι :=
      (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
    have hψ_c : Continuous (ψ k) :=
      (continuous_const.div (continuous_const.add (continuous_const.mul continuous_norm))
        fun z => (by positivity : (0 : ℝ) < ρ_d + s k * ‖z‖).ne').smul hι_c
    exact continuous_iff_continuousAt.mpr fun z =>
      (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
        (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ (ψ k z) (hψ_δ k z) 1))).comp
        (ContinuousAt.comp (g := fun w => P₀.data.expMap (x₀, w)) (f := ψ k) (by
          exact (P₀.data.hexp_c1 x₀ hx₀_δ (ψ k z) (hψ_δ k z)).continuousAt) hψ_c.continuousAt)
  have he_inj : ∀ k, Function.Injective (e_map k) := fun k z w heq => by
    have h1 := P₀.data.hgeod_mem x₀ hx₀_δ (ψ k z) (hψ_δ k z) 1
    have h2 := P₀.data.hgeod_mem x₀ hx₀_δ (ψ k w) (hψ_δ k w) 1
    have hexp_eq : P₀.data.expMap (x₀, ψ k z) = P₀.data.expMap (x₀, ψ k w) :=
      e₀.symm.injOn (by rw [P₀.data.hexp_eq]; exact h1) (by rw [P₀.data.hexp_eq]; exact h2) heq
    have hψ_eq : ψ k z = ψ k w := by
      have l1 := P₀.data.hleft_inv x₀ hx₀_δ (ψ k z) (hψ_δ k z)
      have l2 := P₀.data.hleft_inv x₀ hx₀_δ (ψ k w) (hψ_δ k w)
      rw [← l1, hexp_eq, l2]
    have hgn_eq : gNorm P₀.G x₀ (ψ k z) = gNorm P₀.G x₀ (ψ k w) := congrArg (gNorm P₀.G x₀) hψ_eq
    have hnorm_eq : ‖z‖ = ‖w‖ := by
      have hd1 : 0 < ρ_d + s k * ‖z‖ := by positivity
      have hd2 : 0 < ρ_d + s k * ‖w‖ := by positivity
      simp only [ψ, gNorm_smul, abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hd1),
        abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hd2), hι_gnorm] at hgn_eq
      have : ρ_d * s k * ‖z‖ * (ρ_d + s k * ‖w‖) = ρ_d * s k * ‖w‖ * (ρ_d + s k * ‖z‖) := by
        have h1 : (ρ_d * s k / (ρ_d + s k * ‖z‖)) * ‖z‖ = ρ_d * s k * ‖z‖ / (ρ_d + s k * ‖z‖) := by ring
        have h2 : (ρ_d * s k / (ρ_d + s k * ‖w‖)) * ‖w‖ = ρ_d * s k * ‖w‖ / (ρ_d + s k * ‖w‖) := by ring
        rw [h1, h2] at hgn_eq
        exact (div_eq_div_iff hd1.ne' hd2.ne').mp (by simpa [mul_div_assoc] using hgn_eq)
      have : ρ_d * s k * ρ_d * (‖z‖ - ‖w‖) = 0 := by linarith
      have hcne : ρ_d * s k * ρ_d ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp this).resolve_left hcne]
    have hc_pos : 0 < ρ_d * s k / (ρ_d + s k * ‖z‖) := by positivity
    rw [show ψ k w = (ρ_d * s k / (ρ_d + s k * ‖z‖)) • ι w by simp [ψ, hnorm_eq]] at hψ_eq
    exact hι_inj (smul_right_injective E hc_pos.ne' hψ_eq)
  have hψ_div_tend : ∀ v : ℂ,
      Tendsto (fun p : ℕ × ℂ => (s p.1)⁻¹ • ψ p.1 p.2) (atTop ×ˢ 𝓝 v) (𝓝 (ι v)) := by
    intro v
    have hsc : Tendsto (fun p : ℕ × ℂ => ρ_d / (ρ_d + s p.1 * ‖p.2‖)) (atTop ×ˢ 𝓝 v) (𝓝 1) := by
      have h0 : Tendsto (fun p : ℕ × ℂ => s p.1 * ‖p.2‖) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
        simpa using (hs_tend.comp tendsto_fst).mul (continuous_norm.continuousAt.tendsto.comp tendsto_snd)
      have ht := (tendsto_const_nhds (x := ρ_d)).div ((tendsto_const_nhds (x := ρ_d)).add h0) (by simpa using hρ_d.ne')
      rw [add_zero, div_self hρ_d.ne'] at ht
      exact ht
    have hι_c : Continuous ι :=
      (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
    have hιt : Tendsto (fun p : ℕ × ℂ => ι p.2) (atTop ×ˢ 𝓝 v) (𝓝 (ι v)) :=
      hι_c.continuousAt.tendsto.comp tendsto_snd
    refine (by simpa using hsc.smul hιt : Tendsto _ _ (𝓝 (ι v))).congr fun p => ?_
    simp only [ψ, smul_smul]; congr 1
    have hd : ρ_d + s p.1 * ‖p.2‖ ≠ 0 := by positivity
    field_simp [(hs_pos p.1).ne', hd]
  have hfirst_var : ∀ {x : M}, x ∈ U_uniq → ∀ v : ℂ,
      Tendsto (fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
        (atTop ×ˢ 𝓝 v) (𝓝 (-⟪G₀ (v₀ x), ι v⟫)) := by
    intro x hx v
    have hx_ne : x ≠ p₀ := hx.1
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx_ne.symm
    obtain ⟨_, hgn_v0, γx, hγx0, hγx1, hγxd, hγxi⟩ := hv₀_spec hx
    let δ_f : ℝ := min (dist p₀ x / 2) (ρ_d / 2)
    have hδ_f : 0 < δ_f := lt_min (half_pos hd_pos) (half_pos hρ_d)
    let p_pt : M := γx δ_f
    let p_e : E := e₀ p_pt
    have hδf_le_d : δ_f ≤ dist p₀ x := by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2), hd_pos]
    have hδf_le_ρ : δ_f ≤ ρ_d / 2 := min_le_right (dist p₀ x / 2) (ρ_d / 2)
    have hρ_def : ρ_d = δ₀ / 2 := rfl
    have hδf_le_δ0 : δ_f ≤ δ₀ := by linarith
    have hp_W : p_pt ∈ P₀.W := hδ₀_W p_pt (by
      have := hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, hδf_le_d⟩
      rw [hγx0, zero_sub, abs_neg, abs_of_pos hδ_f] at this; rw [this]; exact hδf_le_δ0)
    have hp_U : p_pt ∈ P₀.U := P₀.hW_sub_U hp_W
    have hp_ne : p_pt ≠ p₀ := fun he => hδ_f.ne' (by
      have := hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, hδf_le_d⟩
      rw [hγx0, show γx δ_f = p_pt from rfl, he, dist_self, zero_sub, abs_neg, abs_of_pos hδ_f] at this; exact this.symm)
    have hp_r : p_e ∈ Metric.ball x₀ P₀.data.r := hp_U.2
    have hvel_p_x0 : (gNorm P₀.G p_e (P₀.data.invMap p_e x₀))⁻¹ • P₀.data.vel (p_e, P₀.data.invMap p_e x₀) 1 =
        -(v₀ x) := by
      have hrev := (P₀.hrev_vel P₀.hz_U hp_U hp_ne.symm).1
      have hinv_0p : P₀.data.invMap x₀ p_e = δ_f • v₀ x := by
        have h1 := hγxi δ_f ⟨hδ_f.le, le_min hδf_le_δ0 hδf_le_d⟩
        have hlam : δ_f / δ₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hδ_f.le hδ₀.le, (div_le_one hδ₀).mpr hδf_le_δ0⟩
        have hδu_δ := (hunit_δ (v₀ x) hgn_v0.le δ₀ hδ₀.le le_rfl).1
        have hsm_δ := (hunit_δ (v₀ x) hgn_v0.le δ_f hδ_f.le hδf_le_δ0).1
        have hexp : P₀.data.expMap (x₀, δ_f • v₀ x) = p_e := by
          rw [show δ_f • v₀ x = (δ_f / δ₀) • (δ₀ • v₀ x) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam 1]
          have hpeq : (⟨δ_f / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (δ_f / δ₀) :=
            Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq, ← e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu_δ _), ← h1]
        rw [← hexp, P₀.data.hleft_inv x₀ hx₀_δ _ hsm_δ]
      have hgn_px : gNorm P₀.G p_e (P₀.data.invMap p_e x₀) = δ_f := by
        rw [← (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1, dist_comm, ← hγx0,
          hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩,
          zero_sub, abs_neg, abs_of_pos hδ_f]
      rw [hgn_px, hrev, hinv_0p, smul_neg, smul_smul, inv_mul_cancel₀ hδ_f.ne', one_smul]
    let h_dist (q w : E) : ℝ := gNorm P₀.G q (P₀.data.invMap q (P₀.data.expMap (x₀, w)))
    let grad_h (q w : E) : E →L[ℝ] ℝ :=
      let q_end := P₀.data.expMap (x₀, w)
      let ξ := P₀.data.invMap q q_end
      let uRad := (gNorm P₀.G q ξ)⁻¹ • P₀.data.vel (q, ξ) 1
      (innerSL ℝ (P₀.G q_end uRad)).comp (fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) w)
    have hgrad_0 : grad_h p_e 0 = -innerSL ℝ (G₀ (v₀ x)) := by
      simp only [grad_h, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
      rw [show (fun w' => P₀.data.geod (x₀, w') 1) = (fun w' => P₀.data.expMap (x₀, w')) from funext fun w' => (P₀.data.hexp_eq x₀ w').symm,
        P₀.data.hDf_zero x₀ hx₀_δ, ContinuousLinearMap.comp_id, hvel_p_x0, map_neg]
      ext u; simp [innerSL_apply_apply]; rfl
    have hgrad_cont : ContinuousAt (Function.uncurry grad_h) (p_e, (0 : E)) := by
      have hp_V0 := (P₀.data.hr_sub_V p_e hp_r x₀ hx₀_r).1
      have hξ0_lt := P₀.data.hinv_lt p_e hp_r x₀ hp_V0
      have hξ0_δ := P₀.data.hball_sub_δ p_e hp_r _ hξ0_lt.le
      have hqend_c : ContinuousAt (fun qw : E × E => P₀.data.expMap (x₀, qw.2)) (p_e, 0) :=
        (P₀.data.hexp_c1_joint x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt.comp
          (f := fun qw : E × E => (x₀, qw.2)) (continuousAt_const.prodMk continuousAt_snd)
      have hξ_c : ContinuousAt (fun qw : E × E => P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) (p_e, 0) :=
        ContinuousAt.comp (g := Function.uncurry P₀.data.invMap)
          (f := fun qw : E × E => (qw.1, P₀.data.expMap (x₀, qw.2)))
          (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using (P₀.data.hinv_c1_joint p_e hp_r x₀ hp_V0).continuousAt)
          (continuousAt_fst.prodMk hqend_c)
      have hgn_pos : 0 < gNorm P₀.G p_e (P₀.data.invMap p_e x₀) := by
        rw [← (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1]; exact dist_pos.mpr hp_ne
      have hgn_c : ContinuousAt (fun qw : E × E =>
          gNorm P₀.G qw.1 (P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2)))) (p_e, 0) :=
        Real.continuous_sqrt.continuousAt.comp
          (((P₀.hG_smooth.continuousOn.continuousAt (e₀.open_target.mem_nhds (e₀.map_source hp_U.1))).comp
            (f := Prod.fst) continuousAt_fst |>.clm_apply hξ_c).inner hξ_c)
      have hvel_c : ContinuousAt (fun qw : E × E =>
          P₀.data.vel (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) 1) (p_e, 0) :=
        (evalCM (E := E) (1 : UI)).continuous.continuousAt.comp
          (ContinuousAt.comp (g := P₀.data.vel)
            (f := fun qw : E × E => (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))))
            (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using
              (P₀.data.hvel_c1_joint p_e (Metric.ball_subset_ball P₀.data.hr_le_δ hp_r) _ hξ0_δ).continuousAt)
            (continuousAt_fst.prodMk hξ_c))
      have hgn_pos' : gNorm P₀.G (p_e, (0 : E)).1 (P₀.data.invMap (p_e, (0 : E)).1 (P₀.data.expMap (x₀, (p_e, (0 : E)).2))) ≠ 0 := by
        simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using hgn_pos.ne'
      have huRad_c : ContinuousAt (fun qw : E × E =>
          (gNorm P₀.G qw.1 (P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))))⁻¹ •
          P₀.data.vel (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) 1) (p_e, 0) :=
        (hgn_c.inv₀ hgn_pos').smul hvel_c
      have hGend_c : ContinuousAt (fun qw : E × E =>
          P₀.G (P₀.data.expMap (x₀, qw.2))) (p_e, 0) :=
        ContinuousAt.comp (g := P₀.G) (f := fun qw : E × E => P₀.data.expMap (x₀, qw.2))
          (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using
            P₀.hG_smooth.continuousOn.continuousAt (e₀.open_target.mem_nhds hx₀Ω)) hqend_c
      have hDexp_c : ContinuousAt (fun qw : E × E =>
          fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) qw.2) (p_e, 0) :=
        ContinuousAt.comp (g := fun w => fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) w)
          (f := Prod.snd)
          ((P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt_fderiv one_ne_zero)
          continuousAt_snd
      exact ((innerSL ℝ (E := E)).continuous.continuousAt.comp (hGend_c.clm_apply huRad_c)).clm_comp hDexp_c
    have hdiff_mvt : ∀ {qn : E} {wn : E},
        qn ∈ Metric.ball x₀ P₀.data.r → wn ∈ Metric.ball (0 : E) P₀.data.δ →
        (∀ t ∈ Icc (0 : ℝ) 1,
          P₀.data.expMap (x₀, t • wn) ∈ P₀.data.expMap '' (({qn} : Set E) ×ˢ {v | ⟪P₀.G qn v, v⟫ < P₀.data.ε ^ 2}) ∧
          P₀.data.expMap (x₀, t • wn) ≠ qn) →
        ∃ t ∈ Icc (0 : ℝ) 1, h_dist qn wn - h_dist qn 0 = grad_h qn (t • wn) wn := by
      intro qn wn hqn hwn hseg
      have hder : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => h_dist qn (s • wn)) (grad_h qn (t • wn) wn) t := by
        intro t ht
        have htw : t • wn ∈ Metric.ball (0 : E) P₀.data.δ := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          have hlt : ‖wn‖ < P₀.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hwn
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hlt)
        have h1 := hasFDerivAt_gNorm_invMap P₀.hG_pos P₀.hG_sym P₀.data hqn (hseg t ht).1 (hseg t ht).2
        have h2 := ((P₀.data.hexp_c1 x₀ hx₀_δ (t • wn) htw).differentiableAt one_ne_zero).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => s • wn) wn t := by
          simpa using (hasDerivAt_id t).smul_const wn
        simpa [h_dist, grad_h, Function.comp_def] using (h1.comp (t • wn) h2).comp_hasDerivAt t hline
      obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope (fun s : ℝ => h_dist qn (s • wn)) zero_lt_one
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      rw [(hder t (Ioo_subset_Icc_self ht)).deriv, sub_zero, div_one, one_smul, zero_smul] at heq
      exact heq.symm
    have hupper : ∀ ε > 0, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
        (dist x (e_map p.1 p.2) - dist x p₀) / s p.1 < -⟪G₀ (v₀ x), ι v⟫ + ε := by
      intro ε hε
      obtain ⟨δg, hδg, hgrad_bd⟩ := Metric.continuousAt_iff.mp hgrad_cont
        (ε / (2 * (‖ι v‖ + 1))) (by positivity)
      have hψ_small : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v, ‖ψ p.1 p.2‖ < min δg P₀.data.δ ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ p.1 p.2) ∈ P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ p.1 p.2) ≠ p_e) := by
        have hψ0 : Tendsto (fun p : ℕ × ℂ => ψ p.1 p.2) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
          have := (hs_tend.comp tendsto_fst).smul (hψ_div_tend v)
          rw [zero_smul] at this
          exact this.congr fun p => by simp [smul_smul, mul_inv_cancel₀ (hs_pos p.1).ne']
        have hopen_t : IsOpen (P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) \ {p_e}) :=
          (P₀.data.hopen_V p_e hp_r).sdiff isClosed_singleton
        have hmem0 : x₀ ∈ P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) \ {p_e} :=
          ⟨(P₀.data.hr_sub_V p_e hp_r x₀ hx₀_r).1, fun he => hp_ne (e₀.injOn hp_U.1 (mem_chart_source E p₀) he.symm)⟩
        obtain ⟨δ_o, hδ_o, hball_o⟩ := Metric.isOpen_iff.mp hopen_t x₀ hmem0
        have hexp_c : ContinuousAt (fun w : E => P₀.data.expMap (x₀, w)) 0 :=
          (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
        have hexp_0 : P₀.data.expMap (x₀, 0) = x₀ := by rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
        obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.continuousAt_iff.mp hexp_c δ_o hδ_o
        filter_upwards [hψ0.eventually (Metric.ball_mem_nhds 0 (lt_min (lt_min hδg P₀.data.hδ) hδ_e))] with p hp
        have hnorm : ‖ψ p.1 p.2‖ < min (min δg P₀.data.δ) δ_e := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hp
        refine ⟨hnorm.trans_le (min_le_left _ _), fun t ht => ?_⟩
        have htn : dist (t • ψ p.1 p.2) 0 < δ_e := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
            (by simpa using hnorm.trans_le (min_le_right _ _))
        exact hball_o (by simpa [hexp_0] using hball_e htn)
      have hdiv_close : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
          ‖(s p.1)⁻¹ • ψ p.1 p.2 - ι v‖ < min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) :=
        (hψ_div_tend v).eventually (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [hψ_small, hdiv_close] with p ⟨hψn, hseg⟩ hdiv
      obtain ⟨t, ht, hmvt⟩ := hdiff_mvt hp_r (by rw [Metric.mem_ball, dist_zero_right]; exact hψn.trans_le (min_le_right _ _)) hseg
      have htri : dist x (e_map p.1 p.2) - dist x p₀ ≤ h_dist p_e (ψ p.1 p.2) - h_dist p_e 0 := by
        have hxp : dist x p_pt + dist p_pt p₀ = dist x p₀ := by
          rw [dist_comm x p_pt, dist_comm p_pt p₀, dist_comm x p₀, ← hγx0, ← hγx1,
            hγxd _ ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩ _ ⟨hd_pos.le, le_rfl⟩,
            hγxd 0 ⟨le_rfl, hd_pos.le⟩ _ ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩,
            hγxd 0 ⟨le_rfl, hd_pos.le⟩ _ ⟨hd_pos.le, le_rfl⟩,
            abs_of_neg (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]),
            abs_of_neg (by linarith [hδ_f]), abs_of_neg (by linarith [hd_pos])]; ring
        have h0 : dist p_pt p₀ = h_dist p_e 0 := by
          simp only [h_dist, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          exact (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1
        have hw : dist p_pt (e_map p.1 p.2) = h_dist p_e (ψ p.1 p.2) := by
          have hmemV := (hseg 1 (right_mem_Icc.mpr zero_le_one)).1; simp only [one_smul] at hmemV
          have hlt_ε : dist p_pt (e_map p.1 p.2) < P₀.data.ε := by
            have h1 := (P₀.hrad_dist p_e hp_r (P₀.data.invMap p_e (P₀.data.expMap (x₀, ψ p.1 p.2)))
              (P₀.data.hinv_lt p_e hp_r _ hmemV) 1 (right_mem_Icc.mpr zero_le_one)).1
            have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
            rw [e₀.left_inv hp_U.1, hp1, ← P₀.data.hexp_eq, P₀.data.hright_inv p_e hp_r _ hmemV, one_mul] at h1
            have h2 := P₀.data.hinv_lt p_e hp_r _ hmemV
            have h3 : gNorm P₀.G p_e (P₀.data.invMap p_e (P₀.data.expMap (x₀, ψ p.1 p.2))) < P₀.data.ε := by
              rw [← Real.sqrt_sq P₀.data.hε.le]
              exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (P₀.hG_pos p_e (e₀.map_source hp_U.1)) _) h2
            exact h1.trans_lt h3
          have hed := (P₀.hed_of_lt p_pt hp_U (e_map p.1 p.2) hlt_ε).2.2
          have hmemΩ : P₀.data.expMap (x₀, ψ p.1 p.2) ∈ e₀.target := by
            rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ (ψ p.1 p.2) (hψ_δ p.1 p.2) 1
          rw [e₀.right_inv hmemΩ] at hed
          exact hed
        linarith [dist_triangle x p_pt (e_map p.1 p.2)]
      have hquot : (h_dist p_e (ψ p.1 p.2) - h_dist p_e 0) / s p.1 =
          grad_h p_e (t • ψ p.1 p.2) ((s p.1)⁻¹ • ψ p.1 p.2) := by
        rw [hmvt, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
      have hgd : ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ < ε / (2 * (‖ι v‖ + 1)) := by
        have hd_p : dist (p_e, t • ψ p.1 p.2) (p_e, (0 : E)) < δg := by
          rw [Prod.dist_eq, dist_self]
          refine max_lt hδg ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hψn.trans_le (min_le_left _ _))
        have hb := hgrad_bd hd_p
        change dist (grad_h p_e (t • ψ p.1 p.2)) (grad_h p_e 0) < _ at hb
        rwa [dist_eq_norm] at hb
      have hdiv_norm : ‖(s p.1)⁻¹ • ψ p.1 p.2‖ ≤ ‖ι v‖ + 1 := by
        have := norm_sub_norm_le ((s p.1)⁻¹ • ψ p.1 p.2) (ι v)
        linarith [hdiv.trans_le (min_le_left _ _)]
      have herr1 : |grad_h p_e (t • ψ p.1 p.2) ((s p.1)⁻¹ • ψ p.1 p.2) - grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2)| < ε / 2 := by
        change ‖(grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0) ((s p.1)⁻¹ • ψ p.1 p.2)‖ < ε / 2
        calc ‖(grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0) ((s p.1)⁻¹ • ψ p.1 p.2)‖
            ≤ ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ * ‖(s p.1)⁻¹ • ψ p.1 p.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ * (‖ι v‖ + 1) :=
              mul_le_mul_of_nonneg_left hdiv_norm (norm_nonneg _)
          _ < (ε / (2 * (‖ι v‖ + 1))) * (‖ι v‖ + 1) :=
              mul_lt_mul_of_pos_right hgd (by positivity)
          _ = ε / 2 := by
              have hne : ‖ι v‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have herr2 : |grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2) - grad_h p_e 0 (ι v)| < ε / 2 := by
        rw [← map_sub]
        calc ‖grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2 - ι v)‖
            ≤ ‖grad_h p_e 0‖ * ‖(s p.1)⁻¹ • ψ p.1 p.2 - ι v‖ := ContinuousLinearMap.le_opNorm _ _
          _ < (‖grad_h p_e 0‖ + 1) * (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
              have hlt1 := hdiv.trans_le (min_le_right _ _)
              nlinarith [norm_nonneg (grad_h p_e 0), norm_nonneg ((s p.1)⁻¹ • ψ p.1 p.2 - ι v)]
          _ = ε / 2 := by
              have hne : ‖grad_h p_e 0‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hval : grad_h p_e 0 (ι v) = -⟪G₀ (v₀ x), ι v⟫ := by rw [hgrad_0]; simp [innerSL_apply_apply]
      have hle_q := div_le_div_of_nonneg_right htri (hs_pos p.1).le
      rw [hquot] at hle_q
      rw [abs_lt] at herr1 herr2
      linarith
    have hlower : ∀ ε > 0, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
        -⟪G₀ (v₀ x), ι v⟫ - ε < (dist x (e_map p.1 p.2) - dist x p₀) / s p.1 := by
      intro ε hε
      by_contra hnot
      have hseq : ∃ (kn : ℕ → ℕ) (zn : ℕ → ℂ),
          Tendsto kn atTop atTop ∧ Tendsto zn atTop (𝓝 v) ∧
          ∀ n, (dist x (e_map (kn n) (zn n)) - dist x p₀) / s (kn n) ≤ -⟪G₀ (v₀ x), ι v⟫ - ε := by
        have hstep : ∀ n : ℕ, ∃ k ≥ n, ∃ z ∈ Metric.ball v (1 / (n + 1 : ℝ)),
            (dist x (e_map k z) - dist x p₀) / s k ≤ -⟪G₀ (v₀ x), ι v⟫ - ε := fun n => by
          by_contra h; push Not at h
          apply hnot
          refine Filter.eventually_iff.mpr (Filter.mem_prod_iff.mpr
            ⟨Ici n, Ici_mem_atTop n, Metric.ball v (1 / (n + 1 : ℝ)), Metric.ball_mem_nhds v (by positivity), ?_⟩)
          rintro ⟨k, z⟩ ⟨hk, hz⟩; exact h k hk z hz
        choose kn hkn zn hzn hle using hstep
        exact ⟨kn, zn, tendsto_atTop_mono hkn tendsto_id,
          Metric.tendsto_atTop.mpr fun r hr => by
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
            exact ⟨N, fun n hn => (hzn n).trans_le (by
              have : (N : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hn
              exact (one_div_le_one_div (by positivity) (by positivity)).mpr this |>.trans hN.le)⟩, hle⟩
      obtain ⟨kn, zn, hkn_t, hzn_t, hle_bad⟩ := hseq
      choose ηn hηn0 hηn1 hηnd using fun n => exists_min_curve (m := m) (e_map (kn n) (zn n)) x
      let L := Metric.diam (Set.univ : Set M)
      let hT (n : ℕ) (t : ℝ) : M := ηn n (t * dist (e_map (kn n) (zn n)) x)
      have hhT_lip : ∀ n, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, dist (hT n t₁) (hT n t₂) ≤ L * |t₁ - t₂| := by
        intro n t₁ ht₁ t₂ ht₂
        have hd_n := dist_nonneg (x := e_map (kn n) (zn n)) (y := x)
        rw [hηnd n _ ⟨mul_nonneg ht₁.1 hd_n, by nlinarith [ht₁.2]⟩ _ ⟨mul_nonneg ht₂.1 hd_n, by nlinarith [ht₂.2]⟩,
          ← sub_mul, abs_mul, abs_of_nonneg hd_n, mul_comm]
        exact mul_le_mul_of_nonneg_right (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) (abs_nonneg _)
      obtain ⟨φ, hφ_mono, hT_lim, hhT_tend, _⟩ := exists_subseq_lipschitz Metric.diam_nonneg hT hhT_lip
      have hψ_tend0 : Tendsto (fun n => ψ (kn (φ n)) (zn (φ n))) atTop (𝓝 0) := by
        have ht1 := (hψ_div_tend v).comp ((hkn_t.comp hφ_mono.tendsto_atTop).prodMk (hzn_t.comp hφ_mono.tendsto_atTop))
        have ht2 := (hs_tend.comp (hkn_t.comp hφ_mono.tendsto_atTop)).smul ht1
        rw [zero_smul] at ht2
        exact ht2.congr fun n => by simp [smul_smul, mul_inv_cancel₀ (hs_pos _).ne']
      have he_tend0 : Tendsto (fun n => e_map (kn (φ n)) (zn (φ n))) atTop (𝓝 p₀) := by
        have hexp_t : Tendsto (fun n => P₀.data.expMap (x₀, ψ (kn (φ n)) (zn (φ n)))) atTop (𝓝 x₀) := by
          have h0 : P₀.data.expMap (x₀, 0) = x₀ := by rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          have ht := (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt.tendsto.comp hψ_tend0
          rwa [h0] at ht
        have := (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω)).tendsto.comp hexp_t
        rwa [e₀.left_inv (mem_chart_source E p₀)] at this
      have hdn_tend : Tendsto (fun n => dist (e_map (kn (φ n)) (zn (φ n))) x) atTop (𝓝 (dist p₀ x)) :=
        he_tend0.dist tendsto_const_nhds
      let η_lim : ℝ → M := fun t => hT_lim (t / dist p₀ x)
      have hη0 : η_lim 0 = p₀ := by
        have h1 := hhT_tend 0 (left_mem_Icc.mpr zero_le_one)
        simpa [η_lim, zero_div] using tendsto_nhds_unique h1 (by simpa [hT, hηn0] using he_tend0)
      have hη1 : η_lim (dist p₀ x) = x := by
        have h1 := hhT_tend 1 (right_mem_Icc.mpr zero_le_one)
        simpa [η_lim, div_self hd_pos.ne'] using tendsto_nhds_unique h1 (by simp [hT, hηn1])
      have hηd : ∀ t₁ ∈ Icc 0 (dist p₀ x), ∀ t₂ ∈ Icc 0 (dist p₀ x), dist (η_lim t₁) (η_lim t₂) = |t₁ - t₂| := by
        intro t₁ ht₁ t₂ ht₂
        have ht₁' : t₁ / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₁.1 hd_pos.le, (div_le_one hd_pos).mpr ht₁.2⟩
        have ht₂' : t₂ / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₂.1 hd_pos.le, (div_le_one hd_pos).mpr ht₂.2⟩
        have hlhs := (hhT_tend _ ht₁').dist (hhT_tend _ ht₂')
        have hrhs := hdn_tend.const_mul |(t₁ - t₂) / dist p₀ x|
        rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hrhs
        refine tendsto_nhds_unique hlhs (hrhs.congr fun n => ?_)
        have hd_n := dist_nonneg (x := e_map (kn (φ n)) (zn (φ n))) (y := x)
        dsimp only [hT]
        rw [hηnd (φ n) _ ⟨mul_nonneg ht₁'.1 hd_n, mul_le_of_le_one_left hd_n ht₁'.2⟩ _ ⟨mul_nonneg ht₂'.1 hd_n, mul_le_of_le_one_left hd_n ht₂'.2⟩,
          ← sub_mul, ← sub_div, abs_mul, abs_of_nonneg hd_n, abs_div, abs_of_pos hd_pos]
      obtain ⟨u_lim, hgn_ul, hinit_ul⟩ := hmin_has_dir hx_ne hη0 hη1 hηd
      have hul_eq : u_lim = v₀ x := hv₀_uniq hx ⟨hx_ne, hgn_ul, η_lim, hη0, hη1, hηd, hinit_ul⟩
      have hη_p : η_lim δ_f = p_pt := by
        have h1 := hinit_ul δ_f ⟨hδ_f.le, le_min (by linarith [min_le_right (dist p₀ x / 2) (ρ_d / 2)])
          (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)])⟩
        have h2 := hγxi δ_f ⟨hδ_f.le, le_min (by linarith [min_le_right (dist p₀ x / 2) (ρ_d / 2)])
          (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)])⟩
        rw [hul_eq] at h1; exact h1.trans h2.symm
      have hδf_lt_d : δ_f < dist p₀ x := lt_of_le_of_lt (min_le_left (dist p₀ x / 2) (ρ_d / 2)) (half_lt_self hd_pos)
      have hp_n_tend : Tendsto (fun n => ηn (φ n) δ_f) atTop (𝓝 p_pt) := by
        have h1 : Tendsto (fun n => hT (φ n) (δ_f / dist p₀ x)) atTop (𝓝 p_pt) := by
          rw [← hη_p]; exact hhT_tend (δ_f / dist p₀ x) ⟨div_nonneg hδ_f.le hd_pos.le,
            (div_le_one hd_pos).mpr hδf_lt_d.le⟩
        have hev_le : ∀ᶠ n in atTop, δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x :=
          hdn_tend.eventually (Ici_mem_nhds hδf_lt_d)
        have hdiff : Tendsto (fun n => dist (ηn (φ n) δ_f) (hT (φ n) (δ_f / dist p₀ x))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa [div_mul_cancel₀ _ hd_pos.ne'] using ((tendsto_const_nhds (x := δ_f)).sub (hdn_tend.const_mul (δ_f / dist p₀ x))).abs)
            (Eventually.of_forall fun _ => dist_nonneg) ?_
          filter_upwards [hev_le] with n hn
          exact (hηnd (φ n) δ_f ⟨hδ_f.le, hn⟩ _
            ⟨mul_nonneg (div_nonneg hδ_f.le hd_pos.le) dist_nonneg,
             mul_le_of_le_one_left dist_nonneg ((div_le_one hd_pos).mpr hδf_lt_d.le)⟩).le
        exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp h1))
          (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun n => dist_triangle _ _ _))
      have hpe_n_tend : Tendsto (fun n => e₀ (ηn (φ n) δ_f)) atTop (𝓝 p_e) :=
        (e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hp_U.1)).tendsto.comp hp_n_tend
      have hdiv_n := (hψ_div_tend v).comp ((hkn_t.comp hφ_mono.tendsto_atTop).prodMk (hzn_t.comp hφ_mono.tendsto_atTop))
      obtain ⟨δg, hδg, hgrad_bd⟩ := Metric.continuousAt_iff.mp hgrad_cont
        (ε / (2 * (‖ι v‖ + 1))) (by positivity)
      have hopen_V : ∀ᶠ n in atTop,
          ηn (φ n) δ_f ∈ P₀.U ∧
          δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x ∧
          dist (e₀ (ηn (φ n) δ_f)) p_e < δg ∧
          ‖ψ (kn (φ n)) (zn (φ n))‖ < min δg P₀.data.δ ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈
              P₀.data.expMap '' (({e₀ (ηn (φ n) δ_f)} : Set E) ×ˢ {w | ⟪P₀.G (e₀ (ηn (φ n) δ_f)) w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ≠ e₀ (ηn (φ n) δ_f)) ∧
          ‖(s (kn (φ n)))⁻¹ • ψ (kn (φ n)) (zn (φ n)) - ι v‖ < min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
        have h1 : ∀ᶠ n in atTop, ηn (φ n) δ_f ∈ P₀.U := hp_n_tend.eventually (P₀.hU_open.mem_nhds hp_U)
        have h2 : ∀ᶠ n in atTop, δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x :=
          hdn_tend.eventually (Ici_mem_nhds (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]))
        have h3 : ∀ᶠ n in atTop, dist (e₀ (ηn (φ n) δ_f)) p_e < δg :=
          hpe_n_tend.eventually (Metric.ball_mem_nhds p_e hδg)
        have h4 : ∀ᶠ n in atTop, ‖ψ (kn (φ n)) (zn (φ n))‖ < min δg P₀.data.δ :=
          (hψ_tend0.eventually (Metric.ball_mem_nhds 0 (lt_min hδg P₀.data.hδ))).mono fun _ hw => by simpa [dist_zero_right] using hw
        have h5 : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈
              P₀.data.expMap '' (({e₀ (ηn (φ n) δ_f)} : Set E) ×ˢ {w | ⟪P₀.G (e₀ (ηn (φ n) δ_f)) w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ≠ e₀ (ηn (φ n) δ_f) := by
          have hdist_ev : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
              dist (e_map (kn (φ n)) (zn (φ n))) (ηn (φ n) δ_f) < P₀.data.ε ∧
              dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) (ηn (φ n) δ_f) < P₀.data.ε := by
            have hd_pos_p : 0 < dist p₀ p_pt := dist_pos.mpr hp_ne.symm
            have hdp_lt : dist p₀ p_pt < P₀.data.ε / 2 := (P₀.hdist_of_U p₀ P₀.hz_U p_pt hp_U).2
            have hexp_c : ContinuousAt (fun w : E => P₀.data.expMap (x₀, w)) 0 :=
              (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
            have hsym_c : ContinuousAt (fun w : E => e₀.symm (P₀.data.expMap (x₀, w))) 0 :=
              ContinuousAt.comp (g := e₀.symm) (f := fun w : E => P₀.data.expMap (x₀, w))
                (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω)) hexp_c
            have hm_pos : 0 < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) :=
              lt_min (div_pos hd_pos_p (by norm_num)) (div_pos P₀.data.hε (by norm_num))
            obtain ⟨δs, hδs, hbd_s⟩ := Metric.continuousAt_iff.mp hsym_c (min (dist p₀ p_pt / 4) (P₀.data.ε / 4)) hm_pos
            filter_upwards [hψ_tend0.eventually (Metric.ball_mem_nhds 0 hδs),
              hp_n_tend.eventually (Metric.ball_mem_nhds p_pt hm_pos)] with n hn hpn t ht
            have htn : dist (t • ψ (kn (φ n)) (zn (φ n))) 0 < δs := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
              exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using Metric.mem_ball.mp hn)
            have h1 := hbd_s htn
            have h0_eq : e₀.symm (P₀.data.expMap (x₀, 0)) = p₀ := by
              rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1, e₀.left_inv (mem_chart_source E p₀)]
            have h1' : dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ <
                min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := by rwa [h0_eq] at h1
            have h1_full := hbd_s (Metric.mem_ball.mp hn)
            have h1_full' : dist (e_map (kn (φ n)) (zn (φ n))) p₀ < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := by
              rwa [h0_eq] at h1_full
            have hpn' : dist (ηn (φ n) δ_f) p_pt < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := Metric.mem_ball.mp hpn
            have ht1 := dist_triangle (e_map (kn (φ n)) (zn (φ n))) p₀ p_pt
            have ht2 := dist_triangle (e_map (kn (φ n)) (zn (φ n))) p_pt (ηn (φ n) δ_f)
            have ht3 := dist_triangle (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ p_pt
            have ht4 := dist_triangle (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p_pt (ηn (φ n) δ_f)
            rw [dist_comm p_pt] at ht2 ht4
            exact ⟨by linarith [h1_full'.trans_le (min_le_right _ _), hpn'.trans_le (min_le_right _ _)],
                   by linarith [h1'.trans_le (min_le_right _ _), hpn'.trans_le (min_le_right _ _)]⟩
          have hne_ev : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
              e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n)))) ≠ ηn (φ n) δ_f := by
            have hd_pos_p : 0 < dist p₀ p_pt := dist_pos.mpr hp_ne.symm
            have hsym_c : ContinuousAt (fun w : E => e₀.symm (P₀.data.expMap (x₀, w))) 0 :=
              ContinuousAt.comp (g := e₀.symm) (f := fun w : E => P₀.data.expMap (x₀, w))
                (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω))
                (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
            have hd4_pos : 0 < dist p₀ p_pt / 4 := div_pos hd_pos_p (by norm_num)
            obtain ⟨δs, hδs, hbd_s⟩ := Metric.continuousAt_iff.mp hsym_c (dist p₀ p_pt / 4) hd4_pos
            filter_upwards [hψ_tend0.eventually (Metric.ball_mem_nhds 0 hδs),
              hp_n_tend.eventually (Metric.ball_mem_nhds p_pt hd4_pos)] with n hn hpn t ht heq
            have htn : dist (t • ψ (kn (φ n)) (zn (φ n))) 0 < δs := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
              exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using Metric.mem_ball.mp hn)
            have h0_eq : e₀.symm (P₀.data.expMap (x₀, 0)) = p₀ := by
              rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1, e₀.left_inv (mem_chart_source E p₀)]
            have h1 : dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ < dist p₀ p_pt / 4 := by
              have hb := hbd_s htn; rwa [h0_eq] at hb
            rw [heq] at h1
            have hpn' : dist (ηn (φ n) δ_f) p_pt < dist p₀ p_pt / 4 := Metric.mem_ball.mp hpn
            linarith [dist_triangle p₀ (ηn (φ n) δ_f) p_pt, dist_comm p₀ (ηn (φ n) δ_f)]
          filter_upwards [h1, h4, hdist_ev, hne_ev] with n hnU hψn hdn hnen t ht
          have htw_δ : t • ψ (kn (φ n)) (zn (φ n)) ∈ Metric.ball (0 : E) P₀.data.δ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
            exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
              (by simpa using hψn.trans_le (min_le_right _ _))
          have hmemΩ : P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈ e₀.target := by
            rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ _ htw_δ 1
          have hed := P₀.hed_of_lt (ηn (φ n) δ_f) hnU _ (by rw [dist_comm]; exact (hdn t ht).2)
          rw [e₀.right_inv hmemΩ] at hed
          exact ⟨hed.2.1, fun he => hnen t ht (by rw [he, e₀.left_inv hnU.1])⟩
        have h6 : ∀ᶠ n in atTop, ‖(s (kn (φ n)))⁻¹ • ψ (kn (φ n)) (zn (φ n)) - ι v‖ <
            min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) :=
          hdiv_n.eventually (Metric.ball_mem_nhds _ (by positivity))
        filter_upwards [h1, h2, h3, h4, h5, h6] with n a1 a2 a3 a4 a5 a6
        exact ⟨a1, a2, a3, a4, a5, a6⟩
      obtain ⟨n, hnU, hδ_le, hpe_d, hψn, hseg, hdiv⟩ := hopen_V.exists
      let pn := ηn (φ n) δ_f
      let pe_n := e₀ pn
      let wn := ψ (kn (φ n)) (zn (φ n))
      obtain ⟨t, ht, hmvt⟩ := hdiff_mvt hnU.2 (by rw [Metric.mem_ball, dist_zero_right]; exact hψn.trans_le (min_le_right _ _)) hseg
      have htri : h_dist pe_n wn - h_dist pe_n 0 ≤ dist x (e_map (kn (φ n)) (zn (φ n))) - dist x p₀ := by
        have hsplit : dist x (e_map (kn (φ n)) (zn (φ n))) = dist x pn + dist pn (e_map (kn (φ n)) (zn (φ n))) := by
          have hd01 := hηnd (φ n) 0 ⟨le_rfl, dist_nonneg⟩ δ_f ⟨hδ_f.le, hδ_le⟩
          have hd1e := hηnd (φ n) δ_f ⟨hδ_f.le, hδ_le⟩ (dist (e_map (kn (φ n)) (zn (φ n))) x) ⟨dist_nonneg, le_rfl⟩
          have hd0e := hηnd (φ n) 0 ⟨le_rfl, dist_nonneg⟩ (dist (e_map (kn (φ n)) (zn (φ n))) x) ⟨dist_nonneg, le_rfl⟩
          rw [hηn0 (φ n), hηn1 (φ n)] at hd0e; rw [hηn0 (φ n)] at hd01; rw [hηn1 (φ n)] at hd1e
          rw [dist_comm x (e_map (kn (φ n)) (zn (φ n))), dist_comm x pn, dist_comm pn (e_map (kn (φ n)) (zn (φ n))), hd01, hd1e, hd0e,
            abs_of_neg (by linarith [hδ_f]), abs_of_nonpos (by linarith [hδ_le]), abs_of_nonpos (by linarith [dist_nonneg (x := e_map (kn (φ n)) (zn (φ n))) (y := x)])]
          ring
        have hw : dist pn (e_map (kn (φ n)) (zn (φ n))) = h_dist pe_n wn := by
          have hmemV := (hseg 1 (right_mem_Icc.mpr zero_le_one)).1; simp only [one_smul] at hmemV
          have h1 := (P₀.hrad_dist pe_n hnU.2 (P₀.data.invMap pe_n (P₀.data.expMap (x₀, wn)))
            (P₀.data.hinv_lt pe_n hnU.2 _ hmemV) 1 (right_mem_Icc.mpr zero_le_one)).1
          have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
          rw [e₀.left_inv hnU.1, hp1, ← P₀.data.hexp_eq, P₀.data.hright_inv pe_n hnU.2 _ hmemV, one_mul] at h1
          have h3 : gNorm P₀.G pe_n (P₀.data.invMap pe_n (P₀.data.expMap (x₀, wn))) < P₀.data.ε := by
            rw [← Real.sqrt_sq P₀.data.hε.le]
            exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (P₀.hG_pos pe_n (e₀.map_source hnU.1)) _)
              (P₀.data.hinv_lt pe_n hnU.2 _ hmemV)
          have hed := (P₀.hed_of_lt pn hnU (e_map (kn (φ n)) (zn (φ n))) (h1.trans_lt h3)).2.2
          rw [e₀.right_inv (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ wn (hψ_δ _ _) 1)] at hed
          exact hed
        have h0 : dist pn p₀ = h_dist pe_n 0 := by
          simp only [h_dist, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          exact (P₀.hdist_of_U pn hnU p₀ P₀.hz_U).1
        linarith [dist_triangle x pn p₀]
      have hquot : (h_dist pe_n wn - h_dist pe_n 0) / s (kn (φ n)) =
          grad_h pe_n (t • wn) ((s (kn (φ n)))⁻¹ • wn) := by
        rw [hmvt, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
      have hgd : ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ < ε / (2 * (‖ι v‖ + 1)) := by
        have hd_p : dist (pe_n, t • wn) (p_e, (0 : E)) < δg := by
          rw [Prod.dist_eq]
          refine max_lt hpe_d ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hψn.trans_le (min_le_left _ _))
        have hb := hgrad_bd hd_p
        change dist (grad_h pe_n (t • wn)) (grad_h p_e 0) < _ at hb
        rwa [dist_eq_norm] at hb
      have hdiv_norm : ‖(s (kn (φ n)))⁻¹ • wn‖ ≤ ‖ι v‖ + 1 := by
        have := norm_sub_norm_le ((s (kn (φ n)))⁻¹ • wn) (ι v)
        linarith [hdiv.trans_le (min_le_left _ _)]
      have herr1 : |grad_h pe_n (t • wn) ((s (kn (φ n)))⁻¹ • wn) - grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn)| < ε / 2 := by
        change ‖(grad_h pe_n (t • wn) - grad_h p_e 0) ((s (kn (φ n)))⁻¹ • wn)‖ < ε / 2
        calc ‖(grad_h pe_n (t • wn) - grad_h p_e 0) ((s (kn (φ n)))⁻¹ • wn)‖
            ≤ ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ * ‖(s (kn (φ n)))⁻¹ • wn‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ * (‖ι v‖ + 1) :=
              mul_le_mul_of_nonneg_left hdiv_norm (norm_nonneg _)
          _ < (ε / (2 * (‖ι v‖ + 1))) * (‖ι v‖ + 1) :=
              mul_lt_mul_of_pos_right hgd (by positivity)
          _ = ε / 2 := by
              have hne : ‖ι v‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have herr2 : |grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn) - grad_h p_e 0 (ι v)| < ε / 2 := by
        rw [← map_sub]
        calc ‖grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn - ι v)‖
            ≤ ‖grad_h p_e 0‖ * ‖(s (kn (φ n)))⁻¹ • wn - ι v‖ := ContinuousLinearMap.le_opNorm _ _
          _ < (‖grad_h p_e 0‖ + 1) * (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
              have hlt1 := hdiv.trans_le (min_le_right _ _)
              nlinarith [norm_nonneg (grad_h p_e 0), norm_nonneg ((s (kn (φ n)))⁻¹ • wn - ι v)]
          _ = ε / 2 := by
              have hne : ‖grad_h p_e 0‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hval : grad_h p_e 0 (ι v) = -⟪G₀ (v₀ x), ι v⟫ := by rw [hgrad_0]; simp [innerSL_apply_apply]
      have hle_q := div_le_div_of_nonneg_right htri (hs_pos (kn (φ n))).le
      rw [hquot] at hle_q
      rw [abs_lt] at herr1 herr2
      linarith [hle_bad (φ n)]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hupper ε hε, hlower ε hε] with p hu hl
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  let projP (u : E) : ℂ := ⟨⟪G₀ u, u₁⟫, ⟪G₀ u, u₂⟫⟩
  have hprojP_cont : Continuous projP :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((G₀.continuous).inner continuous_const).prodMk ((G₀.continuous).inner continuous_const))
  let θ : M → ℝ := fun x =>
    if projP (v₀ x) = 0 then 0 else Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))
  have hθ_meas : Measurable θ := by
    have hp_meas : Measurable (fun x => projP (v₀ x)) := hprojP_cont.measurable.comp hv₀_meas
    have hzero : MeasurableSet {x : M | projP (v₀ x) = 0} := hp_meas (measurableSet_singleton 0)
    have harg_meas : Measurable (fun x => Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) :=
      measurable_fract.comp ((Complex.measurable_arg.comp hp_meas).div_const _)
    have heq_f : Set.piecewise {x : M | projP (v₀ x) = 0}ᶜ (fun x => Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) (fun _ => 0) = θ := by
      funext x; by_cases h : projP (v₀ x) = 0 <;> simp [Set.piecewise, θ, h]
    rw [← heq_f]; exact harg_meas.piecewise hzero.compl measurable_const
  have hθ_mem : ∀ x : M, θ x ∈ Ico (0 : ℝ) 1 := fun x => by
    by_cases h : projP (v₀ x) = 0
    · simp [θ, h]
    · simp only [θ, h, ↓reduceIte]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hscore_eq : ∀ {x : M} (hpx : projP (v₀ x) ≠ 0) (v : ℂ),
      ⟪G₀ (v₀ x), ι v⟫ = ‖projP (v₀ x)‖ * score (θ x) v := fun {x} hpx v => by
    have hnorm_pos : 0 < ‖projP (v₀ x)‖ := norm_pos_iff.mpr hpx
    have hcos : Real.cos (2 * Real.pi * θ x) = (projP (v₀ x)).re / ‖projP (v₀ x)‖ := by
      simp only [θ, hpx, ↓reduceIte, Int.fract]
      rw [show 2 * Real.pi * (Complex.arg (projP (v₀ x)) / (2 * Real.pi) -
          ⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋) =
          Complex.arg (projP (v₀ x)) + (-⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [Real.pi_ne_zero]; ring,
        Real.cos_add_int_mul_two_pi, Complex.cos_arg hpx]
    have hsin : Real.sin (2 * Real.pi * θ x) = (projP (v₀ x)).im / ‖projP (v₀ x)‖ := by
      simp only [θ, hpx, ↓reduceIte, Int.fract]
      rw [show 2 * Real.pi * (Complex.arg (projP (v₀ x)) / (2 * Real.pi) -
          ⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋) =
          Complex.arg (projP (v₀ x)) + (-⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [Real.pi_ne_zero]; ring,
        Real.sin_add_int_mul_two_pi, Complex.sin_arg]
    simp only [score, hcos, hsin, ι, inner_add_right, inner_smul_right]
    change v.re * ⟪G₀ (v₀ x), u₁⟫ + v.im * ⟪G₀ (v₀ x), u₂⟫ =
      ‖projP (v₀ x)‖ * ((projP (v₀ x)).re / ‖projP (v₀ x)‖ * v.re +
        (projP (v₀ x)).im / ‖projP (v₀ x)‖ * v.im)
    field_simp [hnorm_pos.ne']; dsimp only [projP]
  have hray_null : ∀ α : ℝ, μ {x : M | θ x = α} = 0 := by
    intro α
    let a_vec : E := (-Real.sin (2 * Real.pi * α)) • u₁ + Real.cos (2 * Real.pi * α) • u₂
    have ha_ne : a_vec ≠ 0 := by
      intro h0
      have hsq := hι_inner ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
        ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
      change ⟪G₀ a_vec, a_vec⟫ = _ at hsq
      rw [h0, map_zero, inner_zero_left] at hsq
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α)]
    have hnull_hyp := null_minDir_hyperplane hm p₀ P₀ hδ₀ hδ₀_W hδ₀_ε ha_ne
    have hsub : {x : M | θ x = α} ⊆ U_uniqᶜ ∪
        {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪G₀ a_vec, u⟫ = 0} := by
      intro x hx
      by_cases hxU : x ∈ U_uniq
      · right; refine ⟨v₀ x, hv₀_spec hxU, ?_⟩
        rw [hG₀_sym]
        by_cases hpx : projP (v₀ x) = 0
        · simp only [a_vec, inner_add_right, inner_smul_right]
          have h1 : ⟪G₀ (v₀ x), u₁⟫ = 0 := by change (projP (v₀ x)).re = 0; rw [hpx]; rfl
          have h2 : ⟪G₀ (v₀ x), u₂⟫ = 0 := by change (projP (v₀ x)).im = 0; rw [hpx]; rfl
          simp [h1, h2]
        · have heq := hscore_eq hpx ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
          have hα : θ x = α := hx
          rw [hα] at heq
          change ⟪G₀ (v₀ x), a_vec⟫ = ‖projP (v₀ x)‖ * score α ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩ at heq
          rw [heq]; simp only [score]; ring
      · exact Or.inl hxU
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hμ_U_uniq_compl, hnull_hyp, add_zero]))) bot_le
  have hwedge_pos : ∀ a b : ℝ, a < b → 0 < μ {x : M | InArc (θ x) a b} := by
    intro a b hab
    let t₀ : ℝ := (a + b) / 2
    have ht₀_a : a < t₀ := by dsimp [t₀]; linarith
    have ht₀_b : t₀ < b := by dsimp [t₀]; linarith
    let u₀ : E := (ρ_d / 2) • (Real.cos (2 * Real.pi * t₀) • u₁ + Real.sin (2 * Real.pi * t₀) • u₂)
    have hgn_u0 : gNorm P₀.G x₀ u₀ = ρ_d / 2 := by
      have h1 := hι_gnorm ⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩
      have hnorm : ‖(⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.cos_sq_add_sin_sq]
      simp only [u₀, gNorm_smul, abs_of_pos (half_pos hρ_d)]
      change (ρ_d / 2) * gNorm P₀.G x₀ (ι ⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩) = ρ_d / 2
      rw [h1, hnorm, mul_one]
    have hu0_δ := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
      simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
        inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).1
    have hu0_δ' : u₀ ∈ Metric.ball (0 : E) P₀.data.δ := by
      rwa [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul] at hu0_δ
    have hproj_u0 : projP u₀ = ⟨(ρ_d / 2) * Real.cos (2 * Real.pi * t₀), (ρ_d / 2) * Real.sin (2 * Real.pi * t₀)⟩ := by
      apply Complex.ext
      · change ⟪G₀ u₀, u₁⟫ = _
        simp only [u₀, map_smul, map_add, inner_smul_left, inner_add_left, RCLike.conj_to_real, hu1_sq, hu21]
        ring
      · change ⟪G₀ u₀, u₂⟫ = _
        simp only [u₀, map_smul, map_add, inner_smul_left, inner_add_left, RCLike.conj_to_real, hu12, hu2_sq]
        ring
    have hproj_u0_ne : projP u₀ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      rw [hproj_u0] at hre him
      have h1 : Real.cos (2 * Real.pi * t₀) = 0 :=
        (mul_eq_zero.mp (by simpa using hre)).resolve_left (half_pos hρ_d).ne'
      have h2 : Real.sin (2 * Real.pi * t₀) = 0 :=
        (mul_eq_zero.mp (by simpa using him)).resolve_left (half_pos hρ_d).ne'
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t₀)]
    let angOk (w : ℂ) : Prop := w ≠ 0 ∧ ∃ k : ℤ,
      a < Complex.arg w / (2 * Real.pi) + k ∧ Complex.arg w / (2 * Real.pi) + k < b
    have hang_u0 : angOk (projP u₀) := by
      refine ⟨hproj_u0_ne, ?_⟩
      let k : ℤ := round (t₀ - Complex.arg (projP u₀) / (2 * Real.pi))
      have hnorm_u0 : ‖projP u₀‖ = ρ_d / 2 := by
        rw [hproj_u0, Complex.norm_def, Complex.normSq_mk]
        have hsq : (ρ_d / 2 * Real.cos (2 * Real.pi * t₀)) * (ρ_d / 2 * Real.cos (2 * Real.pi * t₀)) +
            (ρ_d / 2 * Real.sin (2 * Real.pi * t₀)) * (ρ_d / 2 * Real.sin (2 * Real.pi * t₀)) = (ρ_d / 2) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t₀)]
        rw [hsq, Real.sqrt_sq (half_pos hρ_d).le]
      have hcos1 : Real.cos (2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀)) = 1 := by
        rw [show 2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀) =
            (Complex.arg (projP u₀) - 2 * Real.pi * t₀) + k * (2 * Real.pi) by field_simp [Real.pi_ne_zero]; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_sub, Complex.cos_arg hproj_u0_ne, Complex.sin_arg,
          hnorm_u0, hproj_u0]
        simp only
        have hr_ne : ρ_d / 2 ≠ 0 := (half_pos hρ_d).ne'
        field_simp [hr_ne]; linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t₀)]
      have hdiff_le : |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| ≤ 1 / 2 := by
        have := abs_sub_round (t₀ - Complex.arg (projP u₀) / (2 * Real.pi))
        rw [show Complex.arg (projP u₀) / (2 * Real.pi) + (k : ℝ) - t₀ =
          -((t₀ - Complex.arg (projP u₀) / (2 * Real.pi)) - k) by ring, abs_neg]; exact this
      have hzero : Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀ = 0 := by
        by_contra hne
        have hpos_a : 0 < |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| := abs_pos.mpr hne
        have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi * |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀|)
        rw [Real.cos_zero, show 2 * Real.pi * |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| =
          |2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀)| by
            rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)], Real.cos_abs, hcos1] at hlt
        exact lt_irrefl 1 hlt
      exact ⟨k, by linarith, by linarith⟩
    have hang_open : IsOpen {w : ℂ | angOk w} := by
      refine isOpen_iff_mem_nhds.mpr fun w ⟨hw_ne, k, hk1, hk2⟩ => ?_
      let tz := Complex.arg w / (2 * Real.pi) + k
      let ε_t := min (tz - a) (b - tz) / 2
      have hε_t : 0 < ε_t := half_pos (lt_min (sub_pos.mpr hk1) (sub_pos.mpr hk2))
      let c_vec : ℂ := ⟨Real.cos (2 * Real.pi * tz), Real.sin (2 * Real.pi * tz)⟩
      let cone (z : ℂ) : Prop :=
        z ≠ 0 ∧ Real.cos (2 * Real.pi * min ε_t (1 / 8)) * ‖z‖ < z.re * c_vec.re + z.im * c_vec.im
      have hcone_open : IsOpen {z : ℂ | cone z} :=
        (isOpen_ne.inter (isOpen_lt (continuous_const.mul continuous_norm)
          ((Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const))))
      have hw_cone : w ∈ {z : ℂ | cone z} := by
        refine ⟨hw_ne, ?_⟩
        have hdot : w.re * c_vec.re + w.im * c_vec.im = ‖w‖ := by
          simp only [c_vec, tz,
            show 2 * Real.pi * (Complex.arg w / (2 * Real.pi) + (k : ℝ)) =
              Complex.arg w + k * (2 * Real.pi) by field_simp [Real.pi_ne_zero],
            Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
            Complex.cos_arg hw_ne, Complex.sin_arg]
          have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
          field_simp [norm_ne_zero_iff.mpr hw_ne]; linarith
        rw [hdot]
        have hclt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < 1 := by
          have hcos_lt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨mul_nonneg (by positivity) (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)).le,
               by have := min_le_right ε_t (1 / 8); nlinarith [Real.pi_pos]⟩
              (mul_pos (by positivity) (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)))
          rwa [Real.cos_zero] at hcos_lt
        nlinarith [norm_pos_iff.mpr hw_ne]
      filter_upwards [hcone_open.mem_nhds hw_cone] with z ⟨hz_ne, hz_dot⟩
      refine ⟨hz_ne, ?_⟩
      let α_z := Complex.arg z / (2 * Real.pi)
      have hcos_eq : Real.cos (2 * Real.pi * (α_z - tz)) = (z.re * c_vec.re + z.im * c_vec.im) / ‖z‖ := by
        simp only [c_vec, α_z, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi) - tz) =
            Complex.arg z - 2 * Real.pi * tz by field_simp [Real.pi_ne_zero],
          Real.cos_sub, Complex.cos_arg hz_ne, Complex.sin_arg]; ring
      have hcos_gt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < Real.cos (2 * Real.pi * (α_z - tz)) := by
        rw [hcos_eq, lt_div_iff₀ (norm_pos_iff.mpr hz_ne)]; exact hz_dot
      let m_z : ℤ := round (tz - α_z)
      have hdiff_le : |(α_z + m_z) - tz| ≤ 1 / 2 := by
        have := abs_sub_round (tz - α_z)
        rw [show (α_z + (m_z : ℝ)) - tz = -((tz - α_z) - m_z) by ring, abs_neg]; exact this
      have hcos_mz : Real.cos (2 * Real.pi * ((α_z + m_z) - tz)) = Real.cos (2 * Real.pi * (α_z - tz)) := by
        rw [show 2 * Real.pi * ((α_z + m_z) - tz) = 2 * Real.pi * (α_z - tz) + m_z * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      rw [← hcos_mz] at hcos_gt
      have habs_lt : |(α_z + m_z) - tz| < min ε_t (1 / 8) := by
        by_contra hge; push Not at hge
        have hpi2 : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
        have hle := Real.strictAntiOn_cos.antitoneOn
          ⟨mul_nonneg hpi2.le (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)).le,
           by have := min_le_right ε_t (1 / 8); nlinarith [Real.pi_pos]⟩
          ⟨mul_nonneg hpi2.le (abs_nonneg ((α_z + m_z) - tz)),
           by nlinarith [hdiff_le, Real.pi_pos]⟩
          (mul_le_mul_of_nonneg_left hge hpi2.le)
        rw [← Real.cos_abs (2 * Real.pi * ((α_z + m_z) - tz)), abs_mul, abs_of_pos hpi2] at hcos_gt
        linarith
      have hlt_εt := habs_lt.trans_le (min_le_left _ _)
      rw [abs_lt] at hlt_εt
      have hε_le1 : ε_t ≤ tz - a := by dsimp only [ε_t]; linarith [min_le_left (tz - a) (b - tz)]
      have hε_le2 : ε_t ≤ b - tz := by dsimp only [ε_t]; linarith [min_le_right (tz - a) (b - tz)]
      exact ⟨m_z, by linarith [hlt_εt.1], by linarith [hlt_εt.2]⟩
    let W_euc : Set E := Metric.ball (0 : E) P₀.data.δ ∩
      {v : E | gNorm P₀.G x₀ v < ρ_d ∧ 0 < gNorm P₀.G x₀ v ∧ angOk (projP v)} ∩
      (fun v => P₀.data.expMap (x₀, v)) ⁻¹' (e₀ '' P₀.W)
    have hW_euc_open : IsOpen W_euc := by
      have hW_img_open : IsOpen (e₀ '' P₀.W) := by
        have hEq : e₀ '' P₀.W = e₀.target ∩ e₀.symm ⁻¹' P₀.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨e₀.map_source (P₀.hW_sub_U hw).1, by change e₀.symm (e₀ w) ∈ P₀.W; rwa [e₀.left_inv (P₀.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨e₀.symm y, hw, e₀.right_inv hy⟩
        rw [hEq]; exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target P₀.hW_open
      refine isOpen_iff_mem_nhds.mpr fun v ⟨⟨hvδ, hv1, hv2, hv3⟩, hv4⟩ => ?_
      have hgn_c : ContinuousAt (fun w : E => gNorm P₀.G x₀ w) v :=
        (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)).continuousAt
      have hexp_c := (P₀.data.hexp_c1 x₀ hx₀_δ v hvδ).continuousAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hvδ,
        hgn_c.preimage_mem_nhds (Iio_mem_nhds hv1),
        hgn_c.preimage_mem_nhds (Ioi_mem_nhds hv2),
        hprojP_cont.continuousAt.preimage_mem_nhds (hang_open.mem_nhds hv3),
        hexp_c.preimage_mem_nhds (hW_img_open.mem_nhds hv4)] with w a1 a2 a3 a4 a5
      exact ⟨⟨a1, a2, a3, a4⟩, a5⟩
    have hu0_mem : u₀ ∈ W_euc := by
      refine ⟨⟨hu0_δ', by rw [hgn_u0]; linarith, by rw [hgn_u0]; positivity, hang_u0⟩, ?_⟩
      have hdist_le : dist p₀ (e₀.symm (P₀.data.expMap (x₀, u₀))) ≤ δ₀ := by
        have h1 := (P₀.hrad_dist x₀ hx₀_r u₀ (by
          have := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
            simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
              inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).2
          have hsq := this.trans (by nlinarith [P₀.data.hε] : (P₀.data.ε / 2) ^ 2 < P₀.data.ε ^ 2)
          have hsm : (ρ_d / 2) • (ρ_d / 2)⁻¹ • u₀ = u₀ := by rw [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul]
          rw [hsm] at hsq; exact hsq)
          1 (right_mem_Icc.mpr zero_le_one)).1
        have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
        rw [e₀.left_inv (mem_chart_source E p₀), hp1, ← P₀.data.hexp_eq, one_mul, hgn_u0] at h1
        have hρ_def : ρ_d = δ₀ / 2 := rfl; linarith
      refine ⟨e₀.symm (P₀.data.expMap (x₀, u₀)), hδ₀_W _ hdist_le,
        e₀.right_inv (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ u₀ hu0_δ' 1)⟩
    have hW_sub_wedge : (fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' W_euc ⊆ {x : M | InArc (θ x) a b} := by
      rintro _ ⟨v, ⟨⟨hvδ, hv_lt, hv_pos, hv_ang⟩, hvW⟩, rfl⟩
      let x := e₀.symm (P₀.data.expMap (x₀, v))
      have hmemΩ : P₀.data.expMap (x₀, v) ∈ e₀.target := by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ 1
      have hxW : x ∈ P₀.W := by
        obtain ⟨y, hyW, hy_eq⟩ := hvW
        dsimp only at hy_eq
        have : x = y := by rw [show x = e₀.symm (P₀.data.expMap (x₀, v)) from rfl, ← hy_eq, e₀.left_inv (P₀.hW_sub_U hyW).1]
        rwa [this]
      have hxU : x ∈ P₀.U := P₀.hW_sub_U hxW
      have hv_eq : P₀.data.invMap x₀ (e₀ x) = v := by
        rw [e₀.right_inv hmemΩ, P₀.data.hleft_inv x₀ hx₀_δ v hvδ]
      have hdx : dist p₀ x = gNorm P₀.G x₀ v := by
        rw [(P₀.hdist_of_U p₀ P₀.hz_U x hxU).1, hv_eq]
      have hx_ne : x ≠ p₀ := fun he => hv_pos.ne' (by rw [← hdx, he, dist_self])
      have hmd_v : MinDir p₀ P₀ δ₀ x ((gNorm P₀.G x₀ v)⁻¹ • v) := by
        have hgn1 : gNorm P₀.G x₀ ((gNorm P₀.G x₀ v)⁻¹ • v) = 1 := by
          simp [gNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
        refine ⟨hx_ne, hgn1, fun t => e₀.symm (P₀.data.geod (x₀, v) (projUI (t / gNorm P₀.G x₀ v))),
            ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [zero_div]
          have h0 : projUI 0 = (0 : UI) := Subtype.ext (projUI_of_mem (left_mem_Icc.mpr zero_le_one))
          rw [h0, P₀.data.hgeod_eq x₀ hx₀_δ v hvδ 0]; simp; exact e₀.left_inv (mem_chart_source E p₀)
        · dsimp only; rw [hdx, div_self hv_pos.ne']
          have h1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
          rw [h1, ← P₀.data.hexp_eq]
        · intro s hs t ht
          rw [hdx] at hs ht
          have hle_ord : ∀ s₁ s₂, s₁ ∈ Icc 0 (gNorm P₀.G x₀ v) → s₂ ∈ Icc 0 (gNorm P₀.G x₀ v) →
              s₁ ≤ s₂ → dist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) = s₂ - s₁ := by
            intro s₁ s₂ hs₁ hs₂ hs12
            rcases hs12.eq_or_lt with rfl | hlt
            · simp
            have hv_sq : ⟪G₀ v, v⟫ < P₀.data.ε ^ 2 := by
              have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos v)
              have hρ_def : ρ_d = δ₀ / 2 := rfl
              nlinarith [P₀.data.hε, hδ₀_ε]
            have h01 := (P₀.hrad_dist x₀ hx₀_r v hv_sq (s₁ / gNorm P₀.G x₀ v)
              ⟨div_nonneg hs₁.1 hv_pos.le, (div_le_one hv_pos).mpr hs₁.2⟩).1
            have h21 := (P₀.hrad_dist x₀ hx₀_r v hv_sq (s₂ / gNorm P₀.G x₀ v)
              ⟨div_nonneg hs₂.1 hv_pos.le, (div_le_one hv_pos).mpr hs₂.2⟩).2
            rw [e₀.left_inv (mem_chart_source E p₀), div_mul_cancel₀ _ hv_pos.ne'] at h01
            rw [show (1 - s₂ / gNorm P₀.G x₀ v) * gNorm P₀.G x₀ v = gNorm P₀.G x₀ v - s₂ by field_simp [hv_pos.ne']] at h21
            have h12_le : dist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) ≤ s₂ - s₁ := by
              let γe : ℝ → E := fun r => x₀ + intFun (P₀.data.vel (x₀, v)) r
              have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e₀.symm ∘ γe) (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) :=
                (contMDiffOn_extChartAt_symm p₀).comp (by
                  rw [contMDiffOn_iff_contDiffOn]
                  exact (contDiff_one_iff_deriv.mpr
                    ⟨fun r => ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).differentiableAt,
                     ((P₀.data.vel (x₀, v)).continuous.comp continuous_projUI).congr fun r =>
                       ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).deriv.symm⟩).contDiffOn)
                  fun r hr => by
                    have hm : r ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hr.1, hr.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                    have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI r); rw [projUI_of_mem hm] at he
                    change γe r ∈ (extChartAt 𝓘(ℝ, E) p₀).target; dsimp only [γe, intFun]; rw [← he]
                    simpa [extChartAt_target] using P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI r)
              have hlen_le : pathELength 𝓘(ℝ, E) (e₀.symm ∘ γe) (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v) ≤
                  ENNReal.ofReal (s₂ - s₁) := by
                rw [pathELength_eq_lintegral_mfderivWithin_Icc]
                have heq_f : ∀ r ∈ Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v),
                    ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                      (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1‖ₑ = ENNReal.ofReal (gNorm P₀.G x₀ v) := by
                  intro r hr
                  have hm : r ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hr.1, hr.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                  have hγr_eq : γe r = P₀.data.geod (x₀, v) (projUI r) := by
                    have := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI r); rw [projUI_of_mem hm] at this; exact this.symm
                  have hmem : γe r ∈ e₀.target := by rw [hγr_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI r)
                  have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r)) :=
                    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := p₀) (e₀.map_target hmem)
                  rw [← ofReal_norm, P₀.hnorm_chart _ (e₀.map_target hmem)]
                  have hd_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r))
                      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1) = P₀.data.vel (x₀, v) (projUI r) := by
                    have hc := mfderiv_comp_mfderivWithin r hmd_e (hγ_c1.mdifferentiableOn one_ne_zero r hr)
                      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
                          exact uniqueDiffOn_Icc ((div_lt_div_iff_of_pos_right hv_pos).mpr hlt) r hr)
                    have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1 =
                        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r))
                          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                            (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1) := congrArg (fun L => L 1) hc
                    rw [← hcomp2]
                    have heq_on : EqOn (e₀ ∘ (e₀.symm ∘ γe)) γe (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) :=
                      fun u hu => e₀.right_inv (by
                        have hmu : u ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hu.1, hu.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                        have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI u); rw [projUI_of_mem hmu] at he
                        dsimp only [γe, intFun]; rw [← he]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI u))
                    have hd_on : HasDerivWithinAt (e₀ ∘ (e₀.symm ∘ γe)) (P₀.data.vel (x₀, v) (projUI r))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r :=
                      ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).hasDerivWithinAt.congr
                        heq_on (heq_on hr)
                    have hud : UniqueDiffWithinAt ℝ (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r :=
                      uniqueDiffOn_Icc ((div_lt_div_iff_of_pos_right hv_pos).mpr hlt) r hr
                    have hfd := hd_on.hasFDerivWithinAt.fderivWithin hud
                    have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r =
                        fderivWithin ℝ (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r := mfderivWithin_eq_fderivWithin
                    rw [hmf]
                    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) hfd).trans (by simp)
                  rw [hd_eq, e₀.right_inv hmem, hγr_eq]
                  unfold gNorm; rw [P₀.data.hspeed x₀ hx₀_δ v hvδ (projUI r)]
                have := MeasureTheory.setLIntegral_congr_fun (μ := MeasureTheory.volume) measurableSet_Icc heq_f
                rw [this, MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
                  ← ENNReal.ofReal_mul (gNorm_nonneg _ _ _)]
                apply le_of_eq; congr 1; field_simp [hv_pos.ne']
              have hed : edist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                  (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) ≤ ENNReal.ofReal (s₂ - s₁) := by
                rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
                refine (riemannianEDist_le_pathELength hγ_c1 ?_ ?_ (div_le_div_of_nonneg_right hs12 hv_pos.le)).trans hlen_le
                · change e₀.symm (γe (s₁ / gNorm P₀.G x₀ v)) = _
                  have hm : s₁ / gNorm P₀.G x₀ v ∈ Icc 0 1 := ⟨div_nonneg hs₁.1 hv_pos.le, (div_le_one hv_pos).mpr hs₁.2⟩
                  have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI (s₁ / gNorm P₀.G x₀ v)); rw [projUI_of_mem hm] at he
                  dsimp only [γe, intFun]; rw [← he]
                · change e₀.symm (γe (s₂ / gNorm P₀.G x₀ v)) = _
                  have hm : s₂ / gNorm P₀.G x₀ v ∈ Icc 0 1 := ⟨div_nonneg hs₂.1 hv_pos.le, (div_le_one hv_pos).mpr hs₂.2⟩
                  have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI (s₂ / gNorm P₀.G x₀ v)); rw [projUI_of_mem hm] at he
                  dsimp only [γe, intFun]; rw [← he]
              rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hs12)).mp hed
            have htri1 := dist_triangle p₀ (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
              (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v))))
            have htri2 := dist_triangle p₀ (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) x
            exact le_antisymm h12_le (by linarith)
          rcases le_total s t with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hle_ord s t hs ht h
          · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_ord t s ht hs h
        · intro t ht
          have hρ_def : ρ_d = δ₀ / 2 := rfl
          have hlam : gNorm P₀.G x₀ v / δ₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hv_pos.le hδ₀.le, (div_le_one hδ₀).mpr (by linarith)⟩
          have ht1 : t / gNorm P₀.G x₀ v ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hv_pos.le, (div_le_one hv_pos).mpr (by rw [← hdx]; exact ht.2.trans (min_le_right _ _))⟩
          have ht2 : t / δ₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hδ₀.le, (div_le_one hδ₀).mpr (ht.2.trans (min_le_left _ _))⟩
          have hδu_δ := (hunit_δ ((gNorm P₀.G x₀ v)⁻¹ • v) (by
            simp [gNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']) δ₀ hδ₀.le le_rfl).1
          have hsm : v = (gNorm P₀.G x₀ v / δ₀) • (δ₀ • ((gNorm P₀.G x₀ v)⁻¹ • v)) := by
            rw [smul_smul, smul_smul, mul_assoc]
            have : gNorm P₀.G x₀ v / δ₀ * (δ₀ * (gNorm P₀.G x₀ v)⁻¹) = 1 := by field_simp [hδ₀.ne', hv_pos.ne']
            rw [this, one_smul]
          dsimp only
          rw [show P₀.data.geod (x₀, v) = P₀.data.geod (x₀, (gNorm P₀.G x₀ v / δ₀) • (δ₀ • ((gNorm P₀.G x₀ v)⁻¹ • v))) by rw [← hsm],
            P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam (projUI (t / gNorm P₀.G x₀ v))]
          congr 2; exact Subtype.ext (by simp [projUI_of_mem ht1, projUI_of_mem ht2]; field_simp [hδ₀.ne', hv_pos.ne'])
      have hx_uniq : x ∈ U_uniq := by
        refine ⟨hx_ne, (gNorm P₀.G x₀ v)⁻¹ • v, hmd_v, ?_⟩
        intro u' hu'
        obtain ⟨_, hgn_u', γ, hγ0, hγ1, hγd, hγi⟩ := hu'
        have hγ_U : ∀ t ∈ Icc 0 (dist p₀ x), γ t ∈ P₀.U := fun t ht =>
          P₀.hW_sub_U (hδ₀_W (γ t) (by
            rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
            have : ρ_d = δ₀ / 2 := rfl; linarith [ht.2, hdx]))
        have hrad := P₀.hunique_radial P₀.hz_U hxU hx_ne.symm hγ0 hγ1 hγd hγ_U
          (dist p₀ x) ⟨dist_nonneg, le_rfl⟩
        have hρ_def : ρ_d = δ₀ / 2 := rfl
        have hinit_end := hγi (dist p₀ x) ⟨dist_nonneg, le_min (by linarith) le_rfl⟩
        rw [hγ1] at hinit_end
        have hδu'_δ := (hunit_δ u' hgn_u'.le δ₀ hδ₀.le le_rfl).1
        have hlam : dist p₀ x / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hδ₀.le, (div_le_one hδ₀).mpr (by linarith)⟩
        have hdu'_δ := (hunit_δ u' hgn_u'.le (dist p₀ x) dist_nonneg (by linarith)).1
        have hexp_eq : P₀.data.expMap (x₀, dist p₀ x • u') = P₀.data.expMap (x₀, v) := by
          rw [show dist p₀ x • u' = (dist p₀ x / δ₀) • (δ₀ • u') by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ hx₀_δ _ hδu'_δ _ hlam 1]
          have hpeq : (⟨dist p₀ x / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (dist p₀ x / δ₀) :=
            Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq, ← e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu'_δ _), ← hinit_end,
            e₀.right_inv hmemΩ]
        have hsm_eq : dist p₀ x • u' = v := by
          have := P₀.data.hleft_inv x₀ hx₀_δ _ hdu'_δ
          rw [hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v hvδ] at this; exact this.symm
        rw [hdx] at hsm_eq
        exact smul_right_injective E hv_pos.ne' (by
          simpa [smul_smul, mul_inv_cancel₀ hv_pos.ne'] using hsm_eq)
      have hv0_x : v₀ x = (gNorm P₀.G x₀ v)⁻¹ • v := (hv₀_uniq hx_uniq hmd_v).symm
      have hproj_eq : projP (v₀ x) = ((gNorm P₀.G x₀ v)⁻¹ : ℝ) * projP v := by
        rw [hv0_x]; apply Complex.ext <;> simp [projP, map_smul, inner_smul_left]
      have hpx_ne : projP (v₀ x) ≠ 0 := by
        rw [hproj_eq]; exact mul_ne_zero (by exact_mod_cast (inv_pos.mpr hv_pos).ne') hv_ang.1
      have harg_eq : Complex.arg (projP (v₀ x)) = Complex.arg (projP v) := by
        rw [hproj_eq]; exact Complex.arg_real_mul _ (inv_pos.mpr hv_pos)
      obtain ⟨k, hk1, hk2⟩ := hv_ang.2
      have hθ_eq : θ x = Complex.arg (projP v) / (2 * Real.pi) - ⌊Complex.arg (projP v) / (2 * Real.pi)⌋ := by
        change (if projP (v₀ x) = 0 then 0 else Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) = _
        rw [if_neg hpx_ne, harg_eq, Int.fract]
      refine ⟨k + ⌊Complex.arg (projP v) / (2 * Real.pi)⌋, ?_, ?_⟩
      · change a < θ x + _; rw [hθ_eq]; push_cast; linarith
      · change θ x + _ < b; rw [hθ_eq]; push_cast; linarith
    have hW_euc_pos : 0 < Measure.hausdorffMeasure (m : ℝ) W_euc := by
      have hfin_pos : 0 < Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) W_euc :=
        hW_euc_open.measure_pos _ ⟨u₀, hu0_mem⟩
      rwa [finrank_euclideanSpace_fin] at hfin_pos
    have hpull : W_euc ⊆ (fun x => P₀.data.invMap x₀ (e₀ x)) ''
        ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' W_euc) := by
      intro v hv
      refine ⟨e₀.symm (P₀.data.expMap (x₀, v)), mem_image_of_mem _ hv, ?_⟩
      dsimp only; rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v hv.1.1 1), ← P₀.data.hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v hv.1.1]
    have hinv_lip_on : ∃ U₀ ∈ 𝓝 u₀, ∃ C₀ : ℝ≥0,
        U₀ ⊆ W_euc ∧ LipschitzOnWith C₀ (fun x => P₀.data.invMap x₀ (e₀ x))
          ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := by
      have hinv_cd := P₀.data.hinv_c1_V x₀ hx₀_r (P₀.data.expMap (x₀, u₀)) (by
        have hlt := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
          simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
            inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).2
        exact ⟨(x₀, u₀), ⟨rfl, by
          have hsq := hlt.trans (by nlinarith [P₀.data.hε] : (P₀.data.ε / 2) ^ 2 < P₀.data.ε ^ 2)
          have hsm : (ρ_d / 2) • (ρ_d / 2)⁻¹ • u₀ = u₀ := by rw [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul]
          rw [hsm] at hsq; exact hsq⟩, rfl⟩)
      obtain ⟨V_inv, hV_inv, C_inv, hC_inv⟩ := contDiffAt_locally_lipschitz hinv_cd
      have hpre := (P₀.data.hexp_c1 x₀ hx₀_δ u₀ hu0_δ').continuousAt.preimage_mem_nhds hV_inv
      obtain ⟨U₀, hU₀_sub, hU₀_open, hu0_U₀⟩ := mem_nhds_iff.mp (inter_mem (hW_euc_open.mem_nhds hu0_mem) hpre)
      refine ⟨U₀, hU₀_open.mem_nhds hu0_U₀, C_inv * P₀.C_lip, fun v hv => (hU₀_sub hv).1, ?_⟩
      refine hC_inv.comp (P₀.hlip_chart.mono ?_) ?_
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨y, hyW, hy_eq⟩ := (hU₀_sub hv).1.2
        dsimp only at hy_eq ⊢
        have : e₀.symm (P₀.data.expMap (x₀, v)) = y := by rw [← hy_eq, e₀.left_inv (P₀.hW_sub_U hyW).1]
        rwa [this]
      · rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v (hU₀_sub hv).1.1.1 1), ← P₀.data.hexp_eq]
        exact (hU₀_sub hv).2
    obtain ⟨U₀, hU₀_nhds, C₀, hU₀_sub, hC₀⟩ := hinv_lip_on
    obtain ⟨U₀', hU₀'_sub, hU₀'_open, hu0_U₀'⟩ := mem_nhds_iff.mp hU₀_nhds
    have hU₀'_pos : 0 < Measure.hausdorffMeasure (m : ℝ) U₀' := by
      have := hU₀'_open.measure_pos (μ := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)) ⟨u₀, hu0_U₀'⟩
      rwa [finrank_euclideanSpace_fin] at this
    have hsub_img : U₀' ⊆ (fun x => P₀.data.invMap x₀ (e₀ x)) ''
        ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := fun v hv =>
      ⟨e₀.symm (P₀.data.expMap (x₀, v)), mem_image_of_mem _ (hU₀'_sub hv), by
        dsimp only; rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v (hU₀_sub (hU₀'_sub hv)).1.1 1),
          ← P₀.data.hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v (hU₀_sub (hU₀'_sub hv)).1.1]⟩
    have hineq : Measure.hausdorffMeasure (m : ℝ) U₀' ≤
        (C₀ : ℝ≥0∞) ^ (m : ℝ) * μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) :=
      (measure_mono hsub_img).trans (hC₀.hausdorffMeasure_image_le (Nat.cast_nonneg m))
    have hpos_img : 0 < μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := by
      by_contra hle; push Not at hle
      have h0 : μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) = 0 := le_antisymm hle bot_le
      rw [h0, mul_zero] at hineq
      exact hU₀'_pos.ne' (le_antisymm hineq bot_le)
    exact lt_of_lt_of_le hpos_img (measure_mono ((image_mono hU₀_sub).trans hW_sub_wedge))
  let c : ℝ := μ.real Set.univ
  have hc_pos : 0 < c := by
    have h1 := hwedge_pos 0 1 zero_lt_one
    have h2 : 0 < μ Set.univ := lt_of_lt_of_le h1 (measure_mono (subset_univ _))
    exact ENNReal.toReal_pos h2.ne' (measure_ne_top μ Set.univ)
  let F : ℝ → ℝ := fun t => (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < Int.fract t}
  have hF_period : ∀ t : ℝ, F (t + 1) = F t + 1 := fun t => by
    simp only [F, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]; ring
  have hF_arc : ∀ a b : ℝ, a < b → b ≤ a + 1 →
      μ.real {x : M | InArc (θ x) a b} = c * (F b - F a) := by
    intro a b hab hba
    have hfl_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab.le
    have hfl_hi : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
      have := Int.floor_mono hba; rwa [Int.floor_add_one] at this
    have hrc : ⌊b⌋ = ⌊a⌋ ∨ ⌊b⌋ = ⌊a⌋ + 1 := by omega
    have hlt_meas : ∀ t : ℝ, MeasurableSet {x : M | θ x < t} := fun t => hθ_meas measurableSet_Iio
    rcases hrc with hEq | hSucc
    · have hfab : Int.fract a < Int.fract b := by
        simp only [Int.fract, hEq]; linarith
      have hset : {x : M | InArc (θ x) a b} = {x : M | Int.fract a < θ x ∧ θ x < Int.fract b} := by
        ext x; constructor
        · rintro ⟨k, hk1, hk2⟩
          have hk_eq : k = ⌊a⌋ := by
            have h1 : (⌊a⌋ : ℝ) + Int.fract a < θ x + k := by linarith [Int.floor_add_fract a]
            have h2 : θ x + k < (⌊a⌋ : ℝ) + Int.fract b := by rw [← hEq]; linarith [Int.floor_add_fract b]
            have hθ1 : 0 ≤ θ x := (hθ_mem x).1; have hθ2 : θ x < 1 := (hθ_mem x).2
            have hlow : (-1 : ℝ) < (k : ℝ) - ⌊a⌋ := by linarith [Int.fract_nonneg a]
            have hhigh : (k : ℝ) - ⌊a⌋ < 1 := by linarith [Int.fract_lt_one b]
            have : -1 < k - ⌊a⌋ := by exact_mod_cast hlow
            have : k - ⌊a⌋ < 1 := by exact_mod_cast hhigh
            omega
          subst hk_eq
          exact ⟨by linarith [Int.floor_add_fract a], by rw [← hEq] at hk2; linarith [Int.floor_add_fract b]⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⌊a⌋, by linarith [Int.floor_add_fract a],
            by rw [← hEq]; linarith [Int.floor_add_fract b]⟩
      rw [hset]
      have hdiff_eq : {x : M | Int.fract a < θ x ∧ θ x < Int.fract b} =
          ({x : M | θ x < Int.fract b} \ {x : M | θ x < Int.fract a}) \ {x : M | θ x = Int.fract a} := by
        ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1.le⟩, h1.ne'⟩
        · rintro ⟨⟨h2, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
      have hsub_meas : {x : M | θ x < Int.fract a} ⊆ {x : M | θ x < Int.fract b} :=
        fun x hx => hx.trans hfab
      rw [hdiff_eq, measureReal_sdiff_null (by rw [measureReal_def, hray_null _, ENNReal.toReal_zero]),
        measureReal_def, measure_sdiff hsub_meas (hlt_meas _).nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub_meas) (measure_ne_top μ _)]
      simp only [← measureReal_def]
      simp only [F, hEq]; field_simp [hc_pos.ne']; ring
    · have hfb_le : Int.fract b ≤ Int.fract a := by
        simp only [Int.fract, hSucc, Int.cast_add, Int.cast_one]; linarith
      have hset : {x : M | InArc (θ x) a b} =
          ({x : M | Int.fract a < θ x} ∪ {x : M | θ x < Int.fract b}) := by
        ext x; constructor
        · rintro ⟨k, hk1, hk2⟩
          by_cases h1 : k = ⌊a⌋
          · left; subst h1; change Int.fract a < θ x; linarith [Int.floor_add_fract a]
          · right
            have h2 : k = ⌊b⌋ := by
              have hθ1 : 0 ≤ θ x := (hθ_mem x).1; have hθ2 : θ x < 1 := (hθ_mem x).2
              have ha_f := Int.floor_add_fract a; have hb_f := Int.floor_add_fract b
              have hlow : (-1 : ℝ) < (k : ℝ) - ⌊a⌋ := by linarith [Int.fract_nonneg a]
              have hhigh : (k : ℝ) - ⌊b⌋ < 1 := by linarith [Int.fract_lt_one b]
              have : -1 < k - ⌊a⌋ := by exact_mod_cast hlow
              have : k - ⌊b⌋ < 1 := by exact_mod_cast hhigh
              omega
            subst h2; change θ x < Int.fract b; linarith [Int.floor_add_fract b]
        · rintro (h1 | h2)
          · change Int.fract a < θ x at h1
            have hθ2 : θ x < 1 := (hθ_mem x).2
            exact ⟨⌊a⌋, by linarith [Int.floor_add_fract a],
              by linarith [Int.floor_add_fract b, Int.fract_nonneg b,
                show (⌊b⌋ : ℝ) = ⌊a⌋ + 1 by exact_mod_cast hSucc]⟩
          · change θ x < Int.fract b at h2
            have hθ1 : 0 ≤ θ x := (hθ_mem x).1
            exact ⟨⌊b⌋, by linarith [Int.floor_add_fract a, Int.fract_lt_one a,
                show (⌊b⌋ : ℝ) = ⌊a⌋ + 1 by exact_mod_cast hSucc],
              by linarith [Int.floor_add_fract b]⟩
      have hdisj : Disjoint {x : M | Int.fract a < θ x} {x : M | θ x < Int.fract b} :=
        Set.disjoint_left.mpr fun x h1 h2 => (h2.trans_le hfb_le).not_gt h1
      rw [hset, measureReal_union hdisj (hlt_meas _)]
      have hcomp_eq : {x : M | Int.fract a < θ x} = (Set.univ \ {x : M | θ x < Int.fract a}) \ {x : M | θ x = Int.fract a} := by
        ext x; simp only [Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq, not_lt]; constructor
        · intro h; exact ⟨h.le, h.ne'⟩
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      rw [hcomp_eq, measureReal_sdiff_null (by rw [measureReal_def, hray_null _, ENNReal.toReal_zero]),
        measureReal_def, measure_sdiff (subset_univ _) (hlt_meas _).nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top μ _)]
      simp only [← measureReal_def]
      change c - μ.real {x : M | θ x < Int.fract a} + μ.real {x : M | θ x < Int.fract b} = c * (F b - F a)
      simp only [F, hSucc, Int.cast_add, Int.cast_one]; field_simp [hc_pos.ne']; ring
  have hF_strict : StrictMono F := fun a b hab => by
    by_cases h1 : b ≤ a + 1
    · have hpos := ENNReal.toReal_pos (hwedge_pos a b hab).ne' (measure_ne_top μ _)
      change 0 < μ.real {x : M | InArc (θ x) a b} at hpos
      rw [hF_arc a b hab h1] at hpos
      nlinarith
    · push Not at h1
      have hstep : F a < F (a + 1) := by rw [hF_period]; linarith
      have hle_ind : ∀ n : ℕ, F a < F (a + (n + 1 : ℝ)) := fun n => by
        induction n with
        | zero => simpa using hstep
        | succ n ih =>
          rw [show a + ((n + 1 : ℕ) + 1 : ℝ) = (a + (n + 1 : ℝ)) + 1 by push_cast; ring, hF_period]; linarith
      let n : ℕ := ⌊b - a⌋₊
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.lt_floor_add_one (b - a); rw [show ⌊b - a⌋₊ = 0 from h0] at this; push_cast at this; linarith)
      have hlo : a + n ≤ b := by linarith [Nat.floor_le (by linarith : 0 ≤ b - a)]
      have hhi : b ≤ a + n + 1 := by linarith [Nat.lt_floor_add_one (b - a)]
      have hFa_n : F a < F (a + n) := by
        have := hle_ind (n - 1)
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        rwa [hcast] at this
      rcases hlo.eq_or_lt with hEq | hlt
      · rwa [← hEq]
      · have hpos := ENNReal.toReal_pos (hwedge_pos (a + n) b hlt).ne' (measure_ne_top μ _)
        change 0 < μ.real {x : M | InArc (θ x) (a + n) b} at hpos
        rw [hF_arc (a + n) b hlt hhi] at hpos
        nlinarith
  have hF_cont : Continuous F := by
    have hlt_cont : ∀ t : ℝ,
        Tendsto (fun s : ℝ => μ.real {x : M | θ x < s}) (𝓝 t) (𝓝 (μ.real {x : M | θ x < t})) := by
      intro t
      have hmono : Monotone (fun s : ℝ => μ.real {x : M | θ x < s}) := fun s₁ s₂ h =>
        measureReal_mono (fun x hx => lt_of_lt_of_le hx h)
      have hleft : Tendsto (fun n : ℕ => μ.real {x : M | θ x < t - 1 / (n + 1 : ℝ)}) atTop
          (𝓝 (μ.real {x : M | θ x < t})) := by
        have hU : (⋃ n : ℕ, {x : M | θ x < t - 1 / (n + 1 : ℝ)}) = {x : M | θ x < t} := by
          ext x; simp only [mem_iUnion, mem_ofPred_eq]; constructor
          · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
          · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); exact ⟨n, by linarith⟩
        have hm : Monotone (fun n : ℕ => {x : M | θ x < t - 1 / (n + 1 : ℝ)}) := fun i j hij x hx => by
          have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
          have h2 : θ x < t - 1 / ((i : ℝ) + 1) := hx
          change θ x < t - 1 / ((j : ℝ) + 1); linarith
        have ht1 := tendsto_measure_iUnion_atTop hm (μ := μ)
        rw [hU] at ht1
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
      have hright : Tendsto (fun n : ℕ => μ.real {x : M | θ x < t + 1 / (n + 1 : ℝ)}) atTop
          (𝓝 (μ.real {x : M | θ x < t})) := by
        have hI : (⋂ n : ℕ, {x : M | θ x < t + 1 / (n + 1 : ℝ)}) = {x : M | θ x ≤ t} := by
          ext x; simp only [mem_iInter, mem_ofPred_eq]; constructor
          · intro h; by_contra hgt; push Not at hgt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [h n]
          · intro hx n; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        have ha : Antitone (fun n : ℕ => {x : M | θ x < t + 1 / (n + 1 : ℝ)}) := fun i j hij x hx => by
          have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
          have h2 : θ x < t + 1 / ((j : ℝ) + 1) := hx
          change θ x < t + 1 / ((i : ℝ) + 1); linarith
        have ht1 := tendsto_measure_iInter_atTop (fun n => (hθ_meas measurableSet_Iio).nullMeasurableSet)
          ha ⟨0, measure_ne_top μ _⟩
        change Tendsto (fun n : ℕ => μ {x : M | θ x < t + 1 / (n + 1 : ℝ)}) atTop (𝓝 (μ (⋂ n : ℕ, {x : M | θ x < t + 1 / (n + 1 : ℝ)}))) at ht1
        rw [hI] at ht1
        have heq_m : μ {x : M | θ x ≤ t} = μ {x : M | θ x < t} := by
          have : {x : M | θ x ≤ t} = {x : M | θ x < t} ∪ {x : M | θ x = t} := by
            ext x; simp [le_iff_lt_or_eq]
          rw [this]; exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hray_null t, add_zero])) (measure_mono subset_union_left)
        rw [heq_m] at ht1
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hleft ε hε
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hright ε hε
      let N := max N1 N2
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      rw [Real.dist_eq, abs_lt]
      have hlo := hmono (show t - 1 / (N + 1 : ℝ) ≤ s by linarith)
      have hhi := hmono (show s ≤ t + 1 / (N + 1 : ℝ) by linarith)
      have hl1 := hN1 N (le_max_left _ _); rw [Real.dist_eq, abs_lt] at hl1
      have hr1 := hN2 N (le_max_right _ _); rw [Real.dist_eq, abs_lt] at hr1
      exact ⟨by linarith, by linarith⟩
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hEq_F : ∀ s : ℝ, s ∈ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1) →
        F s = (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - ⌊t⌋} := by
      intro s hs
      rcases hs.2.eq_or_lt with hEq | hlt
      · rw [hEq, hF_period]
        simp only [F, Int.floor_intCast, Int.fract_intCast, add_sub_cancel_left]
        have h0 : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
        have h1 : {x : M | θ x < 1} = Set.univ := Set.eq_univ_of_forall fun x => (hθ_mem x).2
        rw [h0, h1, measureReal_empty, mul_zero, add_zero]
        change (⌊t⌋ : ℝ) + 1 = (⌊t⌋ : ℝ) + c⁻¹ * c
        field_simp [hc_pos.ne']
      · have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1, hlt⟩
        simp only [F, hfl]; rw [Int.fract, hfl]
    have hshift : ContinuousAt (fun s : ℝ => (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - ⌊t⌋}) t :=
      continuousAt_const.add (continuousAt_const.mul
        ((hlt_cont (t - ⌊t⌋)).comp
          (continuousAt_id.sub continuousAt_const)))
    have hleft_F : ContinuousAt (fun s : ℝ => ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - (⌊t⌋ - 1 : ℤ)}) t :=
      continuousAt_const.add (continuousAt_const.mul
        ((hlt_cont (t - (⌊t⌋ - 1 : ℤ))).comp
          (continuousAt_id.sub continuousAt_const)))
    by_cases hInt : t = (⌊t⌋ : ℝ)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hshift ε hε
      obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hleft_F ε hε
      refine ⟨min (min δ1 δ2) (1 / 2), lt_min (lt_min hδ1 hδ2) (by norm_num), fun s hs => ?_⟩
      have hst_half : |s - t| < 1 / 2 := by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)
      rw [abs_lt] at hst_half
      by_cases hge : (⌊t⌋ : ℝ) ≤ s
      · have hsm : s ∈ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1) := ⟨hge, by linarith [hInt, hst_half.2]⟩
        rw [hEq_F s hsm, hEq_F t ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩]
        exact h1 (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      · push Not at hge
        have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hInt, hst_half.1], by push_cast; linarith⟩
        rw [show F s = ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - (⌊t⌋ - 1 : ℤ)} by simp only [F, hfl]; rw [Int.fract, hfl]]
        have hFt_eq : F t = ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < t - (⌊t⌋ - 1 : ℤ)} := by
          rw [hInt]; push_cast
          have h1s : {x : M | θ x < 1} = Set.univ := Set.eq_univ_of_forall fun x => (hθ_mem x).2
          have h0s : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
          simp only [F, Int.floor_intCast, Int.fract_intCast, h0s, h1s, sub_sub_cancel, measureReal_empty, mul_zero, add_zero]
          change (⌊t⌋ : ℝ) = (⌊t⌋ : ℝ) - 1 + c⁻¹ * c
          field_simp [hc_pos.ne']; ring
        rw [hFt_eq]; exact h2 (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    · have hgt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm hInt)
      refine hshift.congr ?_
      filter_upwards [Ioo_mem_nhds hgt (Int.lt_floor_add_one t)] with s hs
      exact (hEq_F s ⟨hs.1.le, hs.2.le⟩).symm
  have hF_surj : Function.Surjective F := fun y => by
    let k : ℤ := ⌊y⌋
    have hF0 : F 0 = 0 := by
      have h0s : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
      simp [F, h0s]
    have hF_int : ∀ n : ℤ, F n = n := fun n => by
      induction n using Int.induction_on with
      | zero => simpa using hF0
      | succ i ih => rw [Int.cast_add, Int.cast_one, hF_period, ih]
      | pred i ih =>
        have hp := hF_period (-(i : ℝ) - 1)
        rw [show -(i : ℝ) - 1 + 1 = -(i : ℝ) by ring] at hp
        rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
        rw [Int.cast_neg, Int.cast_natCast] at ih
        linarith
    have hy_mem : y ∈ Icc (F k) (F (k + 1 : ℤ)) := by
      rw [hF_int k, hF_int (k + 1)]
      exact ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by push_cast; linarith : (k : ℝ) ≤ (k + 1 : ℤ))
      hF_cont.continuousOn hy_mem
    exact ⟨t, ht⟩
  let eF : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F hF_strict hF_surj
  let q : ℝ → ℝ := eF.symm
  have hq_cont : Continuous q := eF.toHomeomorph.symm.continuous
  have hq_strict : StrictMono q := eF.symm.strictMono
  have hq_period : ∀ t : ℝ, q (t + 1) = q t + 1 := fun t => eF.injective (by
    change eF (eF.symm (t + 1)) = F (eF.symm t + 1)
    rw [eF.apply_symm_apply, hF_period, show F (eF.symm t) = eF (eF.symm t) from rfl, eF.apply_symm_apply])
  refine ⟨e_map, he_cont, he_inj, θ, hθ_meas, q, hq_cont, hq_strict, hq_period, c, hc_pos, ?_, ?_⟩
  · intro a b hab hba
    rw [hF_arc (q a) (q b) (hq_strict hab) (by rw [← hq_period]; exact hq_strict.monotone hba)]
    change c * (eF (eF.symm b) - eF (eF.symm a)) = c * (b - a)
    simp
  · intro v w hvw
    let a_vw : E := ι (w - v)
    have ha_vw_ne : a_vw ≠ 0 := by
      intro h0; exact hvw (sub_eq_zero.mp (hι_inj (by simpa [a_vw, ι] using h0))).symm
    have hnull_vw := null_minDir_hyperplane hm p₀ P₀ hδ₀ hδ₀_W hδ₀_ε ha_vw_ne
    have hbad_sub : {x : M | ¬ ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
        dist x (e_map z.1 z.2.1) < dist x (e_map z.1 z.2.2) ↔ score (θ x) w < score (θ x) v} ⊆
        U_uniqᶜ ∪ {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪G₀ a_vw, u⟫ = 0} := by
      intro x hx
      by_cases hxU : x ∈ U_uniq
      · by_cases horth : ⟪G₀ a_vw, v₀ x⟫ = 0
        · exact Or.inr ⟨v₀ x, hv₀_spec hxU, horth⟩
        exfalso; apply hx
        have hdiff_ne : ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ ≠ 0 := by
          rw [← inner_sub_right, show ι w - ι v = a_vw by simp [a_vw, ι, sub_smul]; abel, hG₀_sym]
          exact horth
        have hpx_ne : projP (v₀ x) ≠ 0 := by
          intro h0
          have h1 : ⟪G₀ (v₀ x), u₁⟫ = 0 := by simpa [projP] using congrArg Complex.re h0
          have h2 : ⟪G₀ (v₀ x), u₂⟫ = 0 := by simpa [projP] using congrArg Complex.im h0
          apply hdiff_ne; simp [ι, inner_add_right, inner_smul_right, h1, h2]
        have hf1 : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.1) - dist x p₀) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (-⟪G₀ (v₀ x), ι v⟫)) :=
          Filter.Tendsto.comp (g := fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
            (f := Prod.map id Prod.fst) (hfirst_var hxU v)
            (Filter.Tendsto.prodMap tendsto_id tendsto_fst)
        have hf2 : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.2) - dist x p₀) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (-⟪G₀ (v₀ x), ι w⟫)) :=
          Filter.Tendsto.comp (g := fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
            (f := Prod.map id Prod.snd) (hfirst_var hxU w)
            (Filter.Tendsto.prodMap tendsto_id tendsto_snd)
        have hsub_t : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.1) - dist x (e_map z.1 z.2.2)) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫)) := by
          exact ((hf1.sub hf2).congr fun z => by ring).trans (by rw [show -⟪G₀ (v₀ x), ι v⟫ - -⟪G₀ (v₀ x), ι w⟫ = ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ by ring])
        have hlim_eq : ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ = ‖projP (v₀ x)‖ * (score (θ x) w - score (θ x) v) := by
          rw [hscore_eq hpx_ne w, hscore_eq hpx_ne v]; ring
        rw [hlim_eq] at hsub_t
        have hnorm_pos : 0 < ‖projP (v₀ x)‖ := norm_pos_iff.mpr hpx_ne
        rcases lt_or_gt_of_ne (by intro h; exact hdiff_ne (by rw [hlim_eq, h, sub_self, mul_zero]) : score (θ x) w ≠ score (θ x) v) with hlt | hgt
        · filter_upwards [hsub_t.eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg hnorm_pos (sub_neg.mpr hlt)))] with z hz
          have hd_lt : dist x (e_map z.1 z.2.1) < dist x (e_map z.1 z.2.2) := by
            have := (div_neg_iff.mp hz).resolve_left (fun h => (hs_pos z.1).not_gt h.2)
            linarith
          exact iff_of_true hd_lt hlt
        · filter_upwards [hsub_t.eventually (Ioi_mem_nhds (mul_pos hnorm_pos (sub_pos.mpr hgt)))] with z hz
          have hd_gt : dist x (e_map z.1 z.2.2) < dist x (e_map z.1 z.2.1) := by
            have := (div_pos_iff.mp hz).resolve_right (fun h => (hs_pos z.1).not_gt h.2)
            linarith
          exact iff_of_false hd_gt.not_gt hgt.not_gt
      · exact Or.inl hxU
    exact ae_iff.mpr (le_antisymm ((measure_mono hbad_sub).trans ((measure_union_le _ _).trans_eq
      (by rw [hμ_U_uniq_compl, hnull_vw, add_zero]))) bot_le)

end H3Solution

end

end ManifoldH3

theorem OMA.solution : OMA.R_mo_437584_R1.H3 := H3_proof

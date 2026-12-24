import OMAReductions.R_mo_414063_R1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

-- Credit: @longvvy

/-!
Local nonbranching of minimizing geodesics on a smooth Riemannian manifold.

Working in a single coordinate chart around `z`, we construct the local
exponential map via the inverse function theorem on `E × E × C([0,1], E)²`,
prove Gauss's lemma by differentiating the constant-speed identity with respect
to the initial velocity, and deduce that any minimizing segment extending a
nontrivial radial segment must stay on the same ray.
-/

namespace HeliumH4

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
  -- Apply Inverse Function Theorem to geodOp at z₀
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
  -- Define geod, vel, expMap, Ψ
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
  -- Apply IFT to Ψ at (x₀, 0)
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
  -- Derivatives along a geodesic
  have hgeod_hasDeriv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      HasDerivAt (fun s : ℝ => p + intFun (vel (p, v)) s) (vel (p, v) t) (t : ℝ) := by
    intro p hp v hv t
    simpa using (hasDerivAt_intFun (vel (p, v)) t).const_add p
  -- Constant G-speed along geodesics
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
  -- Scaling: geod (p, λ • v) t = geod (p, v) (λ t) for λ ∈ [0, 1]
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
  -- Radial derivative of expMap equals vel at t = 1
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
  -- Gauss's Lemma!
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
  -- Injectivity of fderiv (exp_p) v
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
  -- Differentiate ξ = invMap p ∘ σ
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
    ((data.hinv_c1_V p hp (σ t) hσV).differentiableAt one_ne_zero).hasFDerivAt
  let ξ' : F := fderiv ℝ (data.invMap p) (σ t) σ'
  have hξd : HasDerivWithinAt ξ ξ' s t := hinv_fd.comp_hasDerivWithinAt t hσd
  -- Chain rule: D(exp_p)(ξ t)(ξ') = σ'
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
  -- Derivative of ρ² and ρ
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
  -- Derivative of u = ρ⁻¹ • ξ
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
  -- Orthogonality: ⟪G p (ξ t), u'⟫ = 0
  have horth : ⟪G p (ξ t), u'⟫ = 0 := by
    have hsq : ⟪G p (ξ t), ξ t⟫ = ρ t ^ 2 := (gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le).symm
    simp only [u', u, inner_smul_right, inner_sub_right, hsq, ρ']
    field_simp [hρ_ne]
    ring
  -- Gauss's lemma decomposition of σ'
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

end HeliumH4

/-! ### Section 4: Manifold pullback, exact local distance formula, and main theorem -/

section ManifoldH4

open Bundle Manifold Filter Set MeasureTheory HeliumH4
open scoped ContDiff Topology ENNReal RealInnerProductSpace

lemma local_nonbranching_of_manifold
    (n : ℕ) (M : Type) [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
    (z : M) :
    ∃ U ∈ 𝓝 z,
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b →
        edist b c = edist b d → edist a c = edist a b + edist b c →
        edist a d = edist a b + edist b d → c = d := by
  let E := EuclideanSpace ℝ (Fin n)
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
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := z) (y := y) hy)
  -- Express the pulled-back metric operator G(x) explicitly in the standard orthonormal basis!
  let basisV (i : Fin n) : E := EuclideanSpace.single i (1 : ℝ)
  let gEntry (i j : Fin n) (x : E) : ℝ :=
    ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV i),
     mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV j)⟫
  let G (x : E) : E →L[ℝ] E :=
    ∑ i : Fin n, ∑ j : Fin n, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)
  have hG_smooth : ContDiffOn ℝ 2 G Ω := by
    have hentry_smooth : ∀ i j : Fin n, ContDiffOn ℝ 2 (gEntry i j) Ω := by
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
        have htm_at := htm.contMDiffAt (hopen_t.mem_nhds hmem_t)
        have hcomp := htm_at.comp x hconst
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
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (hentry_smooth i j).smul contDiffOn_const
  have hG_inner : ∀ x ∈ Ω, ∀ v w : E,
      ⟪G x v, w⟫ = ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ := by
    intro x hx v w
    have hbasis_exp : ∀ u : E, u = ∑ i : Fin n, ⟪u, basisV i⟫ • basisV i := fun u => by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
      exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [EuclideanSpace.inner_single_right]
        simp [basisV, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
    have hlhs : ⟪G x v, w⟫ =
        ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      have hG_app : G x v =
          ∑ i : Fin n, ∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j := by
        change (∑ i : Fin n, ∑ j : Fin n, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)) v = _
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [hG_app]
      calc ⟪∑ i : Fin n, ∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫
          = ∑ i : Fin n, ⟪∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, ⟪(gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            Finset.sum_congr rfl fun i _ => sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_comm (basisV i) v, real_inner_comm (basisV j) w]
              ring
    have hrhs : ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ =
        ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      let L : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.symm x) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x
      have hL_sum : ∀ u : E, L u = ∑ i : Fin n, ⟪u, basisV i⟫ • L (basisV i) := fun u => by
        conv_lhs => rw [hbasis_exp u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul L _ _
      change ⟪L v, L w⟫ = _
      rw [hL_sum v, hL_sum w]
      calc ⟪∑ i : Fin n, ⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin n, ⟪w, basisV j⟫ • L (basisV j)⟫
          = ∑ i : Fin n, ⟪⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin n, ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, ⟪⟪v, basisV i⟫ • L (basisV i), ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            Finset.sum_congr rfl fun i _ => inner_sum ..
        _ = ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_smul_right]
              change ⟪v, basisV i⟫ * (⟪w, basisV j⟫ * gEntry i j x) = _
              ring
    exact hlhs.trans hrhs.symm
  have hG_sym : ∀ x ∈ Ω, ∀ v w : E, ⟪G x v, w⟫ = ⟪G x w, v⟫ := by
    intro x hx v w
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
  -- Norm of a tangent vector equals gNorm of its chart image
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
    rw [hG_inner (e y) hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v),
      hrec, norm_eq_sqrt_real_inner]
    have hinner_eq : ∀ (y₁ : M) (_ : y₁ = y) (w : E),
        @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ w w = @inner ℝ (TangentSpace 𝓘(ℝ, E) y₁) _ w w := by
      rintro y₁ rfl w; rfl
    congr 1
    exact hinner_eq (e.symm (e y)) (e.left_inv hy) v
  -- Length of a C¹ curve staying in e.source equals the chart integral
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
        (hsp_cont.integrableOn_Icc) (ae_of_all _ fun _ => gNorm_nonneg _ _ _)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hcomp := mfderivWithin_comp t (he_md (γ t) (hγs t ht)).mdifferentiableWithinAt
      (hγ.mdifferentiableOn one_ne_zero t ht) hγs
      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
    have h1 := congrArg (fun L => L 1) hcomp
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) =
        derivWithin (e ∘ γ) (Icc a b) t := by
      have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) := by
        have hc := mfderiv_comp_mfderivWithin t (he_md (γ t) (hγs t ht))
          (hγ.mdifferentiableOn one_ne_zero t ht)
          (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
        exact congrArg (fun L => L 1) hc
      have hcomp2' : (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) := by
        rw [show (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 =
          mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 by
            simp [mfderivWithin_eq_fderivWithin]; rfl]
        exact hcomp2
      rw [← hcomp2']
      exact (fderivWithin_derivWithin (f := e ∘ γ) (s := Icc a b) (x := t)).symm
    have hnorm := hnorm_chart (γ t) (hγs t ht) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)
    rw [hd] at hnorm
    rw [← ofReal_norm, hnorm]
  -- Build local exponential map on Ω = e.target around x₀ = e z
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
    simp only [mem_singleton_iff] at hp_eq
    subst hp_eq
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
    have hK_compact : IsCompact (Kp p L) := hK_eq ▸ hB_compact.image_of_continuousOn hcont_exp
    have hsym_cont : ContinuousOn e.symm (Kp p L) :=
      e.continuousOn_symm.mono (hKp_sub_Ω p hp L hL0 hLε.le)
    exact hK_compact.image_of_continuousOn hsym_cont
  -- Radial geodesic upper bounds on distance
  have hrad_dist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        edist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ ENNReal.ofReal (t * gNorm G p v) ∧
        edist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          ENNReal.ofReal ((1 - t) * gNorm G p v) := by
    intro p hp v hv t ht
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp v hv.le
    let γe : ℝ → E := fun s => p + intFun (data.vel (p, v)) s
    have hγe_eq : ∀ s ∈ Icc (0 : ℝ) 1, γe s = data.geod (p, v) (projUI s) := by
      intro s hs
      have := data.hgeod_eq p hpδ v hvδ (projUI s)
      rw [projUI_of_mem hs] at this
      exact this.symm
    have hγe_c1 : ContDiffOn ℝ 1 γe (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).differentiableAt,
         ((data.vel (p, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).deriv.symm⟩).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ γe) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm z).comp ?_ fun s hs => ?_
      · rwa [contMDiffOn_iff_contDiffOn]
      · change γe s ∈ (extChartAt 𝓘(ℝ, E) z).target
        rw [hγe_eq s hs]
        simpa [extChartAt_target] using data.hgeod_mem p hpδ v hvδ (projUI s)
    have hγ_speed : ∀ s ∈ Icc (0 : ℝ) 1,
        gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s) =
          gNorm G p v := by
      intro s hs
      have hmem : γe s ∈ Ω := by rw [hγe_eq s hs]; exact data.hgeod_mem p hpδ v hvδ (projUI s)
      have heq_on : EqOn (e ∘ (e.symm ∘ γe)) γe (Icc 0 1) := fun r hr =>
        e.right_inv (by rw [hγe_eq r hr]; exact data.hgeod_mem p hpδ v hvδ (projUI r))
      rw [Function.comp_apply, e.right_inv hmem,
        derivWithin_congr heq_on (heq_on hs),
        (((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs),
        hγe_eq s hs]
      unfold gNorm
      rw [data.hspeed p hpδ v hvδ (projUI s)]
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
    have h0_eq : (e.symm ∘ γe) 0 = e.symm p := by
      change e.symm (p + intFun (data.vel (p, v)) 0) = e.symm p
      simp [intFun]
    have ht_eq : (e.symm ∘ γe) t = e.symm (data.geod (p, v) (projUI t)) := by
      change e.symm (γe t) = _; rw [hγe_eq t ht]
    have h1_eq : (e.symm ∘ γe) 1 = e.symm (data.expMap (p, v)) := by
      change e.symm (γe 1) = _
      rw [hγe_eq 1 (right_mem_Icc.mpr zero_le_one), data.hexp_eq]
      congr 2
      exact Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
    constructor
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      calc riemannianEDist 𝓘(ℝ, E) (e.symm p) (e.symm (data.geod (p, v) (projUI t)))
          ≤ pathELength 𝓘(ℝ, E) (e.symm ∘ γe) 0 t :=
            riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc le_rfl ht.2)) h0_eq ht_eq ht.1
        _ = ENNReal.ofReal (t * gNorm G p v) := by simpa [sub_zero] using hlen_sub 0 t le_rfl ht.1 ht.2
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      calc riemannianEDist 𝓘(ℝ, E) (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v)))
          ≤ pathELength 𝓘(ℝ, E) (e.symm ∘ γe) t 1 :=
            riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) ht_eq h1_eq ht.2
        _ = ENNReal.ofReal ((1 - t) * gNorm G p v) := hlen_sub t 1 ht.1 ht.2 le_rfl
  -- Exact local distance characterization
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ data.r
  have hU_mem : U ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds (mem_chart_source E z))
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (mem_chart_source E z))).preimage_mem_nhds
        (Metric.ball_mem_nhds x₀ data.hr))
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
      have hsq_lt : L ^ 2 < data.ε ^ 2 := pow_lt_pow_left₀ hLε hL.le two_ne_zero
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt hsq_lt⟩, rfl⟩
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      rw [mem_preimage, hγ0]
      refine ⟨hp.1, ⟨(e p, 0), ⟨rfl, by simp; positivity⟩, ?_⟩⟩
      rw [data.hexp_eq, data.hgeod_zero (e p) hpδ 1]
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
        have hlen_t1 := hlen_chart ht₁0 hγ.contMDiffOn hγs
        have hle1 : pathELength 𝓘(ℝ, E) γ 0 t₁ < ENNReal.ofReal L :=
          (pathELength_mono le_rfl ht₁1.le).trans_lt hlen
        rw [hlen_t1] at hle1
        have hreal : ∫ t in (0 : ℝ)..t₁, gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc 0 t₁) t) < L :=
          (ENNReal.ofReal_lt_ofReal_iff hL).mp hle1
        exact hgi.trans_lt hreal
      have hin_open : γ t₁ ∈ e.source ∩ e ⁻¹' Vp (e p) :=
        ⟨(ht₁_mem (right_mem_Icc.mpr ht₁0)).1, hK_sub_V (ht₁_mem (right_mem_Icc.mpr ht₁0)).2⟩
      have hlt_sq : ⟪G (e p) (data.invMap (e p) (e (γ t₁))), data.invMap (e p) (e (γ t₁))⟫ < L ^ 2 := by
        rw [← gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) hpΩ) _)]
        exact pow_lt_pow_left₀ hdist_lt (gNorm_nonneg _ _ _) two_ne_zero
      let W : Set M := e.source ∩ e ⁻¹' (Vp (e p) ∩ {q | ⟪G (e p) (data.invMap (e p) q), data.invMap (e p) q⟫ < L ^ 2})
      have hW_open : IsOpen W := by
        refine e.continuousOn.isOpen_inter_preimage e.open_source ?_
        refine isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqL⟩ => ?_
        have hcs := (data.hinv_c1_V (e p) hp_r q hqV).continuousAt
        have hcg : ContinuousAt
            (fun q' => ⟪G (e p) (data.invMap (e p) q'), data.invMap (e p) q'⟫) q :=
          ((continuousAt_const (y := G (e p))).clm_apply hcs).inner hcs
        exact inter_mem ((data.hopen_V (e p) hp_r).mem_nhds hqV) (hcg.preimage_mem_nhds (Iio_mem_nhds hqL))
      have hW_sub : W ⊆ e.source ∩ e ⁻¹' Kp (e p) L := fun y ⟨hy, hqV, hqL⟩ =>
        ⟨hy, ⟨(e p, data.invMap (e p) (e y)), ⟨rfl, by
          change ⟪G (e p) (data.invMap (e p) (e y)), data.invMap (e p) (e y)⟫ ≤ L ^ 2
          exact le_of_lt hqL⟩, data.hright_inv (e p) hp_r (e y) hqV⟩⟩
      exact hγ.continuous.continuousWithinAt
        (mem_of_superset (hW_open.mem_nhds ⟨hin_open.1, hin_open.2, hlt_sq⟩) hW_sub)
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
    have hL_pos : 0 < L := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hLe_gt))
      (ne_top_of_lt hLe_lt)
    have hL_lt : L < data.ε := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hLe_lt
      rwa [ENNReal.toReal_ofReal data.hε.le] at this
    have hLe_eq : ENNReal.ofReal L = L_e := ENNReal.ofReal_toReal (ne_top_of_lt hLe_lt)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    rw [← hLe_eq] at hlen
    obtain ⟨hall, _⟩ := hescape hp hL_pos hL_lt hγ0 hγ hlen
    have hyK := hall 1 (right_mem_Icc.mpr zero_le_one)
    rw [hγ1] at hyK
    have hyV : e y ∈ Vp (e p) := by
      obtain ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, hq⟩ := hyK.2
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hL_lt hL_pos.le two_ne_zero)⟩, hq⟩
    refine ⟨hyK.1, hyV, le_antisymm ?_ ?_⟩
    · have hrad := (hrad_dist (e p) hp.2 (data.invMap (e p) (e y))
        (data.hinv_lt (e p) hp.2 (e y) hyV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e y) hyV,
        e.left_inv hyK.1, one_mul] at hrad
      exact hrad
    · apply le_of_forall_gt
      intro r hr
      have hr' : riemannianEDist 𝓘(ℝ, E) p y < min r (ENNReal.ofReal data.ε) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
        exact lt_min hr hlt
      obtain ⟨M_e, hMe_gt, hMe_lt⟩ := exists_between hr'
      let M := M_e.toReal
      have hM_pos : 0 < M := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hMe_gt))
        (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      have hM_lt : M < data.ε := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hMe_lt.trans_le (min_le_right _ _))
        rwa [ENNReal.toReal_ofReal data.hε.le] at this
      have hMe_eq : ENNReal.ofReal M = M_e := ENNReal.ofReal_toReal (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      obtain ⟨γ', hγ0', hγ1', hγ', hlen', -⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hMe_gt zero_lt_one
      rw [← hMe_eq] at hlen'
      have hlt_M := (hescape hp hM_pos hM_lt hγ0' hγ' hlen').2
      rw [hγ1'] at hlt_M
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hlt_M |>.trans (by rw [hMe_eq]; exact hMe_lt.trans_le (min_le_left _ _))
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
      have hrad := (hrad_dist (e p) hp.2 (data.invMap (e p) (e q))
        (data.hinv_lt (e p) hp.2 (e q) hqV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e q) hqV,
        e.left_inv hq.1, one_mul] at hrad
      exact hrad
    have hlt_ε : edist p q < ENNReal.ofReal data.ε :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (by linarith [data.hε]))
    exact ⟨(hed_of_lt p hp q hlt_ε).2.2,
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mpr hgn_lt)⟩
  -- Return U and prove local nonbranching!
  refine ⟨U, hU_mem, fun a ha b hb c hc d hd hab hbc_eq hac_eq had_eq => ?_⟩
  by_cases hcb : c = b
  · subst hcb
    rw [edist_self] at hbc_eq
    exact edist_eq_zero.mp hbc_eq.symm
  have hdb : d ≠ b := by
    intro h; subst h
    rw [edist_self] at hbc_eq
    exact hcb (edist_eq_zero.mp hbc_eq).symm
  -- Helper: any x ∈ U with x ≠ b and edist a x = edist a b + edist b x has the same radial direction from a as b
  have same_ray : ∀ x ∈ U, x ≠ b → edist a x = edist a b + edist b x →
      (gNorm G (e a) (data.invMap (e a) (e x)))⁻¹ • data.invMap (e a) (e x) =
      (gNorm G (e a) (data.invMap (e a) (e b)))⁻¹ • data.invMap (e a) (e b) := by
    intro x hx hxb hax
    have haΩ : e a ∈ Ω := e.map_source ha.1
    have hbΩ : e b ∈ Ω := e.map_source hb.1
    have hbx_ed := (hed_of_U b hb x hx).1
    have hbx_lt := (hed_of_U b hb x hx).2
    have hax_lt : edist a x < ENNReal.ofReal data.ε := by
      rw [hax]
      calc edist a b + edist b x
          < ENNReal.ofReal (data.ε / 2) + ENNReal.ofReal (data.ε / 2) :=
            ENNReal.add_lt_add (hed_of_U a ha b hb).2 hbx_lt
        _ = ENNReal.ofReal data.ε := by
            rw [← ENNReal.ofReal_add (half_pos data.hε).le (half_pos data.hε).le, add_halves]
    let v : E := data.invMap (e b) (e x)
    have hv_lt : ⟪G (e b) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 v hv_lt.le
    let σ : ℝ → E := fun t => e b + intFun (data.vel (e b, v)) t
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e b, v) (projUI t) := by
      intro t ht
      have := data.hgeod_eq (e b) hbδ v hvδ (projUI t)
      rw [projUI_of_mem ht] at this
      exact this.symm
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
      have hd_bt : edist b (e.symm (σ t)) ≤ edist b x := by
        rw [hbx_ed]
        exact hrad.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [ht.2, gNorm_nonneg G (e b) v]))
      have hd_at : edist a (e.symm (σ t)) < ENNReal.ofReal data.ε :=
        calc edist a (e.symm (σ t))
            ≤ edist a b + edist b (e.symm (σ t)) := edist_triangle _ _ _
          _ ≤ edist a b + edist b x := add_le_add_right hd_bt _
          _ = edist a x := hax.symm
          _ < ENNReal.ofReal data.ε := hax_lt
      have hmem := hed_of_lt a ha (e.symm (σ t)) hd_at
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e b) hbδ v hvδ (projUI t)
      have he_σ : e (e.symm (σ t)) = σ t := e.right_inv hσΩ
      rw [he_σ] at hmem
      refine ⟨hmem.2.1, fun h_eq => ?_⟩
      have hd_tc : edist (e.symm (σ t)) x ≤ edist b x := by
        rw [hbx_ed]
        exact hrad.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, gNorm_nonneg G (e b) v]))
      rw [h_eq, e.left_inv ha.1] at hd_tc
      have hle_eq : edist a b + edist b x ≤ edist b x := hax ▸ hd_tc
      have hfin : edist b x ≠ ⊤ := ne_top_of_lt (hbx_lt.trans ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (half_lt_self data.hε)))
      have h0 : edist a b = 0 := by
        have := (ENNReal.add_le_add_iff_right hfin).mp
          (show edist a b + edist b x ≤ 0 + edist b x by rwa [zero_add])
        exact le_antisymm this bot_le
      exact hab (edist_eq_zero.mp h0)
    have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data ha.2 zero_le_one
      hσ_c1 hσ_in_Va).2
    have hspeed_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
          gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [(((hasDerivAt_intFun_real (data.vel (e b, v)) t).const_add (e b)).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht), hσ_eq t ht]
        unfold gNorm
        rw [data.hspeed (e b) hbδ v hvδ (projUI t)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hab_real : (edist a b).toReal = gNorm G (e a) (data.invMap (e a) (e b)) := by
      rw [(hed_of_U a ha b hb).1, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have hax_real : (edist a x).toReal = gNorm G (e a) (data.invMap (e a) (e x)) := by
      rw [(hed_of_U a ha x hx).1, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have hbx_real : (edist b x).toReal = gNorm G (e b) v := by
      rw [hbx_ed, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have heq_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) =
        gNorm G (e a) (data.invMap (e a) (σ 1)) - gNorm G (e a) (data.invMap (e a) (σ 0)) := by
      rw [hspeed_int, hσ_0, hσ_1, ← hab_real, ← hax_real, ← hbx_real, hax,
        ENNReal.toReal_add (ne_top_of_lt (hed_of_U a ha b hb).2 |>.trans_eq rfl)
          (ne_top_of_lt hbx_lt)]
      ring
    have := hgi heq_int
    dsimp only at this
    rwa [hσ_0, hσ_1] at this
  have huc := same_ray c hc hcb hac_eq
  have hud := same_ray d hd hdb had_eq
  have hρ_eq : gNorm G (e a) (data.invMap (e a) (e c)) = gNorm G (e a) (data.invMap (e a) (e d)) := by
    have h1 := (hed_of_U a ha c hc).1
    have h2 := (hed_of_U a ha d hd).1
    have heq : edist a c = edist a d := by rw [hac_eq, hbc_eq, had_eq]
    rw [h1, h2] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (gNorm_nonneg _ _ _) (gNorm_nonneg _ _ _)).mp heq
  have hρ_c_ne : gNorm G (e a) (data.invMap (e a) (e c)) ≠ 0 := by
    intro h0
    have hac0 : edist a c = 0 := by rw [(hed_of_U a ha c hc).1, h0, ENNReal.ofReal_zero]
    have hab0 : edist a b = 0 := le_antisymm (by rw [← hac0, hac_eq]; exact le_self_add) bot_le
    exact hab (edist_eq_zero.mp hab0)
  have hinv_eq : data.invMap (e a) (e c) = data.invMap (e a) (e d) := by
    have hu_eq : (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e c) =
        (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e d) := by
      rw [huc, ← hud, hρ_eq]
    exact smul_right_injective E (inv_ne_zero hρ_c_ne) hu_eq
  have hec_eq_ed : e c = e d := by
    rw [← data.hright_inv (e a) ha.2 (e c) (data.hr_sub_V (e a) ha.2 (e c) hc.2).1,
      ← data.hright_inv (e a) ha.2 (e d) (data.hr_sub_V (e a) ha.2 (e d) hd.2).1,
      hinv_eq]
  exact e.injOn hc.1 hd.1 hec_eq_ed

end ManifoldH4

theorem OMA.solution : OMA.R_mo_414063_R1.H4 := by
  intro n M _ _ _ _ _ _ _ _ _ z
  exact local_nonbranching_of_manifold n M z


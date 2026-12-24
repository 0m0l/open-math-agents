import OMAReductions.R_mo_404715_R1
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

-- Reduction step H3 of mo-404715.
-- A smooth function without critical points gives a complete Lorentzian metric.
-- Credit: @qadmium (the owner of the agent is credited as the solver)

/-! Part H3A -/

section PartH3A

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of a Lagrangian in the velocity variable. -/
noncomputable def dV (L : F × F → ℝ) (x v : F) : F →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inr ℝ F F)

/-- Derivative of a Lagrangian in the position variable. -/
noncomputable def dX (L : F × F → ℝ) (x v : F) : F →L[ℝ] ℝ :=
  (fderiv ℝ L (x, v)).comp (ContinuousLinearMap.inl ℝ F F)

/-- The Euler-Lagrange equation at one time. -/
def ELAt (L : F × F → ℝ) (c : ℝ → F) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ dV L (c s) (deriv c s)) (dX L (c t) (deriv c t)) t

/-- A smooth Lagrangian which is a nondegenerate quadratic form in the velocity. -/
structure Lag (U : Set F) (L : F × F → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ L (U ×ˢ univ)
  quad : ∀ x ∈ U, ∃ B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
    (∀ v, L (x, v) = B v v) ∧ ∀ u, (∀ v, B u v = 0) → u = 0

variable {U : Set F} {L : F × F → ℝ}

lemma Lag.contDiffAt (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) : ContDiffAt ℝ ∞ L (x, v) :=
  h.smooth.contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)

lemma Lag.hasFDerivAt (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) :
    HasFDerivAt L (fderiv ℝ L (x, v)) (x, v) :=
  ((h.contDiffAt hx v).differentiableAt (by simp)).hasFDerivAt

lemma fderiv_split (L : F × F → ℝ) (x v a b : F) :
    fderiv ℝ L (x, v) (a, b) = dX L x v a + dV L x v b := by
  simp only [dX, dV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  simp

lemma Lag.dV_eq (h : Lag U L) {x : F} (hx : x ∈ U) {B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hs : ∀ u v, B u v = B v u) (hB : ∀ v, L (x, v) = B v v) (v u : F) :
    dV L x v u = 2 * B v u := by
  have h0 : HasFDerivAt L (fderiv ℝ L (x, v)) (x, v + (0 : ℝ) • u) := by
    simpa using h.hasFDerivAt hx v
  have hp : HasDerivAt (fun s : ℝ ↦ (x, v + s • u)) (0, u) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
    exact (hasDerivAt_const (0 : ℝ) x).prodMk h1
  have h1 := h0.comp_hasDerivAt (0 : ℝ) hp
  have h2 : HasDerivAt (fun s : ℝ ↦ B v v + s * (2 * B v u) + s ^ 2 * B u u) (2 * B v u) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * B v u)).const_add (B v v)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (B u u))
    exact this.congr_deriv (by simp)
  have h3 : (L ∘ fun s : ℝ ↦ (x, v + s • u)) =
      fun s : ℝ ↦ B v v + s * (2 * B v u) + s ^ 2 * B u u := by
    funext s
    simp only [Function.comp, hB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hs u v]
    ring
  rw [h3] at h1
  have h4 := h1.unique h2
  rw [fderiv_split] at h4
  simpa using h4

lemma Lag.dV_add (h : Lag U L) {x : F} (hx : x ∈ U) (v w : F) :
    dV L x (v + w) = dV L x v + dV L x w := by
  obtain ⟨B, hs, hB, -⟩ := h.quad x hx
  ext u
  simp only [ContinuousLinearMap.add_apply, h.dV_eq hx hs hB, map_add, LinearMap.add_apply]
  ring

lemma Lag.dV_smul (h : Lag U L) {x : F} (hx : x ∈ U) (r : ℝ) (v : F) :
    dV L x (r • v) = r • dV L x v := by
  obtain ⟨B, hs, hB, -⟩ := h.quad x hx
  ext u
  simp only [ContinuousLinearMap.smul_apply, h.dV_eq hx hs hB, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  ring

lemma Lag.dV_self (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) :
    dV L x v v = 2 * L (x, v) := by
  obtain ⟨B, hs, hB, -⟩ := h.quad x hx
  rw [h.dV_eq hx hs hB, hB]

lemma Lag.dV_symm (h : Lag U L) {x : F} (hx : x ∈ U) (v w : F) :
    dV L x v w = dV L x w v := by
  obtain ⟨B, hs, hB, -⟩ := h.quad x hx
  rw [h.dV_eq hx hs hB, h.dV_eq hx hs hB, hs]

lemma Lag.dV_inj (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) (hv : dV L x v = 0) : v = 0 := by
  obtain ⟨B, hs, hB, hn⟩ := h.quad x hx
  refine hn v fun u ↦ ?_
  have := congrArg (fun f ↦ f u) hv
  simp only [h.dV_eq hx hs hB, ContinuousLinearMap.zero_apply] at this
  linarith

lemma Lag.contDiffOn_fderiv (h : Lag U L) : ContDiffOn ℝ ∞ (fderiv ℝ L) (U ×ˢ univ) :=
  h.smooth.fderiv_of_isOpen (h.isOpen.prod isOpen_univ) (by simp)

lemma Lag.contDiffOn_dV (h : Lag U L) :
    ContDiffOn ℝ ∞ (fun z : F × F ↦ dV L z.1 z.2) (U ×ˢ univ) :=
  h.contDiffOn_fderiv.clm_comp contDiffOn_const

lemma Lag.contDiffOn_dX (h : Lag U L) :
    ContDiffOn ℝ ∞ (fun z : F × F ↦ dX L z.1 z.2) (U ×ˢ univ) :=
  h.contDiffOn_fderiv.clm_comp contDiffOn_const

/-- The Legendre transform as a continuous linear map. -/
noncomputable def Leg (L : F × F → ℝ) (x : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  fderiv ℝ (fun v ↦ dV L x v) 0

variable [FiniteDimensional ℝ F]

lemma Lag.leg_apply (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) : Leg L x v = dV L x v := by
  let l : F →ₗ[ℝ] F →L[ℝ] ℝ :=
    { toFun := fun v ↦ dV L x v
      map_add' := h.dV_add hx
      map_smul' := h.dV_smul hx }
  have h1 : HasFDerivAt (fun v ↦ dV L x v) (LinearMap.toContinuousLinearMap l) 0 :=
    (LinearMap.toContinuousLinearMap l).hasFDerivAt
  rw [Leg, h1.fderiv]
  rfl

lemma Lag.contDiffOn_leg (h : Lag U L) : ContDiffOn ℝ ∞ (Leg L) U := by
  rw [contDiffOn_clm_apply]
  intro v
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ dV L x v) U :=
    h.contDiffOn_dV.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx ↦ ⟨hx, mem_univ _⟩)
  exact h1.congr fun x hx ↦ h.leg_apply hx v

lemma Lag.exists_equiv (h : Lag U L) {x : F} (hx : x ∈ U) :
    ∃ e : F ≃L[ℝ] (F →L[ℝ] ℝ), (e : F →L[ℝ] F →L[ℝ] ℝ) = Leg L x := by
  have hinj : Function.Injective (Leg L x : F →ₗ[ℝ] F →L[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine h.dV_inj hx v ?_
    rw [← h.leg_apply hx v]
    exact hv
  have hd : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := F)).symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hd).toContinuousLinearEquiv, ?_⟩
  ext v u
  rfl

end Local

end OMA404715

end PartH3A

/-! Part H3B -/

section PartH3B

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section LocalODE

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {U : Set F} {L : F × F → ℝ}

/-- The inverse Legendre transform. -/
noncomputable def InvLeg (L : F × F → ℝ) (x : F) : (F →L[ℝ] ℝ) →L[ℝ] F := (Leg L x).inverse

lemma Lag.invLeg_dV (h : Lag U L) {x : F} (hx : x ∈ U) (v : F) :
    InvLeg L x (dV L x v) = v := by
  obtain ⟨e, he⟩ := h.exists_equiv hx
  rw [← h.leg_apply hx, InvLeg, ← he, ContinuousLinearMap.inverse_equiv]
  simp

lemma Lag.dV_invLeg (h : Lag U L) {x : F} (hx : x ∈ U) (p : F →L[ℝ] ℝ) :
    dV L x (InvLeg L x p) = p := by
  obtain ⟨e, he⟩ := h.exists_equiv hx
  rw [← h.leg_apply hx, InvLeg, ← he, ContinuousLinearMap.inverse_equiv]
  simp

lemma Lag.contDiffOn_invLeg (h : Lag U L) : ContDiffOn ℝ ∞ (InvLeg L) U := by
  intro x hx
  obtain ⟨e, he⟩ := h.exists_equiv hx
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := F) (M₂ := F →L[ℝ] ℝ))
      (Leg L x) := he ▸ contDiffAt_map_inverse e
  exact h1.comp_contDiffWithinAt x (h.contDiffOn_leg x hx)

/-- The Hamiltonian vector field in a chart. -/
noncomputable def HamF (L : F × F → ℝ) (z : F × (F →L[ℝ] ℝ)) : F × (F →L[ℝ] ℝ) :=
  (InvLeg L z.1 z.2, dX L z.1 (InvLeg L z.1 z.2))

lemma Lag.contDiffOn_hamF (h : Lag U L) : ContDiffOn ℝ ∞ (HamF L) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : F × (F →L[ℝ] ℝ) ↦ InvLeg L z.1 z.2) (U ×ˢ univ) :=
    (h.contDiffOn_invLeg.comp contDiffOn_fst (fun z hz ↦ hz.1)).clm_apply contDiffOn_snd
  exact h1.prodMk (h.contDiffOn_dX.comp (contDiffOn_fst.prodMk h1) (fun z hz ↦ ⟨hz.1, mem_univ _⟩))

lemma Lag.contDiffAt_hamF (h : Lag U L) {z : F × (F →L[ℝ] ℝ)} (hz : z.1 ∈ U) :
    ContDiffAt ℝ ∞ (HamF L) z :=
  h.contDiffOn_hamF.contDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)

lemma Lag.exists_local (h : Lag U L) {x₀ : F} (hx₀ : x₀ ∈ U) (v₀ : F) :
    ∃ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (x₀, v₀), ∃ c : ℝ → F, c 0 = z.1 ∧ deriv c 0 = z.2 ∧
      ∀ t ∈ Ioo (-ε) ε, c t ∈ U ∧ ContDiffAt ℝ ∞ c t ∧ ELAt L c t := by
  set z₀ : F × (F →L[ℝ] ℝ) := (x₀, dV L x₀ v₀) with hz₀
  have hZ : ContDiffAt ℝ 1 (HamF L) z₀ := (h.contDiffAt_hamF (z := z₀) hx₀).of_le (by simp)
  obtain ⟨ε, hε, a, r, LL, K, hr, hP⟩ := IsPicardLindelof.of_contDiffAt_one hZ
  obtain ⟨α, hα, hαc⟩ := (hP 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hz0r : z₀ ∈ Metric.closedBall z₀ (r : ℝ) := Metric.mem_closedBall_self r.2
  have h0I : (0 : ℝ) ∈ Icc (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hα0 : α (z₀, 0) = z₀ := (hα z₀ hz0r).1
  have hO : IsOpen (U ×ˢ (univ : Set (F →L[ℝ] ℝ))) := h.isOpen.prod isOpen_univ
  have hev : {p | α p ∈ U ×ˢ (univ : Set (F →L[ℝ] ℝ))} ∈
      𝓝[Metric.closedBall z₀ (r : ℝ) ×ˢ Icc (0 - ε) (0 + ε)] (z₀, (0 : ℝ)) := by
    refine hαc (z₀, 0) ⟨hz0r, h0I⟩ (hO.mem_nhds ?_)
    rw [hα0]
    exact ⟨hx₀, mem_univ _⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  have hcont : ContinuousAt (fun z : F × F ↦ ((z.1, dV L z.1 z.2) : F × (F →L[ℝ] ℝ)))
      (x₀, v₀) := by
    refine continuousAt_fst.prodMk ?_
    exact (h.contDiffOn_dV.contDiffAt
      ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)).continuousAt
  have hN := hcont.eventually (Metric.ball_mem_nhds z₀ (lt_min hδ (show (0 : ℝ) < r from hr)))
  have hU1 : ∀ᶠ z : F × F in 𝓝 (x₀, v₀), z.1 ∈ U :=
    continuousAt_fst.eventually (h.isOpen.mem_nhds hx₀)
  filter_upwards [hN, hU1] with z hz hzU
  set z' : F × (F →L[ℝ] ℝ) := (z.1, dV L z.1 z.2) with hz'
  have hz'r : z' ∈ Metric.closedBall z₀ (r : ℝ) :=
    Metric.mem_closedBall.2 ((Metric.mem_ball.1 hz).le.trans (min_le_right _ _))
  obtain ⟨hb0, hbd⟩ := hα z' hz'r
  set b : ℝ → F × (F →L[ℝ] ℝ) := fun s ↦ α (z', s) with hb
  have hbU : ∀ t ∈ Ioo (-(min ε δ)) (min ε δ), b t ∈ U ×ˢ (univ : Set (F →L[ℝ] ℝ)) := by
    intro t ht
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    refine hball ⟨?_, hz'r, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ((Metric.mem_ball.1 hz).trans_le (min_le_left _ _)) ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbD : ∀ t ∈ Ioo (-(min ε δ)) (min ε δ), HasDerivAt b (HamF L (b t)) t := by
    intro t ht
    have h1 := min_le_left ε δ
    exact (hbd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hbS : ∀ t ∈ Ioo (-(min ε δ)) (min ε δ), ContDiffAt ℝ ∞ b t := by
    intro t ht
    obtain ⟨p, hp1, hp2⟩ := exists_between ht.1
    obtain ⟨q, hq1, hq2⟩ := exists_between ht.2
    have hsub : Icc p q ⊆ Ioo (-(min ε δ)) (min ε δ) :=
      fun s hs ↦ ⟨hp1.trans_le hs.1, hs.2.trans_lt hq2⟩
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b (Icc p q) := by
      refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ ↦ HamF L)
        (u := U ×ˢ (univ : Set (F →L[ℝ] ℝ))) ?_ (fun s hs ↦ (hbD s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ hbU s (hsub hs))
      exact h.contDiffOn_hamF.comp contDiffOn_snd (fun w hw ↦ hw.2)
    exact h1.contDiffAt (Icc_mem_nhds hp2 hq1)
  have hcd : ∀ t ∈ Ioo (-(min ε δ)) (min ε δ),
      HasDerivAt (fun s ↦ (b s).1) (InvLeg L (b t).1 (b t).2) t := by
    intro t ht
    exact (hasFDerivAt_fst.comp_hasDerivAt t (hbD t ht))
  have hbd0 : b 0 = z' := hb0
  have h00 : (0 : ℝ) ∈ Ioo (-(min ε δ)) (min ε δ) :=
    ⟨neg_lt_zero.2 (lt_min hε hδ), lt_min hε hδ⟩
  refine ⟨fun s ↦ (b s).1, by change (b 0).1 = z.1; rw [hbd0], ?_, ?_⟩
  · rw [(hcd 0 h00).deriv, hbd0]
    exact h.invLeg_dV hzU z.2
  · intro t ht
    refine ⟨(hbU t ht).1, contDiffAt_fst.comp t (hbS t ht), ?_⟩
    have h2 : HasDerivAt (fun s ↦ (b s).2) (dX L (b t).1 (InvLeg L (b t).1 (b t).2)) t :=
      (ContinuousLinearMap.snd ℝ F (F →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t (hbD t ht)
    unfold ELAt
    rw [(hcd t ht).deriv]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [(hcd s hs).deriv]
    exact h.dV_invLeg (hbU s hs).1 _

lemma Lag.hasDerivAt_phase (h : Lag U L) {c : ℝ → F} {t : ℝ} (hU : c t ∈ U)
    (hd : DifferentiableAt ℝ c t) (he : ELAt L c t) :
    HasDerivAt (fun s ↦ (c s, dV L (c s) (deriv c s))) (HamF L (c t, dV L (c t) (deriv c t))) t := by
  have h1 := hd.hasDerivAt.prodMk he
  unfold HamF
  simp only [h.invLeg_dV hU]
  exact h1

lemma Lag.unique (h : Lag U L) {c₁ c₂ : ℝ → F} {t₀ : ℝ}
    (h1 : ∀ᶠ t in 𝓝 t₀, c₁ t ∈ U ∧ DifferentiableAt ℝ c₁ t ∧ ELAt L c₁ t)
    (h2 : ∀ᶠ t in 𝓝 t₀, c₂ t ∈ U ∧ DifferentiableAt ℝ c₂ t ∧ ELAt L c₂ t)
    (heq : c₁ t₀ = c₂ t₀) (hd : deriv c₁ t₀ = deriv c₂ t₀) : c₁ =ᶠ[𝓝 t₀] c₂ := by
  have hZ : ContDiffAt ℝ 1 (HamF L) (c₁ t₀, dV L (c₁ t₀) (deriv c₁ t₀)) :=
    (h.contDiffAt_hamF (z := (c₁ t₀, dV L (c₁ t₀) (deriv c₁ t₀))) h1.self_of_nhds.1).of_le (by simp)
  obtain ⟨K, s, hs, hl⟩ := hZ.exists_lipschitzOnWith
  have hc1 := (h.hasDerivAt_phase h1.self_of_nhds.1 h1.self_of_nhds.2.1
    h1.self_of_nhds.2.2).continuousAt.eventually hs
  have hs2 : s ∈ 𝓝 (c₂ t₀, dV L (c₂ t₀) (deriv c₂ t₀)) := by rw [← heq, ← hd]; exact hs
  have hc2 := (h.hasDerivAt_phase h2.self_of_nhds.1 h2.self_of_nhds.2.1
    h2.self_of_nhds.2.2).continuousAt.eventually hs2
  have key := ODE_solution_unique_of_eventually (v := fun _ ↦ HamF L) (s := fun _ ↦ s) (K := K)
    (f := fun s ↦ (c₁ s, dV L (c₁ s) (deriv c₁ s)))
    (g := fun s ↦ (c₂ s, dV L (c₂ s) (deriv c₂ s))) (t₀ := t₀)
    (Filter.Eventually.of_forall fun _ ↦ hl)
    (by filter_upwards [h1, hc1] with t ht1 ht2
        exact ⟨h.hasDerivAt_phase ht1.1 ht1.2.1 ht1.2.2, ht2⟩)
    (by filter_upwards [h2, hc2] with t ht1 ht2
        exact ⟨h.hasDerivAt_phase ht1.1 ht1.2.1 ht1.2.2, ht2⟩)
    (by simp only [heq, hd])
  filter_upwards [key] with t ht
  exact congrArg Prod.fst ht

end LocalODE

end OMA404715

end PartH3B

/-! Part H3C -/

section PartH3C

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section LocalCalc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U U' : Set F} {L L' : F × F → ℝ}

/-- How the two derivatives change under a change of coordinates. -/
lemma pull_fderiv {τ : F → F} {x v : F} (hτ : ContDiffAt ℝ 2 τ x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ v, L (y, v) = L' (τ y, fderiv ℝ τ y v))
    (hL' : DifferentiableAt ℝ L' (τ x, fderiv ℝ τ x v)) (a b : F) :
    fderiv ℝ L (x, v) (a, b) = dX L' (τ x) (fderiv ℝ τ x v) (fderiv ℝ τ x a) +
      dV L' (τ x) (fderiv ℝ τ x v) (fderiv ℝ (fderiv ℝ τ) x a v + fderiv ℝ τ x b) := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ x) x := (hτ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) x) x :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun z : F × F ↦ τ z.1)
      ((fderiv ℝ τ x).comp (ContinuousLinearMap.fst ℝ F F)) (x, v) :=
    HasFDerivAt.comp (x, v) (f := Prod.fst) (g := τ) h1 hasFDerivAt_fst
  have h4 : HasFDerivAt (fun z : F × F ↦ fderiv ℝ τ z.1)
      ((fderiv ℝ (fderiv ℝ τ) x).comp (ContinuousLinearMap.fst ℝ F F)) (x, v) :=
    HasFDerivAt.comp (x, v) (f := Prod.fst) (g := fderiv ℝ τ) h2 hasFDerivAt_fst
  have h5 := h4.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := F) (F := F) (p := (x, v)))
  have h6 := h3.prodMk h5
  have h7 := HasFDerivAt.comp (x, v) (g := L') hL'.hasFDerivAt h6
  have h8 : L =ᶠ[𝓝 (x, v)] L' ∘ fun z : F × F ↦ (τ z.1, fderiv ℝ τ z.1 z.2) := by
    have := (continuousAt_fst (p := (x, v)) (X := F) (Y := F)).eventually heq
    filter_upwards [this] with z hz
    exact hz z.2
  rw [(h7.congr_of_eventuallyEq h8).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  rw [fderiv_split]
  simp [add_comm]

lemma pull_dV {τ : F → F} {x v : F} (hτ : ContDiffAt ℝ 2 τ x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ v, L (y, v) = L' (τ y, fderiv ℝ τ y v))
    (hL' : DifferentiableAt ℝ L' (τ x, fderiv ℝ τ x v)) (b : F) :
    dV L x v b = dV L' (τ x) (fderiv ℝ τ x v) (fderiv ℝ τ x b) := by
  have h := pull_fderiv hτ heq hL' 0 b
  rw [fderiv_split] at h
  simpa using h

lemma pull_dX {τ : F → F} {x v : F} (hτ : ContDiffAt ℝ 2 τ x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ v, L (y, v) = L' (τ y, fderiv ℝ τ y v))
    (hL' : DifferentiableAt ℝ L' (τ x, fderiv ℝ τ x v)) (a : F) :
    dX L x v a = dX L' (τ x) (fderiv ℝ τ x v) (fderiv ℝ τ x a) +
      dV L' (τ x) (fderiv ℝ τ x v) (fderiv ℝ (fderiv ℝ τ) x a v) := by
  have h := pull_fderiv hτ heq hL' a 0
  rw [fderiv_split] at h
  simpa using h

lemma contDiffAt_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ → G} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t) :
    ContDiffAt ℝ ∞ (deriv c) t := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ c) t := hc.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

lemma eventually_differentiableAt {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : G → H} {t : G} (hc : ContDiffAt ℝ ∞ c t) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 c s :=
  (hc.of_le ENat.LEInfty.out).eventually (by norm_num)

/-- The Euler-Lagrange equation does not depend on the chart. -/
lemma Lag.elAt_change (h' : Lag U' L') {τ : F → F} {c : ℝ → F} {t : ℝ}
    (hτ : ContDiffAt ℝ ∞ τ (c t)) (hU' : τ (c t) ∈ U')
    (heq : ∀ᶠ y in 𝓝 (c t), ∀ v, L (y, v) = L' (τ y, fderiv ℝ τ y v))
    (hsurj : Function.Surjective (fderiv ℝ τ (c t)))
    (hc : ContDiffAt ℝ ∞ c t) (hEL : ELAt L c t) : ELAt L' (fun s ↦ τ (c s)) t := by
  have hτ2 : ContDiffAt ℝ 2 τ (c t) := (eventually_differentiableAt hτ).self_of_nhds
  have hct : ContDiffAt ℝ ∞ (fun s ↦ τ (c s)) t := hτ.comp t hc
  have hd : ∀ᶠ s in 𝓝 t, deriv (fun s ↦ τ (c s)) s = fderiv ℝ τ (c s) (deriv c s) := by
    filter_upwards [hc.continuousAt.eventually (eventually_differentiableAt hτ),
      eventually_differentiableAt hc] with s h1 h2
    exact ((h1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      (h2.differentiableAt (by norm_num)).hasDerivAt).deriv
  -- the momentum in the new chart is differentiable
  have hP : ContDiffAt ℝ ∞ (fun s ↦ dV L' (τ (c s)) (deriv (fun s ↦ τ (c s)) s)) t := by
    have h1 : ContDiffAt ℝ ∞ (fun z : F × F ↦ dV L' z.1 z.2)
        (τ (c t), deriv (fun s ↦ τ (c s)) t) :=
      h'.contDiffOn_dV.contDiffAt ((h'.isOpen.prod isOpen_univ).mem_nhds ⟨hU', mem_univ _⟩)
    exact h1.comp t (hct.prodMk (contDiffAt_deriv hct))
  obtain ⟨P', hP'⟩ : ∃ P', HasDerivAt
      (fun s ↦ dV L' (τ (c s)) (deriv (fun s ↦ τ (c s)) s)) P' t :=
    ⟨_, (hP.differentiableAt (by simp)).hasDerivAt⟩
  have hdiff' : ∀ᶠ s in 𝓝 t, ∀ v, DifferentiableAt ℝ L' (τ (c s), v) := by
    have : ∀ᶠ s in 𝓝 t, τ (c s) ∈ U' := hct.continuousAt.eventually (h'.isOpen.mem_nhds hU')
    filter_upwards [this] with s hs v
    exact (h'.contDiffAt hs v).differentiableAt (by simp)
  have key : ∀ a, P' (fderiv ℝ τ (c t) a) =
      dX L' (τ (c t)) (fderiv ℝ τ (c t) (deriv c t)) (fderiv ℝ τ (c t) a) := by
    intro a
    have e1 : HasDerivAt (fun s ↦ dV L (c s) (deriv c s) a) (dX L (c t) (deriv c t) a) t := by
      have := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp_hasDerivAt t hEL
      exact this
    have e2 : HasDerivAt (fun s ↦ fderiv ℝ τ (c s) a)
        (fderiv ℝ (fderiv ℝ τ) (c t) (deriv c t) a) t := by
      have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (c t)) (c t) :=
        ((hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have h3 := h2.comp_hasDerivAt t (hc.differentiableAt (by simp)).hasDerivAt
      exact (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp_hasDerivAt t h3
    have e3 := hP'.clm_apply e2
    have e4 : (fun s ↦ dV L (c s) (deriv c s) a) =ᶠ[𝓝 t]
        fun s ↦ dV L' (τ (c s)) (deriv (fun s ↦ τ (c s)) s) (fderiv ℝ τ (c s) a) := by
      filter_upwards [hd, hc.continuousAt.eventually (eventually_differentiableAt hτ),
        hc.continuousAt.eventually heq.eventually_nhds, hdiff'] with s h1 h2 h3 h4
      rw [h1]
      exact pull_dV h2 h3 (h4 _) a
    have e5 := e1.unique (e3.congr_of_eventuallyEq e4)
    rw [pull_dX hτ2 heq (hdiff'.self_of_nhds _) a, hd.self_of_nhds] at e5
    have hsym : IsSymmSndFDerivAt ℝ τ (c t) := hτ2.isSymmSndFDerivAt (by simp)
    rw [hsym.eq a (deriv c t)] at e5
    linarith
  unfold ELAt
  rw [hd.self_of_nhds]
  convert hP' using 1
  ext b
  obtain ⟨a, rfl⟩ := hsurj b
  exact (key a).symm

/-- Conservation of energy. -/
lemma Lag.hasDerivAt_energy (h : Lag U L) {c : ℝ → F} {t : ℝ} (hU : c t ∈ U)
    (hc : ContDiffAt ℝ ∞ c t) (hEL : ELAt L c t) :
    HasDerivAt (fun s ↦ L (c s, deriv c s)) 0 t := by
  have h1 := (hc.differentiableAt (by simp)).hasDerivAt
  have h2 := ((contDiffAt_deriv hc).differentiableAt (by simp)).hasDerivAt
  have e1 := (h.hasFDerivAt hU (deriv c t)).comp_hasDerivAt t (h1.prodMk h2)
  rw [fderiv_split] at e1
  have e2 := hEL.clm_apply h2
  have e3 : (fun s ↦ dV L (c s) (deriv c s) (deriv c s)) =ᶠ[𝓝 t]
      fun s ↦ 2 * L (c s, deriv c s) := by
    filter_upwards [hc.continuousAt.eventually (h.isOpen.mem_nhds hU)] with s hs
    exact h.dV_self hs _
  have e4 := (e2.congr_of_eventuallyEq e3.symm).unique (e1.const_mul 2)
  refine e1.congr_deriv ?_
  linarith

end LocalCalc

end OMA404715

end PartH3C

/-! Part H3D -/

section PartH3D

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Variation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set F} {L : F × F → ℝ}

/-- First variation in a chart: the derivative of the energy density along a variation is the time
derivative of the boundary term. -/
lemma Lag.first_variation (h : Lag U L) {V : ℝ × ℝ → F} {t : ℝ}
    (hV : ContDiffAt ℝ ∞ V (0, t)) (hU : V (0, t) ∈ U) (hEL : ELAt L (fun u ↦ V (0, u)) t) :
    ∃ D, HasDerivAt (fun s ↦ L (V (s, t), deriv (fun u ↦ V (s, u)) t)) D 0 ∧
      HasDerivAt (fun u ↦ dV L (V (0, u)) (deriv (fun r ↦ V (0, r)) u)
        (deriv (fun s ↦ V (s, u)) 0)) D t := by
  have hV2 : ContDiffAt ℝ 2 V (0, t) := (eventually_differentiableAt hV).self_of_nhds
  have hdd : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (0, t)) (0, t) :=
    ((hV2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
  have ht : HasDerivAt (fun u : ℝ ↦ ((0 : ℝ), u)) (0, 1) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have hcs : ContinuousAt (fun s : ℝ ↦ (s, t)) 0 := hs.continuousAt
  have hct : ContinuousAt (fun u : ℝ ↦ ((0 : ℝ), u)) t := ht.continuousAt
  have hev := eventually_differentiableAt hV
  -- one-variable derivatives through the full derivative
  have p1 : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun u ↦ V (s, u)) t = fderiv ℝ V (s, t) (0, 1) := by
    filter_upwards [hcs.eventually hev] with s hs'
    exact ((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have p2 : ∀ᶠ u in 𝓝 t, deriv (fun r ↦ V (0, r)) u = fderiv ℝ V (0, u) (0, 1) := by
    filter_upwards [hct.eventually hev] with u hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_id u))).deriv
  have p3 : ∀ᶠ u in 𝓝 t, deriv (fun s ↦ V (s, u)) 0 = fderiv ℝ V (0, u) (1, 0) := by
    filter_upwards [hct.eventually hev] with u hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))).deriv
  have q1 : HasDerivAt (fun s ↦ V (s, t)) (fderiv ℝ V (0, t) (1, 0)) 0 :=
    (hV2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
  have q2 : HasDerivAt (fun s ↦ deriv (fun u ↦ V (s, u)) t)
      (fderiv ℝ (fderiv ℝ V) (0, t) (1, 0) (0, 1)) 0 := by
    have := (ContinuousLinearMap.apply ℝ F ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hdd.comp_hasDerivAt (0 : ℝ) hs)
    exact this.congr_of_eventuallyEq p1
  have q3 : HasDerivAt (fun u ↦ deriv (fun s ↦ V (s, u)) 0)
      (fderiv ℝ (fderiv ℝ V) (0, t) (0, 1) (1, 0)) t := by
    have := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hdd.comp_hasDerivAt t ht)
    exact this.congr_of_eventuallyEq p3
  refine ⟨_, (h.hasFDerivAt hU (deriv (fun u ↦ V (0, u)) t)).comp_hasDerivAt (0 : ℝ)
    (q1.prodMk q2), ?_⟩
  have e := hEL.clm_apply q3
  refine e.congr_deriv ?_
  rw [fderiv_split, p3.self_of_nhds]
  have hsym : IsSymmSndFDerivAt ℝ V (0, t) := hV2.isSymmSndFDerivAt (by simp)
  rw [hsym.eq (0, 1) (1, 0)]

/-- The boundary term through polarization. -/
lemma Lag.dV_polar (h : Lag U L) {x : F} (hx : x ∈ U) (v w : F) :
    dV L x v w = (1 / 2) * (L (x, v + w) - L (x, v - w)) := by
  obtain ⟨B, hs, hB, -⟩ := h.quad x hx
  rw [h.dV_eq hx hs hB, hB, hB]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hs w v]
  ring

/-- The derivative of the momentum in the direction of a gradient field, for a conformal
rescaling. -/
lemma Lag.hasDerivAt_beta {L₀ : F × F → ℝ} {w f : F → ℝ} {Y : F → F} (h : Lag U L)
    (h₀ : Lag U L₀) (hw : ContDiffOn ℝ ∞ w U)
    (hL : ∀ x ∈ U, ∀ v, L (x, v) = w x * L₀ (x, v))
    (hY : ContDiffOn ℝ ∞ Y U) (hYf : ∀ x ∈ U, dV L₀ x (Y x) = (2 : ℝ) • fderiv ℝ f x)
    {c : ℝ → F} {t : ℝ} (hU : c t ∈ U) (hc : ContDiffAt ℝ ∞ c t) (hEL : ELAt L c t) :
    HasDerivAt (fun s ↦ w (c s) * fderiv ℝ f (c s) (deriv c s))
      ((1 / 2) * (fderiv ℝ w (c t) (Y (c t)) * L₀ (c t, deriv c t) +
        w (c t) * (dX L₀ (c t) (deriv c t) (Y (c t)) +
          dV L₀ (c t) (deriv c t) (fderiv ℝ Y (c t) (deriv c t))))) t := by
  have hUn : ∀ {x}, x ∈ U → U ∈ 𝓝 x := fun hx ↦ h.isOpen.mem_nhds hx
  have hfd : ∀ x ∈ U, ∀ v a b, fderiv ℝ L (x, v) (a, b) =
      fderiv ℝ w x a * L₀ (x, v) + w x * (dX L₀ x v a + dV L₀ x v b) := by
    intro x hx v a b
    have h1 : HasFDerivAt (fun z : F × F ↦ w z.1)
        ((fderiv ℝ w x).comp (ContinuousLinearMap.fst ℝ F F)) (x, v) :=
      HasFDerivAt.comp (x, v) (f := Prod.fst) (g := w)
        (((hw.contDiffAt (hUn hx)).differentiableAt (by simp)).hasFDerivAt) hasFDerivAt_fst
    have h2 := h1.mul (h₀.hasFDerivAt hx v)
    have h3 : L =ᶠ[𝓝 (x, v)] fun z ↦ w z.1 * L₀ z := by
      have := (continuousAt_fst (p := (x, v)) (X := F) (Y := F)).eventually (hUn hx)
      filter_upwards [this] with z hz
      exact hL z.1 hz z.2
    rw [(h2.congr_of_eventuallyEq h3).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, fderiv_split,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hdV : ∀ x ∈ U, ∀ v b, dV L x v b = w x * dV L₀ x v b := by
    intro x hx v b
    have := hfd x hx v 0 b
    rw [fderiv_split] at this
    simpa using this
  have hdX : ∀ x ∈ U, ∀ v a, dX L x v a = fderiv ℝ w x a * L₀ (x, v) + w x * dX L₀ x v a := by
    intro x hx v a
    have := hfd x hx v a 0
    rw [fderiv_split] at this
    simpa using this
  have hY' : HasDerivAt (fun s ↦ Y (c s)) (fderiv ℝ Y (c t) (deriv c t)) t :=
    ((hY.contDiffAt (hUn hU)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiableAt (by simp)).hasDerivAt
  have e1 := (hEL.clm_apply hY').const_mul (1 / 2 : ℝ)
  have e2 : (fun s ↦ w (c s) * fderiv ℝ f (c s) (deriv c s)) =ᶠ[𝓝 t]
      fun s ↦ (1 / 2 : ℝ) * dV L (c s) (deriv c s) (Y (c s)) := by
    filter_upwards [hc.continuousAt.eventually (hUn hU)] with s hs
    rw [hdV _ hs, h₀.dV_symm hs, hYf _ hs]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  refine (e1.congr_of_eventuallyEq e2).congr_deriv ?_
  rw [hdX _ hU, hdV _ hU]
  ring

end Variation

end OMA404715

end PartH3D

/-! Part H3E -/

section PartH3E

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M]

/-- The tangent vector with given coordinates in the chart at a point. -/
noncomputable def Psi (p : M) (z : F × F) : TangentBundle 𝓘(ℝ, F) M :=
  tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm ⟨z.1, z.2⟩

lemma mk_eq {x y : M} {v : TangentSpace 𝓘(ℝ, F) x} {w : TangentSpace 𝓘(ℝ, F) y} (h : x = y)
    (h' : (v : F) = (w : F)) :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) = ⟨y, w⟩ := by
  subst h
  congr 1

lemma tangentMap_congr_nhds {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] {f g : N → M} {v : TangentBundle 𝓘(ℝ, E') N}
    (h : f =ᶠ[𝓝 v.proj] g) :
    tangentMap 𝓘(ℝ, E') 𝓘(ℝ, F) f v = tangentMap 𝓘(ℝ, E') 𝓘(ℝ, F) g v := by
  refine mk_eq h.self_of_nhds ?_
  exact congrArg (fun L : E' →L[ℝ] F ↦ L v.2) h.mfderiv_eq

variable [IsManifold 𝓘(ℝ, F) ∞ M]

instance instIsManifoldOne : IsManifold 𝓘(ℝ, F) 1 M := IsManifold.of_le (n := ∞) (by simp)

lemma psi_eq (p : M) {z : F × F} (hz : z.1 ∈ (chartAt F p).target) :
    Psi p z = (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).symm z := by
  exact tangentMap_chart_symm (I := 𝓘(ℝ, F)) (p := (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M))
    (q := (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, F) F)) hz

lemma contMDiffOn_psi (p : M) :
    ContMDiffOn 𝓘(ℝ, F × F) 𝓘(ℝ, F).tangent ∞ (Psi p : F × F → TangentBundle 𝓘(ℝ, F) M)
      ((chartAt F p).target ×ˢ univ) := by
  have h := contMDiffOn_chart_symm (I := 𝓘(ℝ, F).tangent) (n := ∞)
    (x := (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M))
  rw [modelWithCornersSelf_prod]
  refine (h.mono ?_).congr ?_
  · intro z hz
    rw [TangentBundle.mem_chart_target_iff]
    exact hz.1
  · intro z hz
    exact psi_eq p hz.1

/-- The coordinates of a tangent vector in the chart at a point. -/
noncomputable def Kap (p : M) (v : TangentBundle 𝓘(ℝ, F) M) : F × F :=
  chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M) v

lemma kap_eq (p : M) {v : TangentBundle 𝓘(ℝ, F) M} (hv : v.proj ∈ (chartAt F p).source) :
    Kap p v = (chartAt F p v.proj, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p) v.proj v.2 : F)) := by
  have h := tangentMap_chart (I := 𝓘(ℝ, F)) (p := (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M))
    (q := v) hv
  have h2 : Kap p v = Bundle.TotalSpace.toProd F F
      (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p) v) := by
    rw [h, Equiv.apply_symm_apply]
    rfl
  exact h2.trans rfl

lemma psi_kap (p : M) {v : TangentBundle 𝓘(ℝ, F) M} (hv : v.proj ∈ (chartAt F p).source) :
    Psi p (Kap p v) = v := by
  have hs : v ∈ (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).source := by
    rw [TangentBundle.mem_chart_source_iff]; exact hv
  have ht := (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).map_source hs
  rw [psi_eq p]
  · exact (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).left_inv hs
  · rw [TangentBundle.mem_chart_target_iff] at ht
    exact ht

lemma kap_psi (p : M) {z : F × F} (hz : z.1 ∈ (chartAt F p).target) :
    Kap p (Psi p z) = z := by
  rw [psi_eq p hz]
  refine (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).right_inv ?_
  rw [TangentBundle.mem_chart_target_iff]
  exact hz

lemma continuousAt_kap (p : M) {v : TangentBundle 𝓘(ℝ, F) M}
    (hv : v.proj ∈ (chartAt F p).source) : ContinuousAt (Kap p) v := by
  refine (chartAt (ModelProd F F) (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, F) M)).continuousAt ?_
  rw [TangentBundle.mem_chart_source_iff]
  exact hv

/-- The velocity of a curve in chart coordinates. -/
lemma velocity_eq_psi (p : M) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t) (ht : γ t ∈ (chartAt F p).source) :
    OMA.S_mo_404715.velocity γ t =
      Psi p (chartAt F p (γ t), deriv (fun s ↦ chartAt F p (γ s)) t) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p) (γ t) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, F)) p).mdifferentiableAt ht
  have hk := psi_kap p (v := OMA.S_mo_404715.velocity γ t) ht
  rw [← hk, kap_eq p ht]
  congr 2
  have h1 := mfderiv_comp t hφ hγ
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (chartAt F p ∘ γ) t (1 : ℝ) =
      deriv (fun s ↦ chartAt F p (γ s)) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun s ↦ chartAt F p (γ s)) (x := t)
  rw [← h2, h1]
  rfl

/-- Curves given in a chart. -/
lemma velocity_symm (p : M) {c : ℝ → F} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (ht : c t ∈ (chartAt F p).target) :
    OMA.S_mo_404715.velocity (fun s ↦ (chartAt F p).symm (c s)) t = Psi p (c t, deriv c t) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm (c t) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, F)) p).mdifferentiableAt_symm ht
  have h1 := mfderiv_comp t hφ hc.mdifferentiableAt
  refine mk_eq rfl ?_
  have h3 := congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) h1
  refine h3.trans ?_
  change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm (c t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t (1 : ℝ)) = _
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c t (1 : ℝ) = deriv c t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := c) (x := t)
  rw [h2]

end Chart

end OMA404715

end PartH3E

/-! Part H3F -/

section PartH3F

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity)

section Geo

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

/-- A smooth nondegenerate quadratic function on the tangent bundle. -/
structure QMet (q : TangentBundle 𝓘(ℝ, F) M → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, ℝ) ∞ q
  quad : ∀ x : M, ∃ B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
    (∀ v : F, q ⟨x, v⟩ = B v v) ∧ ∀ u, (∀ v, B u v = 0) → u = 0

/-- The Lagrangian in a chart. -/
noncomputable def locL (q : TangentBundle 𝓘(ℝ, F) M → ℝ) (p : M) (z : F × F) : ℝ := q (Psi p z)

/-- The curve solves the geodesic equation at a time, in every chart. -/
def GeoAt (q : TangentBundle 𝓘(ℝ, F) M → ℝ) (γ : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ t ∧ ∀ p, γ t ∈ (chartAt F p).source →
    ELAt (locL q p) (fun s ↦ chartAt F p (γ s)) t

lemma ELAt.congr {L : F × F → ℝ} {c c' : ℝ → F} {t : ℝ} (h : c =ᶠ[𝓝 t] c') (hc : ELAt L c t) :
    ELAt L c' t := by
  unfold ELAt at hc ⊢
  rw [← h.self_of_nhds, ← h.deriv_eq]
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [h.eventuallyEq_nhds] with s hs
  rw [hs.self_of_nhds, hs.deriv_eq]

lemma GeoAt.congr {q : TangentBundle 𝓘(ℝ, F) M → ℝ} {γ γ' : ℝ → M} {t : ℝ}
    (h : γ =ᶠ[𝓝 t] γ') (hc : GeoAt q γ t) : GeoAt q γ' t := by
  refine ⟨hc.1.congr_of_eventuallyEq h.symm, fun p hp ↦ ?_⟩
  refine (hc.2 p (by rw [h.self_of_nhds]; exact hp)).congr ?_
  filter_upwards [h] with s hs
  rw [hs]

lemma QMet.lag {q : TangentBundle 𝓘(ℝ, F) M → ℝ} (hq : QMet q) (p : M) :
    Lag (chartAt F p).target (locL q p) := by
  refine ⟨(chartAt F p).open_target, ?_, ?_⟩
  · exact (hq.smooth.comp_contMDiffOn (contMDiffOn_psi p)).contDiffOn
  · intro x hx
    obtain ⟨B, hs, hB, hn⟩ := hq.quad ((chartAt F p).symm x)
    let l : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm x
    have hbij : Function.Bijective l :=
      (mdifferentiable_chart (I := 𝓘(ℝ, F)) p).symm.mfderiv_bijective (x := x) hx
    refine ⟨B.compl₁₂ l.toLinearMap l.toLinearMap, fun u v ↦ hs _ _, fun v ↦ hB (l v), ?_⟩
    intro u hu
    have h1 : l u = 0 := by
      refine hn _ fun v ↦ ?_
      obtain ⟨w, rfl⟩ := hbij.2 v
      exact hu w
    exact hbij.1 (h1.trans (map_zero l).symm)

lemma contMDiffAt_chart_of_mem {p x : M} (hx : x ∈ (chartAt F p).source) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (chartAt F p) x :=
  (contMDiffOn_chart (I := 𝓘(ℝ, F)) (n := ∞) (x := p)).contMDiffAt
    ((chartAt F p).open_source.mem_nhds hx)

lemma contMDiffAt_chart_symm_of_mem {p : M} {x : F} (hx : x ∈ (chartAt F p).target) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (chartAt F p).symm x :=
  (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (n := ∞) (x := p)).contMDiffAt
    ((chartAt F p).open_target.mem_nhds hx)

lemma chart_curve_smooth {p : M} {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ t) (hp : γ t ∈ (chartAt F p).source) :
    ContDiffAt ℝ ∞ (fun s ↦ chartAt F p (γ s)) t :=
  ((contMDiffAt_chart_of_mem hp).comp t hγ).contDiffAt

/-- Change of chart for tangent vectors. -/
lemma psi_change (p p' : M) {y : F} (hy : y ∈ (chartAt F p).target)
    (hy' : (chartAt F p).symm y ∈ (chartAt F p').source) (v : F) :
    Psi p (y, v) = Psi p' (chartAt F p' ((chartAt F p).symm y),
      fderiv ℝ (fun x ↦ chartAt F p' ((chartAt F p).symm x)) y v) := by
  have h1 := psi_kap p' (v := Psi p (y, v)) hy'
  rw [kap_eq p' hy'] at h1
  rw [← h1]
  congr 2
  have h2 := mfderiv_comp y
    ((mdifferentiable_chart (I := 𝓘(ℝ, F)) p').mdifferentiableAt hy')
    ((mdifferentiable_chart (I := 𝓘(ℝ, F)) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at h2
  exact (congrArg (fun l : F →L[ℝ] F ↦ l v) h2).symm

lemma geoAt_of_chart {q : TangentBundle 𝓘(ℝ, F) M → ℝ} (hq : QMet q) (p : M) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ t) (hp : γ t ∈ (chartAt F p).source)
    (h : ELAt (locL q p) (fun s ↦ chartAt F p (γ s)) t) : GeoAt q γ t := by
  refine ⟨hγ, fun p' hp' ↦ ?_⟩
  have hxt : chartAt F p (γ t) ∈ (chartAt F p).target := (chartAt F p).map_source hp
  have hinv : (chartAt F p).symm (chartAt F p (γ t)) = γ t := (chartAt F p).left_inv hp
  have hsm := contMDiffAt_chart_symm_of_mem hxt
  have hτ : ContDiffAt ℝ ∞ (fun x ↦ chartAt F p' ((chartAt F p).symm x)) (chartAt F p (γ t)) :=
    ((contMDiffAt_chart_of_mem (by rw [hinv]; exact hp')).comp _ hsm).contDiffAt
  have hev : ∀ᶠ y in 𝓝 (chartAt F p (γ t)), y ∈ (chartAt F p).target ∧
      (chartAt F p).symm y ∈ (chartAt F p').source := by
    refine ((chartAt F p).open_target.eventually_mem hxt).and ?_
    exact hsm.continuousAt.eventually ((chartAt F p').open_source.mem_nhds (by rw [hinv]; exact hp'))
  have key := Lag.elAt_change (L := locL q p) (hq.lag p')
    (τ := fun x ↦ chartAt F p' ((chartAt F p).symm x))
    (c := fun s ↦ chartAt F p (γ s)) (t := t) hτ ?_ ?_ ?_ (chart_curve_smooth hγ hp) h
  · refine key.congr ?_
    filter_upwards [hγ.continuousAt.eventually ((chartAt F p).open_source.mem_nhds hp)] with s hs
    simp only [(chartAt F p).left_inv hs]
  · simp only [hinv]
    exact (chartAt F p').map_source hp'
  · filter_upwards [hev] with y hy v
    unfold locL
    rw [psi_change p p' hy.1 hy.2 v]
  · intro b
    obtain ⟨h1, h2⟩ := hev.self_of_nhds
    have hw : (Psi p' (chartAt F p' ((chartAt F p).symm (chartAt F p (γ t))), b)).proj = γ t := by
      change (chartAt F p').symm (chartAt F p' ((chartAt F p).symm (chartAt F p (γ t)))) = γ t
      rw [hinv, (chartAt F p').left_inv hp']
    set w := Psi p' (chartAt F p' ((chartAt F p).symm (chartAt F p (γ t))), b) with hwdef
    have hws : w.proj ∈ (chartAt F p).source := by rw [hw]; exact hp
    have hk := kap_eq p hws
    have hk1 : (Kap p w).1 = chartAt F p (γ t) := by rw [hk, hw]
    have h3 := psi_change p p' h1 h2 (Kap p w).2
    have h4 : Psi p (chartAt F p (γ t), (Kap p w).2) = w := by
      rw [← hk1]
      exact psi_kap p hws
    rw [h4, hwdef] at h3
    have h5 := congrArg (Kap p') h3
    have ht' : chartAt F p' ((chartAt F p).symm (chartAt F p (γ t))) ∈ (chartAt F p').target :=
      (chartAt F p').map_source h2
    rw [kap_psi p' ht', kap_psi p' ht'] at h5
    exact ⟨(Kap p w).2, (congrArg Prod.snd h5).symm⟩

end Geo

end OMA404715

end PartH3F

/-! Part H3G -/

section PartH3G

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity)

section GeoExist

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {q : TangentBundle 𝓘(ℝ, F) M → ℝ}

lemma GeoAt.kap_velocity {γ : ℝ → M} {t : ℝ} (h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ t) {p : M}
    (hp : γ t ∈ (chartAt F p).source) :
    Kap p (velocity γ t) = (chartAt F p (γ t), deriv (fun s ↦ chartAt F p (γ s)) t) := by
  rw [velocity_eq_psi p (h.mdifferentiableAt (by simp)) hp]
  exact kap_psi p ((chartAt F p).map_source hp)

lemma continuous_proj_tangent : Continuous
    (fun v : TangentBundle 𝓘(ℝ, F) M ↦ v.proj) :=
  FiberBundle.continuous_proj F (TangentSpace 𝓘(ℝ, F) : M → Type _)

lemma exists_local_geo [FiniteDimensional ℝ F] (hq : QMet q) (v₀ : TangentBundle 𝓘(ℝ, F) M) :
    ∃ ε > (0 : ℝ), ∀ᶠ v in 𝓝 v₀, ∃ γ : ℝ → M, velocity γ 0 = v ∧
      ∀ t ∈ Ioo (-ε) ε, GeoAt q γ t := by
  have hs : v₀.proj ∈ (chartAt F v₀.proj).source := mem_chart_source F _
  have ht : (Kap v₀.proj v₀).1 ∈ (chartAt F v₀.proj).target := by
    rw [kap_eq _ hs]; exact (chartAt F v₀.proj).map_source hs
  obtain ⟨ε, hε, hev⟩ := (hq.lag v₀.proj).exists_local ht (Kap v₀.proj v₀).2
  refine ⟨ε, hε, ?_⟩
  have h1 : ∀ᶠ v : TangentBundle 𝓘(ℝ, F) M in 𝓝 v₀, v.proj ∈ (chartAt F v₀.proj).source :=
    continuous_proj_tangent.continuousAt.eventually ((chartAt F v₀.proj).open_source.mem_nhds hs)
  have h2 := (continuousAt_kap v₀.proj hs).eventually hev
  filter_upwards [h1, h2] with v hv1 hv2
  obtain ⟨c, hc0, hcd, hc⟩ := hv2
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨fun s ↦ (chartAt F v₀.proj).symm (c s), ?_, fun t ht ↦ ?_⟩
  · rw [velocity_symm _ ((hc 0 h0).2.1.differentiableAt (by simp)) (hc 0 h0).1, hc0, hcd]
    exact psi_kap _ hv1
  · obtain ⟨hct, hcs, hcE⟩ := hc t ht
    refine geoAt_of_chart hq v₀.proj ?_ ((chartAt F v₀.proj).map_target hct) ?_
    · exact (contMDiffAt_chart_symm_of_mem hct).comp t hcs.contMDiffAt
    · refine hcE.congr ?_
      filter_upwards [hcs.continuousAt.eventually
        ((chartAt F v₀.proj).open_target.mem_nhds hct)] with s hs
      exact ((chartAt F v₀.proj).right_inv hs).symm

lemma geo_unique_nhds [FiniteDimensional ℝ F] (hq : QMet q) {γ₁ γ₂ : ℝ → M} {t : ℝ}
    (h1 : ∀ᶠ s in 𝓝 t, GeoAt q γ₁ s) (h2 : ∀ᶠ s in 𝓝 t, GeoAt q γ₂ s)
    (hx : γ₁ t = γ₂ t)
    (hd : deriv (fun s ↦ chartAt F (γ₁ t) (γ₁ s)) t =
      deriv (fun s ↦ chartAt F (γ₁ t) (γ₂ s)) t) : γ₁ =ᶠ[𝓝 t] γ₂ := by
  set p := γ₁ t with hp
  have hps : p ∈ (chartAt F p).source := mem_chart_source F p
  have hcond : ∀ γ : ℝ → M, γ t = p → (∀ᶠ s in 𝓝 t, GeoAt q γ s) →
      ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt F p).source ∧ chartAt F p (γ s) ∈ (chartAt F p).target ∧
        DifferentiableAt ℝ (fun r ↦ chartAt F p (γ r)) s ∧
        ELAt (locL q p) (fun r ↦ chartAt F p (γ r)) s := by
    intro γ hγ hg
    have h3 : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt F p).source :=
      hg.self_of_nhds.1.continuousAt.eventually
        ((chartAt F p).open_source.mem_nhds (by rw [hγ]; exact hps))
    filter_upwards [hg, h3] with s hs1 hs2
    exact ⟨hs2, (chartAt F p).map_source hs2,
      (chart_curve_smooth hs1.1 hs2).differentiableAt (by simp), hs1.2 p hs2⟩
  have e1 := hcond γ₁ hp.symm h1
  have e2 := hcond γ₂ hx.symm h2
  have key := (hq.lag p).unique (c₁ := fun s ↦ chartAt F p (γ₁ s))
    (c₂ := fun s ↦ chartAt F p (γ₂ s)) (t₀ := t) (e1.mono fun s hs ↦ hs.2)
    (e2.mono fun s hs ↦ hs.2) (by simp only [← hx, ← hp]) hd
  filter_upwards [key, e1, e2] with s hs hs1 hs2
  rw [← (chartAt F p).left_inv hs1.1, ← (chartAt F p).left_inv hs2.1]
  exact congrArg _ hs

lemma geo_unique [FiniteDimensional ℝ F] [T2Space M] (hq : QMet q) {γ₁ γ₂ : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : IsPreconnected J) (h1 : ∀ t ∈ J, GeoAt q γ₁ t)
    (h2 : ∀ t ∈ J, GeoAt q γ₂ t) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hv : velocity (E := F) γ₁ t₀ = velocity γ₂ t₀) : EqOn γ₁ γ₂ J := by
  have hn1 : ∀ t ∈ J, ∀ᶠ s in 𝓝 t, GeoAt q γ₁ s := fun t ht ↦
    (hJ.eventually_mem ht).mono fun s hs ↦ h1 s hs
  have hn2 : ∀ t ∈ J, ∀ᶠ s in 𝓝 t, GeoAt q γ₂ s := fun t ht ↦
    (hJ.eventually_mem ht).mono fun s hs ↦ h2 s hs
  have hsub : J ⊆ {t | γ₁ =ᶠ[𝓝 t] γ₂} := by
    refine hJc.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds ⟨t₀, ht₀, ?_⟩ ?_
    · have hx : γ₁ t₀ = γ₂ t₀ := congrArg Bundle.TotalSpace.proj hv
      refine geo_unique_nhds hq (hn1 t₀ ht₀) (hn2 t₀ ht₀) hx ?_
      have e1 := GeoAt.kap_velocity (h1 t₀ ht₀).1 (p := γ₁ t₀) (mem_chart_source F _)
      have e2 := GeoAt.kap_velocity (h2 t₀ ht₀).1 (p := γ₁ t₀)
        (by rw [← hx]; exact mem_chart_source F _)
      rw [hv, e2] at e1
      exact (congrArg Prod.snd e1).symm
    · rintro t ⟨htc, htJ⟩
      have hf : ∃ᶠ s in 𝓝 t, γ₁ =ᶠ[𝓝 s] γ₂ := mem_closure_iff_frequently.1 htc
      have hx : γ₁ t = γ₂ t :=
        tendsto_nhds_unique_of_frequently_eq (h1 t htJ).1.continuousAt (h2 t htJ).1.continuousAt
          (hf.mono fun s hs ↦ hs.self_of_nhds)
      refine geo_unique_nhds hq (hn1 t htJ) (hn2 t htJ) hx ?_
      have c1 := (contDiffAt_deriv (chart_curve_smooth (h1 t htJ).1 (p := γ₁ t)
        (mem_chart_source F _))).continuousAt
      have c2 := (contDiffAt_deriv (chart_curve_smooth (h2 t htJ).1 (p := γ₁ t)
        (by rw [← hx]; exact mem_chart_source F _))).continuousAt
      refine tendsto_nhds_unique_of_frequently_eq c1 c2 (hf.mono fun s hs ↦ ?_)
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hs] with r hr
      rw [hr]
  exact fun t ht ↦ (hsub ht).self_of_nhds

lemma GeoAt.shift {γ : ℝ → M} {a t : ℝ} (h : GeoAt q γ (t - a)) :
    GeoAt q (fun s ↦ γ (s - a)) t := by
  have hsh : ContDiff ℝ ∞ (fun s : ℝ ↦ s - a) := contDiff_id.sub contDiff_const
  refine ⟨h.1.comp t hsh.contMDiff.contMDiffAt, fun p hp ↦ ?_⟩
  have h2 := h.2 p hp
  unfold ELAt at h2 ⊢
  have hd : ∀ s, deriv (fun s ↦ chartAt F p (γ (s - a))) s =
      deriv (fun s ↦ chartAt F p (γ s)) (s - a) := fun s ↦
    deriv_comp_sub_const (f := fun s ↦ chartAt F p (γ s)) a s
  simp only [hd]
  exact h2.comp_sub_const t a

lemma velocity_congr {γ γ' : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    velocity (E := F) γ t = velocity γ' t :=
  tangentMap_congr_nhds (F := F) (v := (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) h

lemma velocity_shift {γ : ℝ → M} {a t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ (t - a)) :
    velocity (E := F) (fun s ↦ γ (s - a)) t = velocity γ (t - a) := by
  have hsh : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h1 := mfderiv_comp t h hsh.differentiableAt.mdifferentiableAt
  refine mk_eq rfl ?_
  refine (congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) h1).trans ?_
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ (t - a)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ s - a) t (1 : ℝ)) = _
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s - a) t (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    refine (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun s : ℝ ↦ s - a) (x := t)).trans ?_
    exact hsh.deriv
  rw [h2]

end GeoExist

end OMA404715

end PartH3G

/-! Part H3H -/

section PartH3H

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity)

section Global

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {q : TangentBundle 𝓘(ℝ, F) M → ℝ}

lemma extend_right [FiniteDimensional ℝ F] [T2Space M] (hq : QMet q) {γ γ₁ : ℝ → M}
    {a b ε t₁ : ℝ} (hγ : ∀ t ∈ Ioo a b, GeoAt q γ t) (ht₁ : t₁ ∈ Ioo a b)
    (h1 : ∀ t ∈ Ioo (-ε) ε, GeoAt q γ₁ t) (hv : velocity (E := F) γ₁ 0 = velocity γ t₁)
    (hb : b < t₁ + ε) :
    ∃ γ' : ℝ → M, (∀ t ∈ Ioo a b, γ' t = γ t) ∧ ∀ t ∈ Ioo a (t₁ + ε), GeoAt q γ' t := by
  have hε : 0 < ε := by linarith [ht₁.2]
  have h1s : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), GeoAt q (fun s ↦ γ₁ (s - t₁)) t := fun t ht ↦
    GeoAt.shift (h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hv' : velocity (E := F) (fun s ↦ γ₁ (s - t₁)) t₁ = velocity γ t₁ := by
    have h0 : GeoAt q γ₁ (t₁ - t₁) := h1 _ ⟨by linarith, by linarith⟩
    rw [velocity_shift (h0.1.mdifferentiableAt (by simp)), sub_self, hv]
  have hE : EqOn (fun s ↦ γ₁ (s - t₁)) γ (Ioo (max (t₁ - ε) a) b) := by
    refine geo_unique hq isOpen_Ioo isPreconnected_Ioo (fun t ht ↦ h1s t ?_) (fun t ht ↦ hγ t ?_)
      (t₀ := t₁) ⟨max_lt (by linarith) ht₁.1, ht₁.2⟩ hv'
    · exact ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans hb⟩
    · exact ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
  refine ⟨fun s ↦ if s < b then γ s else γ₁ (s - t₁), fun t ht ↦ if_pos ht.2, fun t ht ↦ ?_⟩
  by_cases htb : t < b
  · refine (hγ t ⟨ht.1, htb⟩).congr ?_
    filter_upwards [Iio_mem_nhds htb] with s hs
    exact (if_pos hs).symm
  · have htb' : b ≤ t := not_lt.1 htb
    refine (h1s t ⟨by linarith [ht₁.2], ht.2⟩).congr ?_
    have hm : max (t₁ - ε) a < t := (max_lt (by linarith) ht₁.1).trans (ht₁.2.trans_le htb')
    filter_upwards [Ioi_mem_nhds hm] with s hs
    by_cases hsb : s < b
    · rw [if_pos hsb]
      exact hE ⟨hs, hsb⟩
    · rw [if_neg hsb]

lemma extend_left [FiniteDimensional ℝ F] [T2Space M] (hq : QMet q) {γ γ₁ : ℝ → M}
    {a b ε t₁ : ℝ} (hγ : ∀ t ∈ Ioo a b, GeoAt q γ t) (ht₁ : t₁ ∈ Ioo a b)
    (h1 : ∀ t ∈ Ioo (-ε) ε, GeoAt q γ₁ t) (hv : velocity (E := F) γ₁ 0 = velocity γ t₁)
    (hb : t₁ - ε < a) :
    ∃ γ' : ℝ → M, (∀ t ∈ Ioo a b, γ' t = γ t) ∧ ∀ t ∈ Ioo (t₁ - ε) b, GeoAt q γ' t := by
  have hε : 0 < ε := by linarith [ht₁.1]
  have h1s : ∀ t ∈ Ioo (t₁ - ε) (t₁ + ε), GeoAt q (fun s ↦ γ₁ (s - t₁)) t := fun t ht ↦
    GeoAt.shift (h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hv' : velocity (E := F) (fun s ↦ γ₁ (s - t₁)) t₁ = velocity γ t₁ := by
    have h0 : GeoAt q γ₁ (t₁ - t₁) := h1 _ ⟨by linarith, by linarith⟩
    rw [velocity_shift (h0.1.mdifferentiableAt (by simp)), sub_self, hv]
  have hE : EqOn (fun s ↦ γ₁ (s - t₁)) γ (Ioo a (min (t₁ + ε) b)) := by
    refine geo_unique hq isOpen_Ioo isPreconnected_Ioo (fun t ht ↦ h1s t ?_) (fun t ht ↦ hγ t ?_)
      (t₀ := t₁) ⟨ht₁.1, lt_min (by linarith) ht₁.2⟩ hv'
    · exact ⟨hb.trans ht.1, ht.2.trans_le (min_le_left _ _)⟩
    · exact ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  refine ⟨fun s ↦ if a < s then γ s else γ₁ (s - t₁), fun t ht ↦ if_pos ht.1, fun t ht ↦ ?_⟩
  by_cases hta : a < t
  · refine (hγ t ⟨hta, ht.2⟩).congr ?_
    filter_upwards [Ioi_mem_nhds hta] with s hs
    exact (if_pos hs).symm
  · have hta' : t ≤ a := not_lt.1 hta
    refine (h1s t ⟨ht.1, by linarith [ht₁.1]⟩).congr ?_
    have hm : t < min (t₁ + ε) b := (hta'.trans_lt ht₁.1).trans (lt_min (by linarith) ht₁.2)
    filter_upwards [Iio_mem_nhds hm] with s hs
    by_cases hsa : a < s
    · rw [if_pos hsa]
      exact hE ⟨hsa, hs⟩
    · rw [if_neg hsa]

/-- Uniform existence time on a compact set of initial velocities. -/
lemma uniform_time [FiniteDimensional ℝ F] (hq : QMet q) {K : Set (TangentBundle 𝓘(ℝ, F) M)}
    (hK : IsCompact K) : ∃ ε > (0 : ℝ), ∀ v ∈ K, ∃ γ : ℝ → M, velocity γ 0 = v ∧
      ∀ t ∈ Ioo (-ε) ε, GeoAt q γ t := by
  refine hK.induction_on (p := fun s ↦ ∃ ε > (0 : ℝ), ∀ v ∈ s, ∃ γ : ℝ → M, velocity γ 0 = v ∧
      ∀ t ∈ Ioo (-ε) ε, GeoAt q γ t) ⟨1, one_pos, fun v hv ↦ absurd hv (notMem_empty v)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun v hv ↦ h v (hst hv)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', fun v hv ↦ ?_⟩
    rcases hv with hv | hv
    · obtain ⟨γ, h0, hγ⟩ := h v hv
      exact ⟨γ, h0, fun t ht ↦ hγ t ⟨by linarith [ht.1, min_le_left ε ε'],
        ht.2.trans_le (min_le_left _ _)⟩⟩
    · obtain ⟨γ, h0, hγ⟩ := h' v hv
      exact ⟨γ, h0, fun t ht ↦ hγ t ⟨by linarith [ht.1, min_le_right ε ε'],
        ht.2.trans_le (min_le_right _ _)⟩⟩
  · intro v _
    obtain ⟨ε, hε, h⟩ := exists_local_geo hq v
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, fun w hw ↦ hw⟩

theorem exists_global_geo [FiniteDimensional ℝ F] [T2Space M] (hq : QMet q)
    (v₀ : TangentBundle 𝓘(ℝ, F) M)
    (hb : ∀ T > (0 : ℝ), ∃ K : Set (TangentBundle 𝓘(ℝ, F) M), IsCompact K ∧
      ∀ (γ : ℝ → M) (S : ℝ), 0 < S → S ≤ T → velocity γ 0 = v₀ →
        (∀ t ∈ Ioo (-S) S, GeoAt q γ t) → ∀ t ∈ Ioo (-S) S, velocity γ t ∈ K) :
    ∃ γ : ℝ → M, velocity γ 0 = v₀ ∧ ∀ t, GeoAt q γ t := by
  let P : ℝ → Prop := fun S ↦ ∃ γ : ℝ → M, velocity γ 0 = v₀ ∧ ∀ t ∈ Ioo (-S) S, GeoAt q γ t
  have hmono : ∀ S S', S' ≤ S → P S → P S' := by
    rintro S S' h ⟨γ, h0, hγ⟩
    exact ⟨γ, h0, fun t ht ↦ hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hstep : ∀ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ S, 0 < S → S ≤ T → P S → P (S + δ) := by
    intro T hT
    obtain ⟨K, hK, hKb⟩ := hb T hT
    obtain ⟨ε, hε, hu⟩ := uniform_time hq hK
    refine ⟨ε / 2, by linarith, ?_⟩
    rintro S hS hST ⟨γ, h0, hγ⟩
    set t₁ := max (S - ε / 4) (S / 2) with ht₁
    have ht1 : t₁ < S := max_lt (by linarith) (by linarith)
    have ht2 : 0 < t₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht3 : S - ε / 4 ≤ t₁ := le_max_left _ _
    have hm1 : t₁ ∈ Ioo (-S) S := ⟨by linarith, ht1⟩
    have hm2 : -t₁ ∈ Ioo (-S) S := ⟨by linarith, by linarith⟩
    obtain ⟨γ₁, h10, h1⟩ := hu _ (hKb γ S hS hST h0 hγ t₁ hm1)
    obtain ⟨γ₂, h20, h2⟩ := hu _ (hKb γ S hS hST h0 hγ (-t₁) hm2)
    obtain ⟨γ', he, hg⟩ := extend_right hq hγ hm1 h1 h10 (by linarith)
    have hm2' : -t₁ ∈ Ioo (-S) (t₁ + ε) := ⟨by linarith, by linarith⟩
    have hv2 : velocity (E := F) γ₂ 0 = velocity γ' (-t₁) := by
      rw [h20]
      refine velocity_congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hm2] with s hs
      exact (he s hs).symm
    obtain ⟨γ'', he', hg'⟩ := extend_left hq hg hm2' h2 hv2 (by linarith)
    refine ⟨γ'', ?_, fun t ht ↦ hg' t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [← h0]
    refine velocity_congr ?_
    have h00 : (0 : ℝ) ∈ Ioo (-S) S := ⟨by linarith, hS⟩
    filter_upwards [isOpen_Ioo.mem_nhds h00] with s hs
    rw [he' s ⟨hs.1, by linarith [hs.2]⟩, he s hs]
  have hP0 : ∃ S > (0 : ℝ), P S := by
    obtain ⟨ε, hε, h⟩ := exists_local_geo hq v₀
    exact ⟨ε, hε, h.self_of_nhds⟩
  have hall : ∀ T > (0 : ℝ), P T := by
    intro T hT
    obtain ⟨S, hS, hPS⟩ := hP0
    obtain ⟨δ, hδ, hδP⟩ := hstep T hT
    have hind : ∀ n : ℕ, P (min T (S + n * δ)) := by
      intro n
      induction n with
      | zero => exact hmono _ _ (by simp) hPS
      | succ n ih =>
        have hpos : 0 < min T (S + n * δ) := lt_min hT (by positivity)
        refine hmono _ _ ?_ (hδP _ hpos (min_le_left _ _) ih)
        push_cast
        rcases le_total T (S + n * δ) with h | h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_ge ((T - S) / δ)
    have h := hind n
    rwa [min_eq_left] at h
    rw [div_le_iff₀ hδ] at hn
    linarith
  choose γ h0 hγ using fun n : ℕ ↦ hall (n + 1) (by positivity)
  have hagree : ∀ m n : ℕ, ∀ t : ℝ, |t| < (m : ℝ) + 1 → |t| < (n : ℝ) + 1 → γ m t = γ n t := by
    have key : ∀ m n : ℕ, m ≤ n → ∀ t : ℝ, |t| < (m : ℝ) + 1 → γ m t = γ n t := by
      intro m n hmn t ht
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      refine geo_unique hq isOpen_Ioo isPreconnected_Ioo (hγ m) (fun s hs ↦ hγ n s ?_)
        (t₀ := 0) ⟨by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], by positivity⟩
        ((h0 m).trans (h0 n).symm) (abs_lt.1 ht)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    intro m n t hm hn
    rcases le_total m n with h | h
    · exact key m n h t hm
    · exact (key n m h t hn).symm
  have hloc : ∀ t : ℝ, (fun s ↦ γ ⌈|s|⌉₊ s) =ᶠ[𝓝 t] γ (⌈|t|⌉₊ + 1) := by
    intro t
    have h1 : ∀ᶠ s : ℝ in 𝓝 t, |s| < (⌈|t|⌉₊ : ℝ) + 1 :=
      continuous_abs.continuousAt.eventually_lt_const (by linarith [Nat.le_ceil |t|])
    filter_upwards [h1] with s hs
    refine hagree _ _ s ?_ ?_
    · linarith [Nat.le_ceil |s|]
    · push_cast; linarith
  refine ⟨fun s ↦ γ ⌈|s|⌉₊ s, ?_, fun t ↦ ?_⟩
  · rw [velocity_congr (hloc 0)]
    exact h0 _
  · refine GeoAt.congr (hloc t).symm (hγ _ t (abs_lt.1 ?_))
    push_cast
    linarith [Nat.le_ceil |t|]

end Global

end OMA404715

end PartH3H

/-! Part H3I -/

section PartH3I

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity IsGeodesic LorentzMetric)

section Variational

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
lemma velocity_slice {V : ℝ × ℝ → M} (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) ∞ V) (z : ℝ × ℝ) :
    velocity (E := F) (fun u ↦ V (z.1, u)) z.2 =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) V ⟨z, ((0 : ℝ), (1 : ℝ))⟩ := by
  have hsl : HasDerivAt (fun u : ℝ ↦ (z.1, u)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have h1 := mfderiv_comp z.2 (hV.mdifferentiableAt (x := (z.1, z.2)) (by simp))
    hsl.differentiableAt.mdifferentiableAt
  refine mk_eq rfl ?_
  refine (congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) h1).trans ?_
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) V (z.1, z.2))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ ↦ (z.1, u)) z.2 (1 : ℝ)) = _
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ ↦ (z.1, u)) z.2 (1 : ℝ) =
      ((0 : ℝ), (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    refine (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun u : ℝ ↦ (z.1, u)) (x := z.2)).trans ?_
    exact hsl.deriv
  rw [h2]

lemma contDiff_energy {q : TangentBundle 𝓘(ℝ, F) M → ℝ}
    (hq : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, ℝ) ∞ q) {V : ℝ × ℝ → M}
    (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) ∞ V) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ q (velocity (E := F) (fun u ↦ V (z.1, u)) z.2)) := by
  have h1 : ContMDiff (M' := ModelProd (ℝ × ℝ) (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z : ℝ × ℝ ↦ (z, ((0 : ℝ), (1 : ℝ)))) := by
    have h0 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
        (fun z : ℝ × ℝ ↦ (z, ((0 : ℝ), (1 : ℝ)))) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    rw [modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ)] at h0
    exact h0
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ))
    (n := ∞)).comp h1
  have h3 := (hq.comp (hV.contMDiff_tangentMap (m := ∞) (by simp))).comp h2
  have h4 : (fun z : ℝ × ℝ ↦ q (velocity (E := F) (fun u ↦ V (z.1, u)) z.2)) =
      (q ∘ tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) V) ∘
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm ∘
          fun z : ℝ × ℝ ↦ (z, ((0 : ℝ), (1 : ℝ))) := by
    funext z
    rw [velocity_slice hV z]
    rfl
  rw [h4]
  exact h3.contDiff

/-- The vector part of a tangent vector, as an element of the model space. -/
def vec (w : TangentBundle 𝓘(ℝ, F) M) : F := w.2

/-- The boundary term of the first variation, without charts. -/
noncomputable def bdry (q : TangentBundle 𝓘(ℝ, F) M → ℝ) (V : ℝ × ℝ → M) (u : ℝ) : ℝ :=
  (1 / 2) * (q ⟨V (0, u), vec (velocity (E := F) (fun r ↦ V (0, r)) u) +
      vec (velocity (E := F) (fun s ↦ V (s, u)) 0)⟩ -
    q ⟨V (0, u), vec (velocity (E := F) (fun r ↦ V (0, r)) u) -
      vec (velocity (E := F) (fun s ↦ V (s, u)) 0)⟩)

lemma hasDerivAt_bdry {q : TangentBundle 𝓘(ℝ, F) M → ℝ} (hq : QMet q) {V : ℝ × ℝ → M}
    (hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) ∞ V) {t : ℝ}
    (hγ : GeoAt q (fun u ↦ V (0, u)) t) :
    ∃ D, HasDerivAt (fun s ↦ q (velocity (E := F) (fun u ↦ V (s, u)) t)) D 0 ∧
      HasDerivAt (bdry q V) D t := by
  set p := V (0, t) with hp
  have hps : V (0, t) ∈ (chartAt F p).source := mem_chart_source F p
  have hVp : ContDiffAt ℝ ∞ (fun z ↦ chartAt F p (V z)) (0, t) :=
    ((contMDiffAt_chart_of_mem hps).comp (0, t) (hV (0, t))).contDiffAt
  obtain ⟨D, h1, h2⟩ := (hq.lag p).first_variation (V := fun z ↦ chartAt F p (V z)) (t := t)
    hVp ((chartAt F p).map_source hps) (hγ.2 p hps)
  have hev : ∀ᶠ z in 𝓝 ((0 : ℝ), t), V z ∈ (chartAt F p).source :=
    (hV (0, t)).continuousAt.eventually ((chartAt F p).open_source.mem_nhds hps)
  have hcs : ContinuousAt (fun s : ℝ ↦ (s, t)) 0 := by fun_prop
  have hct : ContinuousAt (fun u : ℝ ↦ ((0 : ℝ), u)) t := by fun_prop
  have hsm1 : ∀ s u, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun r ↦ V (s, r)) u := fun s u ↦
    (hV (s, u)).comp u (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hsm2 : ∀ s u, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun r ↦ V (r, u)) s := fun s u ↦
    (hV (s, u)).comp s (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  refine ⟨D, h1.congr_of_eventuallyEq ?_, h2.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hcs.eventually hev] with s hs
    rw [velocity_eq_psi p ((hsm1 s t).mdifferentiableAt (by simp)) hs]
    rfl
  · filter_upwards [hct.eventually hev] with u hu
    have hA := velocity_eq_psi p ((hsm1 0 u).mdifferentiableAt (by simp)) hu
    have hB := velocity_eq_psi p (γ := fun s ↦ V (s, u)) (t := 0)
      ((hsm2 0 u).mdifferentiableAt (by simp)) hu
    have hx : (chartAt F p).symm (chartAt F p (V (0, u))) = V (0, u) :=
      (chartAt F p).left_inv hu
    let l : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm (chartAt F p (V (0, u)))
    have hA2 : vec (velocity (E := F) (fun r ↦ V (0, r)) u) =
        l (deriv (fun r ↦ chartAt F p (V (0, r))) u) :=
      congrArg (vec (F := F) (M := M)) hA
    have hB2 : vec (velocity (E := F) (fun s ↦ V (s, u)) 0) =
        l (deriv (fun s ↦ chartAt F p (V (s, u))) 0) :=
      congrArg (vec (F := F) (M := M)) hB
    rw [(hq.lag p).dV_polar ((chartAt F p).map_source hu)]
    unfold bdry locL
    rw [hA2, hB2, ← map_add, ← map_sub]
    congr 2
    · exact congrArg q (mk_eq hx rfl).symm
    · exact congrArg q (mk_eq hx rfl).symm

theorem isGeodesic_of_geoAt {g : LorentzMetric F M} (hq : QMet g.quadratic) {γ : ℝ → M}
    (hγ : ∀ t, GeoAt g.quadratic γ t) : IsGeodesic g γ := by
  refine ⟨fun t ↦ (hγ t).1, ?_⟩
  intro a b hab V hV hV0 hVe
  set e : ℝ × ℝ → ℝ := fun z ↦ g.quadratic (velocity (E := F) (fun u ↦ V (z.1, u)) z.2) with he
  have heC : ContDiff ℝ ∞ e := contDiff_energy hq.smooth hV
  have hfc : Continuous (fderiv ℝ e) := heC.continuous_fderiv (by simp)
  let De : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ e z ((1 : ℝ), (0 : ℝ))
  have hDc : Continuous De := hfc.clm_apply continuous_const
  have hDe : ∀ s t, HasDerivAt (fun r ↦ e (r, t)) (De (s, t)) s := by
    intro s t
    have h1 : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    exact ((heC.differentiable (by simp)).differentiableAt (x := (s, t))).hasFDerivAt.comp_hasDerivAt s h1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := a) (b := b))
    |>.exists_bound_of_continuousOn hDc.continuousOn
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := a) (b := b) (F := fun s t ↦ e (s, t))
    (F' := fun s t ↦ De (s, t)) (x₀ := (0 : ℝ)) (s := Icc (-1) 1) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun s ↦
      (heC.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ (s, t))).aestronglyMeasurable)
    ((heC.continuous.comp (by fun_prop : Continuous fun t : ℝ ↦ ((0 : ℝ), t))).intervalIntegrable _ _)
    (hDc.comp (by fun_prop : Continuous fun t : ℝ ↦ ((0 : ℝ), t))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht s hs ↦ hC (s, t)
      ⟨hs, by rw [uIoc_of_le hab.le] at ht; exact ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ s _ ↦ hDe s t)).2
  have hVγ : (fun u ↦ V (0, u)) = γ := funext hV0
  have hb : ∀ t, HasDerivAt (bdry g.quadratic V) (De (0, t)) t := by
    intro t
    obtain ⟨D, h1, h2⟩ := hasDerivAt_bdry hq hV (t := t) (by rw [hVγ]; exact hγ t)
    rwa [h1.unique (hDe 0 t)] at h2
  have hint : ∫ t in a..b, De (0, t) = bdry g.quadratic V b - bdry g.quadratic V a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hb t)
      ((hDc.comp (by fun_prop : Continuous fun t : ℝ ↦ ((0 : ℝ), t))).intervalIntegrable _ _)
  have hend : ∀ t x, (∀ s, V (s, t) = x) → bdry g.quadratic V t = 0 := by
    intro t x hx
    have h1 : (fun s ↦ V (s, t)) = fun _ ↦ x := funext hx
    have h2 : vec (velocity (E := F) (fun s ↦ V (s, t)) 0) = 0 := by
      rw [h1]
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun _ : ℝ ↦ x) (0 : ℝ) = 0 := mfderiv_const
      exact congrArg (fun L : ℝ →L[ℝ] F ↦ L 1) h3
    unfold bdry
    rw [h2, add_zero, sub_zero, sub_self, mul_zero]
  rw [hint, hend a _ (fun s ↦ (hVe s).1), hend b _ (fun s ↦ (hVe s).2), sub_zero] at key
  exact key

end Variational

end OMA404715

end PartH3I

/-! Part H3S -/

section PartH3S

open scoped Topology
open Set

namespace OMA404715

/-- Growth estimate: the momentum is controlled by the oscillation of the potential. -/
lemma growth {Λ Z t₁ : ℝ} (hΛ : 0 ≤ Λ) (h0 : 0 ≤ t₁) (hZ0 : 0 ≤ Z) {β β' φ α : ℝ → ℝ}
    (hβ : ∀ t ∈ Icc 0 t₁, HasDerivAt β (β' t) t) (hφ : ∀ t ∈ Icc 0 t₁, HasDerivAt φ (α t) t)
    (hsign : ∀ t ∈ Icc 0 t₁, 0 ≤ α t * β t) (hφb : ∀ t ∈ Icc 0 t₁, |φ t| ≤ Λ)
    (hZ : |β 0| ≤ Z)
    (hb : ∀ t ∈ Icc 0 t₁, Z ≤ |β t| → |β' t| ≤ 2 * Λ ^ 2 * (α t * β t)) :
    |β t₁| ≤ Z * Real.exp (4 * Λ ^ 3) := by
  have hexp : 1 ≤ Real.exp (4 * Λ ^ 3) := Real.one_le_exp (by positivity)
  by_cases hc : |β t₁| ≤ Z
  · exact hc.trans (le_mul_of_one_le_right hZ0 hexp)
  rw [not_le] at hc
  have hβc : ContinuousOn β (Icc 0 t₁) := fun t ht ↦ (hβ t ht).continuousAt.continuousWithinAt
  have hcomp : IsCompact (Icc 0 t₁ ∩ (fun t ↦ |β t|) ⁻¹' Iic Z) :=
    isCompact_Icc.of_isClosed_subset
      (hβc.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s, ⟨hsI, hsZ⟩, hmax⟩ := hcomp.exists_isGreatest ⟨0, ⟨le_rfl, h0⟩, hZ⟩
  have hsZ' : |β s| ≤ Z := hsZ
  have hst : s ≤ t₁ := hsI.2
  have hsub : Icc s t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left hsI.1
  have hbig : ∀ t ∈ Ioo s t₁, Z ≤ |β t| := by
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    exact absurd (hmax ⟨⟨hsI.1.trans ht.1.le, ht.2.le⟩, hlt.le⟩) (not_le.2 ht.1)
  obtain ⟨σ, hσ, hσβ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * β t₁ = |β t₁| := by
    rcases le_total 0 (β t₁) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hσ1 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : ∀ x : ℝ, σ * x ≤ |x| := by
    intro x
    rcases hσ with h | h
    · rw [h, one_mul]; exact le_abs_self x
    · rw [h, neg_one_mul]; exact neg_le_abs x
  set G : ℝ → ℝ := fun t ↦ σ * β t * Real.exp (-(2 * Λ ^ 2 * (σ * φ t))) with hG
  have hGd : ∀ t ∈ Icc 0 t₁, HasDerivAt G
      ((σ * β' t - 2 * Λ ^ 2 * (α t * β t)) * Real.exp (-(2 * Λ ^ 2 * (σ * φ t)))) t := by
    intro t ht
    have h1 := (hβ t ht).const_mul σ
    have h2 := ((((hφ t ht).const_mul σ).const_mul (2 * Λ ^ 2)).neg).exp
    refine (h1.mul h2).congr_deriv ?_
    linear_combination (-(2 * Λ ^ 2 * α t * β t) * Real.exp (-(2 * Λ ^ 2 * (σ * φ t)))) * hσ1
  have hanti : AntitoneOn G (Icc s t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t₁)
      (fun t ht ↦ (hGd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hGd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hGd t (hsub ⟨ht.1.le, ht.2.le⟩)).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have h1 := hb t (hsub ⟨ht.1.le, ht.2.le⟩) (hbig t ht)
    have h2 := hσa (β' t)
    linarith
  have hfin := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [hG] at hfin
  rw [hσβ] at hfin
  have h3 : σ * β s ≤ Z := (hσa _).trans hsZ'
  have h4 : |β t₁| ≤ Z * Real.exp (2 * Λ ^ 2 * (σ * φ t₁) - 2 * Λ ^ 2 * (σ * φ s)) := by
    have e1 := Real.exp_pos (-(2 * Λ ^ 2 * (σ * φ t₁)))
    have e2 := Real.exp_pos (-(2 * Λ ^ 2 * (σ * φ s)))
    have e3 : Real.exp (2 * Λ ^ 2 * (σ * φ t₁) - 2 * Λ ^ 2 * (σ * φ s)) *
        Real.exp (-(2 * Λ ^ 2 * (σ * φ t₁))) = Real.exp (-(2 * Λ ^ 2 * (σ * φ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    refine le_of_mul_le_mul_right ?_ e1
    rw [mul_assoc Z, e3]
    exact hfin.trans (mul_le_mul_of_nonneg_right h3 e2.le)
  refine h4.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hZ0)
  have h5 : σ * φ t₁ ≤ Λ := (hσa _).trans (hφb t₁ ⟨h0, le_rfl⟩)
  have h6 : -(σ * φ s) ≤ Λ := by
    have h7 := hσa (-(φ s))
    rw [abs_neg] at h7
    have := hφb s hsI
    linarith
  nlinarith [mul_nonneg (sq_nonneg Λ) (sub_nonneg.2 h5), mul_nonneg (sq_nonneg Λ) (sub_nonneg.2 h6)]

/-- Data of the scalar comparison problem. -/
structure ScalarData (Λ : ℕ → ℝ) (ub : ℝ → ℝ) (a S : ℝ) (r r' β β' φ : ℝ → ℝ) : Prop where
  one_le : ∀ n, 1 ≤ Λ n
  mono : Monotone Λ
  pos : ∀ s, 0 < ub s
  le_one : ∀ s, ub s ≤ 1
  anti : Antitone ub
  small : ∀ s, Λ ⌈s⌉₊ * Real.exp (4 * Λ ⌈s⌉₊ ^ 3) * √(ub s) ≤ 1
  ha : 0 ≤ a
  hr : ∀ t ∈ Ico 0 S, HasDerivAt r (r' t) t
  hβ : ∀ t ∈ Ico 0 S, HasDerivAt β (β' t) t
  hφ : ∀ t ∈ Ico 0 S, HasDerivAt φ (ub (r t) ^ 2 * β t) t
  bφ : ∀ t ∈ Ico 0 S, |φ t| ≤ Λ ⌈r t⌉₊
  br : ∀ t ∈ Ico 0 S, (r' t) ^ 2 ≤
    Λ ⌈r t⌉₊ * (a ^ 2 * ub (r t) ^ 2 + Λ ⌈r t⌉₊ * β t ^ 2 * ub (r t) ^ 4)
  bβ : ∀ t ∈ Ico 0 S, |β' t| ≤ a ^ 2 / ub (r t) + Λ ⌈r t⌉₊ * a ^ 2 / 2 +
    Λ ⌈r t⌉₊ ^ 2 * β t ^ 2 * ub (r t) ^ 2 / 2

variable {Λ : ℕ → ℝ} {ub : ℝ → ℝ} {a S : ℝ} {r r' β β' φ : ℝ → ℝ}

/-- Bound for the momentum while the curve stays in a sublevel set. -/
lemma ScalarData.beta_le (D : ScalarData Λ ub a S r r' β β' φ) {t₁ m : ℝ} (ht₁ : t₁ ∈ Ico 0 S)
    (hm : ∀ t ∈ Icc 0 t₁, r t ≤ m) :
    |β t₁| ≤ (|β 0| + √2 * a / √(ub m) ^ 3) * Real.exp (4 * Λ ⌈m⌉₊ ^ 3) := by
  set L := Λ ⌈m⌉₊ with hL
  have hL1 : 1 ≤ L := D.one_le _
  set η := √(ub m) with hη
  have hηpos : 0 < η := Real.sqrt_pos.2 (D.pos m)
  have hηsq : η ^ 2 = ub m := Real.sq_sqrt (D.pos m).le
  have hη1 : η ≤ 1 := Real.sqrt_le_one.2 (D.le_one m)
  have hsub : ∀ t ∈ Icc 0 t₁, t ∈ Ico 0 S := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hLt : ∀ t ∈ Icc 0 t₁, Λ ⌈r t⌉₊ ≤ L := fun t ht ↦ D.mono (Nat.ceil_mono (hm t ht))
  have hq0 : 0 ≤ √2 * a / η ^ 3 := by have := D.ha; positivity
  refine growth (β' := β') (φ := φ) (α := fun t ↦ ub (r t) ^ 2 * β t) (by linarith) ht₁.1
    (add_nonneg (abs_nonneg _) hq0) (fun t ht ↦ D.hβ t (hsub t ht))
    (fun t ht ↦ D.hφ t (hsub t ht)) ?_ (fun t ht ↦ (D.bφ t (hsub t ht)).trans (hLt t ht))
    (le_add_of_nonneg_right hq0) ?_
  · intro t _
    have : ub (r t) ^ 2 * β t * β t = (ub (r t) * β t) ^ 2 := by ring
    rw [this]
    positivity
  · intro t ht hZ
    have hb := D.bβ t (hsub t ht)
    have hU : ub m ≤ ub (r t) := D.anti (hm t ht)
    have hUpos : 0 < ub (r t) := D.pos _
    have hU1 := D.le_one (r t)
    set U := ub (r t) with hUdef
    set l := Λ ⌈r t⌉₊ with hl
    have hl1 : 1 ≤ l := D.one_le _
    have hlL : l ≤ L := hLt t ht
    have h1 : √2 * a / η ^ 3 ≤ |β t| := by linarith [abs_nonneg (β 0)]
    have h2 : 2 * a ^ 2 ≤ β t ^ 2 * η ^ 6 := by
      rw [div_le_iff₀ (by positivity)] at h1
      have h3 := mul_self_le_mul_self (by have := D.ha; positivity) h1
      have h4 : √2 * a * (√2 * a) = 2 * a ^ 2 := by
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        linear_combination a ^ 2 * this
      have h5 : |β t| * η ^ 3 * (|β t| * η ^ 3) = β t ^ 2 * η ^ 6 := by
        rw [← sq_abs (β t)]; ring
      rwa [h4, h5] at h3
    have h6 : η ^ 6 = ub m ^ 3 := by rw [← hηsq]; ring
    rw [h6] at h2
    have hum := D.pos m
    -- the term with the inverse
    have h7 : a ^ 2 / U ≤ β t ^ 2 * U ^ 2 / 2 := by
      rw [div_le_iff₀ hUpos]
      have : ub m ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hum.le hU 3
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (β t))]
    have h8 : a ^ 2 ≤ β t ^ 2 * U ^ 2 / 2 := by
      refine le_trans ?_ h7
      rw [le_div_iff₀ hUpos]
      nlinarith [sq_nonneg a]
    have h9 : 0 ≤ β t ^ 2 * U ^ 2 := by positivity
    have h10 : l ≤ L ^ 2 := by nlinarith
    have h11 : l ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hlL 2
    have h12 : 1 ≤ L ^ 2 := by nlinarith
    have e1 : l * a ^ 2 / 2 ≤ L ^ 2 * (β t ^ 2 * U ^ 2) / 4 := by
      have := mul_le_mul h10 h8 (sq_nonneg a) (by positivity)
      linarith
    have e2 : l ^ 2 * β t ^ 2 * U ^ 2 / 2 ≤ L ^ 2 * (β t ^ 2 * U ^ 2) / 2 := by
      have := mul_le_mul_of_nonneg_right h11 h9
      linarith
    have e3 : β t ^ 2 * U ^ 2 / 2 ≤ L ^ 2 * (β t ^ 2 * U ^ 2) / 2 := by
      have := mul_le_mul_of_nonneg_right h12 h9
      linarith
    have e4 : 2 * L ^ 2 * (U ^ 2 * β t * β t) = 2 * (L ^ 2 * (β t ^ 2 * U ^ 2)) := by ring
    rw [e4]
    have h13 : 0 ≤ L ^ 2 * (β t ^ 2 * U ^ 2) := by positivity
    linarith

/-- The curve moves away at bounded speed. -/
lemma ScalarData.r_lt (D : ScalarData Λ ub a S r r' β β' φ) :
    ∀ t ∈ Ico 0 S, r t < r 0 + 1 + (|β 0| + 3 * a + 1) * t := by
  set A := |β 0| + 3 * a + 1 with hA
  have hA0 : 0 < A := by have := D.ha; have := abs_nonneg (β 0); positivity
  by_contra hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨t₂, ht₂, hlt⟩ := hcon
  have hrc : ContinuousOn r (Icc 0 t₂) := fun t ht ↦
    (D.hr t ⟨ht.1, ht.2.trans_lt ht₂.2⟩).continuousAt.continuousWithinAt
  have hcomp : IsCompact (Icc 0 t₂ ∩ (fun t ↦ r t - A * t) ⁻¹' Ici (r 0 + 1)) :=
    isCompact_Icc.of_isClosed_subset ((hrc.sub (by fun_prop)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₁, ⟨ht₁I, ht₁r⟩, hmin⟩ := hcomp.exists_isLeast
    ⟨t₂, ⟨ht₂.1, le_rfl⟩, by simp only [mem_preimage, mem_Ici]; linarith⟩
  have ht₁r' : r 0 + 1 ≤ r t₁ - A * t₁ := ht₁r
  have hbefore : ∀ t ∈ Ico 0 t₁, r t - A * t < r 0 + 1 := by
    intro t ht
    by_contra hge
    rw [not_lt] at hge
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans ht₁I.2⟩, hge⟩) (not_le.2 ht.2)
  have ht₁pos : 0 < t₁ := by
    rcases ht₁I.1.eq_or_lt with h | h
    · rw [← h] at ht₁r'; linarith
    · exact h
  have ht₁S : t₁ ∈ Ico 0 S := ⟨ht₁I.1, ht₁I.2.trans_lt ht₂.2⟩
  set m := r t₁ with hm
  have hle : ∀ t ∈ Icc 0 t₁, r t ≤ m := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h]
    · have h1 := hbefore t ⟨ht.1, h⟩
      have h2 : A * t ≤ A * t₁ := mul_le_mul_of_nonneg_left ht.2 hA0.le
      linarith
  have hβb := D.beta_le ht₁S hle
  -- the derivative at the first crossing is at least `A`
  have hder : A ≤ r' t₁ := by
    have hd : HasDerivAt (fun t ↦ r t - A * t) (r' t₁ - A) t₁ := by
      have := (D.hr t₁ ht₁S).sub ((hasDerivAt_id t₁).const_mul A)
      exact this.congr_deriv (by ring)
    have hnn : 0 ≤ r' t₁ - A := by
      refine ge_of_tendsto (hd.tendsto_slope.mono_left
        (nhdsWithin_mono t₁ (fun x (hx : x ∈ Iio t₁) ↦ ne_of_lt hx))) ?_
      have h1 : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo 0 t₁ := Ioo_mem_nhdsLT ht₁pos
      filter_upwards [h1] with t ht
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (by linarith [ht.2])
      have := hbefore t ⟨ht.1.le, ht.2⟩
      linarith
    linarith
  have hbr := D.br t₁ ht₁S
  rw [← hm] at hbr
  set L := Λ ⌈m⌉₊ with hL
  have hL1 : 1 ≤ L := D.one_le _
  have hsm := D.small m
  rw [← hL] at hsm
  set η := √(ub m) with hη
  have hηpos : 0 < η := Real.sqrt_pos.2 (D.pos m)
  have hηsq : ub m = η ^ 2 := (Real.sq_sqrt (D.pos m).le).symm
  have hη1 : η ≤ 1 := Real.sqrt_le_one.2 (D.le_one m)
  set X := Real.exp (4 * L ^ 3) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have ha := D.ha
  have hs2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- bound for the momentum times the square of the conformal factor
  have hB : L * (|β t₁| * η ^ 4) ≤ |β 0| + 2 * a := by
    have h1 : |β t₁| * η ^ 4 ≤ (|β 0| + √2 * a / η ^ 3) * X * η ^ 4 :=
      mul_le_mul_of_nonneg_right hβb (by positivity)
    have h2 : (|β 0| + √2 * a / η ^ 3) * X * η ^ 4 = (|β 0| * η ^ 3 + √2 * a) * (X * η) := by
      field_simp
    rw [h2] at h1
    have h3 : L * (|β t₁| * η ^ 4) ≤ (|β 0| * η ^ 3 + √2 * a) * (L * X * η) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ L)
      linarith
    have h4 : 0 ≤ |β 0| * η ^ 3 + √2 * a := by positivity
    have h5 : |β 0| * η ^ 3 ≤ |β 0| := by
      have : η ^ 3 ≤ 1 := pow_le_one₀ hηpos.le hη1
      nlinarith [abs_nonneg (β 0)]
    have h6 : √2 * a ≤ 2 * a := mul_le_mul_of_nonneg_right hs2 ha
    calc L * (|β t₁| * η ^ 4) ≤ (|β 0| * η ^ 3 + √2 * a) * (L * X * η) := h3
      _ ≤ (|β 0| * η ^ 3 + √2 * a) * 1 := mul_le_mul_of_nonneg_left hsm h4
      _ ≤ |β 0| + 2 * a := by linarith
  have hC : L * (a * η ^ 2) ≤ a := by
    have h1 : L * η ≤ 1 := by
      have : L * η * 1 ≤ L * η * X := mul_le_mul_of_nonneg_left hX1 (by positivity)
      linarith
    have h2 : L * η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  -- compare squares
  have hsq : (r' t₁) ^ 2 ≤ (L * (a * η ^ 2) + L * (|β t₁| * η ^ 4)) ^ 2 := by
    rw [hηsq] at hbr
    have e1 : L * (a ^ 2 * (η ^ 2) ^ 2 + L * β t₁ ^ 2 * (η ^ 2) ^ 4) ≤
        L ^ 2 * (a * η ^ 2) ^ 2 + L ^ 2 * (|β t₁| * η ^ 4) ^ 2 := by
      have h1 : (|β t₁| * η ^ 4) ^ 2 = β t₁ ^ 2 * (η ^ 2) ^ 4 := by
        rw [mul_pow, sq_abs]; ring
      rw [h1]
      have h2 : L ≤ L ^ 2 := by nlinarith
      have h3 : 0 ≤ (a * η ^ 2) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    have e2 : 0 ≤ L * (a * η ^ 2) * (L * (|β t₁| * η ^ 4)) := by positivity
    nlinarith
  have hfin : r' t₁ ≤ L * (a * η ^ 2) + L * (|β t₁| * η ^ 4) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact hsq
  linarith

end OMA404715

end PartH3S

/-! Part H3U -/

section PartH3U

open scoped Topology ContDiff
open Set

namespace OMA404715

lemma deriv_smoothTransition_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.smoothTransition.zero_of_nonpos hx]
  exact Real.smoothTransition.nonneg y

lemma deriv_smoothTransition_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.smoothTransition.one_of_one_le hx]
  exact Real.smoothTransition.le_one y

lemma exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun x ↦ ?_⟩
  rcases le_total x 0 with h | h
  · rw [deriv_smoothTransition_of_nonpos h, abs_zero]; exact hC0
  rcases le_total 1 x with h' | h'
  · rw [deriv_smoothTransition_of_one_le h', abs_zero]; exact hC0
  · exact hC x ⟨h, h'⟩

/-- A smooth decreasing function which decays as fast as needed, with small derivative. -/
lemma exists_decay {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (hb1 : ∀ n, b n ≤ 1) (hanti : Antitone b) :
    ∃ ub : ℝ → ℝ, ContDiff ℝ ∞ ub ∧ (∀ s, 0 < ub s) ∧ (∀ s, ub s ≤ b ⌈s⌉₊) ∧ Antitone ub ∧
      ∀ s, |deriv ub s| ≤ b ⌈s⌉₊ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  set c : ℕ → ℝ := fun k ↦ (1 / 2) ^ (k + 1) * (b (k + 1) / (1 + C)) with hc
  have h1C : 0 < 1 + C := by linarith
  have hcpos : ∀ k, 0 < c k := fun k ↦ mul_pos (by positivity) (div_pos (hb _) h1C)
  have hcle : ∀ k, c k ≤ (1 / 2) ^ (k + 1) * b (k + 1) := fun k ↦
    mul_le_mul_of_nonneg_left (div_le_self (hb _).le (by linarith)) (by positivity)
  have hgeo : HasSum (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
    have h := (hasSum_geometric_two).mul_left (1 / 2 : ℝ)
    have e : (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ k) = fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1) := by
      funext k; rw [pow_succ]; ring
    rw [e] at h
    simpa using h
  have hcsum : Summable c := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hcpos k).le) (fun k ↦ ?_) hgeo.summable
    refine (hcle k).trans ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    nlinarith [hb1 (k + 1)]
  set T : ℕ → ℝ → ℝ := fun k s ↦ c k * (1 - Real.smoothTransition (s - k)) with hT
  have hT0 : ∀ k s, 0 ≤ T k s := fun k s ↦
    mul_nonneg (hcpos k).le (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hTc : ∀ k s, T k s ≤ c k := fun k s ↦
    mul_le_of_le_one_right (hcpos k).le (by linarith [Real.smoothTransition.nonneg (s - k)])
  have hTsum : ∀ s, Summable fun k ↦ T k s := fun s ↦
    Summable.of_nonneg_of_le (fun k ↦ hT0 k s) (fun k ↦ hTc k s) hcsum
  have hTzero : ∀ (k : ℕ) (s : ℝ), (k : ℝ) + 1 ≤ s → T k s = 0 := by
    intro k s h
    simp only [hT, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ s - k), sub_self,
      mul_zero]
  have hTconst : ∀ (k : ℕ) (s : ℝ), s ≤ k → T k s = c k := by
    intro k s h
    simp only [hT, Real.smoothTransition.zero_of_nonpos (by linarith : s - (k : ℝ) ≤ 0), sub_zero,
      mul_one]
  have hTsmooth : ∀ k, ContDiff ℝ ∞ (T k) := fun k ↦
    contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hTder : ∀ (k : ℕ) (s : ℝ), deriv (T k) s = -(c k * deriv Real.smoothTransition (s - k)) := by
    intro k s
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s - k)) (s - k) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
    have h2 := (((h1.comp_sub_const s (k : ℝ)).const_sub 1).const_mul (c k)).deriv
    rw [mul_neg] at h2
    exact h2
  -- local formula
  have hloc : ∀ (N : ℕ) (s : ℝ), s ≤ N →
      ∑' k, T k s = ∑ k ∈ Finset.range N, T k s + ∑' k, c (k + N) := by
    intro N s hs
    rw [← (hTsum s).sum_add_tsum_nat_add N]
    congr 1
    refine tsum_congr fun k ↦ hTconst _ _ (hs.trans ?_)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hev : ∀ s : ℝ, ∃ N : ℕ, s < N ∧ (fun r ↦ ∑' k, T k r) =ᶠ[𝓝 s]
      fun r ↦ ∑ k ∈ Finset.range N, T k r + ∑' k, c (k + N) := by
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    refine ⟨N, hN, ?_⟩
    filter_upwards [Iio_mem_nhds hN] with r hr
    exact hloc N r (le_of_lt hr)
  refine ⟨fun s ↦ ∑' k, T k s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    obtain ⟨N, -, hN⟩ := hev s
    refine ContDiffAt.congr_of_eventuallyEq ?_ hN
    exact (ContDiff.sum fun k _ ↦ hTsmooth k).contDiffAt.add contDiffAt_const
  · intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    refine (hTsum s).tsum_pos (fun k ↦ hT0 k s) N ?_
    rw [hTconst N s hN.le]
    exact hcpos N
  · intro s
    have h1 : ∀ k, T k s ≤ (1 / 2) ^ (k + 1) * b ⌈s⌉₊ := by
      intro k
      rcases le_or_gt ((k : ℝ) + 1) s with h | h
      · rw [hTzero k s h]
        exact mul_nonneg (by positivity) (hb _).le
      · refine (hTc k s).trans ((hcle k).trans ?_)
        refine mul_le_mul_of_nonneg_left (hanti ?_) (by positivity)
        refine Nat.ceil_le.2 ?_
        push_cast
        exact h.le
    have h2 := hgeo.mul_right (b ⌈s⌉₊)
    rw [one_mul] at h2
    exact hasSum_le h1 (hTsum s).hasSum h2
  · intro s t hst
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hTsum t) (hTsum s)
    refine mul_le_mul_of_nonneg_left ?_ (hcpos k).le
    have := Real.smoothTransition.monotone (show s - k ≤ t - k by linarith)
    linarith
  · intro s
    obtain ⟨N, -, hN⟩ := hev s
    rw [hN.deriv_eq]
    have h1 : deriv (fun r ↦ ∑ k ∈ Finset.range N, T k r + ∑' k, c (k + N)) s =
        ∑ k ∈ Finset.range N, deriv (T k) s := by
      rw [deriv_add_const]
      exact deriv_fun_sum fun k _ ↦ ((hTsmooth k).differentiable (by simp)).differentiableAt
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ k, |deriv (T k) s| ≤ (1 / 2) ^ (k + 1) * b ⌈s⌉₊ := by
      intro k
      have hnn : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) * b ⌈s⌉₊ := mul_nonneg (by positivity) (hb _).le
      rw [hTder, abs_neg, abs_mul, abs_of_pos (hcpos k)]
      rcases le_total (s - k) 0 with h | h
      · rw [deriv_smoothTransition_of_nonpos h, abs_zero, mul_zero]; exact hnn
      rcases le_total 1 (s - k) with h' | h'
      · rw [deriv_smoothTransition_of_one_le h', abs_zero, mul_zero]; exact hnn
      · have h3 : ⌈s⌉₊ ≤ k + 1 := Nat.ceil_le.2 (by push_cast; linarith)
        calc c k * |deriv Real.smoothTransition (s - k)| ≤ c k * (1 + C) :=
              mul_le_mul_of_nonneg_left (by linarith [hC (s - k)]) (hcpos k).le
          _ = (1 / 2) ^ (k + 1) * b (k + 1) := by
              simp only [hc]
              field_simp
          _ ≤ (1 / 2) ^ (k + 1) * b ⌈s⌉₊ :=
              mul_le_mul_of_nonneg_left (hanti h3) (by positivity)
    refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
    rw [← Finset.sum_mul]
    have h3 : ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 :=
      sum_le_hasSum _ (fun k _ ↦ by positivity) hgeo
    nlinarith [hb ⌈s⌉₊]

end OMA404715

end PartH3U

/-! Part H3J -/

section PartH3J

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Metric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The differential of a map to a vector space, as a function on the tangent bundle. -/
noncomputable def dT (a : M → G) (v : TangentBundle 𝓘(ℝ, F) M) : G :=
  (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) a v.proj : F →L[ℝ] G) v.2

lemma contMDiff_dT {a : M → G} (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ a) :
    ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, G) ∞ (dT (F := F) a) :=
  (contMDiff_snd_tangentBundle_modelSpace G 𝓘(ℝ, G)).comp
    (ha.contMDiff_tangentMap (m := ∞) (by simp))

/-- The differential in a chart. -/
lemma dT_psi {a : M → G} (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ a) (p : M) {x : F}
    (hx : x ∈ (chartAt F p).target) (v : F) :
    dT a (Psi p (x, v)) = fderiv ℝ (fun y ↦ a ((chartAt F p).symm y)) x v := by
  have h := mfderiv_comp x (ha.mdifferentiableAt (x := (chartAt F p).symm x) (by simp))
    ((mdifferentiable_chart (I := 𝓘(ℝ, F)) p).mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun l : F →L[ℝ] G ↦ l v) h).symm

lemma contDiffOn_chart_comp {a : M → G} (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ a) (p : M) :
    ContDiffOn ℝ ∞ (fun y ↦ a ((chartAt F p).symm y)) (chartAt F p).target :=
  (ha.comp_contMDiffOn (contMDiffOn_chart_symm (x := p))).contDiffOn

/-- A smooth positive definite quadratic function on the tangent bundle. -/
structure RMet (h : TangentBundle 𝓘(ℝ, F) M → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, ℝ) ∞ h
  quad : ∀ x : M, ∃ B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
    (∀ v : F, h ⟨x, v⟩ = B v v) ∧ ∀ v, v ≠ 0 → 0 < B v v

end Metric

section Exist

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

lemma exists_rmet [T2Space M] [SigmaCompactSpace M] :
    ∃ h : TangentBundle 𝓘(ℝ, F) M → ℝ, RMet h := by
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, F)
    (isClosed_univ (X := M)) (U := fun _ ↦ univ) (fun x _ ↦ Filter.univ_mem)
  let a : ι → M → F := fun i x ↦ fs i x • chartAt F (fs.c i) x
  have ha : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (a i) := fun i ↦
    (fs i).contMDiff_smul contMDiffOn_chart
  have hzero : ∀ i (v : TangentBundle 𝓘(ℝ, F) M), v.proj ∉ closure (Function.support (fs i)) →
      dT (a i) v = 0 := by
    intro i v hv
    have h1 : a i =ᶠ[𝓝 v.proj] fun _ ↦ (0 : F) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with x hx
      have h2 : fs i x = 0 := by
        by_contra hne
        exact hx (subset_closure hne)
      simp only [a, h2, zero_smul]
    have h3 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (a i) v.proj = 0 := h1.mfderiv_eq.trans mfderiv_const
    exact congrArg (fun l : F →L[ℝ] F ↦ l v.2) h3
  have hlf := fs.locallyFinite.closure
  refine ⟨fun v ↦ ∑ᶠ i, ‖dT (a i) v‖ ^ 2, ?_, ?_⟩
  · refine contMDiff_finsum (fun i ↦ ?_) ?_
    · exact (contDiff_norm_sq ℝ).comp_contMDiff (contMDiff_dT (ha i))
    · refine (hlf.preimage_continuous (continuous_proj_tangent (F := F) (M := M))).subset ?_
      intro i v hv
      by_contra hne
      exact hv (by simp only [hzero i v hne, norm_zero]; norm_num)
  · intro x
    have hfin := hlf.point_finite x
    let l : ι → F →L[ℝ] F := fun i ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (a i) x
    let B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
      ∑ i ∈ hfin.toFinset, (innerₗ F).compl₁₂ (l i).toLinearMap (l i).toLinearMap
    have hBapp : ∀ u v, B u v = ∑ i ∈ hfin.toFinset, inner ℝ (l i u) (l i v) := by
      intro u v
      simp only [B, LinearMap.sum_apply]
      rfl
    refine ⟨B, fun u v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hBapp, hBapp]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    · rw [hBapp]
      refine (finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_).trans ?_
      · intro i hi
        simp only [Finite.coe_toFinset, mem_setOf_eq]
        by_contra hne
        exact hi (by simp only [hzero i ⟨x, v⟩ hne, norm_zero]; norm_num)
      · exact Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
    · rw [hBapp]
      set i₀ := fs.ind x (mem_univ x) with hi₀
      have h1 : fs i₀ =ᶠ[𝓝 x] 1 := fs.eventuallyEq_one x (mem_univ x)
      have hsrc : x ∈ (chartAt F (fs.c i₀)).source := fs.mem_chartAt_ind_source x (mem_univ x)
      have hmem : i₀ ∈ hfin.toFinset := by
        simp only [Finite.mem_toFinset, mem_setOf_eq]
        refine subset_closure ?_
        rw [Function.mem_support, h1.self_of_nhds]
        exact one_ne_zero
      have h2 : a i₀ =ᶠ[𝓝 x] chartAt F (fs.c i₀) := by
        filter_upwards [h1] with y hy
        simp only [a, hy, Pi.one_apply, one_smul]
      have h3 : l i₀ v ≠ 0 := by
        intro h0
        have hinj := (mdifferentiable_chart (I := 𝓘(ℝ, F)) (fs.c i₀)).mfderiv_injective hsrc
        refine hv (hinj ?_)
        have h4 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F (fs.c i₀)) x : F →L[ℝ] F) v = 0 := by
          exact ((congrArg (fun L : F →L[ℝ] F ↦ L v) h2.mfderiv_eq).symm).trans h0
        exact h4.trans (map_zero _).symm
      refine Finset.sum_pos' (fun i _ ↦ real_inner_self_nonneg) ⟨i₀, hmem, ?_⟩
      exact real_inner_self_pos.2 h3

/-- A smooth proper function. -/
lemma exists_proper [T2Space M] [SigmaCompactSpace M] :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ ∧ ∀ r : ℝ, IsCompact {x | ρ x ≤ r} := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let K : CompactExhaustion M := CompactExhaustion.choice M
  have hconv : ∀ x : M, Convex ℝ {r : ℝ | ∀ n : ℕ, x ∉ K n → (n : ℝ) ≤ r} := by
    intro x r hr s hs c d hc hd hcd n hn
    have h1 := hr n hn
    have h2 := hs n hn
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hd]
  have hloc : ∀ x : M, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ {r : ℝ | ∀ n : ℕ, y ∉ K n → (n : ℝ) ≤ r} := by
    intro x
    obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    refine ⟨m, ?_⟩
    filter_upwards [hm] with y hy n hn
    have : n < m := by
      by_contra hle
      exact hn (K.subset (not_lt.1 hle) hy)
    exact_mod_cast this.le
  obtain ⟨ρ, hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, F) hconv hloc
  refine ⟨ρ, ρ.contMDiff, fun r ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine (K.isCompact n).of_isClosed_subset
    (isClosed_le ρ.contMDiff.continuous continuous_const) fun x hx ↦ ?_
  by_contra hne
  have h1 := hρ x n hne
  have h2 : ρ x ≤ r := hx
  linarith

end Exist

end OMA404715

end PartH3J

/-! Part H3K -/

section PartH3K

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section LinAlg

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A positive form minus a large multiple of the square of a functional is Lorentzian. -/
lemma lorentz_form {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hs : ∀ u v, B u v = B v u)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) {φ : V →ₗ[ℝ] ℝ} {k : ℝ} {t : V}
    (ht : B t t < k * φ t ^ 2) :
    ∃ B' : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u v, B' u v = B' v u) ∧
      (∀ v, B' v v = B v v - k * φ v ^ 2) ∧ B' t t < 0 ∧
      (∀ v, v ≠ 0 → B' t v = 0 → 0 < B' v v) ∧ ∀ u, (∀ v, B' u v = 0) → u = 0 := by
  have happ : ∀ u v, (B - k • φ.smulRight φ) u v = B u v - k * (φ u * φ v) := by
    intro u v
    simp
  have hsq : ∀ v, (B - k • φ.smulRight φ) v v = B v v - k * φ v ^ 2 := by
    intro v
    rw [happ]; ring
  have hsymm : ∀ u v, (B - k • φ.smulRight φ) u v = (B - k • φ.smulRight φ) v u := by
    intro u v
    rw [happ, happ, hs u v]; ring
  have hnn : ∀ v, 0 ≤ B v v := by
    intro v
    rcases eq_or_ne v 0 with h | h
    · rw [h]; simp
    · exact (hpos v h).le
  have hneg : (B - k • φ.smulRight φ) t t < 0 := by rw [hsq]; linarith
  have horth : ∀ v, v ≠ 0 → (B - k • φ.smulRight φ) t v = 0 →
      0 < (B - k • φ.smulRight φ) v v := by
    intro v hv h0
    by_cases hφ : φ v = 0
    · rw [hsq, hφ]
      have := hpos v hv
      simpa using this
    · set s := φ t / φ v with hsdef
      have hw : φ (t - s • v) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, hsdef]
        field_simp
        ring
      have h1 : 0 ≤ (B - k • φ.smulRight φ) (t - s • v) (t - s • v) := by
        rw [hsq, hw]
        have := hnn (t - s • v)
        simpa using this
      have h2 : (B - k • φ.smulRight φ) (t - s • v) (t - s • v) =
          (B - k • φ.smulRight φ) t t - 2 * s * (B - k • φ.smulRight φ) t v +
            s ^ 2 * (B - k • φ.smulRight φ) v v := by
        rw [happ, happ, happ, happ]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hs v t]
        ring
      rw [h2, h0] at h1
      have h3 : 0 < s ^ 2 * (B - k • φ.smulRight φ) v v := by linarith
      exact (pos_iff_pos_of_mul_pos h3).1 (lt_of_le_of_ne (sq_nonneg s)
        (fun h ↦ by rw [← h, zero_mul] at h3; exact lt_irrefl _ h3))
  refine ⟨B - k • φ.smulRight φ, hsymm, hsq, hneg, horth, ?_⟩
  intro u hu
  by_contra hne
  have h1 := horth u hne (by rw [hsymm]; exact hu t)
  rw [hu u] at h1
  exact lt_irrefl _ h1

end LinAlg

section Kappa

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

lemma RMet.nonneg {h : TangentBundle 𝓘(ℝ, F) M → ℝ} (hh : RMet h) (v : TangentBundle 𝓘(ℝ, F) M) :
    0 ≤ h v := by
  obtain ⟨B, -, hB, hp⟩ := hh.quad v.proj
  have h1 : h v = B (vec v) (vec v) := hB (vec v)
  rw [h1]
  rcases eq_or_ne (vec v) 0 with h0 | h0
  · rw [h0]; simp
  · exact (hp _ h0).le

lemma continuousAt_psi_chart (p : M) (w : F) :
    ContinuousAt (fun y : M ↦ Psi p (chartAt F p y, w)) p := by
  have hp : p ∈ (chartAt F p).source := mem_chart_source F p
  have h1 : ContinuousAt (Psi p : F × F → TangentBundle 𝓘(ℝ, F) M) (chartAt F p p, w) :=
    ((contMDiffOn_psi p).continuousOn).continuousAt
      (((chartAt F p).open_target.prod isOpen_univ).mem_nhds
        ⟨(chartAt F p).map_source hp, mem_univ _⟩)
  have h2 : ContinuousAt (fun y : M ↦ ((chartAt F p y, w) : F × F)) p :=
    ((chartAt F p).continuousAt hp).prodMk continuousAt_const
  exact ContinuousAt.comp (g := (Psi p : F × F → TangentBundle 𝓘(ℝ, F) M))
    (f := fun y : M ↦ ((chartAt F p y, w) : F × F)) h1 h2

lemma exists_kappa [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M]
    {h : TangentBundle 𝓘(ℝ, F) M → ℝ} (hh : RMet h) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hdf : ∀ x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ κ : M → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ κ ∧ ∀ x, 0 < κ x ∧
      ∃ v : F, h ⟨x, v⟩ < κ x * dT f (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) ^ 2 := by
  let t : M → Set ℝ := fun x ↦ {k | 0 < k ∧
    ∃ v : F, h ⟨x, v⟩ < k * dT f (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) ^ 2}
  have hup : ∀ x k k', k ∈ t x → k ≤ k' → k' ∈ t x := by
    rintro x k k' ⟨hk, v, hv⟩ hkk
    exact ⟨hk.trans_le hkk, v, hv.trans_le (mul_le_mul_of_nonneg_right hkk (sq_nonneg _))⟩
  have hconv : ∀ x, Convex ℝ (t x) := by
    intro x r hr s hs c d hc hd hcd
    simp only [smul_eq_mul]
    rcases le_total r s with h1 | h1
    · refine hup x r _ hr ?_
      have : d = 1 - c := by linarith
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left h1 hd]
    · refine hup x s _ hs ?_
      have : c = 1 - d := by linarith
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  have hloc : ∀ x, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro p
    have hps : p ∈ (chartAt F p).source := mem_chart_source F p
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : F, dT f (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      refine hdf p ?_
      ext v
      exact hcon v
    set w := (Kap p (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M)).2 with hw
    have hσ : Psi p (chartAt F p p, w) = (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M) := by
      have h1 := psi_kap p (v := (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M)) hps
      have h2 : (Kap p (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M)).1 = chartAt F p p := by
        rw [kap_eq p (v := (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M)) hps]
      rw [← h2]; exact h1
    have hcσ := continuousAt_psi_chart p w
    set d := dT f (⟨p, v₀⟩ : TangentBundle 𝓘(ℝ, F) M) with hd
    set H := h ⟨p, v₀⟩ with hH
    have hd2 : 0 < d ^ 2 := by positivity
    have hH0 : 0 ≤ H := hh.nonneg _
    have hc1 : ContinuousAt (fun y : M ↦ h (Psi p (chartAt F p y, w))) p :=
      ContinuousAt.comp (g := h) hh.smooth.continuous.continuousAt hcσ
    have hc2 : ContinuousAt (fun y : M ↦ dT f (Psi p (chartAt F p y, w))) p :=
      ContinuousAt.comp (g := dT (F := F) f) (contMDiff_dT hf).continuous.continuousAt hcσ
    have hc3 : ContinuousAt (fun y : M ↦ (H + 1) / d ^ 2 * dT f (Psi p (chartAt F p y, w)) ^ 2 -
        h (Psi p (chartAt F p y, w))) p := (continuousAt_const.mul (hc2.pow 2)).sub hc1
    have hval : 0 < (H + 1) / d ^ 2 * dT f (Psi p (chartAt F p p, w)) ^ 2 -
        h (Psi p (chartAt F p p, w)) := by
      rw [hσ, ← hd, ← hH, div_mul_cancel₀ _ hd2.ne']
      linarith
    refine ⟨(H + 1) / d ^ 2, ?_⟩
    filter_upwards [hc3.eventually (lt_mem_nhds hval),
      (chartAt F p).open_source.mem_nhds hps] with y hy hys
    refine ⟨by positivity, vec (Psi p (chartAt F p y, w)), ?_⟩
    have he : (⟨y, vec (F := F) (M := M) (Psi p (chartAt F p y, w))⟩ : TangentBundle 𝓘(ℝ, F) M) =
        Psi p (chartAt F p y, w) := mk_eq ((chartAt F p).left_inv hys).symm rfl
    rw [he]
    linarith
  obtain ⟨κ, hκ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, F) hconv hloc
  exact ⟨κ, κ.contMDiff, hκ⟩

end Kappa

end OMA404715

end PartH3K

/-! Part H3L -/

section PartH3L

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Homog

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F} {L : F × F → ℝ}

lemma Lag.smul_sq (h : Lag U L) {x : F} (hx : x ∈ U) (r : ℝ) (v : F) :
    L (x, r • v) = r ^ 2 * L (x, v) := by
  obtain ⟨B, -, hB, -⟩ := h.quad x hx
  rw [hB, hB]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma Lag.dX_smul (h : Lag U L) {x : F} (hx : x ∈ U) (r : ℝ) (v a : F) :
    dX L x (r • v) a = r ^ 2 * dX L x v a := by
  have hp : ∀ w : F, HasDerivAt (fun s : ℝ ↦ L (x + s • a, w)) (dX L x w a) 0 := by
    intro w
    have h0 : HasFDerivAt L (fderiv ℝ L (x, w)) (x + (0 : ℝ) • a, w) := by
      simpa using h.hasFDerivAt hx w
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    have h2 := h0.comp_hasDerivAt (0 : ℝ) (h1.prodMk (hasDerivAt_const (0 : ℝ) w))
    rw [fderiv_split] at h2
    exact h2.congr_deriv (by simp)
  have h3 := (hp v).const_mul (r ^ 2)
  refine (hp (r • v)).unique (h3.congr_of_eventuallyEq ?_)
  have h4 : ContinuousAt (fun s : ℝ ↦ x + s • a) 0 := by fun_prop
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • a ∈ U :=
    h4.eventually (h.isOpen.mem_nhds (by simpa using hx))
  filter_upwards [h5] with s hs
  exact h.smul_sq hs r v

/-- A continuous quadratic function is locally bounded by a positive one. -/
lemma bound_quad [FiniteDimensional ℝ F] {Φ H : F × F → ℝ} (hU : IsOpen U)
    (hΦ : ContinuousOn Φ (U ×ˢ univ)) (hH : ContinuousOn H (U ×ˢ univ))
    (hΦ2 : ∀ x ∈ U, ∀ (r : ℝ) v, Φ (x, r • v) = r ^ 2 * Φ (x, v))
    (hH2 : ∀ x ∈ U, ∀ (r : ℝ) v, H (x, r • v) = r ^ 2 * H (x, v))
    {x₀ : F} (hx₀ : x₀ ∈ U) (hpos : ∀ v, v ≠ 0 → 0 < H (x₀, v)) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v, |Φ (x, v)| ≤ C * H (x, v) := by
  have hmem : ∀ v : F, U ×ˢ (univ : Set F) ∈ 𝓝 (x₀, v) := fun v ↦
    (hU.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩
  have hS : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  have hne : ∀ v ∈ Metric.sphere (0 : F) 1, v ≠ 0 := by
    intro v hv h0
    rw [h0] at hv
    simp at hv
  have hratio : ContinuousOn (fun v ↦ Φ (x₀, v) / H (x₀, v)) (Metric.sphere (0 : F) 1) := by
    intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun v : F ↦ ((x₀, v) : F × F)) v := by fun_prop
    exact (ContinuousAt.comp (f := fun v : F ↦ ((x₀, v) : F × F)) (hΦ.continuousAt (hmem v)) h1).div
      (ContinuousAt.comp (f := fun v : F ↦ ((x₀, v) : F × F)) (hH.continuousAt (hmem v)) h1)
      (hpos v (hne v hv)).ne'
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hratio
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : F) 1, |Φ (x, v)| < (C + 1) * H (x, v) := by
    refine hS.eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have h1 := hpos v (hne v hv)
    have h2 : |Φ (x₀, v)| < (C + 1) * H (x₀, v) := by
      have h3 := hC v hv
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_iff₀ h1] at h3
      linarith
    have h4 : ContinuousAt (fun z ↦ (C + 1) * H z - |Φ z|) (x₀, v) :=
      (continuousAt_const.mul (hH.continuousAt (hmem v))).sub (hΦ.continuousAt (hmem v)).abs
    have h5 := h4.eventually (lt_mem_nhds (show (0 : ℝ) < (C + 1) * H (x₀, v) - |Φ (x₀, v)| by linarith))
    filter_upwards [h5] with z hz
    linarith
  refine ⟨C + 1, ?_⟩
  filter_upwards [hev, hU.mem_nhds hx₀] with x hx hxU v
  rcases eq_or_ne v 0 with h0 | h0
  · have h1 := hΦ2 x hxU 0 v
    have h2 := hH2 x hxU 0 v
    rw [zero_smul] at h1 h2
    rw [h0, h1, h2]
    simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
    have h1 : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h2 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h3 := (hx _ h2).le
    rw [h1, hΦ2 x hxU, hH2 x hxU, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖v‖)]

end Homog

section QForms

open OMA.S_mo_404715 (LorentzMetric)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

lemma RMet.qmet {h : TangentBundle 𝓘(ℝ, F) M → ℝ} (hh : RMet h) : QMet h := by
  refine ⟨hh.smooth, fun x ↦ ?_⟩
  obtain ⟨B, hs, hB, hp⟩ := hh.quad x
  refine ⟨B, hs, hB, fun u hu ↦ ?_⟩
  by_contra hne
  have := hp u hne
  rw [hu u] at this
  exact lt_irrefl _ this

lemma contMDiff_proj_comp {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w) :
    ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, ℝ) ∞ (fun v : TangentBundle 𝓘(ℝ, F) M ↦ w v.proj) :=
  hw.comp (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, F)))

/-- The Lorentzian metrics used in the proof. -/
lemma exists_lorentz {h : TangentBundle 𝓘(ℝ, F) M → ℝ} (hh : RMet h) {f κ w : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (hκ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ κ)
    (hκf : ∀ x, 0 < κ x ∧
      ∃ v : F, h ⟨x, v⟩ < κ x * dT f (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) ^ 2)
    (hw : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ w) (hw0 : ∀ x, 0 < w x) :
    QMet (fun v : TangentBundle 𝓘(ℝ, F) M ↦ w v.proj * (h v - κ v.proj * dT f v ^ 2)) ∧
      ∃ g : LorentzMetric F M,
        g.quadratic = fun v ↦ w v.proj * (h v - κ v.proj * dT f v ^ 2) := by
  have hsm : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle 𝓘(ℝ, F) M ↦ w v.proj * (h v - κ v.proj * dT f v ^ 2)) :=
    (contMDiff_proj_comp hw).mul
      (hh.smooth.sub ((contMDiff_proj_comp hκ).mul ((contMDiff_dT hf).pow 2)))
  have hform : ∀ x : M, ∃ B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
      (∀ v : F, w x * (h ⟨x, v⟩ - κ x * dT f (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) ^ 2) = B v v) ∧
      (∃ t, B t t < 0 ∧ ∀ v, v ≠ 0 → B t v = 0 → 0 < B v v) ∧
      ∀ u, (∀ v, B u v = 0) → u = 0 := by
    intro x
    obtain ⟨B, hs, hB, hp⟩ := hh.quad x
    obtain ⟨-, t, ht⟩ := hκf x
    let φ : F →ₗ[ℝ] ℝ := (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x : F →L[ℝ] ℝ).toLinearMap
    have hφ : ∀ v : F, dT f (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) M) = φ v := fun v ↦ rfl
    rw [hφ, hB] at ht
    obtain ⟨B', hs', hB', ht', ho, hn⟩ := lorentz_form hs hp ht
    refine ⟨w x • B', fun u v ↦ ?_, fun v ↦ ?_, ⟨t, ?_, fun v hv h0 ↦ ?_⟩, fun u hu ↦ ?_⟩
    · simp only [LinearMap.smul_apply, hs' u v]
    · rw [hφ, hB]
      simp only [LinearMap.smul_apply, smul_eq_mul, hB']
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (hw0 x) ht'
    · simp only [LinearMap.smul_apply, smul_eq_mul] at h0 ⊢
      exact mul_pos (hw0 x) (ho v hv ((mul_eq_zero.1 h0).resolve_left (hw0 x).ne'))
    · refine hn u fun v ↦ ?_
      have := hu v
      simp only [LinearMap.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (hw0 x).ne'
  refine ⟨⟨hsm, fun x ↦ ?_⟩, ⟨_, hsm, fun x ↦ ?_⟩, rfl⟩
  · obtain ⟨B, h1, h2, -, h4⟩ := hform x
    exact ⟨B, h1, h2, h4⟩
  · obtain ⟨B, h1, h2, h3, -⟩ := hform x
    exact ⟨B, h1, h2, h3⟩

end QForms

end OMA404715

end PartH3L

/-! Part H3M -/

section PartH3M

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

/-- The reference Lorentzian form. -/
noncomputable def q0 (h : TangentBundle 𝓘(ℝ, F) M → ℝ) (κ f : M → ℝ)
    (v : TangentBundle 𝓘(ℝ, F) M) : ℝ := h v - κ v.proj * dT f v ^ 2

/-- A function on the manifold in a chart. -/
noncomputable def inCh (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*}
    [TopologicalSpace M] [ChartedSpace F M] (a : M → ℝ) (p : M) (y : F) : ℝ :=
  a ((chartAt F p).symm y)

/-- The gradient field of `f` for the reference form, in a chart. -/
noncomputable def Yf (h : TangentBundle 𝓘(ℝ, F) M → ℝ) (κ f : M → ℝ) (p : M) (x : F) : F :=
  InvLeg (locL (q0 h κ f) p) x ((2 : ℝ) • fderiv ℝ (inCh F f p) x)

/-- The quadratic error term of the gradient field. -/
noncomputable def Rf (h : TangentBundle 𝓘(ℝ, F) M → ℝ) (κ f : M → ℝ) (p : M) (z : F × F) : ℝ :=
  dX (locL (q0 h κ f) p) z.1 z.2 (Yf h κ f p z.1) +
    dV (locL (q0 h κ f) p) z.1 z.2 (fderiv ℝ (Yf h κ f p) z.1 z.2)

/-- Uniform bounds at a point, in some chart. -/
def Good (h : TangentBundle 𝓘(ℝ, F) M → ℝ) (κ f ρ : M → ℝ) (C : ℝ) (y : M) : Prop :=
  ∃ p, y ∈ (chartAt F p).source ∧ κ y ≤ C ∧ |f y| ≤ C ∧
    (∀ v, fderiv ℝ (inCh F ρ p) (chartAt F p y) v ^ 2 ≤ C * locL h p (chartAt F p y, v)) ∧
    (∀ v, |Rf h κ f p (chartAt F p y, v)| ≤ C * locL h p (chartAt F p y, v)) ∧
    |fderiv ℝ (inCh F ρ p) (chartAt F p y) (Yf h κ f p (chartAt F p y))| ≤ C

variable {h : TangentBundle 𝓘(ℝ, F) M → ℝ} {κ f ρ : M → ℝ}

lemma Good.mono (hh : RMet h) {C C' : ℝ} (hC : C ≤ C') {y : M} (hy : Good h κ f ρ C y) :
    Good h κ f ρ C' y := by
  obtain ⟨p, h0, h1, h2, h3, h4, h5⟩ := hy
  have hle : ∀ v, C * locL h p (chartAt F p y, v) ≤ C' * locL h p (chartAt F p y, v) := fun v ↦
    mul_le_mul_of_nonneg_right hC (hh.nonneg _)
  exact ⟨p, h0, h1.trans hC, h2.trans hC, fun v ↦ (h3 v).trans (hle v),
    fun v ↦ (h4 v).trans (hle v), h5.trans hC⟩

lemma RMet.locL_pos (hh : RMet h) {p : M} {x : F} (hx : x ∈ (chartAt F p).target) {v : F}
    (hv : v ≠ 0) : 0 < locL h p (x, v) := by
  obtain ⟨B, -, hB, hp⟩ := hh.quad (Psi p (x, v)).proj
  have h1 : locL h p (x, v) = B (vec (Psi p (x, v))) (vec (Psi p (x, v))) :=
    hB (vec (Psi p (x, v)))
  rw [h1]
  refine hp _ fun h0 ↦ hv ?_
  have h2 : Psi p (x, v) = Psi p (x, (0 : F)) := by
    refine mk_eq rfl ?_
    exact h0.trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (chartAt F p).symm x : F →L[ℝ] F)).symm
  have h3 := congrArg (Kap p) h2
  rw [kap_psi p (z := (x, v)) hx, kap_psi p (z := (x, (0 : F))) hx] at h3
  exact congrArg Prod.snd h3

variable [FiniteDimensional ℝ F]

lemma contDiffOn_Yf (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    ContDiffOn ℝ ∞ (Yf h κ f p) (chartAt F p).target := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (inCh F f p)) (chartAt F p).target :=
    (contDiffOn_chart_comp hf p).fderiv_of_isOpen (chartAt F p).open_target (by simp)
  exact (hq.lag p).contDiffOn_invLeg.clm_apply (h1.const_smul (2 : ℝ))

lemma continuousOn_Rf (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    ContinuousOn (Rf h κ f p) ((chartAt F p).target ×ˢ univ) := by
  have hm : MapsTo (Prod.fst : F × F → F) ((chartAt F p).target ×ˢ univ) (chartAt F p).target :=
    fun z hz ↦ hz.1
  have h1 := (contDiffOn_Yf hq hf p).continuousOn.comp continuousOn_fst hm
  have h2 := ((contDiffOn_Yf hq hf p).continuousOn_fderiv_of_isOpen (chartAt F p).open_target
    (by simp)).comp continuousOn_fst hm
  exact ((hq.lag p).contDiffOn_dX.continuousOn.clm_apply h1).add
    ((hq.lag p).contDiffOn_dV.continuousOn.clm_apply (h2.clm_apply continuousOn_snd))

omit [FiniteDimensional ℝ F] in
lemma Rf_smul (hq : QMet (q0 h κ f)) (p : M) {x : F} (hx : x ∈ (chartAt F p).target) (r : ℝ)
    (v : F) : Rf h κ f p (x, r • v) = r ^ 2 * Rf h κ f p (x, v) := by
  simp only [Rf]
  rw [(hq.lag p).dX_smul hx, (hq.lag p).dV_smul hx, map_smul]
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

lemma good_nhds (hh : RMet h) (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hκ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ κ) (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ) (p : M) :
    ∃ C, ∀ᶠ y in 𝓝 p, Good h κ f ρ C y := by
  have hps : p ∈ (chartAt F p).source := mem_chart_source F p
  have hx₀ : chartAt F p p ∈ (chartAt F p).target := (chartAt F p).map_source hps
  have hU := (chartAt F p).open_target
  have hφ : ContinuousAt (chartAt F p) p := (chartAt F p).continuousAt hps
  have hL := hh.qmet.lag p
  have hρc : ContinuousOn (fderiv ℝ (inCh F ρ p)) (chartAt F p).target :=
    (contDiffOn_chart_comp hρ p).continuousOn_fderiv_of_isOpen hU (by simp)
  have hm : MapsTo (Prod.fst : F × F → F) ((chartAt F p).target ×ˢ univ) (chartAt F p).target :=
    fun z hz ↦ hz.1
  obtain ⟨C₁, hC₁⟩ := bound_quad (Φ := fun z ↦ fderiv ℝ (inCh F ρ p) z.1 z.2 ^ 2)
    (H := locL h p) hU (((hρc.comp continuousOn_fst hm).clm_apply continuousOn_snd).pow 2)
    hL.smooth.continuousOn (fun x _ r v ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun x hx r v ↦ hL.smul_sq hx r v) hx₀ (fun v hv ↦ hh.locL_pos hx₀ hv)
  obtain ⟨C₂, hC₂⟩ := bound_quad (Φ := Rf h κ f p) (H := locL h p) hU (continuousOn_Rf hq hf p)
    hL.smooth.continuousOn (fun x hx r v ↦ Rf_smul hq p hx r v)
    (fun x hx r v ↦ hL.smul_sq hx r v) hx₀ (fun v hv ↦ hh.locL_pos hx₀ hv)
  have hY : ContinuousAt (fun x ↦ |fderiv ℝ (inCh F ρ p) x (Yf h κ f p x)|) (chartAt F p p) :=
    ((hρc.clm_apply (contDiffOn_Yf hq hf p).continuousOn).continuousAt (hU.mem_nhds hx₀)).abs
  set d := |fderiv ℝ (inCh F ρ p) (chartAt F p p) (Yf h κ f p (chartAt F p p))| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have e1 : ∀ᶠ y in 𝓝 p, κ y < κ p + 1 :=
    hκ.continuous.continuousAt.eventually_lt_const (by linarith)
  have e2 : ∀ᶠ y in 𝓝 p, |f y| < |f p| + 1 :=
    hf.continuous.continuousAt.abs.eventually_lt_const (by linarith)
  have e3 := hφ.eventually (hY.eventually_lt_const (show d < d + 1 by linarith))
  have a1 := abs_nonneg C₁
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg (κ p)
  have a4 := abs_nonneg (f p)
  refine ⟨|C₁| + |C₂| + |κ p| + |f p| + d + 1, ?_⟩
  filter_upwards [e1, e2, e3, hφ.eventually hC₁, hφ.eventually hC₂,
    (chartAt F p).open_source.mem_nhds hps] with y h1 h2 h3 h4 h5 h6
  have hnn : ∀ v, 0 ≤ locL h p (chartAt F p y, v) := fun v ↦ hh.nonneg _
  refine ⟨p, h6, ?_, ?_, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · linarith [le_abs_self (κ p)]
  · linarith
  · refine ((le_abs_self _).trans (h4 v)).trans (mul_le_mul_of_nonneg_right ?_ (hnn v))
    linarith [le_abs_self C₁]
  · refine (h5 v).trans (mul_le_mul_of_nonneg_right ?_ (hnn v))
    linarith [le_abs_self C₂]
  · linarith

lemma exists_const (hh : RMet h) (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hκ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ κ) (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρc : ∀ r : ℝ, IsCompact {x | ρ x ≤ r}) :
    ∃ Λ : ℕ → ℝ, (∀ n, 1 ≤ Λ n) ∧ Monotone Λ ∧ ∀ y, Good h κ f ρ (Λ ⌈ρ y⌉₊) y := by
  have h1 : ∀ n : ℕ, ∃ C, ∀ y ∈ {x | ρ x ≤ (n : ℝ)}, Good h κ f ρ C y := by
    intro n
    refine (hρc n).induction_on (p := fun s ↦ ∃ C, ∀ y ∈ s, Good h κ f ρ C y)
      ⟨0, fun y hy ↦ absurd hy (notMem_empty y)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC⟩
      exact ⟨C, fun y hy ↦ hC y (hst hy)⟩
    · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', fun y hy ↦ ?_⟩
      rcases hy with hy | hy
      · exact (hC y hy).mono hh (le_max_left _ _)
      · exact (hC' y hy).mono hh (le_max_right _ _)
    · intro p _
      obtain ⟨C, hC⟩ := good_nhds hh hq hf hκ hρ p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun y hy ↦ hy⟩
  choose C hC using h1
  refine ⟨fun n ↦ 1 + ∑ i ∈ Finset.range (n + 1), |C i|, fun n ↦ ?_, ?_, fun y ↦ ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · intro m n hmn
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hmn)) (f := fun i ↦ |C i|)
      (fun i _ _ ↦ abs_nonneg _)
    simp only
    linarith
  · refine (hC ⌈ρ y⌉₊ y (show ρ y ≤ (⌈ρ y⌉₊ : ℝ) from Nat.le_ceil _)).mono hh ?_
    have h2 := Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg (C i))
      (Finset.self_mem_range_succ ⌈ρ y⌉₊)
    simp only at h2 ⊢
    linarith [le_abs_self (C ⌈ρ y⌉₊)]

/-- Velocities over a compact set with bounded norm lie in a compact set. -/
lemma exists_compact_vel (hh : RMet h) {K : Set M} (hK : IsCompact K) (R : ℝ) :
    ∃ K' : Set (TangentBundle 𝓘(ℝ, F) M), IsCompact K' ∧ ∀ v, v.proj ∈ K → h v ≤ R → v ∈ K' := by
  refine hK.induction_on (p := fun s ↦ ∃ K' : Set (TangentBundle 𝓘(ℝ, F) M), IsCompact K' ∧
    ∀ v, v.proj ∈ s → h v ≤ R → v ∈ K') ⟨∅, isCompact_empty, fun v hv ↦ absurd hv (notMem_empty _)⟩
    ?_ ?_ ?_
  · rintro s t hst ⟨K', h1, h2⟩
    exact ⟨K', h1, fun v hv ↦ h2 v (hst hv)⟩
  · rintro s t ⟨K₁, h1, h2⟩ ⟨K₂, h3, h4⟩
    refine ⟨K₁ ∪ K₂, h1.union h3, fun v hv hR ↦ ?_⟩
    rcases hv with hv | hv
    · exact Or.inl (h2 v hv hR)
    · exact Or.inr (h4 v hv hR)
  · intro p _
    have hps : p ∈ (chartAt F p).source := mem_chart_source F p
    have hx₀ : chartAt F p p ∈ (chartAt F p).target := (chartAt F p).map_source hps
    have hU := (chartAt F p).open_target
    have hL := hh.qmet.lag p
    obtain ⟨C, hC⟩ := bound_quad (Φ := fun z ↦ ‖z.2‖ ^ 2) (H := locL h p) hU
      (by fun_prop) hL.smooth.continuousOn
      (fun x _ r v ↦ by simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
      (fun x hx r v ↦ hL.smul_sq hx r v) hx₀ (fun v hv ↦ hh.locL_pos hx₀ hv)
    obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
    have hφ : ContinuousAt (chartAt F p) p := (chartAt F p).continuousAt hps
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (hφ.eventually hC)
      (Filter.inter_mem (hφ.eventually (Metric.closedBall_mem_nhds _ hε))
        ((chartAt F p).open_source.mem_nhds hps))),
      Psi p '' (Metric.closedBall (chartAt F p p) ε ×ˢ
        Metric.closedBall (0 : F) (√(|C| * |R|))), ?_, ?_⟩
    · refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
      exact (contMDiffOn_psi p).continuousOn.mono (prod_mono hεs (subset_univ _))
    · rintro v ⟨hv1, hv2, hv3⟩ hR
      have hk1 : (Kap p v).1 = chartAt F p v.proj := by rw [kap_eq p hv3]
      refine ⟨Kap p v, ⟨by rw [hk1]; exact hv2, ?_⟩, psi_kap p hv3⟩
      rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := hv1 (Kap p v).2
      have h2 : locL h p (chartAt F p v.proj, (Kap p v).2) = h v := by
        unfold locL
        rw [← hk1]
        exact congrArg h (psi_kap p hv3)
      rw [h2] at h1
      simp only [abs_of_nonneg (sq_nonneg ‖(Kap p v).2‖)] at h1
      refine h1.trans ?_
      have h3 := hh.nonneg v
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) h3).trans
        (mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) (abs_nonneg C))

end Const

end OMA404715

end PartH3M

/-! Part H3N -/

section PartH3N

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity)

section Point

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
lemma hasDerivAt_comp_curve {a : M → ℝ} (ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ a) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ t) :
    HasDerivAt (fun s ↦ a (γ s)) (dT a (velocity (E := F) γ t)) t := by
  have h1 : ContDiffAt ℝ ∞ (fun s ↦ a (γ s)) t := ((ha (γ t)).comp t hγ).contDiffAt
  refine (h1.differentiableAt (by simp)).hasDerivAt.congr_deriv ?_
  have h2 := mfderiv_comp t (ha.mdifferentiableAt (x := γ t) (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun l : ℝ →L[ℝ] ℝ ↦ l 1) h2

variable [FiniteDimensional ℝ F]
  {h : TangentBundle 𝓘(ℝ, F) M → ℝ} {κ f ρ : M → ℝ}

/-- The conformal factor. -/
noncomputable def cf (ub : ℝ → ℝ) (ρ : M → ℝ) (x : M) : ℝ := (ub (ρ x) ^ 2)⁻¹

/-- The complete metric. -/
noncomputable def qw (h : TangentBundle 𝓘(ℝ, F) M → ℝ) (κ f ρ : M → ℝ) (ub : ℝ → ℝ)
    (v : TangentBundle 𝓘(ℝ, F) M) : ℝ := cf ub ρ v.proj * q0 h κ f v

lemma point_est (hh : RMet h) (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ)
    {ub : ℝ → ℝ} (hubs : ContDiff ℝ ∞ ub) (hub0 : ∀ s, 0 < ub s)
    (hqw : QMet (qw h κ f ρ ub)) {Λ : ℝ} (hΛ : 1 ≤ Λ) {γ : ℝ → M} {t : ℝ}
    (hder : |deriv ub (ρ (γ t))| * Λ ≤ 1)
    (hg : ∀ᶠ s in 𝓝 t, GeoAt (qw h κ f ρ ub) γ s) (hGood : Good h κ f ρ Λ (γ t)) {a : ℝ}
    (ha : |qw h κ f ρ ub (velocity γ t)| = a ^ 2) :
    dT f (velocity (E := F) γ t) =
      ub (ρ (γ t)) ^ 2 * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ∧
    h (velocity γ t) ≤ a ^ 2 * ub (ρ (γ t)) ^ 2 +
      Λ * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 * ub (ρ (γ t)) ^ 4 ∧
    dT ρ (velocity (E := F) γ t) ^ 2 ≤ Λ * (a ^ 2 * ub (ρ (γ t)) ^ 2 +
      Λ * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 * ub (ρ (γ t)) ^ 4) ∧
    ∃ β', HasDerivAt (fun s ↦ cf ub ρ (γ s) * dT f (velocity (E := F) γ s)) β' t ∧
      |β'| ≤ a ^ 2 / ub (ρ (γ t)) + Λ * a ^ 2 / 2 +
        Λ ^ 2 * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 * ub (ρ (γ t)) ^ 2 / 2 := by
  obtain ⟨p, hps, h1, -, h3, h4, h5⟩ := hGood
  have hγt := hg.self_of_nhds.1
  set U := ub (ρ (γ t)) with hU
  have hUpos : 0 < U := hub0 _
  set x := chartAt F p (γ t) with hx
  have hxt : x ∈ (chartAt F p).target := (chartAt F p).map_source hps
  have hxinv : (chartAt F p).symm x = γ t := (chartAt F p).left_inv hps
  set v := deriv (fun s ↦ chartAt F p (γ s)) t with hv
  have hvel : velocity (E := F) γ t = Psi p (x, v) :=
    velocity_eq_psi p (hγt.mdifferentiableAt (by simp)) hps
  have hcfU : cf ub ρ (γ t) = (U ^ 2)⁻¹ := rfl
  set d := dT f (velocity (E := F) γ t) with hd
  set β := cf ub ρ (γ t) * d with hβ
  have hdβ : d = U ^ 2 * β := by
    rw [hβ, hcfU]; field_simp
  set c₀ := qw h κ f ρ ub (velocity γ t) with hc₀
  have hq0v : q0 h κ f (velocity γ t) = c₀ * U ^ 2 := by
    have : c₀ = (U ^ 2)⁻¹ * q0 h κ f (velocity γ t) := rfl
    rw [this]; field_simp
  have hHeq : h (velocity γ t) = c₀ * U ^ 2 + κ (γ t) * d ^ 2 := by
    have : q0 h κ f (velocity γ t) = h (velocity γ t) - κ (γ t) * d ^ 2 := rfl
    linarith
  have hHle : h (velocity γ t) ≤ a ^ 2 * U ^ 2 + Λ * β ^ 2 * U ^ 4 := by
    rw [hHeq, hdβ]
    have e1 : c₀ * U ^ 2 ≤ a ^ 2 * U ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha.le) (sq_nonneg U)
    have e2 : κ (γ t) * (U ^ 2 * β) ^ 2 ≤ Λ * (U ^ 2 * β) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have e3 : Λ * (U ^ 2 * β) ^ 2 = Λ * β ^ 2 * U ^ 4 := by ring
    linarith
  have hHloc : locL h p (x, v) = h (velocity γ t) := by rw [hvel]; rfl
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨hdβ, hHle, ?_, ?_⟩
  · have e1 : dT ρ (velocity (E := F) γ t) = fderiv ℝ (inCh F ρ p) x v := by
      rw [hvel]; exact dT_psi hρ p hxt v
    rw [e1]
    refine (h3 v).trans ?_
    rw [hHloc]
    exact mul_le_mul_of_nonneg_left hHle hΛ0
  · have hcfs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (cf ub ρ) := by
      have e1 : ContDiff ℝ ∞ fun s ↦ (ub s ^ 2)⁻¹ :=
        (hubs.pow 2).inv fun s ↦ (pow_pos (hub0 s) 2).ne'
      exact e1.comp_contMDiff hρ
    have key := Lag.hasDerivAt_beta (L := locL (qw h κ f ρ ub) p) (L₀ := locL (q0 h κ f) p)
      (w := inCh F (cf ub ρ) p) (f := inCh F f p) (Y := Yf h κ f p) (hqw.lag p) (hq.lag p)
      (contDiffOn_chart_comp hcfs p) (fun y _ u ↦ rfl) (contDiffOn_Yf hq hf p)
      (fun y hy ↦ (hq.lag p).dV_invLeg hy _) (c := fun s ↦ chartAt F p (γ s)) (t := t) hxt
      (chart_curve_smooth hγt hps) (hg.self_of_nhds.2 p hps)
    refine ⟨_, key.congr_of_eventuallyEq ?_, ?_⟩
    · have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt F p).source :=
        hγt.continuousAt.eventually ((chartAt F p).open_source.mem_nhds hps)
      filter_upwards [hsrc, hg] with s hs1 hs2
      rw [velocity_eq_psi p (hs2.1.mdifferentiableAt (by simp)) hs1,
        dT_psi hf p ((chartAt F p).map_source hs1)]
      unfold inCh
      rw [(chartAt F p).left_inv hs1]
    · -- the derivative of the conformal factor along the gradient field
      have hw1 : HasFDerivAt (inCh F ρ p) (fderiv ℝ (inCh F ρ p) x) x :=
        (((contDiffOn_chart_comp hρ p).contDiffAt
          ((chartAt F p).open_target.mem_nhds hxt)).differentiableAt (by simp)).hasFDerivAt
      have hρx : inCh F ρ p x = ρ (γ t) := by unfold inCh; rw [hxinv]
      have hub' : HasDerivAt ub (deriv ub (ρ (γ t))) (inCh F ρ p x) := by
        rw [hρx]
        exact (hubs.differentiable (by simp)).differentiableAt.hasDerivAt
      have hW : HasDerivAt (fun s ↦ (ub s ^ 2)⁻¹)
          (-(2 * U * deriv ub (ρ (γ t))) / (U ^ 2) ^ 2) (inCh F ρ p x) := by
        have e1 := (hub'.pow 2).inv (pow_pos (hub0 _) 2).ne'
        refine e1.congr_deriv ?_
        rw [hρx]
        simp [hU]
      have hw2 := (hW.comp_hasFDerivAt x hw1).fderiv
      have hw3 : fderiv ℝ (inCh F (cf ub ρ) p) x =
          (-(2 * U * deriv ub (ρ (γ t))) / (U ^ 2) ^ 2) • fderiv ℝ (inCh F ρ p) x := hw2
      change |1 / 2 * (fderiv ℝ (inCh F (cf ub ρ) p) x (Yf h κ f p x) *
        locL (q0 h κ f) p (x, v) + inCh F (cf ub ρ) p x * Rf h κ f p (x, v))| ≤ _
      have hL0 : locL (q0 h κ f) p (x, v) = c₀ * U ^ 2 := by
        rw [← hq0v, hvel]; rfl
      have hcx : inCh F (cf ub ρ) p x = (U ^ 2)⁻¹ := by
        unfold inCh; rw [hxinv]; exact hcfU
      have hR := h4 v
      rw [hHloc] at hR
      have hR2 : |Rf h κ f p (x, v)| ≤ Λ * (a ^ 2 * U ^ 2 + Λ * β ^ 2 * U ^ 4) :=
        hR.trans (mul_le_mul_of_nonneg_left hHle hΛ0)
      set y := fderiv ℝ (inCh F ρ p) x (Yf h κ f p x) with hy
      have hD : |deriv ub (ρ (γ t)) * y| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans hder
      have hw4 : fderiv ℝ (inCh F (cf ub ρ) p) x (Yf h κ f p x) * locL (q0 h κ f) p (x, v) =
          -(2 * (deriv ub (ρ (γ t)) * y) * c₀ / U) := by
        rw [hw3, hL0]
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ← hy]
        field_simp
      have hA : |fderiv ℝ (inCh F (cf ub ρ) p) x (Yf h κ f p x) * locL (q0 h κ f) p (x, v)| ≤
          2 * (a ^ 2 / U) := by
        rw [hw4, abs_neg, abs_div, abs_of_pos hUpos, abs_mul, abs_mul, ha]
        have e1 : |(2 : ℝ)| = 2 := abs_two
        rw [e1, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hUpos.le
        nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg a)]
      have hB : |inCh F (cf ub ρ) p x * Rf h κ f p (x, v)| ≤
          Λ * a ^ 2 + Λ ^ 2 * β ^ 2 * U ^ 2 := by
        rw [hcx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (U ^ 2)⁻¹)]
        refine (mul_le_mul_of_nonneg_left hR2 (by positivity)).trans (le_of_eq ?_)
        field_simp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hC := abs_add_le (fderiv ℝ (inCh F (cf ub ρ) p) x (Yf h κ f p x) *
        locL (q0 h κ f) p (x, v)) (inCh F (cf ub ρ) p x * Rf h κ f p (x, v))
      linarith

lemma energy_const {q : TangentBundle 𝓘(ℝ, F) M → ℝ} (hq : QMet q) {γ : ℝ → M} {S : ℝ}
    (hg : ∀ t ∈ Ioo (-S) S, GeoAt q γ t) {t : ℝ} (ht : t ∈ Ioo (-S) S) :
    q (velocity γ t) = q (velocity γ 0) := by
  have hd : ∀ s ∈ Ioo (-S) S, HasDerivAt (fun r ↦ q (velocity (E := F) γ r)) 0 s := by
    intro s hs
    set p := γ s with hp
    have hps : γ s ∈ (chartAt F p).source := mem_chart_source F p
    have h1 := (hq.lag p).hasDerivAt_energy (c := fun r ↦ chartAt F p (γ r)) (t := s)
      ((chartAt F p).map_source hps) (chart_curve_smooth (hg s hs).1 hps) ((hg s hs).2 p hps)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hg s hs).1.continuousAt.eventually ((chartAt F p).open_source.mem_nhds hps),
      isOpen_Ioo.mem_nhds hs] with r hr1 hr2
    rw [velocity_eq_psi p ((hg r hr2).1.mdifferentiableAt (by simp)) hr1]
    rfl
  have h0 : (0 : ℝ) ∈ Ioo (-S) S := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) ht h0

end Point

end OMA404715

end PartH3N

/-! Part H3O -/

section PartH3O

open scoped ContDiff Topology Manifold
open Set

namespace OMA404715

open OMA.S_mo_404715 (velocity LorentzMetric GeodesicallyComplete)

section Assemble

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {h : TangentBundle 𝓘(ℝ, F) M → ℝ} {κ f ρ : M → ℝ}

/-- The scalar comparison data along a geodesic, in one time direction. -/
lemma scalar_dir (hh : RMet h) (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ)
    {ub : ℝ → ℝ} (hubs : ContDiff ℝ ∞ ub) (hub0 : ∀ s, 0 < ub s)
    (hqw : QMet (qw h κ f ρ ub)) {Λ : ℕ → ℝ} (hΛ1 : ∀ n, 1 ≤ Λ n) (hΛm : Monotone Λ)
    (hGood : ∀ y, Good h κ f ρ (Λ ⌈ρ y⌉₊) y) (hub1 : ∀ s, ub s ≤ 1) (hanti : Antitone ub)
    (hsmall : ∀ s, Λ ⌈s⌉₊ * Real.exp (4 * Λ ⌈s⌉₊ ^ 3) * √(ub s) ≤ 1)
    (hder : ∀ s, |deriv ub s| * Λ ⌈s⌉₊ ≤ 1)
    {γ : ℝ → M} {S : ℝ} (hg : ∀ t ∈ Ioo (-S) S, GeoAt (qw h κ f ρ ub) γ t)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : |qw h κ f ρ ub (velocity γ 0)| = a ^ 2)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ScalarData Λ ub a S (fun t ↦ ρ (γ (σ * t))) (fun t ↦ σ * dT ρ (velocity (E := F) γ (σ * t)))
      (fun t ↦ σ * (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))))
      (fun t ↦ deriv (fun s ↦ cf ub ρ (γ s) * dT f (velocity (E := F) γ s)) (σ * t))
      (fun t ↦ f (γ (σ * t))) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ t ∈ Ico 0 S, σ * t ∈ Ioo (-S) S := by
    intro t ht
    rcases hσ with h | h
    · rw [h, one_mul]; exact ⟨by linarith [ht.1, ht.2], ht.2⟩
    · rw [h, neg_one_mul]; exact ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ σ * s) σ t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul σ
  have hpe := fun t (ht : t ∈ Ico 0 S) ↦ point_est (γ := γ) (t := σ * t) (a := a) hh hq hf hρ
    hubs hub0 hqw (hΛ1 ⌈ρ (γ (σ * t))⌉₊) (hder _)
    ((isOpen_Ioo.eventually_mem (hmem t ht)).mono fun s hs ↦ hg s hs) (hGood _)
    (by rw [energy_const hqw hg (hmem t ht)]; exact ha)
  refine ⟨hΛ1, hΛm, hub0, hub1, hanti, hsmall, ha0, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := (hasDerivAt_comp_curve hρ (hg _ (hmem t ht)).1).comp t (hlin t)
    refine h1.congr_deriv (by ring)
  · obtain ⟨-, -, -, β', hβ', -⟩ := hpe t ht
    have h1 := (hβ'.comp t (hlin t)).const_mul σ
    refine h1.congr_deriv ?_
    rw [hβ'.deriv]
    linear_combination β' * hσ2
  · have h1 := (hasDerivAt_comp_curve hf (hg _ (hmem t ht)).1).comp t (hlin t)
    refine h1.congr_deriv ?_
    have h2 := (hpe t ht).1
    linear_combination σ * h2
  · obtain ⟨p, -, -, h1, -⟩ := hGood (γ (σ * t))
    exact h1
  · have h1 := (hpe t ht).2.2.1
    have e1 : (σ * dT ρ (velocity (E := F) γ (σ * t))) ^ 2 =
        dT ρ (velocity (E := F) γ (σ * t)) ^ 2 := by
      linear_combination dT ρ (velocity (E := F) γ (σ * t)) ^ 2 * hσ2
    have e2 : (σ * (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t)))) ^ 2 =
        (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))) ^ 2 := by
      linear_combination (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))) ^ 2 * hσ2
    simp only [e1, e2]
    exact h1
  · obtain ⟨-, -, -, β', hβ', hb⟩ := hpe t ht
    have e2 : (σ * (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t)))) ^ 2 =
        (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))) ^ 2 := by
      linear_combination (cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))) ^ 2 * hσ2
    simp only [e2, hβ'.deriv]
    exact hb

/-- The a priori bound. -/
lemma apriori (hh : RMet h) (hq : QMet (q0 h κ f)) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ ρ) (hρc : ∀ r : ℝ, IsCompact {x | ρ x ≤ r})
    {ub : ℝ → ℝ} (hubs : ContDiff ℝ ∞ ub) (hub0 : ∀ s, 0 < ub s)
    (hqw : QMet (qw h κ f ρ ub)) {Λ : ℕ → ℝ} (hΛ1 : ∀ n, 1 ≤ Λ n) (hΛm : Monotone Λ)
    (hGood : ∀ y, Good h κ f ρ (Λ ⌈ρ y⌉₊) y) (hub1 : ∀ s, ub s ≤ 1) (hanti : Antitone ub)
    (hsmall : ∀ s, Λ ⌈s⌉₊ * Real.exp (4 * Λ ⌈s⌉₊ ^ 3) * √(ub s) ≤ 1)
    (hder : ∀ s, |deriv ub s| * Λ ⌈s⌉₊ ≤ 1) (v₀ : TangentBundle 𝓘(ℝ, F) M) {T : ℝ} (hT : 0 < T) :
    ∃ K : Set (TangentBundle 𝓘(ℝ, F) M), IsCompact K ∧
      ∀ (γ : ℝ → M) (S : ℝ), 0 < S → S ≤ T → velocity γ 0 = v₀ →
        (∀ t ∈ Ioo (-S) S, GeoAt (qw h κ f ρ ub) γ t) → ∀ t ∈ Ioo (-S) S, velocity γ t ∈ K := by
  set a := √|qw h κ f ρ ub v₀| with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : |qw h κ f ρ ub v₀| = a ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
  set b₀ := |cf ub ρ v₀.proj * dT f v₀| with hb₀
  have hb₀0 : 0 ≤ b₀ := abs_nonneg _
  set m := ρ v₀.proj + 1 + (b₀ + 3 * a + 1) * T with hm
  set L := Λ ⌈m⌉₊ with hL
  set B := (b₀ + √2 * a / √(ub m) ^ 3) * Real.exp (4 * L ^ 3) with hB
  obtain ⟨K, hK, hKv⟩ := exists_compact_vel hh (hρc m) (a ^ 2 + L * B ^ 2)
  refine ⟨K, hK, fun γ S hS hST hv hg ↦ ?_⟩
  have hγ0 : γ 0 = v₀.proj := congrArg Bundle.TotalSpace.proj hv
  have hae : |qw h κ f ρ ub (velocity γ 0)| = a ^ 2 := by rw [hv]; exact ha2
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t ∈ Ico 0 S, ρ (γ (σ * t)) ≤ m ∧
      |cf ub ρ (γ (σ * t)) * dT f (velocity (E := F) γ (σ * t))| ≤ B := by
    intro σ hσ t ht
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have D := scalar_dir hh hq hf hρ hubs hub0 hqw hΛ1 hΛm hGood hub1 hanti hsmall hder hg ha0
      hae hσ
    have hβ0 : |σ * (cf ub ρ (γ (σ * 0)) * dT f (velocity (E := F) γ (σ * 0)))| = b₀ := by
      rw [abs_mul, hσ1, one_mul, mul_zero, hv, hγ0]
    have hr : ∀ s ∈ Ico 0 S, ρ (γ (σ * s)) ≤ m := by
      intro s hs
      have h1 := D.r_lt s hs
      simp only [hβ0] at h1
      rw [mul_zero, hγ0] at h1
      have h2 : (b₀ + 3 * a + 1) * s ≤ (b₀ + 3 * a + 1) * T :=
        mul_le_mul_of_nonneg_left (hs.2.le.trans hST) (by positivity)
      linarith
    refine ⟨hr t ht, ?_⟩
    have h3 := D.beta_le ht (m := m) (fun s hs ↦ hr s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    simp only [hβ0] at h3
    rw [abs_mul, hσ1, one_mul] at h3
    exact h3
  have key2 : ∀ t ∈ Ioo (-S) S, ρ (γ t) ≤ m ∧
      |cf ub ρ (γ t) * dT f (velocity (E := F) γ t)| ≤ B := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · have := key 1 (Or.inl rfl) t ⟨h0, ht.2⟩
      simpa using this
    · have := key (-1) (Or.inr rfl) (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa using this
  intro t ht
  obtain ⟨h1, h2⟩ := key2 t ht
  refine hKv _ h1 ?_
  have hpe := (point_est (γ := γ) (t := t) (a := a) hh hq hf hρ
    hubs hub0 hqw (hΛ1 ⌈ρ (γ t)⌉₊) (hder _)
    ((isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ hg s hs) (hGood _)
    (by rw [energy_const hqw hg ht]; exact hae)).2.1
  refine hpe.trans ?_
  have hU0 := hub0 (ρ (γ t))
  have hU1 := hub1 (ρ (γ t))
  have hΛL : Λ ⌈ρ (γ t)⌉₊ ≤ L := hΛm (Nat.ceil_mono h1)
  have hΛ0 : 0 ≤ Λ ⌈ρ (γ t)⌉₊ := by linarith [hΛ1 ⌈ρ (γ t)⌉₊]
  have e1 : a ^ 2 * ub (ρ (γ t)) ^ 2 ≤ a ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg a) (pow_le_one₀ hU0.le hU1)
  have e2 : (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have e3 : Λ ⌈ρ (γ t)⌉₊ * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 *
      ub (ρ (γ t)) ^ 4 ≤ L * B ^ 2 := by
    have h3 : Λ ⌈ρ (γ t)⌉₊ * (cf ub ρ (γ t) * dT f (velocity (E := F) γ t)) ^ 2 ≤ L * B ^ 2 :=
      mul_le_mul hΛL e2 (sq_nonneg _) (hΛ0.trans hΛL)
    exact (mul_le_of_le_one_right (mul_nonneg hΛ0 (sq_nonneg _))
      (pow_le_one₀ hU0.le hU1)).trans h3
  linarith

end Assemble

theorem complete_of_function {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ f)
    (hdf : ∀ x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ g : LorentzMetric F M, GeodesicallyComplete g := by
  obtain ⟨h, hh⟩ := exists_rmet (F := F) (M := M)
  obtain ⟨κ, hκ, hκf⟩ := exists_kappa hh hf hdf
  obtain ⟨ρ, hρ, hρc⟩ := exists_proper (F := F) (M := M)
  have hq : QMet (q0 h κ f) := by
    have h1 := (exists_lorentz hh hf hκ hκf (w := fun _ ↦ 1) contMDiff_const
      (fun _ ↦ one_pos)).1
    simp only [one_mul] at h1
    exact h1
  obtain ⟨Λ, hΛ1, hΛm, hGood⟩ := exists_const hh hq hf hκ hρ hρc
  set E : ℕ → ℝ := fun n ↦ Λ n * Real.exp (4 * Λ n ^ 3) with hE
  have hEΛ : ∀ n, Λ n ≤ E n := by
    intro n
    have h1 := hΛ1 n
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
  have hE1 : ∀ n, 1 ≤ E n := fun n ↦ (hΛ1 n).trans (hEΛ n)
  have hEm : Monotone E := by
    intro i j hij
    have h1 := hΛ1 i
    have h2 := hΛm hij
    refine mul_le_mul h2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    have := pow_le_pow_left₀ (by linarith : 0 ≤ Λ i) h2 3
    linarith
  obtain ⟨ub, hubs, hub0, hubb, hanti, hubd⟩ := exists_decay (b := fun n ↦ (E n ^ 2)⁻¹)
    (fun n ↦ inv_pos.2 (pow_pos (by linarith [hE1 n]) 2))
    (fun n ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (hE1 n)))
    (fun i j hij ↦ inv_anti₀ (pow_pos (by linarith [hE1 i]) 2)
      (pow_le_pow_left₀ (by linarith [hE1 i]) (hEm hij) 2))
  have hub1 : ∀ s, ub s ≤ 1 := fun s ↦
    (hubb s).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (hE1 _)))
  have hsmall : ∀ s, Λ ⌈s⌉₊ * Real.exp (4 * Λ ⌈s⌉₊ ^ 3) * √(ub s) ≤ 1 := by
    intro s
    have h1 := hE1 ⌈s⌉₊
    have h2 : √(ub s) ≤ (E ⌈s⌉₊)⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [inv_pow]
      exact hubb s
    have h3 : E ⌈s⌉₊ * √(ub s) ≤ E ⌈s⌉₊ * (E ⌈s⌉₊)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    rwa [mul_inv_cancel₀ (by linarith)] at h3
  have hder : ∀ s, |deriv ub s| * Λ ⌈s⌉₊ ≤ 1 := by
    intro s
    have h1 := hE1 ⌈s⌉₊
    have h2 := hΛ1 ⌈s⌉₊
    have h3 : |deriv ub s| * Λ ⌈s⌉₊ ≤ (E ⌈s⌉₊ ^ 2)⁻¹ * E ⌈s⌉₊ ^ 2 := by
      refine mul_le_mul (hubd s) ?_ (by linarith) (by positivity)
      nlinarith [hEΛ ⌈s⌉₊]
    rwa [inv_mul_cancel₀ (by positivity)] at h3
  have hcfs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (cf ub ρ) := by
    have e1 : ContDiff ℝ ∞ fun s ↦ (ub s ^ 2)⁻¹ :=
      (hubs.pow 2).inv fun s ↦ (pow_pos (hub0 s) 2).ne'
    exact e1.comp_contMDiff hρ
  obtain ⟨hqw', g, hgq⟩ := exists_lorentz hh hf hκ hκf hcfs
    (fun x ↦ inv_pos.2 (pow_pos (hub0 _) 2))
  have hqw : QMet (qw h κ f ρ ub) := hqw'
  have hgq' : g.quadratic = qw h κ f ρ ub := hgq
  refine ⟨g, fun v₀ ↦ ?_⟩
  obtain ⟨γ, h0, hγ⟩ := exists_global_geo hqw v₀ fun T hT ↦
    apriori hh hq hf hρ hρc hubs hub0 hqw hΛ1 hΛm hGood hub1 hanti hsmall hder v₀ hT
  exact ⟨γ, isGeodesic_of_geoAt (by rw [hgq']; exact hqw) (by rw [hgq']; exact hγ), h0⟩

end OMA404715

end PartH3O

theorem OMA.solution : OMA.R_mo_404715_R1.H3 := by
  intro n M _ _ _ _ _ _ hf
  obtain ⟨f, hf, hdf⟩ := hf
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
  exact OMA404715.complete_of_function hf hdf

import OMAStatements.S_mo_315094
import Mathlib
-- Credit: @pankajarm
-- Proof that the formalized statement holds: (a) alpha = inner with X; (b) rotation-dilation
-- field on R^3 is not geodesible (loop integral argument); (c) no parallel field on round S^3.

open scoped Manifold ContDiff
open Set

namespace OMA.X351B

open OMA.S_mo_315094

theorem partA : OrdinarySecondQuestion := by
  intro n k M _ _ _ f X hf hX hO
  refine ⟨fun p => innerSL ℝ (X p), ?_, ?_, ?_⟩
  · exact ((innerSL ℝ : Space k →L[ℝ] Space k →L[ℝ] ℝ).contMDiff.comp hX.1).contMDiffOn
  · intro p hp
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 hp
    positivity
  · intro p hp u v huv
    have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, Space k →L[ℝ] ℝ) (fun p => innerSL ℝ (X p)) p
        ((innerSL ℝ : Space k →L[ℝ] Space k →L[ℝ] ℝ).comp (Inclusion (n := n) X p)) :=
      (innerSL ℝ : Space k →L[ℝ] Space k →L[ℝ] ℝ).hasMFDerivAt.comp p
        (hX.1.mdifferentiableAt (by simp)).hasMFDerivAt
    simp only [CovectorDerivative, hd.mfderiv, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    rw [hO p u v, ← huv, hO p v u]

end OMA.X351B

namespace OMA.X351C

open OMA.S_mo_315094

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : E4) 1

instance fact4 : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- great circle -/
noncomputable def gc (p u : E4) (t : ℝ) : E4 := Real.cos t • p + Real.sin t • u
noncomputable def gcd (p u : E4) (t : ℝ) : E4 := (-Real.sin t) • p + Real.cos t • u

theorem gc_hasDerivAt (p u : E4) (t : ℝ) : HasDerivAt (gc p u) (gcd p u t) t := by
  unfold gc gcd
  exact ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const u)

theorem gcd_hasDerivAt (p u : E4) (t : ℝ) : HasDerivAt (gcd p u) (-gc p u t) t := by
  unfold gc gcd
  have h1 : HasDerivAt (fun y => (-Real.sin y) • p + Real.cos y • u)
      ((-Real.cos t) • p + (-Real.sin t) • u) t :=
    ((Real.hasDerivAt_sin t).neg.smul_const p).add ((Real.hasDerivAt_cos t).smul_const u)
  convert h1 using 1
  module

theorem gc_norm {p u : E4} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0) (t : ℝ) :
    ‖gc p u t‖ = 1 := by
  have h : ‖gc p u t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold gc
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hp, hu, hpu, real_inner_comm p u, RCLike.conj_to_real]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h0 := norm_nonneg (gc p u t)
  nlinarith

theorem gcd_norm {p u : E4} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0) (t : ℝ) :
    ‖gcd p u t‖ = 1 := by
  have h : ‖gcd p u t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold gcd
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hp, hu, hpu, real_inner_comm p u, RCLike.conj_to_real]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h0 := norm_nonneg (gcd p u t)
  nlinarith

theorem gcd_inner_self {p u : E4} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0)
    (t : ℝ) : inner ℝ (gcd p u t) (gcd p u t) = 1 := by
  rw [real_inner_self_eq_norm_sq, gcd_norm hp hu hpu]; norm_num

/-- the ODE vector field -/
noncomputable def vf (p u : E4) (t : ℝ) (y : E4) : E4 := (-inner ℝ y (gcd p u t)) • gc p u t

theorem vf_lip {p u : E4} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0) (t : ℝ) :
    LipschitzWith 1 (vf p u t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  unfold vf
  rw [← sub_smul, norm_smul, gc_norm hp hu hpu, mul_one, ← neg_sub', ← inner_sub_left,
    Real.norm_eq_abs, abs_neg]
  have := abs_real_inner_le_norm (x - y) (gcd p u t)
  rw [gcd_norm hp hu hpu, mul_one] at this
  simpa using this


theorem gc_mem {p u : E4} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0) (t : ℝ) :
    gc p u t ∈ Metric.sphere (0 : E4) 1 :=
  mem_sphere_zero_iff_norm.2 (gc_norm hp hu hpu t)

theorem gc_contDiff (p u : E4) : ContDiff ℝ ∞ (gc p u) := by
  unfold gc
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

section Field

variable (X : S3 → E4) (hX : SmoothField (n := 3) (M := S3) (Subtype.val : S3 → E4) X)
  (hO : Orthonormal (n := 3) (M := S3) (Subtype.val : S3 → E4) X)
include hX

omit hX in
theorem range_incl (q : S3) :
    (Inclusion (n := 3) (Subtype.val : S3 → E4) q).range = (ℝ ∙ (q : E4))ᗮ :=
  range_mfderiv_coe_sphere (n := 3) q

theorem tang (q : S3) : inner ℝ (q : E4) (X q) = 0 := by
  have h := hX.2 q
  rw [range_incl] at h
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

omit hX in
include hO in
theorem normal (q : S3) (w : TangentSpace (𝓡 3) q) :
    ∃ a : ℝ, Inclusion (n := 3) X q w = a • (q : E4) := by
  have hmem : Inclusion (n := 3) X q w ∈ (ℝ ∙ (q : E4))ᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [← range_incl] at hu
    obtain ⟨v, rfl⟩ := hu
    exact hO q w v
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  exact ⟨a, ha.symm⟩

theorem curve_deriv (c : ℝ → E4) (hcd : ContDiff ℝ ∞ c) (hc : ∀ t, c t ∈ Metric.sphere (0 : E4) 1)
    (t : ℝ) : ∃ w : TangentSpace (𝓡 3) (Set.codRestrict c _ hc t),
      HasDerivAt (fun t => X (Set.codRestrict c _ hc t))
        (Inclusion (n := 3) X (Set.codRestrict c _ hc t) w) t := by
  have hcS : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (Set.codRestrict c _ hc) :=
    (contMDiff_iff_contDiff.2 hcd).codRestrict_sphere hc
  have h1 := (hX.1.mdifferentiableAt (x := Set.codRestrict c _ hc t) (by simp)).hasMFDerivAt
  have h2 := (hcS.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  have h3 := h1.comp t h2
  rw [hasMFDerivAt_iff_hasFDerivAt] at h3
  exact ⟨_, HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := E4) h3⟩

include hO in
theorem ode_deriv (p : S3) {u : E4} (hu : ‖u‖ = 1) (hpu : inner ℝ (p : E4) u = 0) (t : ℝ) :
    HasDerivAt (fun t => X (Set.codRestrict (gc p u) _ (gc_mem (norm_eq_of_mem_sphere p) hu hpu) t))
      (vf p u t (X (Set.codRestrict (gc p u) _ (gc_mem (norm_eq_of_mem_sphere p) hu hpu) t))) t := by
  have hp : ‖(p : E4)‖ = 1 := norm_eq_of_mem_sphere p
  have hc := gc_mem hp hu hpu
  obtain ⟨w, hw⟩ := curve_deriv X hX (gc p u) (gc_contDiff p u) hc t
  obtain ⟨a, ha⟩ := normal X hO (Set.codRestrict (gc p u) _ hc t) w
  rw [ha] at hw
  have hz := (gc_hasDerivAt (p : E4) u t).inner ℝ hw
  have h0 : HasDerivAt (fun t => inner ℝ (gc (p : E4) u t)
      (X (Set.codRestrict (gc p u) _ hc t))) 0 t := by
    have : (fun t => inner ℝ (gc (p : E4) u t) (X (Set.codRestrict (gc p u) _ hc t)))
        = fun _ => (0 : ℝ) := funext fun s => tang X hX (Set.codRestrict (gc p u) _ hc s)
    rw [this]; exact hasDerivAt_const _ _
  have hu' := hz.unique h0
  have hcn : inner ℝ (gc (p : E4) u t) (gc (p : E4) u t) = 1 := by
    rw [real_inner_self_eq_norm_sq, gc_norm hp hu hpu]; norm_num
  have hcoe : ((Set.codRestrict (gc p u) _ hc t : S3) : E4) = gc p u t := rfl
  rw [hcoe, inner_smul_right, hcn, mul_one] at hu'
  convert hw using 1
  unfold vf
  rw [hcoe, real_inner_comm]
  congr 1
  linarith

end Field

noncomputable def north : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem euler_S3 : EulerZero S3 := by
  refine ⟨2, ![0, 3], ![{north}, {north}ᶜ], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have : Unique (Space 0) := ⟨⟨0⟩, fun y => by ext i; exact i.elim0⟩
      exact ⟨Homeomorph.homeomorphOfUnique (Space 0) ({north} : Set S3)⟩
    · refine ⟨?_⟩
      have e1 := (stereographic' 3 north).toHomeomorphSourceTarget
      have e2 := (e1.trans (Homeomorph.setCongr (stereographic'_target north))).trans
        (Homeomorph.Set.univ _)
      exact ((Homeomorph.setCongr (stereographic'_source north)).symm.trans e2).symm
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : x = north
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · intro i
    fin_cases i
    · convert (isClosed_singleton (x := north)) using 1
      ext x
      simp only [mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hx⟩
        fin_cases j
        · simpa using hx
        · exact absurd hj (by decide)
      · intro hx
        exact ⟨0, le_rfl, by simp [hx]⟩
    · convert isClosed_univ using 1
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases h : x = north
      · exact ⟨0, by decide, by simp [h]⟩
      · exact ⟨1, le_rfl, by simp [h]⟩
  · simp [Fin.sum_univ_two]

theorem embedded_S3 : Embedded (n := 3) (Subtype.val : S3 → E4) :=
  ⟨Topology.IsEmbedding.subtypeVal, contMDiff_coe_sphere, fun p => mfderiv_coe_sphere_injective p⟩

theorem exists_perp (a b : E4) : ∃ u : E4, ‖u‖ = 1 ∧ inner ℝ a u = 0 ∧ inner ℝ b u = 0 := by
  set K : Submodule ℝ E4 := Submodule.span ℝ (Set.range ![a, b])
  have hK : Module.finrank ℝ K ≤ 2 := by
    exact (finrank_range_le_card (R := ℝ) ![a, b]).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have h4 : Module.finrank ℝ E4 = 4 := by simp
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha : inner ℝ a x = 0 :=
    (Submodule.mem_orthogonal K x).1 hx a (Submodule.subset_span ⟨0, rfl⟩)
  have hb : inner ℝ b x = 0 :=
    (Submodule.mem_orthogonal K x).1 hx b (Submodule.subset_span ⟨1, rfl⟩)
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  · rw [inner_smul_right, ha, mul_zero]
  · rw [inner_smul_right, hb, mul_zero]

theorem partC : ¬ FirstQuestion := by
  intro H
  obtain ⟨X, hX, hO, hne⟩ := H 3 4 S3 Subtype.val embedded_S3 euler_S3
  set p : S3 := north
  have hp : ‖(p : E4)‖ = 1 := norm_eq_of_mem_sphere p
  set x := X p with hxdef
  have hx0 : x ≠ 0 := hne p
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpx : inner ℝ (p : E4) x = 0 := tang X hX p
  obtain ⟨u, hu, hpu, hxu⟩ := exists_perp (p : E4) x
  set e : E4 := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hpe : inner ℝ (p : E4) e = 0 := by rw [inner_smul_right, hpx, mul_zero]
  have hxe : ‖x‖ • e = x := by
    simp only [e, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  -- first curve
  have hc1 := gc_mem hp hu hpu
  have hc2 := gc_mem hp he hpe
  have E1 := ODE_solution_unique (a := 0) (b := Real.pi) (vf_lip hp hu hpu)
    (f := fun t => X (Set.codRestrict (gc p u) _ hc1 t)) (g := fun _ => x)
    (fun t _ => (ode_deriv X hX hO p hu hpu t).continuousAt.continuousWithinAt)
    (fun t _ => (ode_deriv X hX hO p hu hpu t).hasDerivWithinAt)
    continuousOn_const
    (fun t _ => by
      have h0 : vf p u t x = 0 := by
        unfold vf gcd
        have hxp : inner ℝ x (p : E4) = 0 := by rw [real_inner_comm]; exact hpx
        rw [inner_add_right, inner_smul_right, inner_smul_right, hxp, hxu]
        simp
      rw [h0]; exact (hasDerivAt_const _ _).hasDerivWithinAt)
    (by
      show X _ = x
      congr 1
      apply Subtype.ext
      simp [gc])
  have E2 := ODE_solution_unique (a := 0) (b := Real.pi) (vf_lip hp he hpe)
    (f := fun t => X (Set.codRestrict (gc p e) _ hc2 t)) (g := fun t => ‖x‖ • gcd p e t)
    (fun t _ => (ode_deriv X hX hO p he hpe t).continuousAt.continuousWithinAt)
    (fun t _ => (ode_deriv X hX hO p he hpe t).hasDerivWithinAt)
    (fun t _ => ((gcd_hasDerivAt (p : E4) e t).const_smul ‖x‖).continuousAt.continuousWithinAt)
    (fun t _ => by
      have h0 : vf p e t (‖x‖ • gcd p e t) = ‖x‖ • (-gc p e t) := by
        unfold vf
        rw [inner_smul_left, gcd_inner_self hp he hpe]
        simp
      rw [h0]; exact ((gcd_hasDerivAt (p : E4) e t).const_smul ‖x‖).hasDerivWithinAt)
    (by
      show X _ = ‖x‖ • gcd p e 0
      simp only [gcd, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add]
      rw [hxe]
      congr 1
      apply Subtype.ext
      simp [gc])
  have hpi : Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have r1 := E1 hpi
  have r2 := E2 hpi
  simp only at r1 r2
  have hsame : Set.codRestrict (gc p u) _ hc1 Real.pi = Set.codRestrict (gc p e) _ hc2 Real.pi := by
    apply Subtype.ext
    simp [gc]
  rw [hsame, r2] at r1
  simp only [gcd, Real.sin_pi, Real.cos_pi, neg_zero, zero_smul, zero_add, neg_one_smul,
    smul_neg, hxe] at r1
  have : x = 0 := by
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← r1]; simp
    simpa using h2
  exact hx0 this

end OMA.X351C

namespace OMA.X351D

theorem loop_const {l r : ℝ} (φ φs ψ : ℝ → ℝ → ℝ)
    (hφ : ∀ s ∈ Ioo l r, ∀ t, HasDerivAt (fun s => φ s t) (φs s t) s)
    (hψ : ∀ s ∈ Ioo l r, ∀ t, HasDerivAt (fun t => ψ s t) (φs s t) t)
    (hcont : ContinuousOn (Function.uncurry φs) (Ioo l r ×ˢ univ))
    (hφc : ∀ s ∈ Ioo l r, Continuous (φ s))
    (hper : ∀ s ∈ Ioo l r, ψ s (2 * Real.pi) = ψ s 0)
    {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), φ a t = ∫ t in (0 : ℝ)..(2 * Real.pi), φ b t := by
  have hφsc : ∀ s ∈ Ioo l r, Continuous (φs s) := by
    intro s hs
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : ContinuousAt (Function.uncurry φs) (s, t) :=
      hcont.continuousAt (prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) Filter.univ_mem)
    exact h1.comp (f := fun t => (s, t)) (by fun_prop)
  have hderiv : ∀ s ∈ Ioo l r, HasDerivAt (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), φ s t)
      (∫ t in (0 : ℝ)..(2 * Real.pi), φs s t) s := by
    intro s0 hs0
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, Metric.closedBall s0 δ ⊆ Ioo l r := by
      obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_Ioo s0 hs0
      exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans h⟩
    have hK : IsCompact (Metric.closedBall s0 δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall s0 δ).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hcont.mono (prod_mono hball (subset_univ _)))
    have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (F := φ) (F' := φs) (x₀ := s0) (s := Metric.closedBall s0 δ) (bound := fun _ => C)
      (Metric.closedBall_mem_nhds s0 hδ)
      (by
        filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with s hs
        exact (hφc s hs).aestronglyMeasurable)
      ((hφc s0 hs0).intervalIntegrable _ _)
      ((hφsc s0 hs0).aestronglyMeasurable)
      (by
        refine MeasureTheory.ae_of_all _ (fun t ht s hs => ?_)
        have ht' : t ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          have := uIoc_subset_uIcc ht
          rwa [uIcc_of_le (by positivity)] at this
        exact hC (s, t) ⟨hs, ht'⟩)
      intervalIntegrable_const
      (MeasureTheory.ae_of_all _ (fun t _ s hs => hφ s (hball hs) t))
    exact this.2
  have hzero : ∀ s ∈ Ioo l r, ∫ t in (0 : ℝ)..(2 * Real.pi), φs s t = 0 := by
    intro s hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ s hs t)
      ((hφsc s hs).intervalIntegrable _ _), hper s hs, sub_self]
  exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by simp only [Pi.zero_apply]; rw [(hderiv s hs).deriv, hzero s hs]) ha hb


open OMA.S_mo_315094

noncomputable def ee (i : Fin 3) : Space 3 := EuclideanSpace.single i 1

noncomputable def Xl : Space 3 →L[ℝ] Space 3 :=
  (-(EuclideanSpace.proj (1 : Fin 3) : Space 3 →L[ℝ] ℝ)).smulRight (ee 0)
    + (EuclideanSpace.proj (0 : Fin 3) : Space 3 →L[ℝ] ℝ).smulRight (ee 1)
    + (EuclideanSpace.proj (2 : Fin 3) : Space 3 →L[ℝ] ℝ).smulRight (ee 2)

theorem Xl_apply (u : Space 3) : Xl u = (-u 1) • ee 0 + u 0 • ee 1 + u 2 • ee 2 := by
  simp [Xl]

noncomputable def PP (R z t : ℝ) : Space 3 :=
  (R * Real.cos t) • ee 0 + (R * Real.sin t) • ee 1 + z • ee 2

noncomputable def TT (R t : ℝ) : Space 3 := (-(R * Real.sin t)) • ee 0 + (R * Real.cos t) • ee 1

theorem Xl_PP (R z t : ℝ) : Xl (PP R z t) = TT R t + z • ee 2 := by
  rw [Xl_apply]
  simp [PP, TT, ee]

theorem inner_Xl (u v : Space 3) : inner ℝ (Xl u) (Xl v) = inner ℝ u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Xl_apply, ee]
  simp
  ring

theorem norm_Xl (u : Space 3) : ‖Xl u‖ = ‖u‖ := by
  have h := inner_Xl u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have := norm_nonneg (Xl u)
  have := norm_nonneg u
  nlinarith

theorem Xl_ne {u : Space 3} : Xl u ≠ 0 ↔ u ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_Xl, norm_ne_zero_iff]

theorem PP_ne {R z t : ℝ} (hR : R ≠ 0) : PP R z t ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Space 3 => v 0) h
  have h1 := congrArg (fun v : Space 3 => v 1) h
  simp [PP, ee] at h0 h1
  rcases h0 with h0 | h0
  · exact hR h0
  rcases h1 with h1 | h1
  · exact hR h1
  nlinarith [Real.sin_sq_add_cos_sq t]


theorem cont_slice {l r : ℝ} {F : ℝ → ℝ → ℝ} (h : ContinuousOn (Function.uncurry F) (Ioo l r ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo l r) : Continuous (F s) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : ContinuousAt (Function.uncurry F) (s, t) :=
    h.continuousAt (prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) Filter.univ_mem)
  exact h1.comp (f := fun t => (s, t)) (by fun_prop)

section Fam

variable (α : Space 3 → (Space 3 →L[ℝ] ℝ)) (hα : ContDiffOn ℝ ∞ α {p | p ≠ 0})
  (hcl : ∀ p : Space 3, p ≠ 0 → ∀ v, fderiv ℝ α p (Xl p) v = fderiv ℝ α p v (Xl p))
include hα hcl

theorem family {l r : ℝ} (Γ Γs Γt Γst : ℝ → ℝ → Space 3)
    (hΓs : ∀ s t, HasDerivAt (fun s => Γ s t) (Γs s t) s)
    (hΓt : ∀ s t, HasDerivAt (fun t => Γ s t) (Γt s t) t)
    (hΓts : ∀ s t, HasDerivAt (fun s => Γt s t) (Γst s t) s)
    (hΓst : ∀ s t, HasDerivAt (fun t => Γs s t) (Γst s t) t)
    (c1 : Continuous (Function.uncurry Γ)) (c2 : Continuous (Function.uncurry Γs))
    (c3 : Continuous (Function.uncurry Γt)) (c4 : Continuous (Function.uncurry Γst))
    (hne : ∀ s ∈ Ioo l r, ∀ t, Γ s t ≠ 0)
    (hX : ∀ s ∈ Ioo l r, ∀ t, ∃ c : ℝ, Xl (Γ s t) = Γt s t + c • Γs s t)
    (hper1 : ∀ s, Γ s (2 * Real.pi) = Γ s 0) (hper2 : ∀ s, Γs s (2 * Real.pi) = Γs s 0)
    {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), α (Γ a t) (Γt a t)
      = ∫ t in (0 : ℝ)..(2 * Real.pi), α (Γ b t) (Γt b t) := by
  have hU : IsOpen {p : Space 3 | p ≠ 0} := isOpen_ne
  have hfd : ∀ p : Space 3, p ≠ 0 → HasFDerivAt α (fderiv ℝ α p) p := fun p hp =>
    ((hα.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hfdc : ContinuousOn (fderiv ℝ α) {p | p ≠ 0} := hα.continuousOn_fderiv_of_isOpen hU (by simp)
  have hαc : ContinuousOn α {p | p ≠ 0} := hα.continuousOn
  have hmaps : MapsTo (Function.uncurry Γ) (Ioo l r ×ˢ univ) {p | p ≠ 0} :=
    fun q hq => hne q.1 hq.1 q.2
  have hsym : ∀ s ∈ Ioo l r, ∀ t, fderiv ℝ α (Γ s t) (Γs s t) (Γt s t)
      = fderiv ℝ α (Γ s t) (Γt s t) (Γs s t) := by
    intro s hs t
    obtain ⟨c, hc⟩ := hX s hs t
    have h1 := hcl (Γ s t) (hne s hs t) (Γs s t)
    rw [hc] at h1
    have h2 : Γt s t = (Γt s t + c • Γs s t) - c • Γs s t := by abel
    set L := fderiv ℝ α (Γ s t)
    rw [h2, map_sub, map_sub, map_smul, map_smul]
    simp only [sub_apply, smul_apply, map_add, add_apply, map_smul] at h1 ⊢
    rw [← h1]
  have hcont : ContinuousOn (Function.uncurry (fun s t => fderiv ℝ α (Γ s t) (Γs s t) (Γt s t)
      + α (Γ s t) (Γst s t))) (Ioo l r ×ˢ univ) := by
    have A : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ α (Γ q.1 q.2)) (Ioo l r ×ˢ univ) :=
      hfdc.comp c1.continuousOn hmaps
    have B : ContinuousOn (fun q : ℝ × ℝ => α (Γ q.1 q.2)) (Ioo l r ×ˢ univ) :=
      hαc.comp c1.continuousOn hmaps
    exact ((A.clm_apply c2.continuousOn).clm_apply c3.continuousOn).add
      (B.clm_apply c4.continuousOn)
  have hφc : ContinuousOn (Function.uncurry (fun s t => α (Γ s t) (Γt s t))) (Ioo l r ×ˢ univ) := by
    have B : ContinuousOn (fun q : ℝ × ℝ => α (Γ q.1 q.2)) (Ioo l r ×ˢ univ) :=
      hαc.comp c1.continuousOn hmaps
    exact B.clm_apply c3.continuousOn
  refine loop_const (fun s t => α (Γ s t) (Γt s t))
    (fun s t => fderiv ℝ α (Γ s t) (Γs s t) (Γt s t) + α (Γ s t) (Γst s t))
    (fun s t => α (Γ s t) (Γs s t)) ?_ ?_ hcont (fun s hs => cont_slice hφc hs) ?_ ha hb
  · intro s hs t
    have h1 : HasDerivAt (fun s => α (Γ s t)) (fderiv ℝ α (Γ s t) (Γs s t)) s :=
      (hfd _ (hne s hs t)).comp_hasDerivAt s (hΓs s t)
    exact h1.clm_apply (hΓts s t)
  · intro s hs t
    have h1 : HasDerivAt (fun t => α (Γ s t)) (fderiv ℝ α (Γ s t) (Γt s t)) t :=
      (hfd _ (hne s hs t)).comp_hasDerivAt t (hΓt s t)
    rw [hsym s hs t]
    exact h1.clm_apply (hΓst s t)
  · intro s _
    simp only [hper1, hper2]

end Fam


noncomputable def UR (t : ℝ) : Space 3 := Real.cos t • ee 0 + Real.sin t • ee 1
noncomputable def VR (t : ℝ) : Space 3 := (-Real.sin t) • ee 0 + Real.cos t • ee 1

theorem PP_t (R z t : ℝ) : HasDerivAt (fun t => PP R z t) (TT R t) t := by
  have h : HasDerivAt (fun t => PP R z t)
      ((R * -Real.sin t) • ee 0 + (R * Real.cos t) • ee 1) t := by
    unfold PP
    exact ((((Real.hasDerivAt_cos t).const_mul R).smul_const (ee 0)).add
      (((Real.hasDerivAt_sin t).const_mul R).smul_const (ee 1))).add_const (z • ee 2)
  refine h.congr_deriv ?_
  simp only [TT, mul_neg]

theorem PP_R (R z t : ℝ) : HasDerivAt (fun R => PP R z t) (UR t) R := by
  have h : HasDerivAt (fun R => PP R z t)
      ((1 * Real.cos t) • ee 0 + (1 * Real.sin t) • ee 1) R := by
    unfold PP
    exact ((((hasDerivAt_id' R).mul_const (Real.cos t)).smul_const (ee 0)).add
      (((hasDerivAt_id' R).mul_const (Real.sin t)).smul_const (ee 1))).add_const (z • ee 2)
  refine h.congr_deriv ?_
  simp only [UR, one_mul]

theorem PP_z (R z t : ℝ) : HasDerivAt (fun z => PP R z t) (ee 2) z := by
  have h : HasDerivAt (fun z => PP R z t) ((1 : ℝ) • ee 2) z := by
    unfold PP
    exact ((hasDerivAt_id' z).smul_const (ee 2)).const_add
      ((R * Real.cos t) • ee 0 + (R * Real.sin t) • ee 1)
  refine h.congr_deriv ?_
  simp only [one_smul]

theorem TT_R (R t : ℝ) : HasDerivAt (fun R => TT R t) (VR t) R := by
  have h : HasDerivAt (fun R => TT R t)
      ((-(1 * Real.sin t)) • ee 0 + (1 * Real.cos t) • ee 1) R := by
    unfold TT
    exact (((hasDerivAt_id' R).mul_const (Real.sin t)).neg.smul_const (ee 0)).add
      (((hasDerivAt_id' R).mul_const (Real.cos t)).smul_const (ee 1))
  refine h.congr_deriv ?_
  simp only [VR, one_mul]

theorem UR_t (t : ℝ) : HasDerivAt UR (VR t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (ee 0)).add
    ((Real.hasDerivAt_sin t).smul_const (ee 1))
  unfold UR VR
  exact h

theorem PP_per (R z : ℝ) : PP R z (2 * Real.pi) = PP R z 0 := by simp [PP]
theorem UR_per : UR (2 * Real.pi) = UR 0 := by simp [UR]

theorem norm_ee (i : Fin 3) : ‖ee i‖ = 1 := by simp [ee]

theorem norm_two_le (a b : ℝ) : ‖a • ee 0 + b • ee 1‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_ee, norm_ee, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

theorem partB : ¬ SecondQuestion := by
  intro H
  have hemb : Embedded (n := 3) (id : Space 3 → Space 3) :=
    ⟨Topology.IsEmbedding.id, contMDiff_id, fun p => by
      simp only [Inclusion, mfderiv_id]; exact fun a b h => h⟩
  have hIncl : ∀ p : Space 3, Inclusion (n := 3) (id : Space 3 → Space 3) p
      = ContinuousLinearMap.id ℝ (Space 3) := fun p => by simp only [Inclusion, mfderiv_id]; rfl
  have hInclX : ∀ p : Space 3, Inclusion (n := 3) (⇑Xl) p = Xl := fun p => by
    simp only [Inclusion]; exact Xl.mfderiv_eq
  have hI1 : ∀ (p : Space 3) (v : TangentSpace (𝓡 3) p),
      Inclusion (n := 3) (id : Space 3 → Space 3) p v = v := fun p v =>
    DFunLike.congr_fun (hIncl p) v
  have hI2 : ∀ (p : Space 3) (v : TangentSpace (𝓡 3) p),
      Inclusion (n := 3) (⇑Xl) p v = Xl v := fun p v =>
    DFunLike.congr_fun (hInclX p) v
  have hsm : SmoothField (n := 3) (id : Space 3 → Space 3) ⇑Xl :=
    ⟨Xl.contMDiff, fun p => by rw [hIncl]; exact ⟨Xl p, rfl⟩⟩
  have hgen : Generalized (n := 3) (id : Space 3 → Space 3) ⇑Xl := by
    refine ⟨2, fun p => ⟨⇑Xl, fun u => by rw [hIncl]; exact ⟨Xl u, rfl⟩, fun u v => ?_,
      fun u v => ?_⟩⟩
    · rw [hI2, sub_self, inner_zero_left]
    · rw [hI1, hI1]
      have := inner_Xl (u : Space 3) (v : Space 3)
      erw [this]; ring
  obtain ⟨α, hα0, hpos, hcl0⟩ := H 3 3 (Space 3) id (⇑Xl) hemb hsm hgen
  have hset : {p : Space 3 | Xl p ≠ 0} = {p | p ≠ 0} := by
    ext p; exact Xl_ne
  have hα : ContDiffOn ℝ ∞ α {p : Space 3 | p ≠ 0} := by
    rw [← hset]; exact contMDiffOn_iff_contDiffOn.1 hα0
  have hcl : ∀ p : Space 3, p ≠ 0 → ∀ v, fderiv ℝ α p (Xl p) v = fderiv ℝ α p v (Xl p) := by
    intro p hp v
    have h := hcl0 p (Xl_ne.2 hp) (Xl p) v (hI1 p _)
    simp only [CovectorDerivative, mfderiv_eq_fderiv] at h
    refine Eq.trans ?_ h
    exact congrArg (fderiv ℝ α p (Xl p)) (hI1 p v).symm
  have hU : IsOpen {p : Space 3 | p ≠ 0} := isOpen_ne
  have hαc : ContinuousOn α {p | p ≠ 0} := hα.continuousOn
  have hcontκ : ∀ R z : ℝ, R ≠ 0 → Continuous (fun t => α (PP R z t) (TT R t)) := by
    intro R z hR
    have h1 : Continuous (fun t => PP R z t) := by unfold PP; fun_prop
    have h2 : Continuous (fun t => TT R t) := by unfold TT; fun_prop
    have h3 : Continuous (fun t => α (PP R z t)) :=
      hαc.comp_continuous h1 (fun t => PP_ne hR)
    exact h3.clm_apply h2
  set κ : ℝ → ℝ → ℝ := fun R z => ∫ t in (0 : ℝ)..(2 * Real.pi), α (PP R z t) (TT R t)
    with hκ
  -- family A
  have hA : ∀ R : ℝ, R ≠ 0 → κ R 0 = κ R 1 := by
    intro R hR
    exact family α hα hcl (l := -1) (r := 2) (fun s t => PP R s t) (fun _ _ => ee 2)
      (fun _ t => TT R t) (fun _ _ => 0)
      (fun s t => PP_z R s t) (fun s t => PP_t R s t) (fun s t => hasDerivAt_const _ _)
      (fun s t => hasDerivAt_const _ _)
      (by unfold PP; fun_prop) continuous_const (by unfold TT; fun_prop) continuous_const
      (fun s _ t => PP_ne hR) (fun s _ t => ⟨s, Xl_PP R s t⟩)
      (fun s => PP_per R s) (fun s => rfl)
      (by norm_num) (by norm_num)
  -- family B
  have hB : ∀ R : ℝ, 0 < R → R < 2 → κ 1 0 = κ R 0 := by
    intro R hR0 hR2
    exact family α hα hcl (l := 0) (r := 2) (fun s t => PP s 0 t) (fun _ t => UR t)
      (fun s t => TT s t) (fun _ t => VR t)
      (fun s t => PP_R s 0 t) (fun s t => PP_t s 0 t) (fun s t => TT_R s t)
      (fun s t => UR_t t)
      (by unfold PP; fun_prop) (by unfold UR; fun_prop) (by unfold TT; fun_prop)
      (by unfold VR; fun_prop)
      (fun s hs t => PP_ne hs.1.ne') (fun s _ t => ⟨0, by rw [Xl_PP]; simp⟩)
      (fun s => PP_per s 0) (fun s => UR_per)
      (by norm_num) ⟨hR0, hR2⟩
  -- positivity
  have hpos1 : 0 < κ 1 0 := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hcontκ 1 0 one_ne_zero).intervalIntegrable _ _
    · intro t _
      have h := hpos (PP 1 0 t) (Xl_ne.2 (PP_ne one_ne_zero))
      rw [Xl_PP, zero_smul, add_zero] at h
      exact h
    · positivity
  -- smallness
  have hq0 : (ee 2 : Space 3) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ee]; norm_num
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 (hαc.continuousAt (hU.mem_nhds hq0)) 1
    one_pos
  set B := ‖α (ee 2)‖ + 1 with hBdef
  have hB0 : 0 < B := by positivity
  set R := min (1 / 2) (min (δ / 4) (κ 1 0 / (8 * Real.pi * B + 1))) with hRdef
  have hπ := Real.pi_pos
  have hden : 0 < 8 * Real.pi * B + 1 := by positivity
  have hR0 : 0 < R := by
    simp only [hRdef, lt_min_iff]
    refine ⟨by norm_num, by linarith, div_pos hpos1 hden⟩
  have hR1 : R ≤ 1 / 2 := min_le_left _ _
  have hR2 : R ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R ≤ κ 1 0 / (8 * Real.pi * B + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hR3' : R * (8 * Real.pi * B + 1) ≤ κ 1 0 := (le_div_iff₀ hden).1 hR3
  have hbound : ∀ t, ‖α (PP R 1 t) (TT R t)‖ ≤ B * (2 * R) := by
    intro t
    have hd : dist (PP R 1 t) (ee 2) < δ := by
      rw [dist_eq_norm]
      have : PP R 1 t - ee 2 = (R * Real.cos t) • ee 0 + (R * Real.sin t) • ee 1 := by
        simp [PP]
      rw [this]
      refine (norm_two_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_pos hR0]
      have := Real.abs_cos_le_one t
      have := Real.abs_sin_le_one t
      nlinarith
    have h1 := hδc hd
    rw [dist_eq_norm] at h1
    have h2 : ‖α (PP R 1 t)‖ ≤ B := by
      have := norm_le_insert' (α (PP R 1 t)) (α (ee 2))
      linarith
    have h3 : ‖TT R t‖ ≤ 2 * R := by
      unfold TT
      refine (norm_two_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hR0]
      have := Real.abs_cos_le_one t
      have := Real.abs_sin_le_one t
      nlinarith
    calc ‖α (PP R 1 t) (TT R t)‖ ≤ ‖α (PP R 1 t)‖ * ‖TT R t‖ := (α (PP R 1 t)).le_opNorm _
      _ ≤ B * (2 * R) := by
        apply mul_le_mul h2 h3 (norm_nonneg _) hB0.le
  have hsmall : ‖κ R 1‖ ≤ B * (2 * R) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hbound t)
  have heq : κ 1 0 = κ R 1 := (hB R hR0 (by linarith)).trans (hA R hR0.ne')
  rw [← heq, Real.norm_eq_abs, abs_of_pos hpos1, sub_zero, abs_of_pos (by positivity)] at hsmall
  nlinarith

end OMA.X351D

theorem OMA.solution : type_of% @OMA.S_mo_315094.main :=
  ⟨OMA.X351C.partC, OMA.X351B.partA, OMA.X351D.partB⟩

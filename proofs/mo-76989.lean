import OMAStatements.S_mo_76989

/-
Crux. For every pair of topological spaces E and B with E preconnected,
every covering map p : E → B, every subset S of B, and every continuous
H : [0,1] × B → B such that H(0,b) = b and H(1,b) ∈ S for every b ∈ B,
and H(t,s) = s for every t ∈ [0,1] and every s ∈ S, the set p ⁻¹' S is
preconnected.
-/

open Set Topology unitInterval
open OMA.S_mo_76989

private theorem preconnected_preimage_of_deformation
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [PreconnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) (S : Set B)
    (H : C(I × B, B)) (hzero : ∀ b, H (0, b) = b)
    (hone : ∀ b, H (1, b) ∈ S) (hfixed : ∀ t b, b ∈ S → H (t, b) = b) :
    IsPreconnected (p ⁻¹' S) := by
  let K : C(I × E, B) := H.comp ⟨fun tx => (tx.1, p tx.2),
    continuous_fst.prodMk (hp.continuous.comp continuous_snd)⟩
  have hKzero (e : E) : K (0, e) = p ((ContinuousMap.id E) e) := hzero (p e)
  let L := hp.liftHomotopy K (ContinuousMap.id E) hKzero
  have hL (t : I) (e : E) : p (L (t, e)) = H (t, p e) :=
    congr_fun (hp.liftHomotopy_lifts K (ContinuousMap.id E) hKzero) (t, e)
  let r : E → E := fun e => L (1, e)
  have hr : Continuous r := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hrS : range r = p ⁻¹' S := by
    ext e
    constructor
    · rintro ⟨x, rfl⟩
      change p (L (1, x)) ∈ S
      rw [hL]
      exact hone (p x)
    · intro he
      have hproj (t : I) : p (L (t, e)) = p e := (hL t e).trans (hfixed t (p e) he)
      have hconst := hp.const_of_comp
        (g := fun t : I => L (t, e))
        (L.continuous.comp (continuous_id.prodMk continuous_const))
        (fun t t' => (hproj t).trans (hproj t').symm) (1 : I) 0
      exact ⟨e, hconst.trans (hp.liftHomotopy_zero K (ContinuousMap.id E) hKzero e)⟩
  rw [← hrS]
  exact isPreconnected_range hr

private def halfBall : Set Spatial :=
  kleinBall ∩ (fun x : Spatial => x 0) ⁻¹' Ici 0

private theorem kleinBall_eq_preimage :
    kleinBall = (WithLp.linearEquiv 2 ℝ Spatial).symm ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext x
  simp only [kleinBall, mem_ofPred_eq, lorentzForm, one_pow, sub_pos, mem_preimage,
    Metric.mem_ball, dist_zero_right]
  have h := EuclideanSpace.real_norm_sq_eq ((WithLp.linearEquiv 2 ℝ Spatial).symm x)
  change ‖(WithLp.linearEquiv 2 ℝ Spatial).symm x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 at h
  rw [← h]
  constructor
  · intro hx
    nlinarith [norm_nonneg ((WithLp.linearEquiv 2 ℝ Spatial).symm x)]
  · intro hx
    nlinarith [norm_nonneg ((WithLp.linearEquiv 2 ℝ Spatial).symm x)]

private theorem isOpen_kleinBall : IsOpen kleinBall := by
  rw [kleinBall_eq_preimage]
  exact Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

private theorem convex_halfBall : Convex ℝ halfBall := by
  apply Convex.inter
  · rw [kleinBall_eq_preimage]
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).linear_preimage
      (WithLp.linearEquiv 2 ℝ Spatial).symm.toLinearMap
  · exact (convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)

private theorem interior_halfBall :
    interior halfBall = kleinBall ∩ (fun x : Spatial => x 0) ⁻¹' Ioi 0 := by
  rw [halfBall, interior_inter, isOpen_kleinBall.interior_eq]
  rw [← (isOpenMap_eval (X := fun _ : Fin 3 => ℝ) 0).preimage_interior_eq_interior_preimage
    (continuous_apply 0) (Ici (0 : ℝ)), interior_Ici]

private theorem mem_frontier_halfBall (x : halfBall) :
    (x : Spatial) ∈ frontier halfBall ↔ (x : Spatial) 0 = 0 := by
  change (x : Spatial) ∈ closure halfBall \ interior halfBall ↔ _
  rw [interior_halfBall]
  have hle : 0 ≤ (x : Spatial) 0 := x.property.2
  have hball : (x : Spatial) ∈ kleinBall := x.property.1
  change ((x : Spatial) ∈ closure halfBall ∧ ¬ ((x : Spatial) ∈ kleinBall ∧ 0 < (x : Spatial) 0)) ↔ _
  rw [and_iff_right (subset_closure x.property), and_iff_right hball]
  exact ⟨fun h => le_antisymm (le_of_not_gt h) hle, fun h => not_lt.mpr h.le⟩

private theorem halfBall_region : IsGeodesicRegion halfBall := by
  refine ⟨inter_subset_left, ?_, convex_halfBall, ?_, ?_⟩
  · have heq : (Subtype.val ⁻¹' halfBall : Set kleinBall) =
        (fun x : kleinBall => (x : Spatial) 0) ⁻¹' Ici 0 := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact isClosed_Ici.preimage ((continuous_apply 0).comp continuous_subtype_val)
  · rw [interior_halfBall]
    refine ⟨fun _ => 1 / 2, ?_, by norm_num⟩
    norm_num [kleinBall, lorentzForm, Fin.sum_univ_three]
  · intro x hx
    have hx0 : x 0 = 0 := (mem_frontier_halfBall ⟨x, hx.1⟩).mp hx.2
    let ℓ : Spatial →ₗ[ℝ] ℝ := -LinearMap.proj 0
    refine ⟨ℓ, ?_, kleinBall, isOpen_kleinBall, hx.1.1, ?_⟩
    · intro he
      have h := DFunLike.congr_fun he (fun _ : Fin 3 => (1 : ℝ))
      norm_num [ℓ] at h
    · ext y
      change (y ∈ kleinBall ∧ (y ∈ kleinBall ∧ 0 ≤ y 0)) ↔
        (y ∈ kleinBall ∧ -(y 0) ≤ -(x 0))
      rw [hx0, neg_zero, neg_nonpos]
      simp only [← and_assoc, and_self]

private def face : Set halfBall := {x | (x : Spatial) 0 = 0}

private def dropFirst (x : Spatial) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else x i

private theorem continuous_dropFirst : Continuous dropFirst := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simpa only [dropFirst, hi, if_pos] using
      (continuous_const : Continuous (fun _ : Spatial => (0 : ℝ)))
  · simpa [dropFirst, hi] using (continuous_apply i : Continuous (fun x : Spatial => x i))

private def retractFace (x : halfBall) : halfBall := by
  refine ⟨dropFirst x.val, ?_, by simp [dropFirst]⟩
  have hx : (∑ i : Fin 3, (x : Spatial) i ^ 2) < 1 := by
    have h : (x : Spatial) ∈ kleinBall := x.property.1
    simpa [kleinBall, lorentzForm] using h
  have hle : (∑ i : Fin 3, dropFirst x.val i ^ 2) ≤ ∑ i : Fin 3, x.val i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · simp [dropFirst, hi, sq_nonneg]
    · simp [dropFirst, hi]
  simpa [kleinBall, lorentzForm] using hle.trans_lt hx

private def deform (tx : I × halfBall) : halfBall :=
  ⟨(1 - (tx.1 : ℝ)) • tx.2.val + (tx.1 : ℝ) • (retractFace tx.2).val,
    convex_halfBall tx.2.property (retractFace tx.2).property
      (sub_nonneg.mpr tx.1.property.2) tx.1.property.1 (sub_add_cancel 1 _)⟩

private theorem continuous_deform : Continuous deform := by
  apply Continuous.subtype_mk
  have h₁ : Continuous (fun tx : I × halfBall => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun tx : I × halfBall => tx.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h₃ : Continuous (fun tx : I × halfBall => (retractFace tx.2).val) :=
    continuous_dropFirst.comp h₂
  exact ((continuous_const.sub h₁).smul h₂).add (h₁.smul h₃)

private theorem deform_zero (x : halfBall) : deform (0, x) = x := by
  apply Subtype.ext
  simp [deform]

private theorem deform_one (x : halfBall) : deform (1, x) ∈ face := by
  change ((1 - ((1 : I) : ℝ)) • x.val + (((1 : I) : ℝ)) • (retractFace x).val) 0 = 0
  simp [retractFace, dropFirst]

private theorem deform_fixed (t : I) (x : halfBall) (hx : x ∈ face) :
    deform (t, x) = x := by
  have h : (retractFace x).val = x.val := by
    funext i
    by_cases hi : i = 0
    · simpa [retractFace, dropFirst, hi, face] using hx.symm
    · simp [retractFace, dropFirst, hi]
  apply Subtype.ext
  change (1 - (t : ℝ)) • x.val + (t : ℝ) • (retractFace x).val = x.val
  rw [h, ← add_smul, sub_add_cancel, one_smul]

local instance : MulAction PUnit halfBall where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousConstSMul PUnit halfBall where
  continuous_const_smul _ := continuous_id

local instance : ProperlyDiscontinuousSMul PUnit halfBall where
  finite_disjoint_inter_image _ _ := Set.toFinite _

local instance : IsCancelSMul PUnit halfBall where
  left_cancel' _ _ _ h := h
  right_cancel' _ _ _ _ := Subsingleton.elim _ _

private theorem trivial_hyperbolic_action : IsHyperbolicAction halfBall PUnit := by
  refine ⟨1, ?_, ?_, ?_⟩
  · intro g v
    rfl
  · intro g v hv _
    exact hv
  · intro g x
    funext i
    simp [projectivize]

private def trivialQuotient : ManifoldQuotient halfBall PUnit ≃ₜ halfBall :=
  (Homeomorph.Quotient.congrRight (r' := ⊥) (by
    intro a b
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    change (∃ _ : PUnit, b = a) ↔ a = b
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩)).trans Homeomorph.quotientBot

private theorem quotient_boundary_eq :
    quotientBoundary halfBall PUnit = trivialQuotient ⁻¹' face := by
  ext z
  refine Quotient.inductionOn z ?_
  intro x
  change Quotient.mk (MulAction.orbitRel PUnit halfBall) x ∈
    (Quotient.mk (MulAction.orbitRel PUnit halfBall)) '' {x : halfBall | (x : Spatial) ∈ frontier halfBall} ↔
    x ∈ face
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : y = x := congrArg trivialQuotient he
    subst y
    exact (mem_frontier_halfBall x).mp hy
  · intro hx
    exact ⟨x, (mem_frontier_halfBall x).mpr hx, rfl⟩

private theorem boundary_nonempty : (quotientBoundary halfBall PUnit).Nonempty := by
  let z : halfBall := ⟨0, by norm_num [halfBall, kleinBall, lorentzForm]⟩
  refine ⟨trivialQuotient.symm z, ?_⟩
  rw [quotient_boundary_eq]
  change trivialQuotient (trivialQuotient.symm z) ∈ face
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76989.main) := by
  intro h
  obtain ⟨E, t, hE⟩ := h halfBall PUnit halfBall_region trivial_hyperbolic_action boundary_nonempty
  let _ : TopologicalSpace E := t
  obtain ⟨p, hconn, _, hp, _, x, hx, y, hy, hxy⟩ := hE
  let _ : ConnectedSpace E := hconn
  have hpre : IsPreconnected (p ⁻¹' quotientBoundary halfBall PUnit) := by
    rw [quotient_boundary_eq, ← preimage_comp]
    exact preconnected_preimage_of_deformation (hp.homeomorph_comp trivialQuotient) face
      ⟨deform, continuous_deform⟩ deform_zero deform_one deform_fixed
  exact hxy (hpre.subset_connectedComponentIn hx Subset.rfl hy)

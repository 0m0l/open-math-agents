import OMAStatements.S_mo_59046

-- Reduction mo-59046.R1 of Can you flip the end of a large exotic $\mathbb{R}^4$
-- Credit: @emothedogg with AI assistance from Codex
-- Source: Kelly Davis, MathOverflow 59046, and Ian Agol's answer 59922.
-- The standard-end obstruction is the input used in the four-torus argument
-- of @emothedogg, previously credited as @melhoward2025, for mo-133797.
-- That argument draws on OpenAI's work on exotic four-spheres.
-- No external result is assumed except the three explicit steps below.

namespace OMA.R_mo_59046_R1

open Set Function IsManifold OMA.S_mo_59046
open scoped Manifold ContDiff Topology

/-- A smoothing of four-space with standard coordinates off a compact set,
admitting no injective smooth local diffeomorphism into ordinary four-space. -/
def H1 : Prop :=
  ∃ (B : Type) (bt : TopologicalSpace B),
    letI := bt
    ∃ bc : ChartedSpace E4 B, letI := bc
      IsManifold (𝓡 4) ∞ B ∧
      (∃ (h : B ≃ₜ E4) (C : Set B), IsCompact C ∧
        ∀ b, b ∉ C → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h b) ∧
      ¬ ∃ g : B → E4, Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

/-- Any such standard end can be normalized so that the unit disk is a smooth
compact domain into which the ambient manifold smoothly compresses. This uses
only the standard-end coordinates, with no nonembedding hypothesis. -/
def H2 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [ChartedSpace E4 B] [IsManifold (𝓡 4) ∞ B]
    (h : B ≃ₜ E4) (C : Set B), IsCompact C →
    (∀ x, x ∉ C → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h x) →
    ∃ k : B ≃ₜ E4,
      (∀ x, 1 ≤ ‖k x‖ → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ k x) ∧
      let S := k ⁻¹' Metric.closedBall (0 : E4) 1
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) S) (_ : IsManifold (𝓡∂ 4) ∞ S)
        (G : B → S),
        embedsSmoothly (Subtype.val : S → B) ∧ ContMDiff (𝓡 4) (𝓡∂ 4) ∞ G ∧
        Injective (Subtype.val ∘ G) ∧
        IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Subtype.val ∘ G)

/-- On the standard exterior, reciprocal radial excess exchanges the two ends. -/
def H3 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [ChartedSpace E4 B] (k : B ≃ₜ E4),
    (∀ x, 1 ≤ ‖k x‖ → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ k x) →
    hasFlip (k ⁻¹' Metric.closedBall (0 : E4) 1)

/-- Apply the inverse function theorem, restricting the resulting neighbourhood
so the inverse is smooth at every point of its domain. -/
theorem euclidean_inverse {U : Set E4} {g : E4 → E4}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hi : ∀ x ∈ U, Injective (fderiv ℝ g x)) {x : E4} (hx : x ∈ U) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have smooth (y : E4) (hy : y ∈ U) : ContDiffAt ℝ ∞ g y :=
    hg.contDiffAt (hU.mem_nhds hy)
  have invertible (y : E4) (hy : y ∈ U) :
      ∃ d : E4 ≃L[ℝ] E4, HasFDerivAt g (d : E4 →L[ℝ] E4) y := by
    let d := (LinearEquiv.ofInjectiveEndo (fderiv ℝ g y).toLinearMap (hi y hy)).toContinuousLinearEquiv
    exact ⟨d, ((smooth y hy).differentiableAt hn).hasFDerivAt⟩
  obtain ⟨d, hd⟩ := invertible x hx
  let e := (smooth x hx).toOpenPartialHomeomorph g hd hn
  let q := e.restrOpen U hU
  have hs : q.source ⊆ U := inter_subset_right
  have hs' : ContDiffOn ℝ ∞ q.symm q.target := by
    intro z hz
    have hy := hs (q.map_target hz)
    obtain ⟨d', hd'⟩ := invertible _ hy
    exact (q.contDiffAt_symm (f₀' := d') hz hd' (smooth _ hy)).contDiffWithinAt
  let p : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
    { q with
      contMDiffOn_toFun := (hg.mono hs).contMDiffOn
      contMDiffOn_invFun := hs'.contMDiffOn }
  exact ⟨p, ⟨(smooth x hx).mem_toOpenPartialHomeomorph_source hd hn, hx⟩, Set.eqOn_refl _ _⟩

theorem of_injective_mfderiv {B : Type*} [TopologicalSpace B] [ChartedSpace E4 B]
    [IsManifold (𝓡 4) ∞ B] {f : B → E4}
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hi : ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) f x)) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := by
  intro x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let c : PartialDiffeomorph (𝓡 4) (𝓡 4) B E4 ∞ :=
    { chartAt E4 x with
      contMDiffOn_toFun := contMDiffOn_chart (x := x)
      contMDiffOn_invFun := contMDiffOn_chart_symm (x := x) }
  have hx : x ∈ c.source := mem_chart_source E4 x
  have hg : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn c.symm.contMDiffOn).contDiffOn
  have inj : ∀ y ∈ c.target, Injective (fderiv ℝ (f ∘ c.symm) y) := by
    intro y hy
    have loc := c.symm.isLocalDiffeomorphAt _ _ _ hy
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hf.mdifferentiable hn _) (loc.mdifferentiableAt hn)]
    exact (hi (c.symm y)).comp (loc.mfderivToContinuousLinearEquiv hn).injective
  obtain ⟨q, hy, eq⟩ := euclidean_inverse c.open_target hg inj (c.map_source hx)
  refine ⟨c.trans q, ⟨hx, hy⟩, ?_⟩
  intro y hy'
  exact (congrArg f (c.left_inv hy'.1)).symm.trans (eq hy'.2)

/-- An embedding of the compact domain would yield an injective local
diffeomorphism of the original smooth space into ordinary four-space. -/
theorem no_core_embedding {B K : Type*} [TopologicalSpace B] [ChartedSpace E4 B]
    [IsManifold (𝓡 4) ∞ B] [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
    {j : K → B} {F : B → K}
    (ob : ¬ ∃ f : B → E4, Injective f ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f)
    (hj : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ j)
    (hF : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ F)
    (hi : Injective (j ∘ F))
    (hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (j ∘ F)) :
    ¬ ∃ e : K → E4, Topology.IsEmbedding e ∧ ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e ∧
        ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 4) e x) := by
  rintro ⟨e, he, es, ei⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have fi : Injective F := fun _ _ h => hi (congrArg j h)
  refine ob ⟨e ∘ F, he.injective.comp fi, of_injective_mfderiv (es.comp hF) ?_⟩
  intro x
  have inj : Injective (mfderiv (𝓡 4) (𝓡 4) (j ∘ F) x) :=
    ((hl x).mfderivToContinuousLinearEquiv hn).injective
  rw [mfderiv_comp x (hj.mdifferentiable hn _) (hF.mdifferentiable hn x)] at inj
  rw [mfderiv_comp x (es.mdifferentiable hn _) (hF.mdifferentiable hn x)]
  intro a b h
  exact inj (congrArg (mfderiv (𝓡∂ 4) (𝓡 4) j (F x)) (ei (F x) h))

theorem disk_embedding {M : Type*} [TopologicalSpace M] (k : M ≃ₜ E4) :
    ∃ d : Metric.closedBall (0 : E4) 1 → M, Topology.IsEmbedding d ∧
      range d = k ⁻¹' Metric.closedBall (0 : E4) 1 := by
  refine ⟨k.symm ∘ Subtype.val, k.symm.isEmbedding.comp .subtypeVal, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change k (k.symm y.val) ∈ Metric.closedBall (0 : E4) 1
    rw [k.apply_symm_apply]
    exact y.property
  · intro hx
    exact ⟨⟨k x, hx⟩, k.symm_apply_apply x⟩


theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_59046.main := by
  intro origin compress flip
  obtain ⟨B, bt, bc, mb, ⟨h, C, hc, reg⟩, obstruction⟩ := origin
  let _ := bt
  let _ := bc
  let _ := mb
  obtain ⟨k, smooth, ch, man, G, hj, hG, fi, fd⟩ := compress B h C hc reg
  let S : Set B := k ⁻¹' Metric.closedBall (0 : E4) 1
  have comp : IsCompact S := k.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let : CompactSpace S := isCompact_iff_compactSpace.mp comp
  let : T2Space B := k.symm.t2Space
  let : SecondCountableTopology B := k.secondCountableTopology
  let _ := ch
  let _ := man
  let j : S → B := Subtype.val
  have noemb : ¬ ∃ e : S → E4, embedsSmoothly e :=
    no_core_embedding (j := j) (F := G) obstruction hj.2.1 hG fi fd
  obtain ⟨d, hd, he⟩ := disk_embedding k
  refine ⟨B, bt, bc, mb, ⟨k⟩, S, inferInstance, inferInstance, inferInstance,
    inferInstance, ch, man, j, d, hj, noemb, hd, ?_, ?_⟩
  · rw [he]
    rintro _ ⟨x, rfl⟩
    exact x.property
  · rw [he]
    exact flip B k smooth

end OMA.R_mo_59046_R1

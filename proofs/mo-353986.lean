import OMAStatements.S_mo_353986
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

open Filter Set ContinuousLinearMap
open scoped TensorProduct

noncomputable section

namespace OMA.S_mo_353986

universe u v

section PointField

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def pointCompacts (T : Type u) :
    NonUnitalStarSubalgebra ℂ (OperatorSections (fun _ : T => E)) where
  carrier := {a | ∀ t, IsCompactOperator (a t) ∧ IsCompactOperator (star (a t) : E →L[ℂ] E)}
  zero_mem' t := by simp [isCompactOperator_zero]
  add_mem' {a b} ha hb t := ⟨(ha t).1.add (hb t).1, by
    change IsCompactOperator (star (a t + b t) : E →L[ℂ] E)
    rw [star_add]
    exact (ha t).2.add (hb t).2⟩
  mul_mem' {a b} ha hb t := ⟨(ha t).1.comp_clm _, by
    change IsCompactOperator (star (a t * b t) : E →L[ℂ] E)
    rw [star_mul]
    exact (hb t).2.comp_clm (star (a t))⟩
  smul_mem' c a ha t := ⟨(ha t).1.smul c, by
    change IsCompactOperator (star (c • a t) : E →L[ℂ] E)
    rw [star_smul]
    exact (ha t).2.smul (star c)⟩
  star_mem' ha t := ⟨(ha t).2, by simpa only [Pi.star_apply, star_star] using (ha t).1⟩

omit [CompleteSpace E] in
private theorem compact_rankOne (x y : E) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)

private theorem pointCompacts_continuousTrace (e : E) (he : ‖e‖ = 1) :
    IsContinuousTraceField (pointCompacts (E := E) PUnit.{u + 1}) := by
  have hclosed : IsClosed {x : E →L[ℂ] E |
      IsCompactOperator x ∧ IsCompactOperator (star x : E →L[ℂ] E)} :=
    isClosed_setOfPred_isCompactOperator.inter
      (isClosed_setOfPred_isCompactOperator.preimage continuous_star)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha s
    apply hclosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b, hb, hab⟩ := ha ε hε
    exact ⟨b s, hb s, by simpa only [dist_eq_norm] using hab s⟩
  · intro a _
    refine ⟨continuous_of_discreteTopology, ?_⟩
    rw [cocompact_eq_bot]
    exact tendsto_bot
  · intro f a ha s
    refine ⟨(ha s).1.smul (f s), ?_⟩
    rw [star_smul]
    exact (ha s).2.smul (star (f s))
  · intro s x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha s
    · intro hx
      exact ⟨fun _ => x, fun _ => hx, rfl⟩
  · intro s
    let p := InnerProductSpace.rankOne ℂ e e
    refine ⟨fun _ => p, fun _ => ⟨compact_rankOne e e, ?_⟩,
      Eventually.of_forall fun _ => ⟨e, he, rfl⟩⟩
    simpa only [p, star_eq_adjoint, InnerProductSpace.adjoint_rankOne] using compact_rankOne e e

end PointField

section TensorRestriction

variable {T : Type u} {H : T → Type v}
  [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)]

private def tensorInclusion {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E) : E →L[ℂ] HilbertSquare E :=
  UniformSpace.Completion.toComplL.comp ((TensorProduct.mkL ℂ E E).flip e)

private theorem spatialTensor_comp_inclusion (a b : OperatorSections H)
    (t : T) (e : H t) :
    (spatialTensor a b t).comp (tensorInclusion e) = (tensorInclusion (b t e)).comp (a t) := by
  ext1 x
  let i : (H t ⊗[ℂ] H t) →L[ℂ] HilbertSquare (H t) := UniformSpace.Completion.toComplL
  change ((i.comp (TensorProduct.mapL (a t) (b t))).extend i) (i (x ⊗ₜ[ℂ] e)) =
    i ((a t x) ⊗ₜ[ℂ] (b t e))
  exact extend_eq _ (show DenseRange i from UniformSpace.Completion.denseRange_coe)
    (show IsUniformInducing i from UniformSpace.Completion.isUniformInducing_coe _) _

/-- A tensor section restricts to a compact map on the subspace obtained by fixing
the second vector. Compactness passes from elementary tensors to the norm closure. -/
private theorem compact_restriction {A : Set (OperatorSections H)} {t : T}
    (hA : ∀ a ∈ A, IsCompactOperator (a t)) (e : H t)
    {g : OperatorSections (fun s => HilbertSquare (H s))} (hg : g ∈ balancedSquare A) :
    IsCompactOperator ((g t).comp (tensorInclusion e)) := by
  let E := H t
  let K := HilbertSquare E
  let j := tensorInclusion e
  let restrict : (K →L[ℂ] K) →L[ℂ] E →L[ℂ] K := (compL ℂ E K K).flip j
  let compact := compactOperator (RingHom.id ℂ) E K
  let S := Submodule.span ℂ {z | ∃ a ∈ A, ∃ b ∈ A, z = spatialTensor a b}
  let evalRestrict : OperatorSections (fun s => HilbertSquare (H s)) →ₗ[ℂ] E →L[ℂ] K :=
    restrict.toLinearMap.comp (LinearMap.proj t)
  have hspan : S ≤ compact.comap evalRestrict := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, _, rfl⟩
    change IsCompactOperator ((spatialTensor a b t).comp j)
    rw [spatialTensor_comp_inclusion]
    exact (hA a ha).clm_comp (tensorInclusion (b t e))
  have heval : g t ∈ closure ((fun f : OperatorSections (fun s => HilbertSquare (H s)) =>
      f t) '' (S : Set _)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b, hb, hab⟩ := hg ε hε
    exact ⟨b t, ⟨b, hb, rfl⟩, by simpa only [dist_eq_norm] using hab t⟩
  have hclosed : IsClosed (restrict ⁻¹' (compact : Set (E →L[ℂ] K))) :=
    isClosed_setOfPred_isCompactOperator.preimage restrict.continuous
  exact hclosed.closure_subset_iff.mpr (by
    rintro _ ⟨f, hf, rfl⟩
    exact hspan hf) heval

variable [∀ t, CompleteSpace (H t)]

private theorem finiteDimensional_of_left_inverse {A : Set (OperatorSections H)} {t : T}
    (hA : ∀ a ∈ A, IsCompactOperator (a t)) (e : H t) (he : ‖e‖ = 1)
    {g h : OperatorSections (fun s => HilbertSquare (H s))}
    (hg : g ∈ balancedSquare A) (hinv : h * g = 1) : FiniteDimensional ℂ (H t) := by
  let j := tensorInclusion e
  have hj : j.adjoint.comp j = ContinuousLinearMap.id ℂ (H t) :=
    (norm_map_iff_adjoint_comp_self j).mp fun x => by
      change ‖(↑(x ⊗ₜ[ℂ] e) : HilbertSquare (H t))‖ = ‖x‖
      rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul, he, mul_one]
  have hleft : (j.adjoint.comp (h t)).comp ((g t).comp j) = ContinuousLinearMap.id ℂ (H t) := by
    have hv : h t * g t = 1 := congrFun hinv t
    rw [comp_assoc, ← comp_assoc (h t)]
    change j.adjoint.comp ((h t * g t).comp j) = _
    rw [hv]
    exact hj
  apply FiniteDimensional.of_isCompactOperator_id
  change IsCompactOperator (ContinuousLinearMap.id ℂ (H t))
  rw [← hleft]
  exact (compact_restriction hA e hg).clm_comp (j.adjoint.comp (h t))

end TensorRestriction

private abbrev SequenceHilbert := lp (fun _ : ULift.{v} ℕ => ℂ) 2

private theorem sequenceHilbert_not_finite :
    ¬ FiniteDimensional ℂ (SequenceHilbert.{v}) := by
  classical
  intro h
  have ho : Orthonormal ℂ (fun i : ULift.{v} ℕ => lp.single 2 i (1 : ℂ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply]
    simp [Pi.single_apply]
  let _ := ho.linearIndependent.finite
  exact _root_.not_finite (ULift.{v} ℕ)

private theorem no_global_Goldman_element : ¬ (type_of% @OMA.S_mo_353986.main.{u, v}) := by
  classical
  intro h
  let E := SequenceHilbert.{v}
  let e : E := lp.single 2 (ULift.up 0) (1 : ℂ)
  have he : ‖e‖ = 1 := by
    change ‖lp.single (E := fun _ : ULift.{v} ℕ => ℂ) 2 (ULift.up 0) (1 : ℂ)‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  let T := PUnit.{u + 1}
  let A := pointCompacts (E := E) T
  obtain ⟨⟨g, k, hg⟩, _⟩ := h T (fun _ => E) A (pointCompacts_continuousTrace e he)
  exact sequenceHilbert_not_finite
    (finiteDimensional_of_left_inverse (t := (PUnit.unit : T))
      (fun a ha => (ha PUnit.unit).1) e he hg.1 hg.2.2.2.1)

end OMA.S_mo_353986

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353986.main) :=
  OMA.S_mo_353986.no_global_Goldman_element

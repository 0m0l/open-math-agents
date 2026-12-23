import OMAStatements.S_mo_394504
import Mathlib

namespace P394504

theorem part1 {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  haveI : IsUniformAddGroup D := IsUniformAddGroup.comap D.subtype
  have hdr : DenseRange (D.subtypeL : D → X) := hD.denseRange_val
  have hui : IsUniformInducing (D.subtypeL : D → X) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  constructor
  · intro f g hfg
    have h : Set.EqOn f g (D : Set X) := fun x hx => by
      have := congrArg (fun h : D →L[ℝ] ℝ => h ⟨x, hx⟩) hfg
      simpa using this
    exact ContinuousLinearMap.coeFn_injective (Continuous.ext_on hD f.continuous g.continuous h)
  · intro φ
    refine ⟨φ.extend D.subtypeL, ?_⟩
    ext x
    exact ContinuousLinearMap.extend_eq φ hdr hui x

end P394504

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => P394504.part1 D hD, ?_⟩
  intro D hD S value
  have hS : Dense (S : Set X) := hD.mono Submodule.subset_span
  refine ⟨?_, ?_⟩
  · intro f g hfg
    have hspan : Submodule.span ℝ (((↑) : S → X) ⁻¹' D) = ⊤ := Submodule.span_span_coe_preimage
    have hlin : (f : S →ₗ[ℝ] ℝ) = (g : S →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext_on hspan
      intro y hy
      have := congrFun hfg ⟨y.1, hy⟩
      simpa [value] using this
    ext y
    exact LinearMap.congr_fun hlin y
  · ext v
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (P394504.part1 S hS).2 f
      refine ⟨g, ?_⟩
      funext x
      rw [← hg]
      rfl
    · rintro ⟨g, rfl⟩
      exact ⟨g.comp S.subtypeL, rfl⟩

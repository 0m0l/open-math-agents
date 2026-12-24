import OMAStatements.S_mo_243795
import Mathlib

-- Problem: mo-243795
-- Upstream: https://mathoverflow.net/questions/243795
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory Limits

namespace OMA.Aux_mo_243795
universe u

theorem groth {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  have sep : HasSeparator (PresheafOfModules.{u} R.obj) :=
    ⟨⟨_, (PresheafOfModules.freeYoneda.isSeparating R.obj).isSeparator_coproduct⟩⟩
  refine { ab5OfSize := ⟨?_⟩, hasSeparator := ?_ }
  · intro I _ _
    have : HasExactColimitsOfShape I (PresheafOfModules.{u} R.obj) :=
      HasExactColimitsOfShape.domain_of_functor I (PresheafOfModules.toPresheaf R.obj)
    exact adj.hasExactColimitsOfShape I
  · let G := separator (PresheafOfModules.{u} R.obj)
    refine ⟨⟨(PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).obj G, (isSeparator_def _).2 ?_⟩⟩
    intro X Y f g h
    apply (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map_injective
    apply (isSeparator_def G).1 (isSeparator_separator _)
    intro a
    apply (adj.homEquiv G Y).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
    exact h _

end OMA.Aux_mo_243795

open CochainComplex.Plus.modelCategoryQuillen

theorem OMA.solution : type_of% @OMA.S_mo_243795.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro C _ J R
    have h := OMA.Aux_mo_243795.groth R
    exact ⟨h, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro D _
    exact ⟨inferInstance, inferInstance⟩
  · intro A _ _ _ Q _ _ ι _ _ _ _ _ _
    have h : IsGrothendieckAbelian Q :=
      { ab5OfSize := ⟨fun I _ _ => HasExactColimitsOfShape.domain_of_functor I ι⟩ }
    exact ⟨h, inferInstance⟩
  · intro C _ J R
    have h := OMA.Aux_mo_243795.groth R
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro K n _
      obtain ⟨L, f, hf, hi, hL⟩ := exists_quasiIso_injective K n
      exact ⟨L, f, hf, CochainComplex.isKInjective_of_injective L n, hi⟩
    · intro _ K L _
      exact CochainComplex.IsKInjective.Qh_map_bijective _ L
    · intro K L n _ _ f
      obtain ⟨M, hM, i, p, hm, hq, hp, e⟩ := cm5a f n
      exact ⟨M, i, p, hM, hm, hq, hp, e⟩

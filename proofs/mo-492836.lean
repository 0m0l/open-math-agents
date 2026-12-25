import OMAStatements.S_mo_492836
import Mathlib.CategoryTheory.Sites.CoverLifting

open CategoryTheory CategoryTheory.Limits Opposite

private theorem jointlyConservative {C : Type*} [Category C]
    (J : GrothendieckTopology C) {A : Type*} [Category A]
    {F G : Sheaf J A} (f : F ⟶ G) :
    IsIso f ↔ ∀ X, IsIso ((J.overPullback A X).map f) := by
  constructor
  · intro hf X
    infer_instance
  · intro h
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    intro Y
    letI := h Y.unop
    exact (NatTrans.isIso_iff_isIso_app ((J.overPullback A Y.unop).map f).hom).mp
      inferInstance (op (Over.mk (𝟙 Y.unop)))

universe v u w z

private theorem sliceAdjoint {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A : Type w) [Category.{z} A]
    [HasLimitsOfSize.{v, max u v} A] (X : C) :
    ∃ R : Sheaf (J.over X) A ⥤ Sheaf J A,
      Nonempty (J.overPullback A X ⊣ R) ∧
      PreservesLimitsOfSize.{v, max u v} (J.overPullback A X) ∧
      PreservesColimitsOfSize.{v, max u v} (J.overPullback A X) := by
  let adj := (Over.forget X).sheafAdjunctionCocontinuous A (J.over X) J
  letI := adj.isLeftAdjoint
  letI : PreservesLimitsOfSize.{v, max u v}
      (J.overPullback A X ⋙ sheafToPresheaf (J.over X) A) :=
    preservesLimits_of_natIso
      ((Over.forget X).sheafPushforwardContinuousCompSheafToPresheafIso A (J.over X) J).symm
  exact ⟨_, ⟨adj⟩, preservesLimits_of_reflects_of_preserves _
    (sheafToPresheaf (J.over X) A), inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_492836.main := by
  intro C _ J
  exact ⟨sliceAdjoint J _, (fun f => jointlyConservative J f),
    sliceAdjoint J _, (fun f => jointlyConservative J f)⟩

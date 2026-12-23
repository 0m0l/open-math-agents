import OMAStatements.S_mo_95966
import Mathlib

namespace OMA.W3006.H95966
open CategoryTheory CategoryTheory.Limits

def Shape : Bool → Type
  | true => WalkingCospan
  | false => WalkingParallelPair

instance shapeCat : (b : Bool) → SmallCategory (Shape b)
  | true => (inferInstance : SmallCategory WalkingCospan)
  | false => (inferInstance : SmallCategory WalkingParallelPair)

universe w

instance shapeSmall : (b : Bool) → Small.{w} (Shape b)
  | true => (inferInstance : Small.{w} WalkingCospan)
  | false => (inferInstance : Small.{w} WalkingParallelPair)

instance shapeLocallySmall : (b : Bool) → LocallySmall.{w} (Shape b)
  | true => (inferInstance : LocallySmall.{w} WalkingCospan)
  | false => (inferInstance : LocallySmall.{w} WalkingParallelPair)

universe v u

theorem forward {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (A : Cᵒᵖ ⥤ Type v) (hA : IsIndObject A) :
    ∃ P : IndObjectPresentation A,
      HasPullbacks P.I ∧ HasEqualizers P.I ∧
      PreservesLimitsOfShape WalkingCospan P.F ∧
      PreservesLimitsOfShape WalkingParallelPair P.F := by
  have hfilt := hA.isFiltered
  have hsmall := hA.finallySmall
  obtain ⟨s, hs, hterm⟩ := FinallySmall.exists_small_weakly_terminal_set.{v}
    (J := CostructuredArrow yoneda A)
  let P₀ : ObjectProperty (CostructuredArrow yoneda A) := fun X => X ∈ s
  have : ObjectProperty.Small.{v} P₀ := hs
  let Q : ObjectProperty (CostructuredArrow yoneda A) := P₀.limitsClosure Shape
  have hQ1 : Q.IsClosedUnderLimitsOfShape WalkingCospan :=
    (inferInstance : Q.IsClosedUnderLimitsOfShape (Shape true))
  have hQ2 : Q.IsClosedUnderLimitsOfShape WalkingParallelPair :=
    (inferInstance : Q.IsClosedUnderLimitsOfShape (Shape false))
  let I := SmallModel.{v} Q.FullSubcategory
  let e := equivSmallModel.{v} Q.FullSubcategory
  let G : I ⥤ CostructuredArrow yoneda A := e.inverse ⋙ Q.ι
  have hex : ∀ d, ∃ c, Nonempty (d ⟶ G.obj c) := by
    intro d
    obtain ⟨j, hj, ⟨f⟩⟩ := hterm d
    let x : Q.FullSubcategory := ⟨j, P₀.le_limitsClosure Shape j hj⟩
    refine ⟨e.functor.obj x, ⟨f ≫ Q.ι.map (e.unitIso.hom.app x)⟩⟩
  have hfin : G.Final := Functor.final_of_exists_of_isFiltered_of_fullyFaithful G hex
  have hIf : IsFiltered I := IsFiltered.of_exists_of_isFiltered_of_fullyFaithful G hex
  let c := (Presheaf.tautologicalCocone A).whisker G
  let hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (Presheaf.isColimitTautologicalCocone A)
  let P : IndObjectPresentation A := ⟨I, G ⋙ CostructuredArrow.proj yoneda A, c.ι, hc⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  · exact Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  · change PreservesLimitsOfShape WalkingCospan ((e.inverse ⋙ Q.ι) ⋙ CostructuredArrow.proj yoneda A)
    infer_instance
  · change PreservesLimitsOfShape WalkingParallelPair
      ((e.inverse ⋙ Q.ι) ⋙ CostructuredArrow.proj yoneda A)
    infer_instance

end OMA.W3006.H95966

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_95966.main := by
  intro C _ _ A
  constructor
  · exact OMA.W3006.H95966.forward A
  · rintro ⟨P, -⟩
    exact IsIndObject.mk P

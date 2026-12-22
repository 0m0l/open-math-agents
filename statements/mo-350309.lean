import Mathlib

/-!
# Sheaf classifier for topoi

Source: https://mathoverflow.net/questions/350309/sheaf-classifier-for-topoi

Does there exist a topos such that, for each source topos, geometric morphisms
into it correspond to Lawvere–Tierney topologies on the source?

We ask for the correspondence on every presheaf topos from the question.
For presheaves on a small category, we use the equivalent description of
Lawvere–Tierney topologies as Grothendieck topologies on the indexing category.
Geometric morphisms are taken up to natural isomorphism of inverse images.
The candidate is an elementary topos. The correspondence is a bijection for
each source, with no naturality requirement.
-/

namespace OMA.S_mo_350309

open CategoryTheory CategoryTheory.Limits

universe u v

/-- Inverse images of geometric morphisms from T to E. -/
def InverseImage (T : Type*) (E : Type*) [Category* T] [Category* E] :=
  {F : E ⥤ T // PreservesFiniteLimits F ∧ F.IsLeftAdjoint}

/-- The equivalence relation of natural isomorphism of inverse images. -/
def inverseImageSetoid (T : Type*) (E : Type*) [Category* T] [Category* E] :
    Setoid (InverseImage T E) where
  r F G := Nonempty (F.val ≅ G.val)
  iseqv :=
    ⟨fun F => ⟨Iso.refl F.val⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- Isomorphism classes of geometric morphisms from T to E. -/
def Geometric (T : Type*) (E : Type*) [Category* T] [Category* E] :=
  Quotient (inverseImageSetoid T E)

/-- The elementary topos conditions, with cartesian closure expressed using binary products. -/
def IsElementaryTopos (E : Type u) [Category.{v} E] : Prop :=
  ∃ (_ : HasFiniteLimits E), HasSubobjectClassifier E ∧
    ∀ X : E, (prod.functor.obj X).IsLeftAdjoint

theorem main :
    ∃ (E : Type u) (_ : Category.{v} E),
      IsElementaryTopos E ∧
        ∀ (C : Type) (_ : SmallCategory C),
          Nonempty (Geometric (Cᵒᵖ ⥤ Type) E ≃ GrothendieckTopology C) := by
  sorry

end OMA.S_mo_350309

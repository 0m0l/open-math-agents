import Mathlib

/-!
# Determining enriched limit-preserving functors by their global sections

MathOverflow question by Martin Bidlingmaier.
https://mathoverflow.net/questions/407281

For a small category C and a complete category M enriched in presheaves of sets on C,
does taking global sections after an enriched limit-preserving functor give an equivalence
with the category of limit-preserving set-valued functors on the underlying category of M?

The opening sentence takes C to be small and M to be complete as an enriched category.
Here C is small relative to the universe of sets, which also bounds the sizes of the
limit diagrams. The object universe of M is arbitrary. Enriched completeness is
expressed by the standard criterion of small conical limits and all cotensors.
The paragraph describing powers uses cotensors in this sense. An enriched
limit-preserving functor preserves cotensors and ordinary small limits. In these
complete enriched categories ordinary limit cones are conical limit cones, so this
expresses preservation of small weighted limits.

The sentence defining the two functor categories specifies enriched natural
transformations on the source side. The source morphisms therefore satisfy the
naturality equation on hom-objects. On the target side the morphisms are ordinary
natural transformations. The same sentence defines global sections as morphisms
out of the terminal presheaf. The product in the displayed formula gives the
cartesian monoidal structure, whose unit is this terminal presheaf. Presheaves
are enriched in themselves by exponential presheaves. The underlying category
of M uses global sections of its enriched hom-objects as its morphisms.

Not stated here: the optional request for a reference in the closing sentence.

Controls: for the walking arrow and the discrete two-object category, enumerated
presheaves with component cardinalities at most three. For each representable
weight, compared the number of maps from it to the presheaf, the number of global
sections of the corresponding cotensor, and the size of the corresponding
presheaf component. All 120 walking-arrow and 32 discrete comparisons agreed.
-/

namespace OMA.S_mo_407281

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

universe u v w s

abbrev Presheaves (C : Type u) [Category.{u} C] :=
  Cᵒᵖ ⥤ Type (max u v)

section Cotensors

variable {V : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {D : Type*} [EnrichedCategory V D]

/-- The comparison induced by a proposed cotensor evaluation. -/
def cotensorComparison {A : V} {P X : D} (e : A ⟶ (P ⟶[V] X)) (Y : D) :
    (Y ⟶[V] P) ⟶ (ihom A).obj (Y ⟶[V] X) :=
  MonoidalClosed.curry ((β_ A (Y ⟶[V] P)).hom ≫ ((Y ⟶[V] P) ◁ e) ≫ eComp V Y P X)

def IsCotensor {A : V} {P X : D} (e : A ⟶ (P ⟶[V] X)) : Prop :=
  ∀ Y : D, IsIso (cotensorComparison e Y)

def HasCotensors (V : Type*) [Category V] [MonoidalCategory V] [BraidedCategory V]
    [MonoidalClosed V] (D : Type*) [EnrichedCategory V D] : Prop :=
  ∀ (A : V) (X : D), ∃ (P : D) (e : A ⟶ (P ⟶[V] X)), IsCotensor e

end Cotensors

section Comparison

variable (V : Type v) [Category.{s} V] [MonoidalCategory V]
variable (M : Type w) [EnrichedCategory V M]
variable [EnrichedOrdinaryCategory V V]

abbrev underlying (F : EnrichedFunctor V M V) : ForgetEnrichment V M ⥤ V :=
  { F.forget ⋙ ForgetEnrichment.equivFunctor V V with
    obj := fun X => F.obj (ForgetEnrichment.to V X) }

variable [BraidedCategory V] [MonoidalClosed V]

def PreservesEnrichedLimits (F : EnrichedFunctor V M V) : Prop :=
  PreservesLimitsOfSize.{s,s} (underlying V M F) ∧
    ∀ (A : V) (P X : M) (e : A ⟶ (P ⟶[V] X)),
      IsCotensor e → IsCotensor (e ≫ F.map P X)

abbrev EnrichedLimitFunctors :=
  { F : EnrichedFunctor V M V // PreservesEnrichedLimits V M F }

def IsEnrichedNatural (F G : EnrichedFunctor V M V)
    (α : underlying V M F ⟶ underlying V M G) : Prop :=
  ∀ X Y : M,
    F.map X Y ≫ eHomWhiskerLeft V (F.obj X) (α.app (ForgetEnrichment.of V Y)) =
    G.map X Y ≫ eHomWhiskerRight V (α.app (ForgetEnrichment.of V X)) (G.obj Y)

instance : Category (EnrichedLimitFunctors V M) where
  Hom F G := { α : underlying V M F.val ⟶ underlying V M G.val //
    IsEnrichedNatural V M F.val G.val α }
  id F := ⟨𝟙 _, by
    intro X Y
    simp⟩
  comp {F G H} α δ := ⟨α.val ≫ δ.val, by
    intro X Y
    simp only [NatTrans.comp_app, eHomWhiskerLeft_comp, eHomWhiskerRight_comp]
    rw [← Category.assoc, α.property X Y, Category.assoc,
      ← eHom_whisker_exchange V (X := F.val.obj X) (X' := G.val.obj X)
        (Y := G.val.obj Y) (Y' := H.val.obj Y) (α.val.app (ForgetEnrichment.of V X))
        (δ.val.app (ForgetEnrichment.of V Y)),
      ← Category.assoc, δ.property X Y, Category.assoc]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

def globalSections : V ⥤ Type s :=
  coyoneda.obj (op (𝟙_ V))

def OrdinaryLimitFunctors : ObjectProperty (ForgetEnrichment V M ⥤ Type s) :=
  fun F => PreservesLimitsOfSize.{s,s} F

noncomputable def globalSectionsComparison :
    EnrichedLimitFunctors V M ⥤ (OrdinaryLimitFunctors V M).FullSubcategory where
  obj F := ⟨underlying V M F.val ⋙ globalSections V, by
    change PreservesLimitsOfSize.{s,s} (underlying V M F.val ⋙ globalSections V)
    let : PreservesLimitsOfSize.{s,s} (underlying V M F.val) := F.property.1
    let : PreservesLimitsOfSize.{s,s} (globalSections V) := by
      constructor
      intro J _
      exact coyonedaPreservesLimitsOfShape J (op (𝟙_ V))
    infer_instance⟩
  map α := ObjectProperty.homMk (Functor.whiskerRight α.val (globalSections V))
  map_id _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Functor.whiskerRight_comp _ _ _)

end Comparison

open scoped MonoidalClosed MonoidalClosed.FunctorCategory

theorem main :
    ∀ (C : Type u) [Category.{u} C] (M : Type w)
    [EnrichedCategory (Presheaves.{u,v} C) M]
    [Enriched.HasConicalLimitsOfSize.{max u v, max u v}
      (Presheaves.{u,v} C) (ForgetEnrichment (Presheaves.{u,v} C) M)],
    HasCotensors (Presheaves.{u,v} C) M →
    (globalSectionsComparison (Presheaves.{u,v} C) M).IsEquivalence := by
  sorry

end OMA.S_mo_407281

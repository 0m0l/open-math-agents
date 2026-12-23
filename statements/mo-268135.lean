import Mathlib

/-!
# Constructible sets, I (Morphisms)

Source: https://mathoverflow.net/questions/268135

Give a subset of a scheme the subspace topology and the inverse image of the
structure sheaf on its reduced closed closure. This works for arbitrary subsets,
in particular for constructible subsets of projective spaces. Over a field,
take the morphisms of these locally ringed spaces over the spectrum of the field.
For closed subsets this must recover the usual morphisms of reduced closed
subschemes over the field. The formulation allows an arbitrary base scheme.
-/

open CategoryTheory TopologicalSpace TopCat
open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace OMA.S_mo_268135

noncomputable section

/-- The vanishing ideal of the closure of the given subset. -/
def hullIdeal (X : Scheme) (S : Set X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure S, isClosed_closure⟩

/-- The reduced closed subscheme supported on the closure. -/
abbrev hull (X : Scheme) (S : Set X) : Scheme := (hullIdeal X S).subscheme

/-- The original subset maps continuously into the reduced closure. -/
def subsetToHull (X : Scheme) (S : Set X) :
    TopCat.of S ⟶ (hull X S).toLocallyRingedSpace.toTopCat :=
  TopCat.ofHom
    ⟨fun x => ⟨x.1, by
        change x.1 ∈ ((hullIdeal X S).support : Set X)
        rw [hullIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact subset_closure x.2⟩,
      continuous_subtype_val.subtype_mk _⟩

/-- The sheaf on the subspace is the sheafification of the presheaf inverse image. -/
def subspacePresheaf (X : Scheme) (S : Set X) :
    (TopCat.of S).Presheaf CommRingCat :=
  (TopCat.Presheaf.pullback CommRingCat (subsetToHull X S)).obj (hull X S).presheaf

/-- The induced ringed space. -/
def subspaceRinged (X : Scheme) (S : Set X) : SheafedSpace CommRingCat where
  carrier := TopCat.of S
  presheaf := ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of S)) CommRingCat).obj
    (subspacePresheaf X S)).obj
  IsSheaf := ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of S)) CommRingCat).obj
    (subspacePresheaf X S)).property

/-- The canonical map to the reduced closure on the underlying ringed spaces. -/
def inclusionData (X : Scheme) (S : Set X) :
    (subspaceRinged X S).toPresheafedSpace.Hom
      (hull X S).toLocallyRingedSpace.toPresheafedSpace where
  base := subsetToHull X S
  c :=
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat (subsetToHull X S)).unit.app
      (hull X S).presheaf) ≫
    (TopCat.Presheaf.pushforward CommRingCat (subsetToHull X S)).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S))
        (subspacePresheaf X S))

/-- The two locality properties needed to lift the induced ringed space and its inclusion. -/
structure Locality (X : Scheme) (S : Set X) : Prop where
  localRing : ∀ x : TopCat.of S, IsLocalRing ((subspaceRinged X S).presheaf.stalk x)
  localInclusion : ∀ x : TopCat.of S, IsLocalHom ((inclusionData X S).stalkMap x).hom

/-- The induced locally ringed space of the subset. -/
def Locality.space {X : Scheme} {S : Set X} (h : Locality X S) :
    LocallyRingedSpace where
  toSheafedSpace := subspaceRinged X S
  isLocalRing := h.localRing

/-- The inclusion in the reduced closure as a locally ringed space morphism. -/
def Locality.inclusion {X : Scheme} {S : Set X} (h : Locality X S) :
    h.space ⟶ (hull X S).toLocallyRingedSpace :=
  ⟨inclusionData X S, h.localInclusion⟩

/-- The reduced closure over the base. -/
def hullOver {X B : Scheme} (p : X ⟶ B) (S : Set X) : Over B :=
  Over.mk ((hullIdeal X S).subschemeι ≫ p)

/-- A subset over the base as a locally ringed space. Its morphisms are the morphisms
in the slice category over the underlying locally ringed space of the base. -/
def Locality.over {X B : Scheme} {S : Set X} (h : Locality X S) (p : X ⟶ B) :
    Over B.toLocallyRingedSpace :=
  Over.mk (h.inclusion ≫ Scheme.forgetToLocallyRingedSpace.map (hullOver p S).hom)

/-- The construction is local on stalks, recovers the induced structure on closed subsets,
and recovers exactly their usual scheme morphisms over the base. -/
theorem main :
    ∃ localize : ∀ (X : Scheme) (S : Set X), Locality X S,
      (∀ (X : Scheme) (S : Set X), IsClosed S → IsIso (localize X S).inclusion) ∧
      ∀ (B X Y : Scheme) (p : X ⟶ B) (q : Y ⟶ B) (S : Set X) (T : Set Y),
        IsClosed S → IsClosed T →
        Nonempty (((localize X S).over p ⟶ (localize Y T).over q) ≃
          (hullOver p S ⟶ hullOver q T)) := by sorry

end

end OMA.S_mo_268135

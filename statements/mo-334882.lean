import Mathlib

/-!
Source: https://mathoverflow.net/questions/334882

Let X represent an isomorphism class of schemes over an algebraically closed field k.
Does forgetting the special-fiber identification give a bijection from the isomorphism
classes of deformations of X over A to the isomorphism classes of families with fibers
in the class of X?

We use a commutative local Artinian k-algebra A with residue field k, as in the usual
deformation problem. The k-algebra map q : A → k is surjective because it splits the
structure map. Its kernel is therefore the maximal ideal. There is only one point of
Spec A, so the fiber condition is exactly the condition at q. Families are flat. A
marking is a pullback square with upper left corner X, or equivalently a k-isomorphism
from X to the special fiber. Isomorphisms of deformations must preserve the marking.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_334882

universe u

variable {S K : Scheme.{u}} (r : K ⟶ S) (X : Over K)

/-- A flat family whose special fiber is isomorphic to X over K. -/
structure Family where
  obj : Over S
  flat : Flat obj.hom
  hasMarking : ∃ i : X.left ⟶ obj.left, IsPullback i X.hom obj.hom r

/-- A family together with an identification of its special fiber with X. -/
structure Deformation where
  family : Family r X
  mark : X.left ⟶ family.obj.left
  cartesian : IsPullback mark X.hom family.obj.hom r

def familyIso : Setoid (Family r X) where
  r F G := Nonempty (F.obj ≅ G.obj)
  iseqv :=
    ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e ≪≫ d⟩⟩

def deformationIso : Setoid (Deformation r X) where
  r F G := ∃ e : F.family.obj ≅ G.family.obj, F.mark ≫ e.hom.left = G.mark
  iseqv := by
    constructor
    · intro F
      exact ⟨Iso.refl _, Category.comp_id _⟩
    · rintro F G ⟨e, h⟩
      refine ⟨e.symm, ?_⟩
      change G.mark ≫ e.inv.left = F.mark
      have he : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg (fun f => f.left) e.hom_inv_id
      rw [← h, Category.assoc, he, Category.comp_id]
    · rintro F G H ⟨e, he⟩ ⟨d, hd⟩
      refine ⟨e ≪≫ d, ?_⟩
      change F.mark ≫ (e.hom.left ≫ d.hom.left) = H.mark
      rw [← Category.assoc, he, hd]

/-- The map on isomorphism classes given by forgetting the identification. -/
def forget : Quotient (deformationIso r X) → Quotient (familyIso r X) :=
  Quotient.map Deformation.family (fun _ _ ⟨e, _⟩ => ⟨e⟩)

theorem main :
    ∀ (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
      [IsLocalRing A] [IsArtinianRing A] (q : A →ₐ[k] k)
      (X : Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of k)))),
      Function.Bijective (forget (Spec.map (CommRingCat.ofHom q.toRingHom)) X) := by
  sorry

end OMA.S_mo_334882

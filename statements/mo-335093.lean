import Mathlib

/-!
# Partially commutative elements in powers of augmentation ideal
Source: https://mathoverflow.net/questions/335093

The image of a free group ring element belongs to the nth augmentation ideal power precisely
when all its grouped Fox coefficients of degree less than n vanish. The group is presented by
the commutations in the given relation. The Fox derivative on a signed word uses the Fox
product rule and the derivative of an inverse, and extends to the free group algebra by
linearity. The iterated derivative for a positive word differentiates first in its last
letter. In the scalar sum for each class, the terms are the augmentations of the images
of these derivatives for the words in the class. The exponent-sum homomorphism gives
the length of each positive word. The question page gives no proof of the equivalence.
-/

namespace OMA.S_mo_335093

variable {X : Type*}

def relations (r : X → X → Prop) : Set (FreeGroup X) :=
  { w | ∃ x y, r x y ∧
      w = (FreeGroup.of x * FreeGroup.of y) * (FreeGroup.of y * FreeGroup.of x)⁻¹ }

abbrev GroupOf (r : X → X → Prop) := PresentedGroup (relations r)

def positive (r : X → X → Prop) : Submonoid (GroupOf r) :=
  Submonoid.closure (Set.range (PresentedGroup.of : X → GroupOf r))

def letter (r : X → X → Prop) (x : X) : positive r :=
  ⟨PresentedGroup.of x, Submonoid.subset_closure ⟨x, rfl⟩⟩

def degree (r : X → X → Prop) : GroupOf r →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (by
    rintro _ ⟨x, y, _, rfl⟩
    simp)

noncomputable def augmentation (K : Type*) [CommRing K] (r : X → X → Prop) :
    MonoidAlgebra K (GroupOf r) →ₐ[K] K :=
  MonoidAlgebra.lift K K (GroupOf r) 1

noncomputable def forward (K : Type*) [CommRing K] (r : X → X → Prop) :
    MonoidAlgebra K (FreeGroup X) →ₐ[K] MonoidAlgebra K (GroupOf r) :=
  MonoidAlgebra.lift K _ _ ((MonoidAlgebra.of K _).comp (PresentedGroup.mk (relations r)))

noncomputable def foxWord (K : Type*) [CommRing K] (x : X) :
    List (X × Bool) → MonoidAlgebra K (FreeGroup X)
  | [] => 0
  | a :: rest => by
      classical
      let g := MonoidAlgebra.of K _ (FreeGroup.mk [a])
      exact (if a.1 = x then (if a.2 then 1 else -g) else 0) + g * foxWord K x rest

noncomputable def foxDeriv (K : Type*) [CommRing K] (x : X)
    (f : MonoidAlgebra K (FreeGroup X)) : MonoidAlgebra K (FreeGroup X) := by
  classical
  exact f.coeff.sum fun g c ↦ c • foxWord K x g.toWord

noncomputable def foxIter (K : Type*) [CommRing K] (w : List X)
    (f : MonoidAlgebra K (FreeGroup X)) : MonoidAlgebra K (FreeGroup X) :=
  w.foldr (foxDeriv K) f

def positiveWord (r : X → X → Prop) (w : List X) : positive r :=
  (w.map (letter r)).prod

noncomputable def groupedFox (K : Type*) [CommRing K] (r : X → X → Prop)
    (f : MonoidAlgebra K (FreeGroup X)) (u : positive r) : K := by
  classical
  exact ∑ᶠ w : {w : List X // positiveWord r w = u},
    augmentation K r (forward K r (foxIter K w.1 f))

theorem main : ∀ {K X : Type*} [CommRing K] (r : X → X → Prop) (n : ℕ)
    (f : MonoidAlgebra K (FreeGroup X)),
    forward K r f ∈ (RingHom.ker (augmentation K r).toRingHom) ^ n ↔
      ∀ w : positive r, Multiplicative.toAdd (degree r w.1) < (n : ℤ) →
        groupedFox K r f w = 0 := by
  sorry

end OMA.S_mo_335093

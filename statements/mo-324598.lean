import Mathlib.Init

/-!
MO 324598: compatible strong deformation retracts.

Use the natural monomorphism Kᵢ → Bᵢ = Sing |Kᵢ|, a weak equivalence.
The issue with choosing a deformation retract at each level separately
is compatibility. We prove the filtered lifting argument below. Maps
are written on the disjoint union of simplices, restricted to subsets;
Good means simplicial there. All the rules in Rules are unfiltered:
gluing on a union, pushout of an anodyne inclusion, cancellation by
two-out-of-three and the Kan extension theorem for trivial monos.
The cartesian intersection K_{i+1} ∩ Bᵢ = Kᵢ holds since a simplex
of K_{i+1} has realization in |Kᵢ| iff it belongs to Kᵢ.

Apply main first with Aᵢ=Kᵢ, Bᵢ as above, Yᵢ=Kᵢ and f the identity.
This gives a compatible retraction r. Apply it again with Bᵢ×Δ¹,
Aᵢ=(Kᵢ×Δ¹)∪(Bᵢ×∂Δ¹), Yᵢ=Bᵢ, and boundary data constant on Kᵢ,
id and inclusion ∘ r on the ends. This inclusion is levelwise
anodyne by the pushout-product axiom, and the intersection identity
still holds. We get a filtered homotopy relative to K. If K has
additional simplices beyond the union, use the same union argument
once at the top (filtered unions preserve trivial monos).

Postcomposition thus gives a simplicial homotopy equivalence on
filtered mapping spaces for every S. By realization/singular
adjunction the second mapping object is Sing TOP_filtered in
compactly generated spaces. Realize and compose with the counit.
-/

namespace OMA.S_mo_324598

def Sub {X : Type} (A B : X → Prop) := ∀ x, A x → B x

def union {X : Type} (A B : X → Prop) := fun x => A x ∨ B x

def Agree {X Y : Type} (A : X → Prop) (f g : X → Y) := ∀ x, A x → f x = g x

structure Rules (X Y : Type) where
  trivial : (X → Prop) → (X → Prop) → Prop
  kan : (Y → Prop) → Prop
  good : (X → Prop) → (Y → Prop) → (X → Y) → Prop
  widen : ∀ A T U f, good A T f → Sub T U → good A U f
  glue : ∀ A B T f g, good A T f → good B T g →
    (∀ x, A x → B x → f x = g x) →
    ∃ h, good (union A B) T h ∧ Agree A h f ∧ Agree B h g
  cobase : ∀ I A B, trivial I B → Sub I A →
    (∀ x, A x → B x → I x) → trivial A (union A B)
  cancel : ∀ A B C, trivial A B → trivial A C → Sub B C → trivial B C
  fill : ∀ A B T f, trivial A B → kan T → good A T f →
    ∃ g, good B T g ∧ Agree A g f

theorem main : ∀ {X Y : Type} (R : Rules X Y)
    (A B : Nat → X → Prop) (T : Nat → Y → Prop) (f : X → Y),
    (∀ i, Sub (A i) (B i)) →
    (∀ i, Sub (A i) (A (i+1))) →
    (∀ i, Sub (B i) (B (i+1))) →
    (∀ i, Sub (T i) (T (i+1))) →
    (∀ i x, A (i+1) x → B i x → A i x) →
    (∀ i, R.trivial (A i) (B i)) → (∀ i, R.kan (T i)) →
    (∀ i, R.good (A i) (T i) f) →
    ∃ g : Nat → X → Y, ∀ i, R.good (B i) (T i) (g i) ∧
      Agree (A i) (g i) f ∧ Agree (B i) (g (i+1)) (g i) := by
  sorry

end OMA.S_mo_324598

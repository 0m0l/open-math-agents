import Mathlib
/-! # Projective and Quasiprojective quotients
https://mathoverflow.net/questions/264723

Use the orbit, quotient-topology and invariant-regular-functions description of a
finite geometric quotient. We describe an open subvariety by its open in the
ambient scheme; its sections on smaller opens are the ambient sections there.
The argument does not require projectivity. -/
namespace OMA.S_mo_264723
open CategoryTheory AlgebraicGeometry

/-- The orbit quotient and invariant sheaf conditions over the open `V` of the target.
The quotient topology on this open is expressed using ambient subsets contained in it. -/
def QuotientOver {G : Type} [Group G] {X Y : Scheme} (a : G →* Aut X)
    (q : X ⟶ Y) (V : Y.Opens) : Prop :=
  (∀ y ∈ V, ∃ x, q x = y) ∧
  (∀ x x' : X, q x ∈ V → (q x = q x' ↔ ∃ g : G, (a g).hom x = x')) ∧
  (∀ S : Set Y, S ⊆ V → (IsOpen S ↔ IsOpen (q ⁻¹' S))) ∧
  (∀ W : Y.Opens, W ≤ V → Function.Injective (q.app W) ∧
    ∀ t : Γ(X, q ⁻¹ᵁ W), (∃ s, q.app W s = t) ↔
      ∀ (g : G) (h : q ⁻¹ᵁ W ≤ (a g).hom ⁻¹ᵁ (q ⁻¹ᵁ W)),
        (a g).hom.appLE _ _ h t = t)

/-- The complement quotient is the open complement of the image of the fixed
subscheme. The fixed subscheme is specified by its functor of points. -/
theorem main : ∀ {G : Type} [Group G] [Finite G] {X Y F : Scheme}
    (a : G →* Aut X) (q : X ⟶ Y) (i : F ⟶ X) [IsClosedImmersion i],
    (∀ (T : Scheme) (f : T ⟶ X), (∃ u : T ⟶ F, u ≫ i = f) ↔
        ∀ g : G, f ≫ (a g).hom = f) →
    QuotientOver a q ⊤ → ∃ V : Y.Opens,
      (V : Set Y) = (q '' Set.range i)ᶜ ∧
      q ⁻¹' (V : Set Y) = (Set.range i)ᶜ ∧ QuotientOver a q V := by sorry
end OMA.S_mo_264723

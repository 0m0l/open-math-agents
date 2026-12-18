import Mathlib
/-! # Irreducibility in a category
https://mathoverflow.net/questions/409505

Only a commutative monoid law up to object isomorphism is needed; no coherence on chosen arrows enters. A symmetric monoidal product supplies the hypotheses. Primality below uses its zero-free divisibility formulation.
-/
namespace OMA.S_mo_409505
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
def isoRel (C : Type u) [Category.{v} C] : Setoid C where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X => ⟨Iso.refl X⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩
def cl (X : C) : Quotient (isoRel C) := Quotient.mk _ X

theorem main : ∀ (t : C → C → C) (e : C),
    (∀ {A B D E}, Nonempty (A ≅ B) → Nonempty (D ≅ E) → Nonempty (t A D ≅ t B E)) →
    (∀ A B D, Nonempty (t (t A B) D ≅ t A (t B D))) →
    (∀ A, Nonempty (t e A ≅ A)) →
    (∀ A B, Nonempty (t A B ≅ t B A)) →
    ∃ m : CommMonoid (Quotient (isoRel C)), letI := m;
      let unitObj := fun A => ∃ B, Nonempty (t A B ≅ e)
      let factor := fun A D => ∃ B, Nonempty (D ≅ t A B)
      (1 = cl e) ∧ (∀ A B, cl A * cl B = cl (t A B)) ∧
      (∀ A, IsUnit (cl A) ↔ unitObj A) ∧
      (∀ A D, cl A ∣ cl D ↔ factor A D) ∧
      (∀ P, Irreducible (cl P) ↔ ¬unitObj P ∧ ∀ A B, Nonempty (P ≅ t A B) → unitObj A ∨ unitObj B) ∧
      (∀ P, (¬IsUnit (cl P) ∧ ∀ a b, cl P ∣ a*b → cl P ∣ a ∨ cl P ∣ b) ↔
        ¬unitObj P ∧ ∀ A B, factor P (t A B) → factor P A ∨ factor P B) := by sorry
end OMA.S_mo_409505

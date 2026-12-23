import Mathlib
/-! # Grothendieck groupoid associated to bicategory
https://mathoverflow.net/questions/344796

The underlying bicategorical construction needs no additive structure: take
2-isomorphism classes of arrows. Weak invertibility suffices. -/
namespace OMA.S_mo_344796
open CategoryTheory Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]
def rel (a b : B) : Setoid (a ⟶ b) where
  r f g := Nonempty (f ≅ g)
  iseqv := ⟨fun f => ⟨Iso.refl f⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩
abbrev H (a b : B) := _root_.Quotient (rel a b)
def cls {a b : B} (f : a ⟶ b) : H a b := Quotient.mk _ f

theorem main : ∀ (B : Type u) [Bicategory.{w,v} B],
  (∀ {a b : B} (f : a ⟶ b), ∃ g : b ⟶ a, Nonempty (f ≫ g ≅ 𝟙 a) ∧ Nonempty (g ≫ f ≅ 𝟙 b)) →
  ∃ comp : ∀ {a b c : B}, H a b → H b c → H a c,
    (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), comp (cls f) (cls g) = cls (f ≫ g)) ∧
    (∀ {a b : B} (x : H a b), comp (cls (𝟙 a)) x = x ∧ comp x (cls (𝟙 b)) = x) ∧
    (∀ {a b c d : B} (x : H a b) (y : H b c) (z : H c d), comp (comp x y) z = comp x (comp y z)) ∧
    (∀ {a b : B} (x : H a b), ∃ y : H b a, comp x y = cls (𝟙 a) ∧ comp y x = cls (𝟙 b)) := by sorry
end OMA.S_mo_344796

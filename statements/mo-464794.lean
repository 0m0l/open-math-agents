import Mathlib
/-! # Large V-categories admitting the construction of V-presheaves
https://mathoverflow.net/questions/464794 -/
namespace OMA.S_mo_464794
universe u
-- Concrete coordinates for enrichment over skeletal finite sets times truth values,
-- with cartesian tensor. Composition is finite-set composition data and transitivity.
structure Base (A : Type u) where
  size : A → A → Nat
  rel : A → A → Prop
  ident : ∀ a, Fin (size a a)
  comp : ∀ {a b c}, Fin (size a b) → Fin (size b c) → Fin (size a c)
  leftId : ∀ {a b} (f : Fin (size a b)), comp (ident a) f = f
  rightId : ∀ {a b} (f : Fin (size a b)), comp f (ident b) = f
  assoc : ∀ {a b c d} (f : Fin (size a b)) (g : Fin (size b c)) (h : Fin (size c d)), comp (comp f g) h = comp f (comp g h)
  refl : ∀ a, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
structure Psh {A : Type u} (C : Base A) where
  size : A → Nat
  flag : A → Prop
  act : ∀ {a b}, Fin (C.size a b) → Fin (size b) → Fin (size a)
  unitLaw : ∀ a x, act (C.ident a) x = x
  compLaw : ∀ {a b c} (f : Fin (C.size a b)) (g : Fin (C.size b c)) x, act (C.comp f g) x = act f (act g x)
  down : ∀ {a b}, C.rel a b → flag b → flag a
-- A parameterized wedge in the first coordinate, and the wedge condition in the second.
def Wedge {A : Type u} {C : Base A} (F G : Psh C) (T : Type) :=
  { k : ∀ a, T → Fin (F.size a) → Fin (G.size a) // ∀ a b (f : Fin (C.size a b)) t x, k a t (F.act f x) = G.act f (k b t x) }
theorem main : ∃ (A : Type 1) (C : Base A),
    (∀ F G : Psh C, ∃ (E : Type) (_ : Finite E) (p : Prop) (ev : Wedge F G E),
      (∀ (T : Type) (w : Wedge F G T), ∃! k : T → E, ∀ a t x, ev.val a (k t) x = w.val a t x) ∧
      (∀ q : Prop, (q → p) ↔ ∀ a, q → F.flag a → G.flag a)) ∧
    (∀ (B : Type) (D : Base B) (map : Psh D → Psh C), ∃ F : Psh C,
      ∀ G : Psh D, ¬ (∀ a, (map G).flag a ↔ F.flag a)) := by sorry
end OMA.S_mo_464794

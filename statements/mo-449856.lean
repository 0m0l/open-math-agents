import Mathlib

/-!
Source: https://mathoverflow.net/questions/449856
Credit: @Kay0k1

Strict transport case on wrapped Floer morphism complexes: mutually inverse chain maps modulo chain homotopies reflect and preserve boundaries on cycles and give surjectivity modulo boundaries. These are the cohomological full-faithfulness conditions; no geometric construction or essential surjectivity is claimed.
-/

namespace OMA.S_mo_449856

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : A →+ A) (δ : B →+ B)
    (f : A →+ B) (g : B →+ A) (h : A →+ A) (k : B →+ B),
    (∀ x, f (d x) = δ (f x)) → (∀ y, g (δ y) = d (g y)) →
    (∀ x, g (f x) - x = d (h x) + h (d x)) →
    (∀ y, f (g y) - y = δ (k y) + k (δ y)) →
    (∀ x, d x = 0 → ((∃ y, δ y = f x) ↔ ∃ z, d z = x)) ∧
    (∀ y, δ y = 0 → ∃ x, d x = 0 ∧ ∃ z, δ z = f x - y) := by
  sorry

end OMA.S_mo_449856

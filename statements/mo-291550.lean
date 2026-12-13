import Mathlib
/-! # Language representation problem regarding non-commutative, non-associative algebras
https://mathoverflow.net/questions/291550 -/
namespace OMA.S_mo_291550
inductive Parse (W : Type) where
  | word (w : W)
  | join (left right : Parse W)

abbrev V (n : ℕ) := Fin (n+2) → ℝ

theorem main : ∀ n : ℕ, ∃ m : V n → V n → V n,
    (∀ x y z, m (x+y) z = m x z + m y z) ∧
    (∀ (a : ℝ) x y, m (a • x) y = a • m x y) ∧
    (∀ x y z, m x (y+z) = m x y + m x z) ∧
    (∀ (a : ℝ) x y, m x (a • y) = a • m x y) ∧
    (∃ x y, 0 < dist (m x y) (m y x)) ∧
    (∃ x y z, 0 < dist (m (m x y) z) (m x (m y z))) ∧
    ∀ (W : Type) (lex : W → V n), ∃! f : Parse W → V n,
      (∀ w, f (.word w) = lex w) ∧ (∀ l r, f (.join l r) = m (f l) (f r)) := by sorry
end OMA.S_mo_291550

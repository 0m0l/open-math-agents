import Mathlib
/-! # Stability of Pontryagin difference
https://mathoverflow.net/questions/507062
-/
namespace OMA.S_mo_507062
abbrev P := ℝ × ℝ
def dot (u p : P) : ℝ := u.1*p.1 + u.2*p.2
def poly {F : ℕ} (A : Fin F → P) (b : Fin F → ℝ) : Set P := {p | ∀ i, dot (A i) p ≤ b i}
def diff (Y X : Set P) : Set P := {s | ∀ x ∈ X, s+x ∈ Y}
def decom (Y X : Set P) : Prop := Y = {p | ∃ x ∈ X, ∃ s ∈ diff Y X, p = x+s}
/-- The proposed implication, restricted to the plane (already enough to refute it). -/
theorem main : ∀ (F : ℕ) (A : Fin F → P) (b : Fin F → ℝ) (X : Set P),
  (∃ p, ∀ i, dot (A i) p < b i) →
  (∀ i, ∃ p, b i < dot (A i) p ∧ ∀ j, j ≠ i → dot (A j) p ≤ b j) →
  (∃ R : ℝ, ∀ p ∈ poly A b, |p.1| ≤ R ∧ |p.2| ≤ R) →
  decom (poly A b) X → ∃ ε : ℝ, 0 < ε ∧ ∀ s : Fin F → ℝ,
  (∀ i, 0 < s i ∧ s i < ε) → decom (poly A (fun i => b i * (1+s i))) X := by sorry
end OMA.S_mo_507062

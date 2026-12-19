import Mathlib
/-! # Sections of 2-vector bundles
https://mathoverflow.net/questions/67121

For the trivial bundle on the discrete natural numbers, the pointwise section category is not equivalent as a linear category to modules over a unital algebra. In fact even an equivalence respecting only the zero morphisms is impossible. -/
namespace OMA.S_mo_67121
open CategoryTheory
universe u
theorem main : ∀ (k : Type u) [Field k], ¬ ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A)
    (e : (ℕ → ModuleCat.{u} k) ≌ ModuleCat.{u} A),
    (∀ (X Y : ℕ → ModuleCat.{u} k), e.functor.map (show X ⟶ Y from fun _ => 0) = 0) ∧
    (∀ (X Y : ModuleCat.{u} A), e.inverse.map (0 : X ⟶ Y) = fun _ => 0) := by sorry
end OMA.S_mo_67121

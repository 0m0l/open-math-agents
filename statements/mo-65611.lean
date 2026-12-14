import Mathlib

/-! # Reformulation of amenability and growth rate of a group in terms of general metric spaces
https://mathoverflow.net/questions/65611

Subquestion on monotonicity, specialized to the infinite cyclic group with symmetric generators ±1. Its word length is absolute value. In the discrete word topology all maps are open and continuous. Packing k disjoint copies by injections is precisely embedding the product with Fin k.
-/
namespace OMA.S_mo_65611
noncomputable def ball (r : ℕ) : Finset ℤ := Finset.Icc (1 - (r : ℤ)) ((r : ℤ) - 1)
def sphere (r : ℕ) : Finset ℤ := {-(r : ℤ), (r : ℤ)}
def packs (r k : ℕ) : Prop := Nonempty ((Fin k × ↥(ball r)) ↪ ↥(sphere r))
theorem main : ∀ r : ℕ, 0 < r → ∀ k : ℕ, packs r k → packs (r+1) k := by sorry
end OMA.S_mo_65611

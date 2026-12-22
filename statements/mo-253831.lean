import Mathlib

/-!
# Does there exist a linear-time algorithm to find a basis of the null space of the adjacency matrix of a tree?

Source: https://mathoverflow.net/questions/253831
Credit: @marcusbuffett
-/

namespace OMA.S_mo_253831

open scoped Matrix BigOperators

/-- Deleting a leaf and its neighbor gives a kernel reduction with two explicit reconstruction equations. Star trees have nullity equal to their number of vertices minus two, so explicitly writing a dense basis has quadratic output size. -/
theorem main : (∀ (V : Type) [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj],
    (∀ i, G.Adj (.inl false) i ↔ i = .inl true) →
    ∀ x : Bool ⊕ V → ℚ, G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0) ∧
  ∀ n : ℕ,
    let G := SimpleGraph.starGraph (Sum.inl true : Bool ⊕ Fin n)
    G.IsTree ∧ Module.finrank ℚ ((G.adjMatrix ℚ).mulVecLin.ker) = n := by sorry

end OMA.S_mo_253831

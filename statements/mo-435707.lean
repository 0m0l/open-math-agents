import Mathlib

/-!
# When do two path algebras share an underlying graph?

Source: https://mathoverflow.net/questions/435707
Credit: @marcusbuffett
-/

namespace OMA.S_mo_435707

open scoped BigOperators

open Quiver

/-- The path algebra has one basis element for each directed path,
including the trivial paths. The vector space suffices to distinguish
the finite-dimensional and infinite-dimensional algebras. -/
abbrev PathSpace (V : Type*) [Quiver V] :=
  (Σ a b : V, Path a b) →₀ ℂ

abbrev cyclicSquare : Quiver (Fin 4) := ⟨fun x y => PLift (x + 1 = y)⟩

abbrev orderedSquare : Quiver (Fin 4) :=
  ⟨fun x y => PLift (x < y ∧ (x + 1 = y ∨ y + 1 = x))⟩

/-- For finite quivers without multiple arrows, finite dimensionality
is equivalent to absence of nontrivial closed paths. The same undirected
square admits orientations with both dimensionality behaviors. -/
theorem main :
    (∀ (V : Type*) [Finite V] [Quiver V] [∀ a b : V, Subsingleton (a ⟶ b)],
      FiniteDimensional ℂ (PathSpace V) ↔ ∀ (a : V) (p : Path a a), p.length = 0) ∧
    (∀ x y : Fin 4,
      (Nonempty (cyclicSquare.Hom x y) ∨ Nonempty (cyclicSquare.Hom y x)) ↔
      (Nonempty (orderedSquare.Hom x y) ∨ Nonempty (orderedSquare.Hom y x))) ∧
    ¬ FiniteDimensional ℂ (@PathSpace _ cyclicSquare) ∧
    FiniteDimensional ℂ (@PathSpace _ orderedSquare) := by
  sorry

end OMA.S_mo_435707

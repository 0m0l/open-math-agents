import Mathlib
/-! # An extremal problem in directed path systems
https://mathoverflow.net/questions/277383 -/
namespace OMA.S_mo_277383
/-- Vertices of each directed path in traversal order. -/
abbrev Paths (n m : ℕ) := Fin n → (Fin m ↪ Fin n)
def Before {n m : ℕ} (P : Paths n m) (p a b : Fin n) : Prop := ∃ i j, i < j ∧ P p i = a ∧ P p j = b
/-- A square with cyclic vertex labels, whose edges point from smaller to larger topological rank. -/
def Square {n m : ℕ} (P : Paths n m) (rank : Equiv.Perm (Fin 4)) : Prop := ∃ (v p : Fin 4 ↪ Fin n), ∀ i : Fin 4, Before P (p i) (v (min (rank i) (rank (i+1)))) (v (max (rank i) (rank (i+1))))
/-- A sublinear upper estimate for every acyclic orientation, including d: for paths on m vertices, floor(m/4)^4 ≤ 3 n^3. -/
theorem main : ∀ n m : ℕ, 0 < n → ∀ (P : Paths n m) (rank : Equiv.Perm (Fin 4)), ¬ Square P rank → n * (m / 4)^4 ≤ 3 * n^4 := by sorry
end OMA.S_mo_277383

import Mathlib

/-!
# Combinatorics of signed oriented graphs/skew-symmetric matrices

Source: https://mathoverflow.net/questions/28358
Credit: @zarnab222-dev

The question considers the adjacency matrix V of a complete oriented graph on n vertices:
v_ij = 1 or -1 according to the orientation of the edge between i and j, and v_ii = 0, so V is
skew-symmetric with entries 1 or -1 off the diagonal. It asserts: by a simple parity argument it
can be shown that det(V) is odd (hence positive) in the latter case, the latter case being n even.
Stated here: for every even n and every such integer matrix V, det V is odd. Only the parity
assertion is stated, not positivity. Vertices are Fin n; n = 0 is included (det of the empty
matrix is 1).
-/

namespace OMA.S_mo_28358

/-- `V` is the signed adjacency matrix of a complete oriented graph: zero diagonal, entries
`1` or `-1` off the diagonal, and skew-symmetric. -/
def IsSignedTournament {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, V i i = 0) ∧ (∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1) ∧ (∀ i j, V j i = - V i j)

theorem main : ∀ n : ℕ, Even n → ∀ V : Matrix (Fin n) (Fin n) ℤ,
    IsSignedTournament V → Odd V.det := by
  sorry

end OMA.S_mo_28358

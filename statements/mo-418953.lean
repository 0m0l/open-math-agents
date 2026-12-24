import Mathlib

/-!
A unitary matrix supported at one distance in a lattice cube

Source: https://mathoverflow.net/questions/418953

The question asks for examples of a unitary matrix indexed by the lattice points
of a cube centered at the origin, with entries zero away from a fixed distance.
The statement expresses the requested existence of one nontrivial finite example.

Formalization notes:
* A positive integer radius `r` gives the full cube of lattice points in
  $[-r,r]^3$. Each coordinate is encoded by an element of `Fin (2*r+1)`
  whose integer value is shifted by $-r$.
* The shifts cancel in coordinate differences. The squared distance is the sum
  of the three squared integer differences.
* The distance is specified by its positive integer square, as in the source.
  Positivity excludes a diagonal matrix at distance zero.
-/

namespace OMA.S_mo_418953

abbrev Cube (r : ℕ) := Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)

def squaredDistance {r : ℕ} (i j : Cube r) : ℤ :=
  ((i.1.val : ℤ) - j.1.val) ^ 2 +
  ((i.2.1.val : ℤ) - j.2.1.val) ^ 2 +
  ((i.2.2.val : ℤ) - j.2.2.val) ^ 2

theorem main : ∃ (r d : ℕ), 0 < r ∧ 0 < d ∧
    ∃ U : Matrix (Cube r) (Cube r) ℂ, U ∈ Matrix.unitaryGroup (Cube r) ℂ ∧
      ∀ i j, squaredDistance i j ≠ (d : ℤ) → U i j = 0 := by
  sorry

end OMA.S_mo_418953

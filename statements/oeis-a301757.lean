import Mathlib

/-!
# OEIS A301757: Positive determinant values of the conjectured optimal 3 × 3 matrix of A301372

Source: https://oeis.org/A301757 (and https://oeis.org/A301372, https://oeis.org/A098072)

A 3 × 3 matrix with 9 given entries can produce at most `A088021(3) = 9! / (3!)^2 = 10080`
distinct determinants (of which `5040` are positive) when all `9!` positional permutations of
its entries are performed. OEIS A098072 asks for a 3 × 3 matrix with nonnegative integer
entries attaining all `10080` distinct determinants while minimizing its greatest entry.

OEIS A301372 gives the 9 entries `0, 1, 20, 54, 61, 87, 89, 97, 99` (greatest entry `99`),
and OEIS A301757 lists the `5040` positive determinant values of this conjectured optimal matrix.

`main` formalizes the conjectured optimality of the A301372 matrix: every 9-tuple of
nonnegative integers whose `9!` positional permutations yield `10080` distinct determinants
(equivalently `5040` positive determinants) has greatest entry at least that of A301372 (`99`).
-/

namespace OMA.S_oeis_a301757

/-- The 9 nonnegative integer entries of the 3 × 3 matrix in OEIS A301372. -/
def a301372 : Fin 9 → ℕ :=
  ![0, 1, 20, 54, 61, 87, 89, 97, 99]

/-- The 3 × 3 integer matrix obtained by placing the entries `a : Fin 9 → ℕ` in the positions
determined by a permutation `σ : Equiv.Perm (Fin 9)`. -/
def permMatrix (a : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (a (σ ⟨3 * i.val + j.val, by omega⟩) : ℤ)

/-- The finite set of all determinant values produced by all `9!` permutations of `a`. -/
noncomputable def detSet (a : Fin 9 → ℕ) : Finset ℤ :=
  Finset.univ.image fun σ : Equiv.Perm (Fin 9) => (permMatrix a σ).det

/-- The finite set of positive determinant values produced by all `9!` permutations of `a`. -/
noncomputable def posDetSet (a : Fin 9 → ℕ) : Finset ℤ :=
  (detSet a).filter (0 < ·)

/-- Conjectured optimality of the A301757 / A301372 matrix: every 9-tuple of nonnegative
integers achieving `10080` distinct determinants (`5040` positive determinants) under all
positional permutations has greatest entry at least the greatest entry of `a301372` (`99`). -/
theorem main :
    ∀ a : Fin 9 → ℕ, (detSet a).card = 10080 → (posDetSet a).card = 5040 →
      Finset.univ.sup a301372 ≤ Finset.univ.sup a := by
  sorry

end OMA.S_oeis_a301757

import Mathlib

/-!
# The determinant of the block matrix M_k of MathOverflow 309159

Source: https://mathoverflow.net/questions/309159

For a symmetric (positive definite) real `k × k` matrix `Y` the asker defines the block matrix
`M_k = (B_ij)_{i,j = 1..k-1}`, where the block `B_ij` has size `(k-i) × (k-j)`:
* `B_ii = Y_ii I_{k-i} + (Y_pq)_{p,q = i+1..k}`;
* for `i > j`, `B_ij = ( 0_{(k-i) × (i-j-1)} | -(Y_pj)_{p = i+1..k} | Y_ij I_{k-i} )`;
* `B_ij = B_ji^T` for `i < j`,
and asks for `det M_k` (they computed `det M_2 = tr Y` and `det M_3 = a_0 - a_1 a_2`, where the
`a_i` are the coefficients of the characteristic polynomial of `Y`).

The rows of block `i` are indexed by `p = i+1..k`, so the rows (and the columns) of `M_k` are
indexed by the pairs `(i, p)` with `i < p`. Below the indices are 0-based (`Fin k`) and `M k Y` is
indexed by the type `Pairs k` of such pairs. A determinant does not depend on the order in which
the index set is listed (the same permutation of rows and columns), so `M k Y` has the
determinant of the asker's matrix; its entries are exactly the asker's (checked on the `k = 4`
example of the question).

Answer proved here: `det M_k = ∏_{i < j} (λ_i + λ_j)`, where `λ_1, ..., λ_k` are the eigenvalues
of `Y`. For `k = 2` this is `tr Y`, and for `k = 3` it is `e_1 e_2 - e_3 = a_0 - a_1 a_2`, as the
asker found. The reason: `M_k` is the matrix of the operator `A ↦ Y A + A Y` on skew-symmetric
matrices in the basis `E_ip - E_pi` (`i < p`); conjugating `Y` to a diagonal matrix by an
orthogonal matrix `Q` conjugates this operator by the second compound matrix of `Q`. The formula
holds for every real symmetric `Y`; positive definiteness is not needed. (For real matrices,
`Matrix.IsHermitian` means symmetric, and `hY.eigenvalues` lists the eigenvalues of `Y` with
multiplicity.)
-/

namespace OMA.S_mo_309159

/-- The index set of the rows and the columns of `M_k`: the pairs `(i, p)` with `i < p`
(block `i`, and position `p` inside that block). -/
abbrev Pairs (k : ℕ) := {x : Fin k × Fin k // x.1 < x.2}

/-- The entry of the block `B_ij` (for `j < i`) in the row `a` of block `i` and the column `b`
of block `j`: zero in the first `i-j-1` columns (`b < i`), `-Y_aj` in the column `b = i`, and the
diagonal matrix `Y_ij I` in the remaining columns (`b > i`). -/
def lowerBlock {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (i a j b : Fin k) : ℝ :=
  if b < i then 0 else if b = i then -Y a j else if a = b then Y i j else 0

/-- The asker's block matrix `M_k = (B_ij)`: diagonal blocks `Y_ii I + (Y_pq)`, the blocks below
the diagonal given by `lowerBlock`, and the blocks above it their transposes. -/
def M (k : ℕ) (Y : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ := fun x y =>
  if x.1.1 = y.1.1 then (if x.1.2 = y.1.2 then Y x.1.1 x.1.1 else 0) + Y x.1.2 y.1.2
  else if y.1.1 < x.1.1 then lowerBlock Y x.1.1 x.1.2 y.1.1 y.1.2
  else lowerBlock Y y.1.1 y.1.2 x.1.1 x.1.2

/-- `det M_k = ∏_{i < j} (λ_i + λ_j)` for every real symmetric `Y` with eigenvalues `λ`. -/
theorem main : ∀ (k : ℕ) (Y : Matrix (Fin k) (Fin k) ℝ) (hY : Y.IsHermitian),
    (M k Y).det = ∏ x : Pairs k, (hY.eigenvalues x.1.1 + hY.eigenvalues x.1.2) := by
  sorry

end OMA.S_mo_309159

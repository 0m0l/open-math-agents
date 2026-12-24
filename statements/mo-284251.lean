import Mathlib

/-!
# Rank of Truncations of Block Binomial Coefficient Matrices

Source: https://mathoverflow.net/questions/284251
Credit: @zarnab222-dev

The source displays the 6 x 6 block Pascal matrix A = M^(2,2) and its truncation
A_[1,2:5],[0:4] (rows 1 to 5 and columns 0 to 4, counting from 0), and asserts that this
truncation has rank 4. This states that assertion for the matrix A exactly as displayed in the
source, over the rationals; the truncation is A with row 0 and column 5 removed, written as the
submatrix along Fin.succ (rows) and Fin.castSucc (columns).
-/

namespace OMA.S_mo_284251

/-- The matrix M^(2,2) as displayed in the source. -/
def A : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 1, 1, 1, 1, 0;
     0, 0, 1, 0, 1, 1]

theorem main : (A.submatrix Fin.succ Fin.castSucc).rank = 4 := by
  sorry

end OMA.S_mo_284251

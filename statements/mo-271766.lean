import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-!
# Krylov vectors of a companion matrix do not see its last column

Source: https://mathoverflow.net/questions/271766, comment by Federico Poloni on the question
(the question has no answer): take a companion matrix (nontrivial entries in the last
column); `n - 1` iterations of the power method or of Arnoldi with starting vector `e₁` tell
nothing about the last column, while the singular values clearly depend on the last column.
Credit: @yhay81

Conventions. The matrix has size `n + 1`, indices `Fin (n + 1)`, and `e₁` is
`Pi.single 0 1`. The companion matrix `C c` has ones on the subdiagonal, the vector `c` as
its last column, and zeros elsewhere. The power method and Arnoldi started at `e₁` only use
the Krylov vectors `e₁, C e₁, C² e₁, …`.

Stated here: (1) for every `k ≤ n`, `C^k e₁ = e_{k+1}` whatever `c` is, so the first `n`
iterations (all of `e₁, …, Cⁿ e₁`) are the same for every last column `c`; (2) the singular
values do depend on `c`: their sum of squares, `trace (Cᵀ C)`, equals `n + ∑ cᵢ²`.

Not stated: the question's complexity claim (the cost of computing the largest singular
value), and the comment's conclusion about worst-case running time.
-/

namespace OMA.S_mo_271766

/-- The companion matrix with last column `c` and ones on the subdiagonal. -/
def C {n : ℕ} (c : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if j = Fin.last n then c i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The first `n + 1` Krylov vectors of `C c` from `e₁` are `e₁, …, e_{n+1}` for every `c`,
while `trace (Cᵀ C) = n + ∑ cᵢ²` depends on `c`. -/
theorem main : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ),
    (∀ k (hk : k ≤ n), (C c ^ k).mulVec (Pi.single 0 1) = Pi.single ⟨k, Nat.lt_succ_of_le hk⟩ 1) ∧
    ((C c).transpose * C c).trace = n + ∑ i, c i ^ 2 := by
  sorry

end OMA.S_mo_271766

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-!
# The Koopman matrix `G_xx⁻¹ G_yx` is similar to a transposed companion matrix

Source: https://mathoverflow.net/questions/477343, the answer (the key deterministic step of
its sketch). With rows `u₁, …, u_{n+1}` of `U`, `X = (u₁; …; u_n)`, `Y = (u₂; …; u_{n+1})`,
`A = G_xx = X Xᵀ` and `B = G_yx = Y Xᵀ`, write the orthogonal projection of `u_{n+1}` on
`span(u₁, …, u_n)` as `∑ c_j u_j` and let `C` be the companion matrix with ones on the
subdiagonal and last column `(c₁, …, c_n)`. The answer states `B = Cᵀ A`, so that
`K = A⁻¹ B = A⁻¹ Cᵀ A` is similar to `Cᵀ` and its eigenvalues are the zeros of
`det(zI - C)`.
Credit: @yhay81

Conventions. The matrices have size `n + 1` (so `n + 2` vectors), indices `Fin (n + 1)`;
the vectors `u_i` lie in `ℝ^m` (`Fin m → ℝ`), `⬝ᵥ` is the dot product. That `∑ c_j u_j` is
the orthogonal projection of `u_{n+2}` is expressed by `(u_{n+2} - ∑ c_j u_j) ⬝ᵥ u_i = 0` for
`i = 1, …, n + 1`. The companion matrix `C` has `C i j = 1` when `i = j + 1` and `j` is not
the last column, last column `c`, and zeros elsewhere.

Stated here: (1) `B = Cᵀ A`; (2) when `A` is invertible (the `u_i`, `i ≤ n + 1`, linearly
independent), `A⁻¹ B` has the same characteristic polynomial as `C`.

Not stated: the question's observation and the answer's main claim (as the size grows, most
eigenvalues of the random matrix `K` cluster near the unit circle), and all the probabilistic
estimates of the answer.
-/

namespace OMA.S_mo_477343

/-- The companion matrix with ones on the subdiagonal and last column `c`. -/
def C {n : ℕ} (c : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if j = Fin.last n then c i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- `X`: the rows `u₁, …, u_{n+1}`. -/
def Xm {n m : ℕ} (u : Fin (n + 2) → Fin m → ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i => u i.castSucc

/-- `Y`: the rows `u₂, …, u_{n+2}`. -/
def Ym {n m : ℕ} (u : Fin (n + 2) → Fin m → ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i => u i.succ

/-- If `∑ c_j u_j` is the orthogonal projection of the last vector on the span of the others,
then `G_yx = Cᵀ G_xx`, and `G_xx⁻¹ G_yx` has the characteristic polynomial of `C` when `G_xx`
is invertible. -/
theorem main : ∀ (n m : ℕ) (u : Fin (n + 2) → Fin m → ℝ) (c : Fin (n + 1) → ℝ),
    (∀ i : Fin (n + 1), (u (Fin.last (n + 1)) - ∑ j, c j • u j.castSucc) ⬝ᵥ u i.castSucc = 0) →
      Ym u * (Xm u).transpose = (C c).transpose * (Xm u * (Xm u).transpose) ∧
      (IsUnit (Xm u * (Xm u).transpose).det →
        ((Xm u * (Xm u).transpose)⁻¹ * (Ym u * (Xm u).transpose)).charpoly = (C c).charpoly) := by
  sorry

end OMA.S_mo_477343

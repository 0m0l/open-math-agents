import Mathlib

namespace OMA.S_mo_26276

/-- The affine Dwork quintic polynomial `x_1^5 + x_2^5 + x_3^5 + x_4^5 + 1 - 5 x_1 x_2 x_3 x_4`. -/
def dworkQuintic (x : Fin 4 → ℂ) : ℂ :=
  (x 0) ^ 5 + (x 1) ^ 5 + (x 2) ^ 5 + (x 3) ^ 5 + 1 - 5 * x 0 * x 1 * x 2 * x 3

/-- The Hessian matrix of the affine Dwork quintic at a point `a : Fin 4 → ℂ`. -/
def dworkHessian (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if i = j then 20 * (a i) ^ 3
    else -5 * ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), a k

theorem main :
    ∀ a : Fin 4 → ℂ, (∀ i, (a i) ^ 5 = 1) → a 0 * a 1 * a 2 * a 3 = 1 →
      dworkQuintic a = 0 ∧
      (dworkHessian a).det ≠ 0 ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℂ, IsUnit A.det ∧
        ∀ v : Fin 4 → ℂ,
          (1 / 2 : ℂ) * (∑ i : Fin 4, ∑ j : Fin 4, v i * dworkHessian a i j * v j) =
            ∑ k : Fin 4, (A.mulVec v k) ^ 2 := by
  sorry

end OMA.S_mo_26276

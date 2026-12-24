import Mathlib

namespace OMA.S_mo_322713

/-- For any symmetric 2×2 real stress-energy tensor `T`, the 2D complex-coordinate
`T\bar{T}` operator `T_{zz} T_{\bar{z}\bar{z}} - T_{z\bar{z}}^2` equals
`-(1/4) det(T)`, and the Euclidean bilocal contraction
`∑_{i,j} T_{ij}^2 - (tr T)^2` equals `-2 det(T)`. -/
theorem main :
    ∀ (T : Matrix (Fin 2) (Fin 2) ℝ), T.IsSymm →
      let Tzz : ℂ := ((T 0 0 - T 1 1 : ℝ) - 2 * Complex.I * (T 0 1 : ℝ)) / 4
      let Tzbzb : ℂ := ((T 0 0 - T 1 1 : ℝ) + 2 * Complex.I * (T 0 1 : ℝ)) / 4
      let Tzzb : ℂ := ((T 0 0 + T 1 1 : ℝ) : ℂ) / 4
      Tzz * Tzbzb - Tzzb ^ 2 = -((T.det : ℂ) / 4) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (T i j) ^ 2) - (Matrix.trace T) ^ 2 = -2 * T.det := by
  sorry

end OMA.S_mo_322713

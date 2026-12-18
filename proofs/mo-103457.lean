import OMAStatements.S_mo_103457

open OMA.S_mo_103457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103457.main) := by
  intro h
  have hcm : CompletelyMonotone ((0 : SchwartzMap ℝ ℝ) : ℝ → ℝ) := by
    intro k t _
    simp
  have hW : InW 1 (0 : ℝ → ℝ) := by
    simpa using ((h (0 : SchwartzMap ℝ ℝ) (by simp)).mpr hcm) 1 (by decide)
  let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hξ : ξ ≠ 0 := by simp [ξ]
  have hFourier : fhat 1 (0 : ℝ → ℝ) = 0 := by
    funext x
    simp [fhat, radial]
  have hpd := hW ξ hξ
  have hzero : (Matrix.diagonal (0 : Fin 1 → ℝ)).PosDef := by
    have he : (fun i j : Fin 1 =>
        hessian 1 (0 : ℝ → ℝ) ξ i j - hessian 1 (0 : ℝ → ℝ) 0 i j) =
          Matrix.diagonal (0 : Fin 1 → ℝ) := by
      ext i j
      simp [hessian, hFourier]
    exact he ▸ hpd
  simpa using Matrix.posDef_diagonal_iff.mp hzero (0 : Fin 1)

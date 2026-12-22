import OMAStatements.S_mo_420860
import Mathlib

-- Problem: mo-420860
-- Upstream: https://mathoverflow.net/questions/420860
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_420860.main := by
  have factor : (∀ (m f : ℕ)
      (ψ : (Fin m → ℝ) → (Fin m → ℝ))
      (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
      (x : Fin m → ℝ) (y : Fin f → ℝ)
      (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
      (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
      (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ)),
      HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ p.1, g p.1 p.2)) L (x, y) →
      HasFDerivAt ψ A x →
      HasFDerivAt (g x) D y →
      LinearMap.det L.toLinearMap =
        LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap) := by
    intro m f ψ g x y L A D hL hA hD
    have proj := hA.comp (x, y) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))
    have top := hL.fst.unique proj
    have bot := (hL.snd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).unique hD
    have ht (p) : (L p).1 = A p.1 := DFunLike.congr_fun top p
    have hb (v) : (L (0, v)).2 = D v := DFunLike.congr_fun bot v
    let b := Pi.basisFun ℝ (Fin m)
    let c := Pi.basisFun ℝ (Fin f)
    let B : Matrix (Fin f) (Fin m) ℝ := Matrix.of fun i j => c.repr (L (b j, 0)).2 i
    have blocks : LinearMap.toMatrix (b.prod c) (b.prod c) L.toLinearMap =
        Matrix.fromBlocks (LinearMap.toMatrix b b A.toLinearMap) 0 B
          (LinearMap.toMatrix c c D.toLinearMap) := by
      ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, ht, B]
      exact congrArg (fun w => c.repr w i) (hb (c j))
    rw [← LinearMap.det_toMatrix (b.prod c), blocks, Matrix.det_fromBlocks_zero₁₂,
      LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  refine ⟨factor, ?_⟩
  intro m f ι ψ g x y L A D hL hA hD
  have eqn (i) := factor m f (ψ i) (g i) (x i) (y i) (L i) (A i) (D i) (hL i) (hA i) (hD i)
  simp only [eqn]
  exact ⟨fun h i => mul_pos (h.1 i) (h.2 i),
    fun h i => pos_of_mul_pos_right (h.2 i) (h.1 i).le,
    fun h i => pos_of_mul_pos_left (h.1 i) (h.2 i).le⟩

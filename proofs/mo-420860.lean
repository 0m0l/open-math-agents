import OMAStatements.S_mo_420860

open OMA.S_mo_420860

namespace OMA.P_mo_420860

theorem det_factor (m f : ℕ)
    (ψ : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (x : Fin m → ℝ) (y : Fin f → ℝ)
    (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ))
    (hL : HasFDerivAt (fun p => (ψ p.1, g p.1 p.2)) L (x, y))
    (hA : HasFDerivAt ψ A x) (hD : HasFDerivAt (g x) D y) :
    LinearMap.det L.toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap := by
  classical
  have hFirst : ∀ p, (L p).1 = A p.1 := by
    have hBase : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => ψ p.1)
        (A.comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ))) (x, y) :=
      hA.comp (x, y) hasFDerivAt_fst
    have h := hL.fst.unique hBase
    intro p
    exact congrArg (fun M : _ →L[ℝ] _ => M p) h
  have hFiber : ∀ v, (L (0, v)).2 = D v := by
    have h := (hL.snd.comp y (hasFDerivAt_prodMk_right x y)).unique hD
    intro v
    exact congrArg (fun M : _ →L[ℝ] _ => M v) h
  let b := Pi.basisFun ℝ (Fin m)
  let c := Pi.basisFun ℝ (Fin f)
  let C : Matrix (Fin f) (Fin m) ℝ :=
    Matrix.of fun i j => c.repr (L ((b.prod c) (Sum.inl j))).2 i
  have hMatrix :
      LinearMap.toMatrix (b.prod c) (b.prod c) L.toLinearMap =
        Matrix.fromBlocks (LinearMap.toMatrix b b A.toLinearMap) 0 C
          (LinearMap.toMatrix c c D.toLinearMap) := by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, hFirst, Module.Basis.prod_apply_inl_fst]
    · simp [LinearMap.toMatrix_apply, hFirst, Module.Basis.prod_apply_inr_fst]
    · simp [LinearMap.toMatrix_apply, C]
    · have hj : (b.prod c) (Sum.inr j) = (0, c j) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst b c j) (Module.Basis.prod_apply_inr_snd b c j)
      simp [LinearMap.toMatrix_apply, hj, hFiber]
  rw [← LinearMap.det_toMatrix (b.prod c), hMatrix, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

end OMA.P_mo_420860

theorem OMA.solution : type_of% @OMA.S_mo_420860.main := by
  constructor
  · exact OMA.P_mo_420860.det_factor
  · intro m f ι ψ g x y L A D hL hA hD
    have h i := OMA.P_mo_420860.det_factor m f (ψ i) (g i) (x i) (y i)
      (L i) (A i) (D i) (hL i) (hA i) (hD i)
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨ha, hd⟩ i
      rw [h i]
      exact mul_pos (ha i) (hd i)
    · intro ⟨ha, hl⟩ i
      exact (mul_pos_iff_of_pos_left (ha i)).mp (h i ▸ hl i)
    · intro ⟨hl, hd⟩ i
      exact (mul_pos_iff_of_pos_right (hd i)).mp (h i ▸ hl i)

import OMAStatements.S_mo_149348

open OMA.S_mo_149348

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_149348.main := by
  intro A n _ _ _ _ _ u hc h1 h2
  set E : Matrix n n A := fun i j => algebraMap ℂ A (Coalgebra.counit (R := ℂ) (u i j)) with hE
  have hEu : E * u = u := by
    ext i j
    have h := congrArg (TensorProduct.lid ℂ A) (Coalgebra.rTensor_counit_comul (R := ℂ) (u i j))
    rw [hc i j] at h
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h
    rw [Matrix.mul_apply]
    simpa [hE, Algebra.smul_def] using h
  have hE1 : E = 1 := by
    calc E = E * (u * Matrix.conjTranspose u) := by rw [h2, Matrix.mul_one]
      _ = (E * u) * Matrix.conjTranspose u := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [hEu, h2]
  have hSu : u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * u = 1 := by
    rw [← hE1]
    ext i j
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) (u i j)
    rw [hc i j] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
    rw [Matrix.mul_apply]
    simpa [hE] using h
  calc u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x)
      = u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * (u * Matrix.conjTranspose u) := by
        rw [h2, Matrix.mul_one]
    _ = (u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * u) * Matrix.conjTranspose u := by
        rw [Matrix.mul_assoc]
    _ = Matrix.conjTranspose u := by rw [hSu, Matrix.one_mul]

import OMAStatements.S_mo_167710

theorem OMA.solution : type_of% @OMA.S_mo_167710.main := by
  constructor
  · intro R A B C _ _ _ _ _ _ _ f g
    refine ⟨Algebra.TensorProduct.lift f g (fun a b => Commute.all (f a) (g b)), ?_, ?_⟩
    · constructor
      · ext a
        simp
      · ext b
        simp
    · intro h ⟨hf, hg⟩
      apply Algebra.TensorProduct.ext'
      intro a b
      have h1 : TensorProduct.tmul R a b =
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B) a) *
          (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) b) := by
        simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
      rw [h1, map_mul, map_mul]
      have ha : h (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B) a) = f a := by
        simpa using congrArg (fun φ => φ a) hf
      have hb : h (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) b) = g b := by
        simpa using congrArg (fun φ => φ b) hg
      rw [ha, hb]
      simp
  · let M1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let M2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
    refine ⟨ℤ, Polynomial ℤ, Polynomial ℤ, Matrix (Fin 2) (Fin 2) ℤ,
      inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      Polynomial.aeval M1, Polynomial.aeval M2, ?_⟩
    rintro ⟨h, hf, hg⟩
    have hcomm :
        (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) *
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) *
        (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) := by
      simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    have hmap := congrArg h hcomm
    rw [map_mul, map_mul] at hmap
    have hX1 : h (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) = M1 := by
      have := congrArg (fun φ => φ Polynomial.X) hf
      simpa using this
    have hX2 : h (Algebra.TensorProduct.includeRight (R := ℤ) (A := Polynomial ℤ) (B := Polynomial ℤ) Polynomial.X) = M2 := by
      have := congrArg (fun φ => φ Polynomial.X) hg
      simpa using this
    rw [hX1, hX2] at hmap
    have h00 := congrFun (congrFun hmap 0) 0
    simp [M1, M2, Matrix.mul_apply, Fin.sum_univ_two] at h00

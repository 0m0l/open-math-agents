import OMAStatements.S_mo_264370

open OMA.S_mo_264370 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264370.main := by
  classical
  intro m
  let D (z : ℂ) : Matrix (Fin m) (Fin m) ℂ := diagonal (fun _ => z)
  let P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
    fromBlocks 1 (D Complex.I) (D (1/2)) (D (-Complex.I/2))
  have hP : Pᵀ * splitForm m * P = 1 := by
    rw [← fromBlocks_one (l := Fin m) (m := Fin m) (α := ℂ)]
    simp only [P, splitForm, fromBlocks_transpose, fromBlocks_multiply, D,
      diagonal_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, diagonal_mul_diagonal]
    congr 1 <;> ext i j <;> by_cases h : i = j <;>
      simp [diagonal_apply, h, Matrix.one_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hu : IsUnit P := by
    exact IsUnit.of_mul_eq_one_right (Pᵀ * splitForm m) hP
  refine ⟨P, hu, hP, ?_⟩
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hu
  have hpi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hd
  have hit : (P⁻¹)ᵀ * Pᵀ = 1 := by
    rw [← transpose_mul, hpi, transpose_one]
  have cancel (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :
      (P⁻¹)ᵀ * (Pᵀ * A * P) * P⁻¹ = A := by
    calc
      _ = ((P⁻¹)ᵀ * Pᵀ) * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hit, hpi, Matrix.one_mul, Matrix.mul_one]
  have hj : (P⁻¹)ᵀ * P⁻¹ = splitForm m := by
    have h := cancel (splitForm m)
    rw [hP, Matrix.mul_one] at h
    exact h
  intro g
  have hg : (P⁻¹ * g * P)ᵀ * (P⁻¹ * g * P) =
      Pᵀ * (gᵀ * splitForm m * g) * P := by
    rw [← hj, transpose_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hg]
  constructor
  · intro h
    rw [h, hP]
  · intro h
    have hh := cancel (gᵀ * splitForm m * g)
    rw [h, Matrix.mul_one, hj] at hh
    exact hh.symm

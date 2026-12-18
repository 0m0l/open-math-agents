import OMAStatements.S_mo_458650
import Mathlib
-- Credit: @pankajarm

theorem OMA.padMatrix_mul_aux {R : Type} [CommRing R] {k : ℕ} (A B : Matrix (Fin k) (Fin k) R) :
    OMA.S_mo_458650.padMatrix (A * B) =
      OMA.S_mo_458650.padMatrix A * OMA.S_mo_458650.padMatrix B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [OMA.S_mo_458650.padMatrix, Fin.val_castSucc, Fin.val_last, lt_irrefl, dif_neg,
    not_false_eq_true, mul_zero, add_zero, Fin.is_lt, dif_pos, Fin.eta]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi, hj, Matrix.mul_apply]

theorem OMA.solution : type_of% @OMA.S_mo_458650.main := by
  intro R _ k
  let ι : Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    { toFun := OMA.S_mo_458650.padMatrix
      map_add' := by
        intro A B; ext i j
        simp only [OMA.S_mo_458650.padMatrix, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := by
        intro c A; ext i j
        simp only [OMA.S_mo_458650.padMatrix, Matrix.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  refine ⟨ι, fun A => rfl, ?_, ?_⟩
  · intro A B
    rw [map_sub]
    show OMA.S_mo_458650.padMatrix (A * B) - OMA.S_mo_458650.padMatrix (B * A) = _
    rw [OMA.padMatrix_mul_aux, OMA.padMatrix_mul_aux]
    rfl
  · intro A B h
    ext i j
    have := congrFun (congrFun h (Fin.castSucc i)) (Fin.castSucc j)
    simpa [ι, OMA.S_mo_458650.padMatrix] using this

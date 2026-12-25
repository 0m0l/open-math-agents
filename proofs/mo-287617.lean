import OMAStatements.S_mo_287617

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_287617.main := by
  intro R _ d
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]
  change
    (Matrix.blockDiagonal (fun _ : Fin d ↦ J)).transpose =
      -Matrix.blockDiagonal (fun _ : Fin d ↦ J) ∧ _
  have hT : J.transpose = -J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  have hJ : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hG (M : Matrix (Fin 2) (Fin 2) R) : M.transpose * J * M = M.det • J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  have hsim (g : Fin d → Matrix (Fin 2) (Fin 2) R) :
      (Matrix.blockDiagonal g).transpose * Matrix.blockDiagonal (fun _ : Fin d ↦ J) *
        Matrix.blockDiagonal g = Matrix.blockDiagonal (fun i ↦ (g i).det • J) := by
    rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    congr 1
    funext i
    exact hG (g i)
  have hdet (g : Fin d → Matrix (Fin 2) (Fin 2) R) :
      (Matrix.blockDiagonal g).det = ∏ i : Fin d, (g i).det := by
    exact Matrix.det_blockDiagonal g
  refine ⟨?_, ?_, fun g ↦ ⟨hsim g, hdet g⟩, ?_⟩
  · rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_neg]
    simp only [hT]
    rfl
  · rw [pow_two, ← Matrix.blockDiagonal_mul]
    change Matrix.blockDiagonal (fun _ : Fin d ↦ J * J) = -1
    rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_neg]
    simp only [hJ]
    rfl
  · intro g c hc
    rw [hsim g, hdet g]
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, and_true]
    exact Matrix.blockDiagonal_smul c (fun _ : Fin d ↦ J)

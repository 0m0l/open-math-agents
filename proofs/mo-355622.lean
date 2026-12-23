import OMAStatements.S_mo_355622
import Mathlib.Tactic.NormNum

/-- Each block of `H` has a zero first row and a standard basis vector as its second
row, while `W` selects the first row of each block. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  intro h
  let H : Matrix (Fin 3 × Fin 2) (Fin 3) ℝ :=
    fun p j => if p.2 = 1 ∧ p.1 = j then 1 else 0
  let W : Matrix (Fin 3) (Fin 3 × Fin 2) ℝ :=
    fun i p => if p.2 = 0 ∧ i = p.1 then 1 else 0
  have hH : H.rank = min (3 * 2) 3 := by
    have hI : H.submatrix (fun i : Fin 3 => (i, 1)) id = 1 := by
      ext i j
      change H (i, 1) j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      simp [H, Matrix.one_apply]
    have hlo := H.rank_submatrix_le (fun i : Fin 3 => (i, 1)) id
    rw [hI, Matrix.rank_one, Fintype.card_fin] at hlo
    have hhi : H.rank ≤ 3 := by simpa using H.rank_le_card_width
    exact le_antisymm hhi hlo
  have hW : W.rank = 3 := by
    have hI : W.submatrix id (fun j : Fin 3 => (j, 0)) = 1 := by
      ext i j
      change W i (j, 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      simp [W, Matrix.one_apply]
    have hlo := W.rank_submatrix_le id (fun j : Fin 3 => (j, 0))
    rw [hI, Matrix.rank_one, Fintype.card_fin] at hlo
    have hhi : W.rank ≤ 3 := by simpa using W.rank_le_card_height
    exact le_antisymm hhi hlo
  have hblock : ∀ i j : Fin 3, ∀ u : Fin 2, i ≠ j → W i (j, u) = 0 := by
    intro i j u hij
    simp [W, hij]
  have hzero : W * H = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.2 = 0
    · have hp' : p.2 ≠ 1 := by simp [hp]
      simp [H, hp']
    · simp [W, hp]
  have hlt := h 3 2 3 (by decide) (by decide) (by decide) H hH W hW hblock
  rw [hzero, Matrix.rank_zero] at hlt
  norm_num at hlt

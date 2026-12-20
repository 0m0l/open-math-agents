import OMAStatements.S_mo_414501
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_414501

theorem OMA.solution : type_of% @OMA.S_mo_414501.main := by
  intro R _
  have hone : sym2Mat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2Mat]
  have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) R, sym2Mat (A * B) = sym2Mat A * sym2Mat B := by
    intro A B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hdet : ∀ A : Matrix (Fin 2) (Fin 2) R, (sym2Mat A).det = A.det ^ 3 := by
    intro A
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [sym2Mat]
    ring
  refine ⟨hone, hmul, hdet, ?_⟩
  let f : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin 3) (Fin 3) R :=
    { toFun := sym2Mat
      map_one' := hone
      map_mul' := hmul }
  exact ⟨Units.map f, fun _ => rfl⟩

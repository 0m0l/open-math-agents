import OMAStatements.S_mo_218699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    ext i
    fin_cases i <;> simp [Q, dotProduct, Fin.sum_univ_two] <;> ring

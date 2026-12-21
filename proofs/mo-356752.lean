import OMAStatements.S_mo_356752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV hda hdC Ax Ay FA Bx By FB
  have hFA : FA.trace = 0 := by
    simp only [FA, Ax, Ay, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_mul_comm Cx Cy]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hFB : FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) := by
    have e2 : (degV : ℂ) / 2 * omega = dC.trace / 2 := by rw [hdC]; ring
    rw [← hda, e2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FA, FB, Ax, Ay, Bx, By, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring
  refine ⟨hFA, hFB, fun s => ?_⟩
  rw [hFB, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

import OMAStatements.S_mo_356752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV hda htr
  intro Ax Ay FA Bx By FB
  have ht : dC 0 0 + dC 1 1 = (degV : ℂ) * omega := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h2 : FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FA, FB, Ax, Ay, Bx, By, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.trace, hda] <;>
      first | ring1 | linear_combination ht | linear_combination (1/2 : ℂ) * ht | linear_combination (-1/2 : ℂ) * ht | linear_combination (-1 : ℂ) * ht
  refine ⟨?_, h2, ?_⟩
  · simp [FA, Ax, Ay, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply]
    ring
  · intro s
    rw [h2]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

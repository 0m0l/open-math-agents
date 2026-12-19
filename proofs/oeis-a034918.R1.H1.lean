import OMAReductions.R_oeis_a034918_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a034918_R1.H1 := by
  intro n A i h0
  rw [← Matrix.det_updateRow_add]
  have hrow : Function.update (A i) i.rev 1 + Function.update (A i) i.rev (-1) = (2 : ℤ) • A i := by
    ext j
    by_cases hj : j = i.rev
    · subst hj
      simp [h0]
    · simp [hj, two_mul]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

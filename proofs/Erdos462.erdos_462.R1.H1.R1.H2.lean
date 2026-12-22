import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1
import Mathlib

/-! Zeta has no zeros on the closed half-plane `1 ≤ re s`: Mathlib's
non-vanishing theorem (de la Vallée Poussin / Hadamard). -/

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R1.H2 := by
  intro z hz _
  exact riemannZeta_ne_zero_of_one_le_re hz

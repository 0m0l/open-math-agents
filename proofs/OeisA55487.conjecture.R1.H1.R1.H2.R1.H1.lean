import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-! Take `x = 2 a` and `y = n! / (2 a)`; `2 a ∣ n!` gives `n! = x y`. -/

theorem OMA.solution : OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n hn hnp
  obtain ⟨a, _, hdvd, _, hp1, hp2⟩ := h n (by omega) hnp
  exact ⟨2 * a, n.factorial / (2 * a), (Nat.mul_div_cancel' hdvd).symm, hp1, hp2⟩

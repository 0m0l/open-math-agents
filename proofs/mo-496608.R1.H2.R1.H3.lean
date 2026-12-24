import OMAReductions.R_mo_496608_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H3 := by
  intro n m K _ x hx
  have h10 := hx 1 0 one_ne_zero
  have hn (a : Fin n) : x 1 a - x 0 a ≠ 0 := by
    intro ha
    have hz : ∏ b, (x 1 b - x 0 b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) ha
    rw [hz] at h10
    simp at h10
  refine ⟨fun i a => (x i a - x 0 a) / (x 1 a - x 0 a), ?_, ?_, ?_⟩
  · funext a
    simp
  · funext a
    exact div_self (hn a)
  · intro i j hij
    simp only [← sub_div, sub_sub_sub_cancel_right]
    rw [Finset.prod_div_distrib, div_pow, hx i j hij, h10, div_one]

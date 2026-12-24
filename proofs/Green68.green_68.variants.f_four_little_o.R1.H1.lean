import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R1
import Mathlib

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_little_o_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨p₀, hp₀⟩ := hcore (m + 1) (Nat.succ_pos m)
  refine ⟨p₀, fun p _ hp => ?_⟩
  have hb := hp₀ p hp
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkε : 1 < ((m : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  have hb' : ((m : ℝ) + 1) * (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (p : ℝ) ^ 3 := by
    exact_mod_cast hb
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  have h1 : ((m : ℝ) + 1) * (Green68.maxNoThreeCollinear 4 p : ℝ) ≤
      ((m : ℝ) + 1) * (ε * (p : ℝ) ^ 3) := by nlinarith
  exact le_of_mul_le_mul_left h1 hk0

import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1

-- Step Erdos68.erdos_68.R1.H1.R1.H1
-- Credit: @Cameron-Lyons

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1.H1 := by
  intro n hn
  change ((1 / (((n + 2).factorial : ℚ) - 1) : ℚ) : ℝ) <
    1 / ((n + 1).factorial : ℝ) - 1 / ((n + 2).factorial : ℝ)
  push_cast
  have hf1_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hf2_eq : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hf1_ge2 : (2 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    have : 2 ≤ (n + 1).factorial := by
      calc
        2 = (2 : ℕ).factorial := by decide
        _ ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    exact_mod_cast this
  have hf2_pos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  have hf2_gt1 : (1 : ℝ) < ((n + 2).factorial : ℝ) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsub_pos : (0 : ℝ) < ((n + 2).factorial : ℝ) - 1 := by linarith
  have hrhs : 1 / ((n + 1).factorial : ℝ) - 1 / ((n + 2).factorial : ℝ) =
      ((n : ℝ) + 1) / ((n + 2).factorial : ℝ) := by
    rw [hf2_eq]
    field_simp
    ring
  rw [hrhs, div_lt_div_iff₀ hsub_pos hf2_pos]
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

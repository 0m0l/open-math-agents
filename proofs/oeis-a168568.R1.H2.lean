import OMAReductions.R_oeis_a168568_R1
import Mathlib
-- Step oeis-a168568.R1.H2
-- Credit: @lennyRug
theorem OMA.P_a168568.key (q : ℕ) (h : q % 50 = 23) : 100 * ((q ^ 2 - 29) / 100) + 29 = q ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 50 * k + 23 := ⟨q / 50, by omega⟩
  have h1 : (50 * k + 23) ^ 2 = 100 * (25 * k ^ 2 + 23 * k + 5) + 29 := by ring
  have h2 : (50 * k + 23) ^ 2 - 29 = 100 * (25 * k ^ 2 + 23 * k + 5) := by omega
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num), h1]

theorem OMA.solution : OMA.R_oeis_a168568_R1.H2 := by
  intro q hq hmod hp
  exact ⟨hp, q, hq, OMA.P_a168568.key q hmod⟩

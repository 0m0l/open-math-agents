import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H2.R2
-- Credit: @qitanda
-- H1 := ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →     ∃ b s : ℕ, b % 24 = 13 ∧ s ≤ 9 ∧ collatzStep^[s] b = a

open CollatzConjecture

private theorem halve_iter (a k : ℕ) : collatzStep^[k] (2^k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_right_comm, collatzStep,
      if_pos (even_iff_two_dvd.mpr (dvd_mul_left _ _)), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ih

private theorem ancestor (a k : ℕ) (hk : k ≤ 8) (hr : 2^k * a % 72 = 40) :
    ∃ b s : ℕ, b % 24 = 13 ∧ s ≤ 9 ∧ collatzStep^[s] b = a := by
  let b := (2^k * a - 1) / 3
  have hb : b % 24 = 13 := by dsimp [b]; omega
  have hodd : ¬ Even b := by rw [Nat.even_iff]; omega
  have hstep : collatzStep b = 2^k * a := by
    rw [collatzStep, if_neg hodd]
    dsimp [b]; omega
  exact ⟨b,k+1,hb,by omega,by rw [Function.iterate_succ_apply,hstep,halve_iter]⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a ha h3
  have hr : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h
  · apply ancestor a 8 (by decide)
    norm_num
    omega
  · apply ancestor a 7 (by decide)
    norm_num
    omega
  · apply ancestor a 6 (by decide)
    norm_num
    omega
  · apply ancestor a 3 (by decide)
    norm_num
    omega
  · apply ancestor a 4 (by decide)
    norm_num
    omega
  · apply ancestor a 5 (by decide)
    norm_num
    omega

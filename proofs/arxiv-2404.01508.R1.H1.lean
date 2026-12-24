import OMAReductions.R_arxiv_2404_01508_R1
import Mathlib

-- Step arxiv-2404.01508.R1.H1: An odd n not divisible by 3 is 1, 5, 7, 11, 13, 17, 19 or 23 modulo 24, and each of these squares to 1 modulo 24.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_2404_01508_R1.H1 := by
  show (∀ n : ℕ, Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24])
  intro n ho _ h3
  have h2 : n % 2 = 1 := Nat.odd_iff.mp ho
  have hcases : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨
      n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by
    omega
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]

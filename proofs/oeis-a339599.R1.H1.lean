import OMAReductions.R_oeis_a339599_R1
import Mathlib

-- Credit: @sashaMSU

open ArithmeticFunction

private theorem smallOfDeficient {n : ℕ}
    (bound : 2 * sigma 1 n < 3 * n)
    (perfect : ((sigma 1 n : ℤ) - 2 * n) ^ 2 = (sigma 1 n : ℤ)) : n < 6 := by
  by_contra! h
  have hn : (6 : ℤ) ≤ n := by exact_mod_cast h
  have hs : (2 : ℤ) * (sigma 1 n : ℤ) < 3 * n := by exact_mod_cast bound
  let d : ℤ := 2 * n - (sigma 1 n : ℤ)
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hσ : (sigma 1 n : ℤ) < 3 * d := by dsimp [d]; omega
  have he : d ^ 2 = (sigma 1 n : ℤ) := by dsimp [d]; nlinarith only [perfect]
  have hprod := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d - 3 by omega)
  nlinarith only [he, hσ, hprod]

private theorem checkSmall (n : ℕ) (odd : Odd n) (small : n < 6)
    (perfect : ((sigma 1 n : ℤ) - 2 * n) ^ 2 = (sigma 1 n : ℤ)) : n = 1 ∨ n = 3 := by
  have h : n = 1 ∨ n = 3 ∨ n = 5 := by rw [Nat.odd_iff] at odd; omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rw [show sigma 1 5 = 6 by decide +kernel] at perfect
    norm_num at perfect

/-- The abundancy bound forces the quadratically perfect number below six. -/
theorem OMA.solution : OMA.R_oeis_a339599_R1.H1 := by
  intro n odd bound perfect
  exact checkSmall n odd (smallOfDeficient bound perfect.2) perfect.2

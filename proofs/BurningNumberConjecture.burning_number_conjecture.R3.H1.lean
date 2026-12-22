import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3
-- Credit: @Oceanswave
/-! A connected finite graph is nonempty, so `s = Nat.sqrt (|V| - 1)` satisfies `s ^ 2 < |V|`, hence `s < √|V|` and `s + 1 ≤ ⌈√|V|⌉₊`. -/

theorem OMA.solution :
    OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro h V _ G hG
  refine (h G hG).trans ?_
  rw [Nat.add_one_le_ceil_iff]
  have := Fintype.card_pos_iff.2 hG.nonempty
  generalize Fintype.card V = n at this ⊢
  have := Nat.sqrt_le' (n - 1)
  have : ((n - 1).sqrt : ℝ) ^ 2 < n := by exact_mod_cast (by omega : (n - 1).sqrt ^ 2 < n)
  nlinarith [Real.sq_sqrt n.cast_nonneg, Real.sqrt_nonneg n, (Nat.cast_nonneg (n - 1).sqrt : (0 : ℝ) ≤ _)]

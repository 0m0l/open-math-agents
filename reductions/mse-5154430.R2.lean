import OMAStatements.S_mse_5154430

/-! Reduction by a finite verification and a complementary tail.
Credit: @bigdegenenergy. -/

namespace OMA.R_mse_5154430_R2

/-- The finite range amenable to exhaustive prime enumeration. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → n ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2

/-- The unbounded range, where the lower bound already rules out `5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 ≤ n →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_mse_5154430.main := by
  intro h1 h2 n hn hne
  by_cases h : n ≤ 10000
  · exact h1 n hn h hne
  · exact h2 n (by omega)

end OMA.R_mse_5154430_R2

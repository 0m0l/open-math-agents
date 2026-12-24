import OMAReductions.R_mse_2161989_R2_H2_R1

open OMA.S_mse_2161989
namespace OMA.R_mse_2161989_R2_H2_R1_H2_R1

/-- Even case of `mse-2161989.R2.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ s : ℕ, Even s → 61 < s → s ≤ 100000 →
    ∃ t < s, ¬ IsSquare t ∧ (∀ n < s, ¬ IsSquare n → f n ≤ f t) ∧
    ¬ IsSquare (s*(f t)^2+1)

/-- Odd case of `mse-2161989.R2.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → 61 < s → s ≤ 100000 →
    ∃ t < s, ¬ IsSquare t ∧ (∀ n < s, ¬ IsSquare n → f n ≤ f t) ∧
    ¬ IsSquare (s*(f t)^2+1)

theorem main : H1 → H2 → OMA.R_mse_2161989_R2_H2_R1.H2 := by
  intro h1 h2 s
  rcases Nat.even_or_odd s with he | ho
  · exact h1 s he
  · exact h2 s ho

end OMA.R_mse_2161989_R2_H2_R1_H2_R1

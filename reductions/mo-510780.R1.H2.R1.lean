import OMAReductions.R_mo_510780_R1

namespace OMA.R_mo_510780_R1_H2_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour)

/-- Divisible-by-four case (`n % 4 = 0`). -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 0 →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

/-- Even not divisible by four (`n % 4 = 2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 →
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ C : ℕ, 1 ≤ C →
      ‖∑ c ∈ (Finset.Ico C (2 * C)).filter (fun c => ¬ 4 ∣ c),
        if hc : c = 0 then 0 else @sumFour n c ⟨hc⟩‖ ≤ K * (C : ℝ) ^ (2 - ε)

theorem main : H1 → H2 → OMA.R_mo_510780_R1.H2 := by
  intro h1 h2 n hn he
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
    obtain ⟨m, hm⟩ := he
    omega
  rcases hmod with h0 | h2m
  · exact h1 n hn h0
  · exact h2 n hn h2m

end OMA.R_mo_510780_R1_H2_R1

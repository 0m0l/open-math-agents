import OMAReductions.R_oeis_a261628_R1

/-!
Split tail 3000 < n at n = 3300.
-/

namespace OMA.R_oeis_a261628_R1_H2_R1

open OMA.S_oeis_a261628

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3300 → ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (n - (p * np n - 1)).Prime ∧ (n + (p * np n - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a261628_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a261628_R1_H2_R1

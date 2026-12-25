import OMAReductions.R_oeis_a249669_R2

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a249669_R2_H2_R1

open OMA.S_oeis_a249669

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → Odd n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

theorem main : H1 → H2 → OMA.R_oeis_a249669_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a249669_R2_H2_R1

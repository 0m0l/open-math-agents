import OMAReductions.R_oeis_a221218_R3

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a221218_R3_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, OMA.S_oeis_a221218.b n (m + p) = OMA.S_oeis_a221218.b n m

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, OMA.S_oeis_a221218.b n (m + p) = OMA.S_oeis_a221218.b n m

theorem main : H1 → H2 → OMA.R_oeis_a221218_R3.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a221218_R3_H2_R1

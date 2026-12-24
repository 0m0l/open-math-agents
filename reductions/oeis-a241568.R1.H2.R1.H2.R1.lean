import OMAReductions.R_oeis_a241568_R1_H2_R1

/-!
Split tail 3 < p at p = 500.
-/

namespace OMA.R_oeis_a241568_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([4, 9] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 500 < p → (p % 24 = 1 ∨ p % 24 = 23) → (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([4, 9] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

theorem main : H1 → H2 → OMA.R_oeis_a241568_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp3 h24 h5 h13
  by_cases hle : p ≤ 500
  · exact h1 p hp hp3 hle h24 h5 h13
  · exact h2 p hp (by omega) h24 h5 h13

end OMA.R_oeis_a241568_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a275169_R1_H2_R1

namespace OMA.R_oeis_a275169_R1_H2_R1_H2_R1

/-- Initial range `375565 < n ≤ 375575`: explicit cube-complement witnesses free of `p ≡ 5, 7 (mod 8)` prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 375565 < n → n ≤ 375575 → ∃ x : ℕ, x ^ 3 ≤ n ∧
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((n - x ^ 3).factorization p)

/-- Remaining integers `375575 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 375575 < n → ∃ x : ℕ, x ^ 3 ≤ n ∧
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((n - x ^ 3).factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a275169_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 375575
  · exact h1 n hgt hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275169_R1_H2_R1_H2_R1

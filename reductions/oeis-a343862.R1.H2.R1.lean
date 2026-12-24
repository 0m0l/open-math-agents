import OMAReductions.R_oeis_a343862_R1

/-!
# Reduction `oeis-a343862.R1.H2.R1`

Splits `OMA.R_oeis_a343862_R1.H2` (the `p ≡ 2 [MOD 3]` prime case of OEIS A343862)
into the finite range `p < 100` (`H1`) and the remaining tail `100 ≤ p` (`H2`).
-/

namespace OMA.R_oeis_a343862_R1_H2_R1

/-- Finite range `p < 100` for `p ≡ 2 [MOD 3]`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 → 2 < p → p < 100 →
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
      let D := 5 * (b ^ 2 + 2 * a ^ 2) * v ^ 2
      let V := D - u ^ 2
      let Z := 2 * a * b * u * v
      u ^ 2 < D ∧ a * V + b * V + Z = p * Nat.gcd (Nat.gcd (a * V) (b * V)) Z

/-- Tail `100 ≤ p` for `p ≡ 2 [MOD 3]`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 → 100 ≤ p →
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧
      let D := 5 * (b ^ 2 + 2 * a ^ 2) * v ^ 2
      let V := D - u ^ 2
      let Z := 2 * a * b * u * v
      u ^ 2 < D ∧ a * V + b * V + Z = p * Nat.gcd (Nat.gcd (a * V) (b * V)) Z

theorem main : H1 → H2 → OMA.R_oeis_a343862_R1.H2 := by
  intro h1 h2 p hp h3 h2p
  by_cases hlt : p < 100
  · exact h1 p hp h3 h2p hlt
  · exact h2 p hp h3 (by omega)

end OMA.R_oeis_a343862_R1_H2_R1

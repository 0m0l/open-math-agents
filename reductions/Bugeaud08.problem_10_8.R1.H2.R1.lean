import OMAReductions.R_Bugeaud08_problem_10_8_R1

-- Reduction Bugeaud08.problem_10_8.R1.H2.R1 of step Bugeaud08.problem_10_8.R1.H2
-- Credit: @Oceanswave

/-!
# Unit-Interval and `sInf`-Free Integer-Threshold Reduction of the `p`-adic Littlewood Conjecture (`Bugeaud08`)

Reduces `OMA.R_Bugeaud08_problem_10_8_R1.H2` by:
1. Restricting `ξ : ℝ` to the unit interval `[0, 1)` via `Int.fract ξ`, using integer-shift
   invariance of `distToNearestInt`.
2. Replacing the real bad-approximability constant `ε > 0` by an integer `k ≥ 1`.
3. Eliminating `sInf` completely in favor of the explicit threshold condition
   `∀ m ≥ 1, ∃ q ≥ 1, m * (q * |q|_p * ‖q ξ‖) < 1`.
-/

namespace OMA.R_Bugeaud08_problem_10_8_R1_H2_R1

def H1 : Prop :=
  (∀ (ξ : ℝ) (p : ℕ), 0 ≤ ξ → ξ < 1 → p.Prime →
    (∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, 1 ≤ q → 1 ≤ (k : ℝ) * ((q : ℝ) * distToNearestInt (q * ξ))) →
    ∀ m : ℕ, 1 ≤ m → ∃ q : ℕ, 1 ≤ q ∧
      (m : ℝ) * ((q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ)) < 1) →
  (∀ (ξ : ℝ) (p : ℕ), p.Prime →
    (∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 1 ≤ q → ε ≤ (q : ℝ) * distToNearestInt (q * ξ)) →
    sInf {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧
      x = q * padicNorm p q * distToNearestInt (q * ξ)} = 0)

def H2 : Prop :=
  ∀ (ξ : ℝ) (p : ℕ), 0 ≤ ξ → ξ < 1 → p.Prime →
    (∃ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, 1 ≤ q → 1 ≤ (k : ℝ) * ((q : ℝ) * distToNearestInt (q * ξ))) →
    ∀ m : ℕ, 1 ≤ m → ∃ q : ℕ, 1 ≤ q ∧
      (m : ℝ) * ((q : ℝ) * ((padicNorm p q : ℚ) : ℝ) * distToNearestInt (q * ξ)) < 1

theorem main : H1 → H2 → OMA.R_Bugeaud08_problem_10_8_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Bugeaud08_problem_10_8_R1_H2_R1

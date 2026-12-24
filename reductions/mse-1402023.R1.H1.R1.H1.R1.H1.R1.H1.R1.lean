import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Pure power of 2 with odd exponent `a`. The right side
`(2 ^ (a + 2) - 1) * (2 ^ (a * (a + 1) + 1) - 1)` is congruent to `1` modulo `2 ^ (a + 2)`,
because both factors are congruent to `-1`. So it is enough to show that the divisor sum
of `(2 ^ (a + 1) - 1) ^ (a + 1)` is not congruent to `1` modulo `2 ^ (a + 2)`.
The two hypotheses split on `a % 4`, that is on whether `4` divides `a + 1`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Case `a % 4 = 1`: the divisor sum is not `1` modulo `2 ^ (a + 2)`. -/
def H1 : Prop :=
  ∀ a : ℕ, a % 4 = 1 → σ 1 ((2 ^ (a + 1) - 1) ^ (a + 1)) % 2 ^ (a + 2) ≠ 1

/-- Case `a % 4 = 3`: the divisor sum is not `1` modulo `2 ^ (a + 2)`. -/
def H2 : Prop :=
  ∀ a : ℕ, a % 4 = 3 → σ 1 ((2 ^ (a + 1) - 1) ^ (a + 1)) % 2 ^ (a + 2) ≠ 1

theorem rhs_mod (a : ℕ) (ha : 1 ≤ a) :
    ((2 ^ (a + 2) - 1) * (2 ^ (a * (a + 1) + 1) - 1)) % 2 ^ (a + 2) = 1 := by
  have he : a * (a + 1) + 1 = (a + 2) + (a * a - 1) := by
    have e : a * (a + 1) = a * a + a := by ring
    have h1 : 1 ≤ a * a := Nat.mul_le_mul ha ha
    omega
  have hp : 2 ^ (a * (a + 1) + 1) = 2 ^ (a + 2) * 2 ^ (a * a - 1) := by
    rw [← pow_add, he]
  rw [hp]
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ (a + 2) = c + 2 := by
    refine ⟨2 ^ (a + 2) - 2, ?_⟩
    have h2 : 2 ≤ 2 ^ (a + 2) := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ (a * a - 1) = s + 1 := by
    refine ⟨2 ^ (a * a - 1) - 1, ?_⟩
    have h3 := Nat.one_le_two_pow (n := a * a - 1)
    omega
  rw [hc, hs]
  have key : (c + 2 - 1) * ((c + 2) * (s + 1) - 1) = (c + 2) * ((c + 1) * s + c) + 1 := by
    have e1 : c + 2 - 1 = c + 1 := by omega
    have e2 : (c + 2) * (s + 1) - 1 = (c + 2) * s + (c + 1) := by
      have e3 : (c + 2) * (s + 1) = (c + 2) * s + (c + 2) := by ring
      omega
    rw [e1, e2]
    ring
  rw [key, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1.H1
  intro a ha hid
  have ha1 : 1 ≤ a := by
    obtain ⟨j, hj⟩ := ha
    omega
  have hm := rhs_mod a ha1
  rw [← hid] at hm
  have h4 : a % 4 = 1 ∨ a % 4 = 3 := by
    obtain ⟨j, hj⟩ := ha
    omega
  rcases h4 with h | h
  · exact h1 a h hm
  · exact h2 a h hm

end OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1

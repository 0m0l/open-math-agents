import FormalConjectures.OEIS.«287616»
import Mathlib

namespace OMA.R_OeisA287616_conjecture_R2

-- Credit: @bigdegenenergy.

/-- The family obtained by pairing the triangular index `k - 1` with pentagonal index `k`. -/
def H1 : Prop :=
  ∀ k z : ℕ, OeisA287616.A (2 * k ^ 2 + z * (5 * z + 1) / 2)

/-- The remaining representations, outside the square-plus-heptagonal family. -/
def H2 : Prop :=
  ∀ n : ℕ, (¬ ∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2) → OeisA287616.A n

/-- The special family has explicit witnesses for every pair of parameters. -/
theorem prove_H1 : H1 := by
  intro k z
  cases k with
  | zero =>
    refine ⟨0, 0, z, ?_⟩
    simp
  | succ k =>
    refine ⟨k, k + 1, z, ?_⟩
    have hEven : (k * (k + 1)) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod]
      have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases h with h | h <;> rw [h] <;> decide
    have hSum : k * (k + 1) + (k + 1) * (3 * (k + 1) + 1) = 4 * (k + 1) ^ 2 := by
      ring
    -- The triangular numerator is even, so the sum identity makes the other even too.
    change 2 * (k + 1) ^ 2 + z * (5 * z + 1) / 2 =
      k * (k + 1) / 2 + (k + 1) * (3 * (k + 1) + 1) / 2 + z * (5 * z + 1) / 2
    omega

theorem main : H1 → H2 → type_of% @OeisA287616.conjecture := by
  intro h1 h2 n
  by_cases hn : ∃ k z : ℕ, n = 2 * k ^ 2 + z * (5 * z + 1) / 2
  · obtain ⟨k, z, rfl⟩ := hn
    exact h1 k z
  · exact h2 n hn

end OMA.R_OeisA287616_conjecture_R2

import OMAStatements.S_mo_368675
import Mathlib

/-! Reduction of MathOverflow 368675. Credit: @bigdegenenergy. -/

namespace OMA.R_mo_368675_R2

/-- Even perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → ArithmeticFunction.sigma 1 n = 2 * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

/-- Odd perfect numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ArithmeticFunction.sigma 1 n = 2 * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

/-- Multiperfect numbers of integral multiplier at least three. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 1 < n → 3 ≤ k → ArithmeticFunction.sigma 1 n = k * n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1

private theorem sigma_ge_self_add_one {n : ℕ} (hn : 1 < n) :
    n + 1 ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hn0 : n ≠ 0 := by omega
  have hsub : ({n, 1} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors, hn0]
  have hne : n ≠ 1 := by omega
  simpa [Finset.sum_insert, hne] using
    (Finset.sum_le_sum_of_subset hsub : (∑ d ∈ ({n, 1} : Finset ℕ), d) ≤ ∑ d ∈ n.divisors, d)

/-- The divisors `1` and `n` rule out multipliers below two. The remaining cases
are multiplier two (split by parity) and multiplier at least three. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_368675.main := by
  intro h₁ h₂ h₃ n hn hd
  obtain ⟨k, hk⟩ := hd
  have hσ : ArithmeticFunction.sigma 1 n = k * n := by simpa [Nat.mul_comm] using hk
  have hbound := sigma_ge_self_add_one hn
  rw [hσ] at hbound
  have hk₂ : 2 ≤ k := by
    by_contra h
    have hk₁ : k ≤ 1 := by omega
    have hle : k * n ≤ 1 * n := Nat.mul_le_mul_right n hk₁
    omega
  by_cases heq : k = 2
  · subst k
    rcases Nat.even_or_odd n with he | ho
    · exact h₁ n hn he hσ
    · exact h₂ n hn ho hσ
  · exact h₃ n k hn (by omega) hσ

end OMA.R_mo_368675_R2

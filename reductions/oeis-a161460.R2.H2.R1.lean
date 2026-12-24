import OMAReductions.R_oeis_a161460_R2

namespace OMA.R_oeis_a161460_R2_H2_R1

/-- Bounded divisor-count case: prime `k` with non-square `k + 1` and `d(k + 1) = 10`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → (Nat.divisors (k + 1)).card = 10 →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧
      (Nat.divisors (m + 1)).card = 10

/-- Higher divisor-count case: prime `k` with non-square `k + 1` and `11 ≤ d(k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Prime k → ¬ IsSquare (k + 1) → 11 ≤ (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧ Nat.Prime m ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

theorem main : H1 → H2 → OMA.R_oeis_a161460_R2.H2 := by
  intro h1 h2 k hk hp hns hgt
  by_cases h10 : (Nat.divisors (k + 1)).card = 10
  · obtain ⟨m, hm, hne, hmp, hmd⟩ := h1 k hk hp hns h10
    exact ⟨m, hm, hne, hmp, hmd.trans h10.symm⟩
  · by_cases h9 : (Nat.divisors (k + 1)).card = 9
    · exfalso
      have hodd : Odd (Nat.divisors (k + 1)).card := by rw [h9]; exact ⟨4, rfl⟩
      exact hns ((OMA.R_oeis_a161460_R2.odd_card_divisors_iff_isSquare (by omega)).mp hodd)
    · exact h2 k hk hp hns (by omega)

end OMA.R_oeis_a161460_R2_H2_R1

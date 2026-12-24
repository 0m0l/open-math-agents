import OMAReductions.R_oeis_a234451_R1

-- Reduction oeis-a234451.R1.H2.R1 of step oeis-a234451.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Four finite bands of the open step, each to be settled by explicit witness tables,
and the open rest.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1

/-- The band `211 < n ≤ 2000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → 211 < n → n ≤ 2000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The band `2000 < n ≤ 5000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 5000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The band `5000 < n ≤ 15000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 15000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The open rest: every `n > 15000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 15000 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a234451_R1.H2 := by
  intro h1 h2 h3 h4 n hn h211
  by_cases c1 : n ≤ 2000
  · exact h1 n hn h211 c1
  by_cases c2 : n ≤ 5000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 15000
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a234451_R1_H2_R1
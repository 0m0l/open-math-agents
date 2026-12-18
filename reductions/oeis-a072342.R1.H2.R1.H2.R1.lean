import OMAReductions.R_oeis_a072342_R1_H2_R1

-- Reduction oeis-a072342.R1.H2.R1.H2.R1 of step oeis-a072342.R1.H2.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Three finite bands of the open step, each a finite witness check (checked by trial division in
the kernel), and the open rest.
-/

namespace OMA.R_oeis_a072342_R1_H2_R1_H2_R1

/-- The band `3150 < n ≤ 5000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≤ 5000 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

/-- The band `5000 < n ≤ 7000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 7000 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

/-- The band `7000 < n ≤ 9000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 9000 → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

/-- The open rest: every `n > 9000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 9000 < n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a072342_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0
  by_cases c1 : n ≤ 5000
  · exact h1 n h0 c1
  by_cases c2 : n ≤ 7000
  · exact h2 n (by omega) c2
  by_cases c3 : n ≤ 9000
  · exact h3 n (by omega) c3
  exact h4 n (by omega)

end OMA.R_oeis_a072342_R1_H2_R1_H2_R1

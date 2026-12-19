import OMAReductions.R_oeis_a233567_R1

/-
  The already-finite claim of oeis-a233567.R1.H1 (admissible n ≤ 400) is
  split at 43, isolating a small initial interval from the remaining
  admissible n up to 400.
-/

namespace OMA.R_oeis_a233567_R1_H1_R1

/-- The two prime-form claims for admissible n with n ≤ 43. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 400 → 2 < n → n ≠ 5 → n ≤ 43 →
    (∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime) ∧
      ∃ r : ℕ, r.Prime ∧ r < n ∧ (r ^ 2 + Nat.totient (n - r) ^ 2).Prime

/-- The two prime-form claims for admissible n with 43 < n ≤ 400. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 400 → 2 < n → n ≠ 5 → 43 < n →
    (∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime) ∧
      ∃ r : ℕ, r.Prime ∧ r < n ∧ (r ^ 2 + Nat.totient (n - r) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233567_R1.H1 := by
  intro h1 h2 n hn hn2 hne
  rcases Nat.lt_or_ge 43 n with hgt | hle
  · exact h2 n hn hn2 hne hgt
  · exact h1 n hn hn2 hne hle

end OMA.R_oeis_a233567_R1_H1_R1

import OMAStatements.S_oeis_a182755

namespace OMA.R_oeis_a182755_R1

open OMA.S_oeis_a182755

/-- The recursive divisibility least-value assertion. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsLeast {h : ℕ | a (n - 1) < h ∧
    a (n - 2) * a (n - 1) * h ∣ (a (n - 2) + a (n - 1)) * (a (n - 2) + h) * (a (n - 1) + h)} (a n)

/-- The exact multiplicative recurrence identity. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (a (n - 2) + a (n - 1)) * (a (n - 2) + a n) * (a (n - 1) + a n) =
      130 * (a (n - 2) * a (n - 1) * a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182755.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a182755_R1

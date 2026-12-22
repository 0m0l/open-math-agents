import OMAStatements.S_oeis_a330532

namespace OMA.R_oeis_a330532_R1

open OMA.S_oeis_a330532

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ h : ℕ, 1 ≤ h → Multiperfect (h * (h + 1) / 2) → sigma (Nat.totient (sigma h)) = h)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ((∃ h : ℕ, n = h * (h + 1) / 2) ∧ Multiperfect n ↔ (Even n ∧ sigma n = 2 * n) ∨ n = 120 ∨ n = 523776))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330532.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a330532_R1

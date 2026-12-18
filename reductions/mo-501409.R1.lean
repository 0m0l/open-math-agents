import OMAStatements.S_mo_501409

/-! Credit: @bigdegenenergy. Split the conjecture into a finite interval and its tail. -/

namespace OMA.R_mo_501409_R1

open OMA.S_mo_501409 (S)

/-- The finite interval, amenable to exhaustive verification. -/
def H1 : Prop :=
  ∀ n : ℕ, 5340 ≤ n → n ≤ 10000 →
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k

/-- The remaining unbounded range. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k

theorem main : H1 → H2 → type_of% @OMA.S_mo_501409.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 10000 with hsmall | hlarge
  · exact h₁ n hn hsmall
  · exact h₂ n hlarge

end OMA.R_mo_501409_R1

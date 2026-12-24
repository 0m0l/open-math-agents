import OMAStatements.S_mo_206581

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_206581_R2

open OMA.S_mo_206581 (p s)

/-- All ten even values through 20 occur within the first 70 second differences. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∃ n : ℕ, n < 70 ∧ s n = 2 * k

/-- The remaining values, starting at 22. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ n : ℕ, s n = 2 * k

theorem main : H1 → H2 → type_of% @OMA.S_mo_206581.main := by
  intro hsmall hlarge k hk
  by_cases h : k ≤ 10
  · obtain ⟨n, _, hn⟩ := hsmall k hk h
    exact ⟨n, hn⟩
  · exact hlarge k (by omega)

end OMA.R_mo_206581_R2

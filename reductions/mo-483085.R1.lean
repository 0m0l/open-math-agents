import OMAStatements.S_mo_483085

namespace OMA.R_mo_483085_R1

open OMA.S_mo_483085

/-- The selected terms are odd. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → a (W n) % 2 = 1

/-- The selected terms are nonzero. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 1 < n → a (W n) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_483085.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_483085_R1

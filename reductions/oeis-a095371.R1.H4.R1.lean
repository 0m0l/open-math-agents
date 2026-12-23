import OMAReductions.R_oeis_a095371_R1

namespace OMA.R_oeis_a095371_R1_H4_R1

open OMA.S_oeis_a095371

/-- Distinct-prime-factor counts strictly increase along the positive record ranks. -/
def H1 : Prop := ∀ n m : ℕ, 1 ≤ n → n < m → a n < a m

/-- The lower bound at the thirty-fifth record. -/
def H2 : Prop := 184 ≤ a 35

/-- The lower bound at the thirty-sixth record. -/
def H3 : Prop := 213 ≤ a 36

theorem main : H1 → H2 → H3 → OMA.R_oeis_a095371_R1.H4 := by
  intro growth h35 h36
  have h37 := growth 36 37 (by decide) (by decide)
  change 213 ≤ a 36 at h36
  exact ⟨h35, h36, by omega⟩

end OMA.R_oeis_a095371_R1_H4_R1

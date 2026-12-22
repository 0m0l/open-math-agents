import OMAReductions.R_oeis_a357741_R2

/-!
Separate the two coarse rank inequalities delimiting the quotient-seven
window from the exact classification of prime candidates within the window.
-/

namespace OMA.R_oeis_a357741_R2_H2_R1

open OMA.S_oeis_a357741

/-- The two endpoint rank estimates. -/
def H1 : Prop := 5 * semiprimeIndex 44714948774 < 44666835097 ∧
  44714948774 < 11 * semiprimeIndex 44666835097

/-- The exact candidates inside the quotient-seven window. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 44666835097 ≤ 7*q → 7*q ≤ 44714948774 →
  semiprimeIndex (7*q) = q → q ∈ ({6384425461,6384425521,6384425569,6384425647} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a357741_R2.H2 := by
  exact fun h₁ h₂ => ⟨h₁.1,h₁.2,h₂⟩

end OMA.R_oeis_a357741_R2_H2_R1

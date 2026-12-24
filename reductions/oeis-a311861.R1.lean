import OMAStatements.S_oeis_a311861

namespace OMA.R_oeis_a311861_R1

open OMA.S_oeis_a311861
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → a n = a (n - 1) + a (n - 3) - a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  mk a * (X^10 - X^9 - X^7 + X^6 + X^4 - X^3 - X + 1 : PowerSeries ℤ) = X^10 + 3*X^9 + 4*X^8 + 4*X^7 + X^6 + X^4 + 4*X^3 + 4*X^2 + 3*X + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a311861.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a311861_R1

import OMAStatements.S_oeis_a144135

namespace OMA.R_oeis_a144135_R1

open OMA.S_oeis_a144135
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → a n = 32 * a (n - 1) - 258 * a (n - 2) + 32 * a (n - 3) - a (n - 4))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  X * PowerSeries.mk a * (X ^ 2 - 16 * X + 1) ^ 2 = X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144135.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a144135_R1

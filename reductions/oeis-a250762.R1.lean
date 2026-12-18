import OMAStatements.S_oeis_a250762

namespace OMA.R_oeis_a250762_R1

open OMA.S_oeis_a250762
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 = X * (29012 - 19680 * X + 6561 * X ^ 2)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250762.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a250762_R1

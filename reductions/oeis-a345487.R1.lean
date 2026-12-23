import OMAStatements.S_oeis_a345487

namespace OMA.R_oeis_a345487_R1

open OMA.S_oeis_a345487
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (X - 1) ^ 2 = X * (-X ^ 9 + X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 - X ^ 4 - 6 * X ^ 2 - 61 * X + 70)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345487.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a345487_R1

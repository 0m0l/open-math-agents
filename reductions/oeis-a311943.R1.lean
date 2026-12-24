import OMAStatements.S_oeis_a311943

namespace OMA.R_oeis_a311943_R1

open OMA.S_oeis_a311943
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 + X + 1)) = X ^ 8 + 3 * X ^ 7 + 4 * X ^ 6 + 4 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 3 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - 2 * a (n - 4) + a (n - 5) + a (n - 7) - a (n - 8)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a311943.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a311943_R1

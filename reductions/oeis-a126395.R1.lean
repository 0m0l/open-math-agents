import OMAStatements.S_oeis_a126395

namespace OMA.R_oeis_a126395_R1

open OMA.S_oeis_a126395
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 5 * X + X ^ 2 + 6 * X ^ 3) = 1 + 3 * X - 5 * X ^ 2 - 6 * X ^ 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 1) - a (n - 2) - 6 * a (n - 3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126395.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a126395_R1

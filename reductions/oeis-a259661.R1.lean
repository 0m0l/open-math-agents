import OMAStatements.S_oeis_a259661

namespace OMA.R_oeis_a259661_R1

open OMA.S_oeis_a259661
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n > 3, a n = 11 * a (n - 1) - 11 * a (n - 2) + 11 * a (n - 3) - 10 * a (n - 4))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 10 * X) * (1 + X ^ 2)) = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259661.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a259661_R1

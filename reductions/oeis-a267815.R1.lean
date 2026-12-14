import OMAStatements.S_oeis_a267815

namespace OMA.R_oeis_a267815_R1

open OMA.S_oeis_a267815
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 111 * a (n - 1) - 1110 * a (n - 2) + 1000 * a (n - 3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X) * (1 - 100 * X)) = (1 - 100 * X + 10000 * X ^ 2 - 10000 * X ^ 3 : PowerSeries ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267815.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267815_R1

import OMAStatements.S_oeis_a266606

namespace OMA.R_oeis_a266606_R1

open OMA.S_oeis_a266606
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → (a n : ℤ) = 10011 * a (n - 2) - 110010 * a (n - 4) + 100000 * a (n - 6))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 10 * X ^ 2)) = (1 + 110 * X - 10001 * X ^ 2 + 9891 * X ^ 3 + 10000 * X ^ 4 - 20000 * X ^ 5 : PowerSeries ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266606.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a266606_R1

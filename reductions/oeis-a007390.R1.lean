import OMAStatements.S_oeis_a007390

namespace OMA.R_oeis_a007390_R1

open OMA.S_oeis_a007390
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ((1-X)^2*(1+X)^2*(1-X-X^2) * mk a = (X^4*(4+X-2*X^2-X^3) : PowerSeries ℤ))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 7 < n → a n = a (n-1)+3*a (n-2)-2*a (n-3)-3*a (n-4) +a (n-5)+a (n-6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007390.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a007390_R1

import OMAStatements.S_oeis_a219700

namespace OMA.R_oeis_a219700_R1

open OMA.S_oeis_a219700
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 = X * (4 - 29 * X + 106 * X ^ 2 - 245 * X ^ 3 + 398 * X ^ 4 - 466 * X ^ 5 + 391 * X ^ 6 - 230 * X ^ 7 + 106 * X ^ 8 - 52 * X ^ 9 + 23 * X ^ 10 - 2 * X ^ 11 - 2 * X ^ 12)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219700.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a219700_R1

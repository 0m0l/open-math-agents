import OMAStatements.S_oeis_a379857

namespace OMA.R_oeis_a379857_R1

open OMA.S_oeis_a379857

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → (a n : ℝ) < ((3 * (n : ℝ)) ^ ((1 : ℝ) / 3)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379857.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a379857_R1

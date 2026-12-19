import OMAStatements.S_oeis_a295460

namespace OMA.R_oeis_a295460_R1

open OMA.S_oeis_a295460

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, ∃ z : ℤ, ffact (15 * (n : ℝ)) * ffact (3 * (n : ℝ) / 2) * ffact ((n : ℝ)) / (ffact (15 * (n : ℝ) / 2) * ffact (5 * (n : ℝ)) * ffact (3 * (n : ℝ)) * ffact (2 * (n : ℝ))) = z)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, ∃ z : ℤ, ffact (15 * (n : ℝ) / 2) * ffact (3 * (n : ℝ) / 4) * ffact ((n : ℝ) / 2) / (ffact (15 * (n : ℝ) / 4) * ffact (5 * (n : ℝ) / 2) * ffact (3 * (n : ℝ) / 2) * ffact ((n : ℝ))) = z)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295460.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a295460_R1

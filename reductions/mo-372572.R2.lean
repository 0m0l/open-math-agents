import OMAStatements.S_mo_372572

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_372572_R2

open Filter Topology
open OMA.S_mo_372572 (f1 f2 p)

/-- The finite range, including strict bias once a pair exists. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → f2 n ≤ f1 n ∧ (3 ≤ n → f2 n < f1 n)

/-- The pointwise inequality beyond the verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → f2 n ≤ f1 n

/-- The asymptotic assertion, separate from the pointwise sign. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => Real.log ((f1 n : ℝ) - f2 n) / Real.log n) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_372572.main := by
  intro h₁ h₂ h₃
  refine ⟨?_, h₃⟩
  intro n
  by_cases hn : n ≤ 1000
  · exact (h₁ n hn).1
  · exact h₂ n (lt_of_not_ge hn)

end OMA.R_mo_372572_R2

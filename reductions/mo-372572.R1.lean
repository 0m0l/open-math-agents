import OMAStatements.S_mo_372572

/-! Separate the pointwise inequality from the asymptotic growth claim. -/

namespace OMA.R_mo_372572_R1

open OMA.S_mo_372572 Filter Topology

/-- Incongruent consecutive prime pairs are at least as numerous at every cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, f2 n ≤ f1 n

/-- The real-valued difference has the required logarithmic growth rate. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => Real.log ((f1 n : ℝ) - f2 n) / Real.log n) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_372572.main := by
  intro h₁ h₂
  exact ⟨h₁, h₂⟩

end OMA.R_mo_372572_R1

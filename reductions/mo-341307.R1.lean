import OMAStatements.S_mo_341307

-- Credit: @bigdegenenergy

namespace OMA.R_mo_341307_R1

open OMA.S_mo_341307 (IsAnalyticSubset IsPureCodim IsSymbolicPowerSection
  asymptoticLCT ReesAlgebraFGOn)

/-- In dimension at most one, finite generation does not require the threshold
or even the pure-codimension condition. -/
def H1 : Prop :=
  ∀ (n c : ℕ) (U Y : Set (Fin n → ℂ)), n ≤ 1 → IsOpen U → (0 : Fin n → ℂ) ∈ U →
    IsAnalyticSubset U Y →
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ (0 : Fin n → ℂ) ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ ReesAlgebraFGOn Y c V

/-- The analytic-local finite generation problem in ambient dimension at least two. -/
def H2 : Prop :=
  ∀ (n c : ℕ) (U Y : Set (Fin n → ℂ)), 2 ≤ n → IsOpen U → (0 : Fin n → ℂ) ∈ U →
    IsAnalyticSubset U Y → IsPureCodim U Y c → asymptoticLCT U Y c = 1 →
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ (0 : Fin n → ℂ) ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ ReesAlgebraFGOn Y c V

theorem main : H1 → H2 → type_of% @OMA.S_mo_341307.main := by
  intro h₁ h₂ n c U Y hU h0 hY hcodim hlct
  by_cases hn : n ≤ 1
  · exact h₁ n c U Y hn hU h0 hY
  · exact h₂ n c U Y (by omega) hU h0 hY hcodim hlct

end OMA.R_mo_341307_R1

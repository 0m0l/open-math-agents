import OMAReductions.R_mo_341307_R1

/-!
Split the higher-dimensional branch `mo-341307.R1.H2` (`2 ≤ n`) into:
- `H1`: complex ambient dimension two (`n = 2`).
- `H2`: ambient dimension at least three (`3 ≤ n`).
-/

namespace OMA.R_mo_341307_R1_H2_R1

open OMA.S_mo_341307 (IsAnalyticSubset IsPureCodim IsSymbolicPowerSection
  asymptoticLCT ReesAlgebraFGOn)

/-- The ambient dimension two case (`n = 2`). -/
def H1 : Prop :=
  ∀ (c : ℕ) (U Y : Set (Fin 2 → ℂ)), IsOpen U → (0 : Fin 2 → ℂ) ∈ U →
    IsAnalyticSubset U Y → IsPureCodim U Y c → asymptoticLCT U Y c = 1 →
    ∃ V : Set (Fin 2 → ℂ), IsOpen V ∧ (0 : Fin 2 → ℂ) ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ ReesAlgebraFGOn Y c V

/-- The ambient dimension at least three case (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n c : ℕ) (U Y : Set (Fin n → ℂ)), 3 ≤ n → IsOpen U → (0 : Fin n → ℂ) ∈ U →
    IsAnalyticSubset U Y → IsPureCodim U Y c → asymptoticLCT U Y c = 1 →
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ (0 : Fin n → ℂ) ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ ReesAlgebraFGOn Y c V

theorem main : H1 → H2 → OMA.R_mo_341307_R1.H2 := by
  intro h1 h2 n c U Y hn hU h0 hY hcodim hlct
  by_cases h2n : n = 2
  · subst n
    exact h1 c U Y hU h0 hY hcodim hlct
  · exact h2 n c U Y (by omega) hU h0 hY hcodim hlct

end OMA.R_mo_341307_R1_H2_R1

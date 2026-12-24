import OMAReductions.R_mo_13681_R1

namespace OMA.R_mo_13681_R1_H2_R1

open OMA.S_mo_13681 (HodgeSplittingDefinedOver HasCM)

/-- Equianharmonic case: curves with nonzero `g₃` and vanishing `g₂` (`j = 0`). -/
def H1 : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
    L.g₃ ≠ 0 → L.g₂ = 0 → L.g₃ ∈ K → HodgeSplittingDefinedOver K L → HasCM L

/-- Generic case: curves with both `g₂` and `g₃` nonzero. -/
def H2 : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
    L.g₃ ≠ 0 → L.g₂ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → HodgeSplittingDefinedOver K L → HasCM L

theorem main : H1 → H2 → OMA.R_mo_13681_R1.H2 := by
  intro h1 h2 K hK L hg₃ hg₂K hg₃K hsplit
  by_cases hg₂ : L.g₂ = 0
  · exact h1 K L hg₃ hg₂ hg₃K hsplit
  · exact h2 K L hg₃ hg₂ hg₂K hg₃K hsplit

end OMA.R_mo_13681_R1_H2_R1

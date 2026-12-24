import OMAStatements.S_mo_13681

-- Credit: @bigdegenenergy
namespace OMA.R_mo_13681_R1

open OMA.S_mo_13681 (HodgeSplittingDefinedOver HasCM)

/-- In the `g₃ = 0` case, the period lattice is stable under multiplication by `i`.
This symmetry does not require a field of definition or a Hodge splitting. -/
def H1 : Prop :=
  ∀ L : PeriodPair, L.g₃ = 0 → ∀ l : ℂ, l ∈ L.lattice → Complex.I * l ∈ L.lattice

/-- The open remainder: the splitting criterion for curves with nonzero `g₃`. -/
def H2 : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K] (L : PeriodPair),
    L.g₃ ≠ 0 → L.g₂ ∈ K → L.g₃ ∈ K → HodgeSplittingDefinedOver K L → HasCM L

theorem main : H1 → H2 → type_of% @OMA.S_mo_13681.main := by
  intro h1 h2 K hK L hg₂ hg₃ hsplit
  by_cases hz : L.g₃ = 0
  · refine ⟨Complex.I, ?_, h1 L hz⟩
    rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simpa using him
  · exact h2 K L hz hg₂ hg₃ hsplit

end OMA.R_mo_13681_R1

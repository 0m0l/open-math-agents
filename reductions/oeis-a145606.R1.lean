import OMAStatements.S_oeis_a145606

/-!
# Reduction of OEIS A145606

Under the hypothesis `EffectiveABC`, the target fixes **five consecutive terms**:

  `a 29 = … ∧ a 30 = … ∧ a 31 = … ∧ a 32 = … ∧ a 33 = …`

Each conjunct pins a different index, so no one implies another (there is no recursion making `a 30` follow from
`a 29`). Splitting into four groups — the first two, then the three singles — gives separately checkable value
computations; a wrong value for one term would not invalidate work on the others. Since `EffectiveABC` is shared, each `H`
stays conditional and `main` applies all four to the same hypothesis.
-/

namespace OMA.R_oeis_a145606_R1

open OMA.S_oeis_a145606

/-- The values at `29` and `30`. -/
def H1 : Prop :=
  EffectiveABC → a 29 = 90550606380841216610 ∧ a 30 = 205142063213188103639

/-- The value at `31`. -/
def H2 : Prop := EffectiveABC → a 31 = 53234795127882729824

/-- The value at `32`. -/
def H3 : Prop := EffectiveABC → a 32 = 4114304445616636016031

/-- The value at `33`. -/
def H4 : Prop := EffectiveABC → a 33 = 124225935845233319439173

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a145606.main := by
  intro h1 h2 h3 h4 habc
  obtain ⟨p29, p30⟩ := h1 habc
  exact ⟨p29, p30, h2 habc, h3 habc, h4 habc⟩

end OMA.R_oeis_a145606_R1

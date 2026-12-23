import OMAStatements.S_mo_501310
open OMA.S_mo_501310 IsAbsoluteValue
-- padicNorm is an IsAbsoluteValue: one simp call with the generic abv lemmas does the first three parts.
theorem OMA.solution : type_of% @OMA.S_mo_501310.main := by
  intro ℓ h
  have := Fact.mk h
  refine ⟨?_, ?_, ?_, fun a b c => ?_⟩ <;> simp [d, abv_eq_zero, sub_eq_zero, Subtype.ext_iff, abv_nonneg, abv_sub]
  simpa using padicNorm.nonarchimedean (q := a - b) (r := b - c)

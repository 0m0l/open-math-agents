import OMAStatements.S_mo_248982

/-!
Source: https://mathoverflow.net/questions/248982
Credit: @Kay0k1

Two strata, given the Borel-Moore localization exact sequence. Identifies the two surviving columns as the image filtration and its quotient (kernel and cokernel of the connecting maps). Does not construct localization or a longer spectral sequence.
-/

open OMA.S_mo_248982

theorem OMA.solution : type_of% @OMA.S_mo_248982.main := by
  intro A B C D E _ _ _ _ _ δ i j ε h k l
  constructor
  · rw [h]; exact ⟨QuotientAddGroup.quotientKerEquivRange i⟩
  · rw [k, ← l]; exact ⟨QuotientAddGroup.quotientKerEquivRange j⟩

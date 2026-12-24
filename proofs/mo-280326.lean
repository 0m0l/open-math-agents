import OMAStatements.S_mo_280326

open OMA.S_mo_280326

theorem OMA.solution : type_of% @OMA.S_mo_280326.main := by
  intro g b c p k h
  constructor
  · rintro ⟨hp, hk⟩
    constructor <;> omega
  · rintro ⟨hp, hk⟩
    constructor <;> omega

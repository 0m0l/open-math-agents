import OMAStatements.S_mo_142304

open OMA.S_mo_142304
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hExact hEpi B
  letI : Epi S.g := hEpi
  constructor
  · intro h₁ h₂ hh
    exact (cancel_epi S.g).mp hh
  · intro k
    constructor
    · intro hk
      exact ⟨hExact.desc k hk, hExact.g_desc k hk⟩
    · rintro ⟨h, rfl⟩
      simp [← Category.assoc, S.zero]

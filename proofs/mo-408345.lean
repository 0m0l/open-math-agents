import OMAStatements.S_mo_408345

open OMA.S_mo_408345
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj
  constructor
  · intro A A' B B' i r j s
    rw [← adj.homEquiv_naturality_right_symm,
      ← adj.homEquiv_naturality_left_symm]
    exact (adj.homEquiv A B').symm.injective.eq_iff.symm
  · constructor
    · intro h
      letI : F.Faithful := ⟨fun hfg => h _ _ hfg⟩
      intro X
      exact adj.unit_mono_of_L_faithful X
    · intro h
      letI : ∀ X, Mono (adj.unit.app X) := h
      letI : F.Faithful := adj.faithful_L_of_mono_unit_app
      intro X Y f g hfg
      exact F.map_injective hfg

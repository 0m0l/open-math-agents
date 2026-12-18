import OMAStatements.S_mo_364550

open OMA.S_mo_364550
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_364550.main := by
  intro C inst U A a f ha hf
  letI : Epi a := ha
  have hfa : f ≫ a = 𝟙 A := by
    apply (cancel_epi_id a).mp
    rw [← Category.assoc, hf, Category.id_comp]
  exact ⟨⟨⟨f, hf, hfa⟩⟩, hfa⟩

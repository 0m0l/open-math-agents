import OMAStatements.S_oeis_a034171

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034171.main) :=
  fun h=>absurd (h 7 50 (by decide) (by decide) (by decide) (by rintro ⟨_,_,_,_,_,_⟩; omega)) (by decide+kernel)

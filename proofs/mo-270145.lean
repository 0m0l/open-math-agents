import OMAStatements.S_mo_270145

open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270145.main) := by
  rintro ⟨C, hC, hA, ⟨X, hX⟩, h⟩
  letI : Category.{0} C := hC
  letI : Preadditive C := hA
  apply hX
  apply (IsZero.iff_id_eq_zero X).2
  have he : 𝟙 (𝟭 C) = (0 : 𝟭 C ⟶ 𝟭 C) := h.elim _ _
  exact NatTrans.congr_app he X

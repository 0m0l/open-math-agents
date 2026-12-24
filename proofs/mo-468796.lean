import OMAStatements.S_mo_468796

theorem OMA.solution : type_of% @OMA.S_mo_468796.main := by
  intro M _ _ _ _ hnonneg
  -- Localizing at the full monoid gives the ordered Grothendieck group.
  let G := Algebra.GrothendieckAddGroup M
  let i : M →+ G := Algebra.GrothendieckAddGroup.of
  have hi : StrictMono i :=
    (AddLocalization.mkOrderEmbedding (0 : (⊤ : AddSubmonoid M))).strictMono
  obtain ⟨f, hf, _⟩ := hahnEmbedding_isOrderedAddMonoid G
  let e := f.toAddMonoidHom.comp i
  have he : StrictMono e := ((OrderHomClass.monotone f).strictMono_of_injective hf).comp hi
  refine ⟨FiniteArchimedeanClass G, inferInstance, e, he, ?_⟩
  intro a
  simpa only [map_zero] using he.monotone (hnonneg a)

import OMAStatements.S_mo_230380

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ h
  have hs : F.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨t⟩⟩ := h Y
    let p := F.preimage (t.r ≫ t.i)
    have hp : F.map p = t.r ≫ t.i := F.map_preimage _
    have hid : p ≫ p = p := by
      apply F.map_injective
      rw [F.map_comp, hp, Category.assoc, ← Category.assoc t.i, t.retract,
        Category.id_comp]
    obtain ⟨Z, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p hid
    have h₁ : F.map i ≫ F.map e = 𝟙 (F.obj Z) := by
      rw [← F.map_comp, hi, F.map_id]
    have h₂ : F.map e ≫ F.map i = t.r ≫ t.i := by
      rw [← F.map_comp, he, hp]
    refine ⟨Z, ⟨⟨F.map i ≫ t.r, t.i ≫ F.map e, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc t.r, ← h₂, Category.assoc,
        h₁, Category.comp_id, h₁]
    · rw [Category.assoc, ← Category.assoc (F.map e), h₂, Category.assoc,
        t.retract, Category.comp_id, t.retract]
  exact ⟨hs, {}⟩

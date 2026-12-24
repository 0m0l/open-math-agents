import OMAStatements.S_mo_136347

open OMA.S_mo_136347
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_136347.main := by
  intro C _ _ D _ _ i h A B hiso
  obtain ⟨e⟩ := hiso
  obtain ⟨F, hF, hG⟩ := h { obj := fun _ => Bool, map := fun _ => 𝟙 _ }
  obtain ⟨eAB⟩ := hG (A ⨯ B)
  obtain ⟨eA⟩ := hG A
  obtain ⟨eB⟩ := hG B
  have e1 : F.obj (i.obj (A ⨯ B)) ≅ F.obj (i.obj A) ⨯ F.obj (i.obj B) :=
    F.mapIso e ≪≫ PreservesLimitPair.iso F _ _
  have e2 : F.obj (i.obj (A ⨯ B)) ≃ F.obj (i.obj A) × F.obj (i.obj B) :=
    (e1 ≪≫ Types.binaryProductIso _ _).toEquiv
  have e3 : Bool ≃ Bool × Bool := eAB.symm.trans (e2.trans (eA.prodCongr eB))
  have := Fintype.card_congr e3
  simp at this

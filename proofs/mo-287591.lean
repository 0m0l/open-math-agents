import OMAStatements.S_mo_287591

open CategoryTheory OMA.S_mo_287591

theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hSerre
  obtain ⟨r, l, hr, hl⟩ := hSerre
  refine ⟨fun X Y => ((a Y (S.obj (I.obj X))).trans (r (I.obj X) (I.obj Y))).trans
      (e X Y).dualMap,
    fun X Y => ((b (T.obj (I.obj Y)) X).trans (l (I.obj X) (I.obj Y))).trans
      (e X Y).dualMap, ?_, ?_⟩
  · intro X Y X' Y' f g t h
    simp only [Functor.comp_map, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [ha g t (S.map (I.map f)), hr (I.map f) (I.map g), he, he]
    simp only [Functor.map_comp]
  · intro X Y X' Y' f g t h
    simp only [Functor.comp_map, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [hb (T.map (I.map g)) t f, hl (I.map f) (I.map g), he, he]
    simp only [Functor.map_comp]

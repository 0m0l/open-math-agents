import OMAStatements.S_mo_260838
open CategoryTheory
-- Repl via NatTrans.isIso_app_iff_of_iso on coyoneda.map f.op; last part via isIso_of_coyoneda_map_bijective.
theorem OMA.solution : type_of% @OMA.S_mo_260838.main := fun C h => ⟨fun T ht X Y f hf => hf T ht,
  fun e ha X Y f hf => (bijective_iff_isIso_ofHom _).2 ((NatTrans.isIso_app_iff_of_iso (coyoneda.map f.op) e).1 ((bijective_iff_isIso_ofHom _).1 (ha X Y f hf))),
  fun X => let ⟨Y,f,hy,hf⟩ := h X; ⟨Y,f,hy,fun T ht => ht X Y f hf⟩,
  fun D rd hd inc X hx => let ⟨Y,f,hy,hf⟩ := hd X; let ⟨g,hg⟩ := (hx X Y f fun T ht => hf T (inc T ht)).2 (𝟙 X); rd ⟨g,f,(hf Y hy).1 (by simp [← Category.assoc, hg]),hg⟩ hy,
  fun ⟨X,Y,f,hf,hn⟩ => not_forall.1 fun h' => hn (isIso_of_coyoneda_map_bijective f fun T => h' T X Y f hf)⟩

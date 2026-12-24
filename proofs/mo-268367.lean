import OMAStatements.S_mo_268367

-- Credit: @pankajarm

open CategoryTheory OMA.S_mo_268367

theorem OMA.solution : type_of% @OMA.S_mo_268367.main := by
  intro C inst T H e unit mul A
  have laws (a : T.obj A ⟶ A) (b : H.obj (yoneda.obj A) ⟶ yoneda.obj A)
      (hab : e.hom.app A ≫ b = yoneda.map a) :
      (T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a) ↔
      (H.η.app (yoneda.obj A) ≫ b = 𝟙 (yoneda.obj A) ∧
        H.μ.app (yoneda.obj A) ≫ b = H.map b ≫ b) := by
    have hu : H.η.app (yoneda.obj A) ≫ b = yoneda.map (T.η.app A ≫ a) := by
      rw [← unit A, Category.assoc, hab, Functor.map_comp]
    let k : yoneda.obj (T.obj (T.obj A)) ⟶ H.obj (H.obj (yoneda.obj A)) :=
      e.hom.app (T.obj A) ≫ H.map (e.hom.app A)
    haveI : IsIso k := by
      dsimp only [k]
      infer_instance
    have hl : k ≫ (H.μ.app (yoneda.obj A) ≫ b) = yoneda.map (T.μ.app A ≫ a) := by
      rw [Functor.map_comp, ← hab]
      simpa only [k, Category.assoc] using (congrArg (fun f => f ≫ b) (mul A)).symm
    have hn : yoneda.map (T.map a) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ H.map (yoneda.map a) :=
      e.hom.naturality a
    have hr : k ≫ (H.map b ≫ b) = yoneda.map (T.map a ≫ a) := by
      calc
        _ = e.hom.app (T.obj A) ≫ H.map (e.hom.app A ≫ b) ≫ b := by
          rw [H.toFunctor.map_comp]
          simp only [k, Category.assoc]
        _ = yoneda.map (T.map a ≫ a) := by
          rw [hab, ← Category.assoc, ← hn, Category.assoc, hab, Functor.map_comp]
    rw [hu, ← yoneda.map_id, ← cancel_epi k, hl, hr]
    exact ⟨fun h => ⟨congrArg yoneda.map h.1, congrArg yoneda.map h.2⟩,
      fun h => ⟨yoneda.map_injective h.1, yoneda.map_injective h.2⟩⟩
  constructor
  · intro a
    exact (laws a.1 _ (by simp only [Iso.hom_inv_id_app_assoc])).mp a.2
  · intro b
    let a : T.obj A ⟶ A := yoneda.preimage (e.hom.app A ≫ b.1)
    have hab : e.hom.app A ≫ b.1 = yoneda.map a :=
      (yoneda.map_preimage _).symm
    have heq : b.1 = e.inv.app A ≫ yoneda.map a := by
      rw [← hab, Iso.inv_hom_id_app_assoc]
    refine ⟨⟨a, (laws a b.1 hab).mpr b.2⟩, heq, ?_⟩
    intro c hc
    apply Subtype.ext
    apply yoneda.map_injective
    rw [← hab, hc, Iso.hom_inv_id_app_assoc]

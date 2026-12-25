import OMAStatements.S_mo_371697

open CategoryTheory DualNumber OMA.S_mo_371697

theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  have hs : Function.Surjective (OMA.S_mo_371697.compare f) := by
    rintro ⟨⟨a, z⟩, hz⟩
    change f a = z.fst at hz
    obtain ⟨t, ht⟩ := hf z.snd
    exact ⟨(a, t), Subtype.ext (Prod.ext rfl (TrivSqZeroExt.ext hz ht))⟩
  refine ⟨hs, ?_⟩
  intro F hu U V r s q c glue x HA HB restrict classA classB repr inv compat h
  obtain ⟨z, i, hi⟩ := repr h
  obtain ⟨p, a, b, hb⟩ := glue x z i
  have hk : ∀ u v, OMA.S_mo_371697.compare f u = 0 →
      OMA.S_mo_371697.compare f v = 0 → u * v = 0 := by
    intro u v eu ev
    have hu' : u.fst = 0 := congrArg (fun w : joint f => w.val.1) eu
    have hv' : v.fst = 0 := congrArg (fun w : joint f => w.val.1) ev
    apply TrivSqZeroExt.ext <;> simp [hu', hv']
  obtain ⟨d, ⟨e⟩⟩ := hu (joint f) (OMA.S_mo_371697.compare f) hs hk p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [compat, ← hi]
  apply inv _ _ _ _ (V.mapIso e ≪≫ b)
  rw [Functor.mapIso_trans, Iso.trans_assoc, hb, ← Iso.trans_assoc,
    Functor.mapIso_trans, ← Iso.trans_assoc]
  congr 1
  apply Iso.ext
  exact c.hom.naturality e.hom

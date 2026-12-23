import OMAStatements.S_mo_371697

open OMA.S_mo_371697 CategoryTheory DualNumber

theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B _ _ _ _ f hf
  have hcompare : Function.Surjective (compare f) := by
    intro p
    obtain ⟨v, hv⟩ := hf p.val.2.snd
    have hp : f p.val.1 = p.val.2.fst := p.property
    refine ⟨(p.val.1, v), Subtype.ext (Prod.ext rfl ?_)⟩
    exact TrivSqZeroExt.ext hp hv
  refine ⟨hcompare, ?_⟩
  intro F hF U V r s q c glue x HA HB restrict classA classB represent invariant compatible h
  obtain ⟨z, i, hi⟩ := represent h
  obtain ⟨p, a, b, hab⟩ := glue x z i
  have hzero : ∀ u v : A[ε], compare f u = 0 → compare f v = 0 → u * v = 0 := by
    intro u v hu hv
    have hu' : u.fst = 0 := congrArg (fun w : joint f => w.val.1) hu
    have hv' : v.fst = 0 := congrArg (fun w : joint f => w.val.1) hv
    apply TrivSqZeroExt.ext
    · change u.fst * v.fst = 0
      simp [hu']
    · change u.fst * v.snd + u.snd * v.fst = 0
      simp [hu', hv']
  obtain ⟨d, ⟨e⟩⟩ := hF (joint f) (compare f) hcompare hzero p
  let a' := U.mapIso e ≪≫ a
  have hn : s.mapIso (V.mapIso e) ≪≫ c.app p =
      c.app (q.obj d) ≪≫ r.mapIso (U.mapIso e) := by
    apply Iso.ext
    exact c.hom.naturality e.hom
  refine ⟨classA d a', ?_⟩
  rw [compatible, ← hi]
  apply invariant _ _ _ _ (V.mapIso e ≪≫ b)
  rw [Functor.mapIso_trans, Iso.trans_assoc, hab, ← Iso.trans_assoc, hn,
    Iso.trans_assoc, ← Functor.mapIso_trans]

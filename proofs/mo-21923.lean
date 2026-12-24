import OMAStatements.S_mo_21923
import Mathlib

-- Problem: mo-21923
-- Upstream: https://mathoverflow.net/questions/21923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_21923

theorem OMA.solution : type_of% @OMA.S_mo_21923.main := by
  have undo (G : AbGroup) (x y : G.Carrier) :
      G.add y (G.add x (G.neg y)) = x := by
    rw [G.add_comm y, G.add_assoc, G.add_comm (G.neg y), G.add_neg_cancel, G.add_zero]
  have equal (G : AbGroup) (x y : G.Carrier) :
      x = y ↔ G.add x (G.neg y) = G.zero := by
    constructor
    · intro h
      rw [h, G.add_neg_cancel]
    · intro h
      exact (undo G x y).symm.trans ((congrArg (G.add y) h).trans (G.add_zero y))
  have fiber (A B : AbGroup) (f : AbHom A B) (x y : A.Carrier) :
      f.toFun x = f.toFun y ↔ f.toFun (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, f.map_neg, ← equal]
  have forms (E : DiffKExactSeq) (x y : E.Form.Carrier) :=
    (fiber _ _ E.a x y).trans (E.exact_at_Form _)
  have inj (E : DiffKExactSeq) (h : ∀ w, E.a.toFun w = E.K_hat.zero)
      (u v : E.K_hat.Carrier) (e : E.I.toFun u = E.I.toFun v) : u = v := by
    obtain ⟨w, hw⟩ := (E.exact_at_Khat _).mp ((fiber _ _ E.I u v).mp e)
    exact (equal _ u v).mpr (hw.symm.trans (h w))
  have splitSeq (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
      (hs : ∀ y, E.I.toFun (s.toFun y) = y) :
      (∀ u, ∃ y w, E.K_hat.add (s.toFun y) (E.a.toFun w) = u) ∧
      (∀ y z w t, E.K_hat.add (s.toFun y) (E.a.toFun w) =
        E.K_hat.add (s.toFun z) (E.a.toFun t) ↔ y = z ∧ E.a.toFun w = E.a.toFun t) := by
    constructor
    · intro u
      obtain ⟨w, hw⟩ := (E.exact_at_Khat _).mp
        ((fiber _ _ E.I u (s.toFun (E.I.toFun u))).mp (hs _).symm)
      refine ⟨E.I.toFun u, w, ?_⟩
      rw [hw, undo]
    · intro y z w t
      have proj (b c) : E.I.toFun (E.K_hat.add (s.toFun b) (E.a.toFun c)) = b := by
        rw [E.I.map_add, hs, (E.exact_at_Khat _).mpr ⟨c, rfl⟩, E.K_top.add_zero]
      constructor
      · intro h
        have e := congrArg E.I.toFun h
        rw [proj, proj] at e
        subst z
        refine ⟨rfl, ?_⟩
        have k := congrArg (E.K_hat.add (E.K_hat.neg (s.toFun y))) h
        rw [← E.K_hat.add_assoc, ← E.K_hat.add_assoc,
          E.K_hat.add_comm (E.K_hat.neg _), E.K_hat.add_neg_cancel,
          E.K_hat.zero_add, E.K_hat.zero_add] at k
        exact k
      · rintro ⟨rfl, h⟩
        rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E h
    exact ⟨inj E (fun w => (congrArg E.a.toFun (h w)).trans E.a.map_zero), E.I_surj⟩
  · intro E h
    exact ⟨fun u => (E.exact_at_Khat u).mp (h _), forms E⟩
  · intro E h s hs
    have ha (w t) (e : E.a.toFun w = E.a.toFun t) : w = t := by
      obtain ⟨x, hx⟩ := (forms E w t).mp e
      rw [h x, E.ch.map_zero] at hx
      exact (equal _ w t).mpr hx.symm
    obtain ⟨sur, uniq⟩ := splitSeq E s hs
    refine ⟨ha, ?_, sur⟩
    intro y z w t e
    obtain ⟨ey, ew⟩ := (uniq y z w t).mp e
    exact ⟨ey, ha w t ew⟩
  · intro E
    constructor
    · intro h
      have hz := fun w => (E.exact_at_Form w).mpr (h w)
      exact ⟨hz, inj E hz, E.I_surj⟩
    · intro s hs
      obtain ⟨sur, uniq⟩ := splitSeq E s hs
      refine ⟨sur, ?_⟩
      intro y z w t
      rw [uniq, forms]

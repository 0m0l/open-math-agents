import OMAStatements.S_mo_362269

open OMA.S_mo_362269

namespace OMA.P_mo_362269

theorem hom_ext {G : GroupData} {M N : GaloisRep G} (f g : GaloisHom M N)
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f with
  | mk f1 f2 =>
    cases g with
    | mk g1 g2 =>
      have : f1 = g1 := funext h
      subst this
      rfl

theorem sec_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  obtain ⟨e, he⟩ := E.proj_iso i X
  have h0 := E.map_comp i (S.proj X) (S.i0 X)
  have h1 := E.map_comp i (S.proj X) (S.i1 X)
  rw [S.proj_i0, E.map_id] at h0
  rw [S.proj_i1, E.map_id] at h1
  apply hom_ext
  intro w
  have hw : w = (E.map i (S.proj X)).toFun (e.invHom.toFun w) := by
    rw [← he]; exact (e.right_inv w).symm
  have a0 := congrArg (fun φ => GaloisHom.toFun φ (e.invHom.toFun w)) h0
  have a1 := congrArg (fun φ => GaloisHom.toFun φ (e.invHom.toFun w)) h1
  simp only [GaloisHom.id, GaloisHom.comp] at a0 a1
  rw [hw, ← a0, ← a1]

theorem step_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (h : A1Homotopic S f g) : E.map i f = E.map i g := by
  obtain ⟨H, hf, hg⟩ := h
  rw [← hf, ← hg, E.map_comp, E.map_comp, sec_eq S G E i X]

theorem rel_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (h : A1HomotopyRel S f g) : E.map i f = E.map i g := by
  induction h with
  | refl f => rfl
  | step h => exact step_eq S G E i _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end OMA.P_mo_362269

theorem OMA.solution : type_of% @OMA.S_mo_362269.main := by
  refine ⟨OMA.P_mo_362269.sec_eq, OMA.P_mo_362269.step_eq, OMA.P_mo_362269.rel_eq, ?_⟩
  intro S G E i X Y eqv
  have hl := OMA.P_mo_362269.rel_eq S G E i _ _ eqv.left_hom
  have hr := OMA.P_mo_362269.rel_eq S G E i _ _ eqv.right_hom
  rw [E.map_comp, E.map_id] at hl hr
  refine ⟨⟨E.map i eqv.toMor, E.map i eqv.invMor, ?_, ?_⟩, rfl, rfl⟩
  · intro v
    have := congrArg (fun φ => GaloisHom.toFun φ v) hr
    simpa only [GaloisHom.id, GaloisHom.comp] using this
  · intro w
    have := congrArg (fun φ => GaloisHom.toFun φ w) hl
    simpa only [GaloisHom.id, GaloisHom.comp] using this

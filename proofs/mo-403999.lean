import OMAStatements.S_mo_403999

open OMA.S_mo_403999

namespace OMA.P_mo_403999

universe u v

theorem indHom_ext {C : SemiCat.{u,v}} {X Y : IndObj C} {f g : IndHom X Y}
    (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem strictHom_ext {C : SemiCat.{u,v}} {X Y : StrictIndObj C} {f g : StrictIndHom X Y}
    (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

def indId {C : SemiCat.{u,v}} (X : IndObj C) : IndHom X X where
  app i := Quot.mk _ ⟨i, X.map (X.idx.le_refl i)⟩
  compat := by
    intro i j h
    change Quot.mk (IndColimRel X (X.obj i)) ⟨j, C.comp (X.map h) (X.map (X.idx.le_refl j))⟩ =
      Quot.mk (IndColimRel X (X.obj i)) ⟨i, X.map (X.idx.le_refl i)⟩
    apply Quot.sound
    refine ⟨j, X.idx.le_refl j, h, ?_⟩
    rw [X.map_comp, X.map_comp, X.map_comp]

theorem ind_ids (C : SemiCat.{u,v}) : HasIdentities (indSemiCat C) := by
  refine ⟨indId, ?_, ?_⟩
  · intro X Y f
    change indComp (indId X) f = f
    apply indHom_ext
    funext i
    exact f.compat (X.idx.le_refl i)
  · intro X Y f
    change indComp f (indId Y) = f
    apply indHom_ext
    funext i
    change Quot.lift _ _ (f.app i) = f.app i
    induction f.app i using Quot.ind with
    | _ p =>
      change Quot.mk _ ⟨p.1, C.comp p.2 (Y.map (Y.idx.le_refl p.1))⟩ =
        Quot.mk _ p
      apply Quot.sound
      refine ⟨p.1, Y.idx.le_refl p.1, Y.idx.le_refl p.1, ?_⟩
      rw [C.assoc, Y.map_comp]

noncomputable def nextIdx (I : StrictDirOrder) (i : I.Idx) : I.Idx :=
  Classical.choose (I.directed i i)

theorem next_lt (I : StrictDirOrder) (i : I.Idx) : I.lt i (nextIdx I i) :=
  (Classical.choose_spec (I.directed i i)).1

noncomputable def strictId {C : SemiCat.{u,v}} (X : StrictIndObj C) : StrictIndHom X X where
  app i := Quot.mk _ ⟨nextIdx X.idx i, X.map (next_lt X.idx i)⟩
  compat := by
    intro i j h
    change Quot.mk (StrictColimRel X (X.obj i)) ⟨nextIdx X.idx j, C.comp (X.map h) (X.map (next_lt X.idx j))⟩ =
      Quot.mk (StrictColimRel X (X.obj i)) ⟨nextIdx X.idx i, X.map (next_lt X.idx i)⟩
    obtain ⟨k, h₁, h₂⟩ := X.idx.directed (nextIdx X.idx j) (nextIdx X.idx i)
    apply Quot.sound
    refine ⟨k, h₁, h₂, ?_⟩
    rw [X.map_comp, X.map_comp, X.map_comp]

theorem strict_ids (C : SemiCat.{u,v}) : HasIdentities (strictIndSemiCat C) := by
  refine ⟨strictId, ?_, ?_⟩
  · intro X Y f
    change strictIndComp (strictId X) f = f
    apply strictHom_ext
    funext i
    exact f.compat (next_lt X.idx i)
  · intro X Y f
    change strictIndComp f (strictId Y) = f
    apply strictHom_ext
    funext i
    change Quot.lift _ _ (f.app i) = f.app i
    induction f.app i using Quot.ind with
    | _ p =>
      change Quot.mk _ ⟨nextIdx Y.idx p.1, C.comp p.2 (Y.map (next_lt Y.idx p.1))⟩ =
        Quot.mk _ p
      obtain ⟨k, h₁, _⟩ := Y.idx.directed (nextIdx Y.idx p.1) (nextIdx Y.idx p.1)
      apply Quot.sound
      refine ⟨k, h₁, Y.idx.lt_trans (next_lt Y.idx p.1) h₁, ?_⟩
      rw [C.assoc, Y.map_comp]

theorem op_ids {C : SemiCat.{u,v}} (h : HasIdentities C) : HasIdentities C.op := by
  obtain ⟨ids, hl, hr⟩ := h
  exact ⟨ids, fun f => hr f, fun f => hl f⟩

end OMA.P_mo_403999

open OMA.P_mo_403999

theorem OMA.solution : type_of% @OMA.S_mo_403999.main := by
  intro C
  exact ⟨ind_ids C, op_ids (ind_ids C.op), strict_ids C, op_ids (strict_ids C.op)⟩

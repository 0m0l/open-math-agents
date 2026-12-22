import OMAStatements.S_mo_496014
import Mathlib

-- Problem: mo-496014
-- Upstream: https://mathoverflow.net/questions/496014
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_496014
open OMA.S_mo_496014

def reflIso (C : SmallCat) (x : C.Obj) : CatIso C x x :=
  ⟨C.id x, C.id x, C.id_comp _, C.id_comp _⟩

theorem isoEq {C : SmallCat} {x y : C.Obj} {f g : CatIso C x y}
    (h : f.toFun = g.toFun) : f = g := by
  have hi : f.invFun = g.invFun := by
    rw [← C.comp_id f.invFun, ← g.right_inv, ← C.assoc, ← h, f.left_inv, C.id_comp]
  cases f
  cases g
  congr

def coreCat (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom := CatIso C
  id := reflIso C
  comp := fun g f => ⟨C.comp g.toFun f.toFun, C.comp f.invFun g.invFun, by
    rw [C.assoc, ← C.assoc g.invFun, g.left_inv, C.id_comp, f.left_inv], by
    rw [C.assoc, ← C.assoc f.toFun, f.right_inv, C.id_comp, g.right_inv]⟩
  id_comp := fun f => isoEq (C.id_comp f.toFun)
  comp_id := fun f => isoEq (C.comp_id f.toFun)
  assoc := fun h g f => isoEq (C.assoc h.toFun g.toFun f.toFun)

def completion (C : SmallCat) : FlaggedCat where
  C := C
  G := {
    toCat := coreCat C
    inv := fun f => ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
    inv_comp := fun f => isoEq f.left_inv
    comp_inv := fun f => isoEq f.right_inv
  }
  flag := {
    obj := fun x => x
    map := fun f => f.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  essSurj := fun x => ⟨x, ⟨reflIso C x⟩⟩

def inclusion (F : FlaggedCat) : FlaggedMor F (completion F.C) where
  onG := {
    obj := F.flag.obj
    map := fun f => flagOnIso F f
    map_id := fun x => isoEq (F.flag.map_id x)
    map_comp := fun g f => isoEq (F.flag.map_comp g f)
  }
  onC := {
    obj := fun x => x
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

theorem coneEq {J C : SmallCat} {D : OMA.S_mo_496014.Functor J C} {x : C.Obj}
    {c d : Cocone D x} (h : ∀ j, c.leg j = d.leg j) : c = d := by
  have := funext h
  cases c
  cases d
  congr

theorem inverseLeg {J C : SmallCat} {D : OMA.S_mo_496014.Functor J C} {x y : C.Obj}
    (c : Cocone D x) (d : Cocone D y)
    (hc : IsBijective (fun h : C.Hom x x => coconePostcomp h c))
    (f : C.Hom x y) (g : C.Hom y x)
    (hf : coconePostcomp f c = d) (hg : coconePostcomp g d = c) :
    C.comp g f = C.id x := by
  obtain ⟨k, hk, _⟩ := hc
  apply Function.LeftInverse.injective (g := k) hk
  apply coneEq
  intro j
  change C.comp (C.comp g f) (c.leg j) = C.comp (C.id x) (c.leg j)
  rw [C.id_comp, C.assoc]
  exact (congrArg (C.comp g) (congrArg (fun t => t.leg j) hf)).trans
    (congrArg (fun t => t.leg j) hg)

theorem weakUnique (F : FlaggedCat) (J : SmallCat) (D : OMA.S_mo_496014.Functor J F.C)
    (a b : F.G.toCat.Obj) (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) :
    WeakIso F a b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨k, _, hk⟩ := hc (F.flag.obj b)
  obtain ⟨l, _, hl⟩ := hd (F.flag.obj a)
  exact ⟨⟨k d, l c, inverseLeg c d (hc _) _ _ (hk d) (hl c),
    inverseLeg d c (hd _) _ _ (hl c) (hk d)⟩⟩

def point (C : SmallCat) (x : C.Obj) : OMA.S_mo_496014.Functor terminalCat C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp _).symm

theorem pointColim (F : FlaggedCat) (x : F.C.Obj) (a : F.G.toCat.Obj)
    (e : CatIso F.C x (F.flag.obj a)) : IsWeakColimit F (point F.C x) a := by
  refine ⟨⟨fun _ => e.toFun, fun _ => F.C.comp_id _⟩, fun y =>
    ⟨fun c => F.C.comp (c.leg ()) e.invFun, ?_, ?_⟩⟩
  · intro f
    change F.C.comp (F.C.comp f e.toFun) e.invFun = f
    rw [F.C.assoc, e.right_inv, F.C.comp_id]
  · intro c
    apply coneEq
    intro j
    cases j
    change F.C.comp (F.C.comp (c.leg ()) e.invFun) e.toFun = c.leg ()
    exact (F.C.assoc (c.leg ()) e.invFun e.toFun).trans
      ((congrArg (F.C.comp (c.leg ())) e.left_inv).trans (F.C.comp_id _))

theorem criterion (F : FlaggedCat) :
    HasStrongUniqueColimits F ↔ (∀ a b, WeakIso F a b → StrongIso F a b) := by
  constructor
  · intro h a b hab
    obtain ⟨e⟩ := hab
    exact h terminalCat (point F.C (F.flag.obj a)) a b
      (pointColim F _ a (reflIso F.C _)) (pointColim F _ b e)
  · exact fun h J D a b ha hb => h a b (weakUnique F J D a b ha hb)

theorem completeResult (F : FlaggedCat) (h : IsComplete F) :
    (∀ a b, StrongIso F a b ↔ WeakIso F a b) ∧ HasStrongUniqueColimits F := by
  have lift : ∀ a b, WeakIso F a b → StrongIso F a b := by
    intro a b he
    obtain ⟨e⟩ := he
    obtain ⟨g, _⟩ := h a b
    exact ⟨g e⟩
  exact ⟨fun a b => ⟨fun ⟨u⟩ => ⟨flagOnIso F u⟩, lift a b⟩, (criterion F).2 lift⟩

theorem emptyColim (a : Bool) :
    IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) a := by
  refine ⟨⟨fun j => Empty.elim j, fun u => Empty.elim u⟩, fun _ =>
    ⟨fun _ => (), fun f => ?_, fun _ => coneEq (fun j => Empty.elim j)⟩⟩
  cases f
  rfl

end OMA.Aux_mo_496014

open OMA.S_mo_496014 OMA.Aux_mo_496014

theorem OMA.solution : type_of% @OMA.S_mo_496014.main := by
  refine ⟨?_, weakUnique, criterion, completeResult, ?_, ?_, ?_⟩
  · intro F a b h
    obtain ⟨e⟩ := h
    refine ⟨⟨e.invFun _ (F.C.id _), e.toFun _ (F.C.id _), ?_, ?_⟩⟩
    · rw [← e.nat_inv, F.C.comp_id, e.left_inv]
    · rw [← e.nat_to, F.C.comp_id, e.right_inv]
  · exact fun _ _ hi hu a b ha h => hu a b ha ((hi a b h).mp ha)
  · intro F
    have hc : IsComplete (completion F.C) :=
      fun _ _ => ⟨fun e => e, fun _ => rfl, fun _ => rfl⟩
    exact ⟨completion F.C, inclusion F, hc,
      ⟨fun x => ⟨x, ⟨reflIso F.C x⟩⟩, fun _ _ => ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩⟩,
      completeResult _ hc⟩
  · have hw : WeakIso nonCompleteFlagged false true := ⟨reflIso terminalCat ()⟩
    have hn : ¬ StrongIso nonCompleteFlagged false true := by
      rintro ⟨u⟩
      exact Bool.false_ne_true u.down
    have hu : ¬ HasStrongUniqueColimits nonCompleteFlagged :=
      fun h => hn ((criterion _).1 h false true hw)
    exact ⟨fun h => hu (completeResult _ h).2, hu, emptyColim false, emptyColim true, hw, hn⟩

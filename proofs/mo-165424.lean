import OMAStatements.S_mo_165424
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_165424

theorem hofib_ext' {I : Interval} {B C : PtSpace} {j : PtMap B C} {u v : Hofib I j}
    (hv : u.val = v.val) (hp : u.path = v.path) : u = v := by
  cases u; cases v; dsimp only at hv hp; subst hv; subst hp; rfl

theorem part1 : ∀ (I : Interval) (A B C A' B' C' : PtSpace)
        (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
        (H : Nullhomotopy I i j) (H' : Nullhomotopy I i' j')
        (L : SequenceLadder i j i' j'),
      (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j H a) =
            comparisonMap I i' j' H' (L.f0.toFun a)) ↔
      (∀ a t, L.f2.toFun (H.hom a t) = H'.hom (L.f0.toFun a) t) := by
  intro I A B C A' B' C' i j i' j' H H' L
  constructor
  · intro h a t
    have := congrArg (fun x => Hofib.path x t) (h a)
    exact this
  · intro h a
    exact hofib_ext' (L.comm_left a) (funext fun t => h a t)

def PU : PtSpace := ⟨Unit, ()⟩
def PB : PtSpace := ⟨Bool, false⟩
def iU : PtMap PU PU := ⟨id, rfl⟩
def jB : PtMap PU PB := ⟨fun _ => false, rfl⟩
abbrev I3 : Interval := ⟨Fin 3, 0, 2⟩
def idB : PtMap PB PB := ⟨id, rfl⟩

def Lad : SequenceLadder iU jB iU jB := ⟨iU, iU, idB, fun _ => rfl, fun _ => rfl⟩
def GF : GoodwillieFactorization I3 iU jB :=
  ⟨PU, iU, jB, ⟨fun _ _ => (), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
def GLd0 : GoodwillieLadder Lad GF GF := ⟨iU, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
def Halt : Nullhomotopy I3 iU jB :=
  ⟨fun _ t => decide (t = (1 : Fin 3)), fun _ => rfl, fun _ => rfl⟩
def x2 : Hofib I3 jB := ⟨(), fun t => decide (t = (1 : Fin 3)), rfl, rfl⟩
def x1 : Hofib I3 jB := ⟨(), fun _ => false, rfl, rfl⟩

end OMA.S_mo_165424

open OMA.S_mo_165424 in
theorem OMA.solution : type_of% @OMA.S_mo_165424.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro I A B C A' B' C' i j i' j' L G G' GLd
    have h1 : ∀ a t, L.f2.toFun (G.nullhomotopy.hom a t) = G'.nullhomotopy.hom (L.f0.toFun a) t := by
      intro a t
      show L.f2.toFun (G.k.toFun (G.contr.hom (G.q.toFun a) t)) =
        G'.k.toFun (G'.contr.hom (G'.q.toFun (L.f0.toFun a)) t)
      rw [GLd.comm_k, GLd.comm_contr, GLd.comm_q]
    exact ⟨h1, (part1 I A B C A' B' C' i j i' j' _ _ L).2 h1⟩
  · intro C D F X
    have h := F.map_zero
    have key : ∀ (z : C.Obj) (hz : F.obj z = D.zero) (f : D.Hom (F.obj z) (F.obj X)),
        HEq f (D.fromZero (F.obj X)) := by
      intro z hz f
      generalize F.obj z = w at hz f
      subst hz
      exact heq_of_eq (D.unique_fromZero f)
    exact key _ h _
  · refine ⟨I3, PU, PU, PB, PU, PU, PB, iU, jB, iU, jB, Lad, GF, GF, GLd0, x1, x2, Halt, (), ?_, ?_, ?_, ?_⟩
    · show (0 : Fin 3) ≠ 2; decide
    · intro h
      have := congrArg (fun x => Hofib.path x (1 : Fin 3)) h
      exact Bool.false_ne_true this
    · intro a; rfl
    · intro h
      have := congrArg (fun x => Hofib.path x (1 : Fin 3)) h
      exact Bool.false_ne_true this

import OMAStatements.S_mo_505948
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_505948

namespace OMA.P_mo_505948

instance (G : AbGroup) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero a := (G.add_comm a G.zero).trans (G.zero_add a)
  neg_add_cancel := G.add_left_neg
  nsmul := @nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec _ ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec _ ⟨G.zero⟩ ⟨G.add⟩)

theorem asAdd (G : AbGroup) (a b : G.carrier) : G.add a b = a + b := rfl
theorem asNeg (G : AbGroup) (a : G.carrier) : G.neg a = -a := rfl
theorem asZero (G : AbGroup) : G.zero = (0 : G.carrier) := rfl

theorem homAdd {G H : AbGroup} (f : AbHom G H) (a b : G.carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b

theorem homZero {G H : AbGroup} (f : AbHom G H) :
    f.toFun 0 = 0 := by
  have e := homAdd f 0 0
  rw [zero_add] at e
  exact (add_left_cancel (show f.toFun 0 + 0 = f.toFun 0 + f.toFun 0 by
    rw [add_zero, ← e])).symm

theorem homNeg {G H : AbGroup} (f : AbHom G H) (a : G.carrier) :
    f.toFun (-a) = -f.toFun a := by
  apply add_right_cancel (b := f.toFun a)
  rw [← homAdd, neg_add_cancel, homZero, neg_add_cancel]

theorem fibEq {A B : Chain2} {j : ChainMap2 A B} {x y : FibCocycle j}
    (h₀ : x.alpha = y.alpha) (h₁ : x.h = y.h) : x = y := by
  cases x
  cases y
  cases h₀
  cases h₁
  rfl

theorem liftEq {A B : Chain2} {j : ChainMap2 A B} {ν : B.deg0.carrier}
    {x y : LiftCocycle j ν} (h₀ : x.xi = y.xi) (h₁ : x.h = y.h) : x = y := by
  cases x
  cases y
  cases h₀
  cases h₁
  rfl

theorem addFibZero {A B : Chain2} (j : ChainMap2 A B) (y : HoFib j) :
    fibAdd j y (fibZero j) = y := by
  induction y using Quot.ind with
  | _ c =>
    apply congrArg (Quot.mk (FibRel j))
    apply fibEq <;> simp only [fibAddCocycle, fibZeroCocycle, asAdd, asZero, add_zero]

theorem pulledBase {AM BM AE BE : Chain2} {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
    (f : PullbackMap jM jE) {νM : BM.deg0.carrier} (β : LiftCocycle jM νM) :
    pullbackFib f (normalPhi jM νM β (Quot.mk (LiftRel jM νM) β)) = fibZero jE := by
  apply congrArg (Quot.mk (FibRel jE))
  apply fibEq <;> simp only [pullbackFibCocycle, diffCocycle, fibZeroCocycle, asAdd,
    asNeg, asZero, add_neg_cancel, homZero]

def integers : AbGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg a := neg_add_cancel (show Int from a)

def zeroHom : AbHom integers integers := ⟨fun _ => 0, fun _ _ => rfl⟩
def idHom : AbHom integers integers := ⟨id, fun _ _ => rfl⟩
def complex : Chain2 := ⟨integers, integers, zeroHom⟩
def jZero : ChainMap2 complex complex := ⟨zeroHom, zeroHom, fun _ => rfl⟩
def idMap : ChainMap2 complex complex := ⟨idHom, idHom, fun _ => rfl⟩
def pullId : PullbackMap jZero jZero := ⟨idMap, idMap, fun _ => rfl, fun _ => rfl⟩

def liftAt (a : Int) : LiftCocycle jZero 0 := ⟨a, 0, rfl⟩
def fiberAt (a : Int) : FibCocycle jZero := ⟨a, 0, rfl⟩

def liftIndex (ν : Int) : HoLift jZero ν → Int :=
  Quot.lift (fun x => x.xi) (by
    rintro x y ⟨u, h, _⟩
    change (0 : Int) = (show Int from x.xi) + -(show Int from y.xi) at h
    exact sub_eq_zero.mp (show (show Int from x.xi) - (show Int from y.xi) = 0 by
      rw [sub_eq_add_neg, ← h]))

def fibIndex : HoFib jZero → Int :=
  Quot.lift (fun x => x.alpha) (by
    rintro x y ⟨u, h, _⟩
    change (0 : Int) = (show Int from x.alpha) + -(show Int from y.alpha) at h
    exact sub_eq_zero.mp (show (show Int from x.alpha) - (show Int from y.alpha) = 0 by
      rw [sub_eq_add_neg, ← h]))

end OMA.P_mo_505948

open OMA.P_mo_505948

theorem OMA.solution : type_of% @OMA.S_mo_505948.main := by
  have split : ∀ {AM BM AE BE : Chain2} {jM : ChainMap2 AM BM} {jE : ChainMap2 AE BE}
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (η : HoLift jM νM),
      normalPhi jE νE (pullbackLiftCocycle f νM νE v βM) (pullbackLift f νM νE v η) =
        pullbackFib f (normalPhi jM νM βM η) := by
    intro AM BM AE BE jM jE f νM νE v βM η
    induction η using Quot.ind with
    | _ x =>
      apply congrArg (Quot.mk (FibRel jE))
      apply fibEq <;> simp only [diffCocycle, pullbackLiftCocycle, pullbackFibCocycle,
        asAdd, asNeg, homAdd, homNeg] <;> abel
  refine ⟨?_, ?_, fun _ _ f νM νE v βM η => split f νM νE v βM η, ?_, ?_, ?_⟩
  · intro A B j ν β
    constructor
    · intro η
      induction η using Quot.ind with
      | _ x =>
        apply congrArg (Quot.mk (LiftRel j ν))
        apply liftEq <;> simp only [shiftCocycle, diffCocycle, asAdd, asNeg, neg_add_cancel_right]
    · intro y
      induction y using Quot.ind with
      | _ c =>
        apply congrArg (Quot.mk (FibRel j))
        apply fibEq <;> simp only [shiftCocycle, diffCocycle, asAdd, asNeg, add_neg_cancel_right]
  · intro AM BM AE BE jM jE f νM νE v βM βE
    have law : ∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE) := by
      intro η
      induction η using Quot.ind with
      | _ x =>
        apply congrArg (Quot.mk (FibRel jE))
        apply fibEq <;> simp only [diffCocycle, pullbackLiftCocycle, pullbackFibCocycle,
          fibAddCocycle, asAdd, asNeg, homAdd, homNeg] <;> abel
    exact ⟨law, fun h => (h _).trans (pulledBase f βM),
      fun h η => (law η).trans (h ▸ addFibZero jE _)⟩
  · refine ⟨complex, complex, complex, complex, jZero, jZero, pullId, 0, 0,
      liftAt 0, liftAt 0, pullbackLiftCocycle pullId 0 0 (liftAt 0) (liftAt 0),
      Quot.mk _ (liftAt 0), Quot.mk _ (liftAt 1), ?_, ?_, split pullId 0 0 (liftAt 0) (liftAt 0)⟩
    all_goals
      intro h
      have e := congrArg (liftIndex 0) h
      exact (by decide : (0 : Int) ≠ 1) e
  · refine ⟨complex, complex, complex, complex, jZero, jZero, pullId, 0, 0,
      liftAt 0, liftAt 0, liftAt 1, ?_, ?_⟩
    · intro h
      exact (by decide : (-1 : Int) ≠ 0) (congrArg fibIndex h)
    · intro η
      induction η using Quot.ind with
      | _ x =>
        intro h
        have e := congrArg fibIndex h
        change (show Int from x.xi) + 0 + -1 = (show Int from x.xi) + -0 at e
        omega
  · refine ⟨complex, complex, jZero, (1 : Int), Quot.mk _ (fiberAt 0), Quot.mk _ (fiberAt 1), ?_, ?_⟩
    · intro h
      exact (by decide : (0 : Int) ≠ 1) (congrArg fibIndex h)
    · intro η
      induction η using Quot.ind with
      | _ x => exact (by decide : (0 : Int) ≠ -1) x.cond

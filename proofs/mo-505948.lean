import OMAStatements.S_mo_505948

open OMA.S_mo_505948

namespace NormalHelpers

theorem rightZero (G : AbGroup) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem rightNeg (G : AbGroup) (x : G.carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem undo (G : AbGroup) (x y : G.carrier) :
    G.add (G.add x (G.neg y)) y = x := by
  rw [G.add_assoc, G.add_left_neg, rightZero]

theorem cancel (G : AbGroup) (x y : G.carrier) :
    G.add (G.add x y) (G.neg y) = x := by
  rw [G.add_assoc, rightNeg, rightZero]

theorem mapsZero {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h := cancel H (f.toFun G.zero) (f.toFun G.zero)
  rw [← f.map_add, G.zero_add, rightNeg] at h
  exact h.symm

theorem affine {G H : AbGroup} (f : AbHom G H) (x b : G.carrier) (v e : H.carrier) :
    H.add (H.add (f.toFun x) v) (H.neg e) =
      H.add (f.toFun (G.add x (G.neg b))) (H.add (H.add (f.toFun b) v) (H.neg e)) := by
  rw [← H.add_assoc, ← H.add_assoc, ← f.map_add, undo]

variable {A B C D : Chain2} {j : ChainMap2 A B} {k : ChainMap2 C D}
  {m : B.deg0.carrier} {n : D.deg0.carrier}

theorem fibExt {x y : FibCocycle j} (a : x.alpha = y.alpha) (b : x.h = y.h) :
    x = y := by
  cases x
  cases y
  congr

theorem liftExt {x y : LiftCocycle j m} (a : x.xi = y.xi) (b : x.h = y.h) :
    x = y := by
  cases x
  cases y
  congr

theorem base (b : LiftCocycle j m) :
    normalPhi j m b (Quot.mk (LiftRel j m) b) = fibZero j := by
  exact congrArg (Quot.mk (FibRel j))
    (show diffCocycle b b = fibZeroCocycle j from fibExt (rightNeg _ _) (rightNeg _ _))

theorem addZero (y : HoFib j) : fibAdd j y (fibZero j) = y := by
  induction y using Quot.ind with
  | _ c =>
    exact congrArg (Quot.mk (FibRel j))
      (show fibAddCocycle c (fibZeroCocycle j) = c from fibExt (rightZero _ _) (rightZero _ _))

theorem law (f : PullbackMap j k)
    (v : LiftCocycle k (D.deg0.add n (D.deg0.neg (f.fB.f0.toFun m))))
    (b : LiftCocycle j m) (e : LiftCocycle k n) (η : HoLift j m) :
    normalPhi k n e (pullbackLift f m n v η) =
      fibAdd k (pullbackFib f (normalPhi j m b η)) (defect f m n v b e) := by
  induction η using Quot.ind with
  | _ x =>
    change Quot.mk (FibRel k) (diffCocycle e (pullbackLiftCocycle f m n v x)) =
      Quot.mk (FibRel k) (fibAddCocycle (pullbackFibCocycle f (diffCocycle b x))
        (diffCocycle e (pullbackLiftCocycle f m n v b)))
    apply congrArg (Quot.mk (FibRel k))
    exact fibExt (affine f.fA.f0 _ _ _ _) (affine f.fB.f1 _ _ _ _)

def bit : AbGroup :=
  ⟨Bool, false, Bool.xor, id, Bool.xor_assoc, Bool.false_xor, Bool.xor_comm, Bool.xor_self⟩

def z : AbHom bit bit := ⟨fun _ => false, fun _ _ => rfl⟩
def i : AbHom bit bit := ⟨id, fun _ _ => rfl⟩
def T : Chain2 := ⟨bit, bit, z⟩
def J : ChainMap2 T T := ⟨z, z, fun _ => rfl⟩
def P : PullbackMap J J := ⟨⟨i, i, fun _ => rfl⟩, ⟨i, i, fun _ => rfl⟩,
  fun _ => rfl, fun _ => rfl⟩

def point (x : Bool) : LiftCocycle J false := ⟨x, false, rfl⟩
def cls (x : Bool) : HoLift J false := Quot.mk _ (point x)
def coord : HoFib J → Bool :=
  Quot.lift (fun c : FibCocycle J => (c.alpha : Bool)) (by
    intro c d h
    obtain ⟨_, a, _⟩ := h
    change false = Bool.xor c.alpha d.alpha at a
    generalize c.alpha = x, d.alpha = y at *
    cases x <;> cases y <;> first | rfl | contradiction)

end NormalHelpers

open NormalHelpers

theorem OMA.solution : type_of% @OMA.S_mo_505948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B j m b
    constructor
    · intro η
      induction η using Quot.ind with
      | _ x =>
        exact congrArg (Quot.mk (LiftRel j m))
          (show shiftCocycle b (diffCocycle b x) = x from liftExt (undo _ _ _) (undo _ _ _))
    · intro y
      induction y using Quot.ind with
      | _ c =>
        exact congrArg (Quot.mk (FibRel j))
          (show diffCocycle b (shiftCocycle b c) = c from fibExt (cancel _ _ _) (cancel _ _ _))
  · intro A B C D j k f m n v b e
    refine ⟨law f v b e, ?_, ?_⟩
    · intro h
      refine (h (Quot.mk (LiftRel j m) b)).trans ((congrArg (pullbackFib f) (base b)).trans ?_)
      exact congrArg (Quot.mk (FibRel k))
        (show pullbackFibCocycle f (fibZeroCocycle j) = fibZeroCocycle k from
          fibExt (mapsZero f.fA.f0) (mapsZero f.fB.f1))
    · intro h η
      rw [law f v b e, h, addZero]
  · intro A B C D j k f m n v b η
    rw [law f v b]
    have h : defect f m n v b (pullbackLiftCocycle f m n v b) = fibZero k :=
      base (pullbackLiftCocycle f m n v b)
    rw [h, addZero]
  · refine ⟨T, T, T, T, J, J, P, false, false, point false, point false, point false,
      cls false, cls true, ?_, ?_, ?_⟩
    · intro h
      exact Bool.false_ne_true (congrArg (fun x => coord (normalPhi J false (point false) x)) h)
    · intro h
      exact Bool.false_ne_true (congrArg (fun x => coord (normalPhi J false (point false) x)) h)
    · intro η
      refine (@law T T T T J J false false P (point false) (point false) (point false) η).trans ?_
      exact addZero (pullbackFib P (normalPhi J false (point false) η))
  · refine ⟨T, T, T, T, J, J, P, false, false, point false, point false, point true, ?_, ?_⟩
    · intro h
      exact Bool.false_ne_true (congrArg coord h.symm)
    · intro η
      induction η using Quot.ind with
      | _ x =>
        intro h
        have a := congrArg coord h
        change Bool.xor (Bool.xor x.xi false) true = Bool.xor x.xi false at a
        generalize Bool.xor x.xi false = y at a
        cases y <;> contradiction
  · refine ⟨T, T, J, true, fibZero J, normalPhi J false (point false) (cls true), ?_, ?_⟩
    · intro h
      exact Bool.false_ne_true (congrArg coord h)
    · intro η
      induction η using Quot.ind with
      | _ x => exact Bool.false_ne_true x.cond

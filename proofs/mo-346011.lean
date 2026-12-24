import OMAStatements.S_mo_346011
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_346011

theorem shiftMap_ext' {f g : ShiftMap} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

def ilComp {V W U : PersMod} {f1 g1 f2 g2 : ShiftMap}
    (I1 : Interleaving V W f1 g1) (I2 : Interleaving W U f2 g2) :
    Interleaving V U (f2.comp f1) (g1.comp g2) where
  toW :=
    { app := fun t x => I2.toW.app (f1.toFun t) (I1.toW.app t x)
      nat := fun {s t} h x => by
        have e1 := I1.toW.nat h x
        have e2 := I2.toW.nat (f1.mono h) (I1.toW.app s x)
        exact e2.trans (congrArg (I2.toW.app (f1.toFun t)) e1) }
  toV :=
    { app := fun t z => I1.toV.app (g2.toFun t) (I2.toV.app t z)
      nat := fun {s t} h z => by
        have e1 := I2.toV.nat h z
        have e2 := I1.toV.nat (g2.mono h) (I2.toV.app s z)
        exact e2.trans (congrArg (I1.toV.app (g2.toFun t)) e1) }
  left_tri := fun t x => by
    change I1.toV.app (g2.toFun (f2.toFun (f1.toFun t)))
      (I2.toV.app (f2.toFun (f1.toFun t)) (I2.toW.app (f1.toFun t) (I1.toW.app t x))) = _
    have hle : f1.toFun t ≤ g2.toFun (f2.toFun (f1.toFun t)) :=
      (ShiftMap.comp g2 f2).ge_id (f1.toFun t)
    have e := I1.toV.nat hle (I1.toW.app t x)
    have e3 := I2.left_tri (f1.toFun t) (I1.toW.app t x)
    have e4 := I1.left_tri t x
    have e5 : V.trans (g1.mono hle) (I1.toV.app (f1.toFun t) (I1.toW.app t x)) =
        V.trans (g1.mono hle) (V.trans ((ShiftMap.comp g1 f1).ge_id t) x) :=
      congrArg (V.trans (g1.mono hle)) e4
    exact (congrArg (I1.toV.app (g2.toFun (f2.toFun (f1.toFun t)))) e3).trans
      (e.symm.trans (e5.trans (V.trans_comp _ _ x)))
  right_tri := fun t z => by
    change I2.toW.app (f1.toFun (g1.toFun (g2.toFun t)))
      (I1.toW.app (g1.toFun (g2.toFun t)) (I1.toV.app (g2.toFun t) (I2.toV.app t z))) = _
    have hle : g2.toFun t ≤ f1.toFun (g1.toFun (g2.toFun t)) :=
      (ShiftMap.comp f1 g1).ge_id (g2.toFun t)
    have e := I2.toW.nat hle (I2.toV.app t z)
    have e3 := I1.right_tri (g2.toFun t) (I2.toV.app t z)
    have e4 := I2.right_tri t z
    have e5 : U.trans (f2.mono hle) (I2.toW.app (g2.toFun t) (I2.toV.app t z)) =
        U.trans (f2.mono hle) (U.trans ((ShiftMap.comp f2 g2).ge_id t) z) :=
      congrArg (U.trans (f2.mono hle)) e4
    exact (congrArg (I2.toW.app (f1.toFun (g1.toFun (g2.toFun t)))) e3).trans
      (e.symm.trans (e5.trans (U.trans_comp _ _ z)))

theorem colimInv {V W : PersMod} {f g : ShiftMap} (I : Interleaving V W f g) :
    ∀ x : ColimInfty V, colimMapOfShift I.toV (colimMapOfShift I.toW x) = x := by
  intro x
  induction x using Quotient.inductionOn with
  | h p =>
    apply Quotient.sound
    refine ⟨g.toFun (f.toFun p.1), Nat.le_refl _, (ShiftMap.comp g f).ge_id p.1, ?_⟩
    exact (V.trans_id _ _).trans (I.left_tri p.1 p.2)

def sublevelIl (X : Type) (f g : X → Nat) (rho theta : ShiftMap)
    (h1 : ∀ x : X, f x ≤ rho.toFun (g x)) (h2 : ∀ x : X, g x ≤ theta.toFun (f x)) :
    Interleaving (sublevelPersMod X f) (sublevelPersMod X g) theta rho where
  toW :=
    { app := fun t x => ⟨x.1, Nat.le_trans (h2 x.1) (theta.mono x.2)⟩
      nat := fun _ _ => rfl }
  toV :=
    { app := fun t x => ⟨x.1, Nat.le_trans (h1 x.1) (rho.mono x.2)⟩
      nat := fun _ _ => rfl }
  left_tri := fun _ _ => rfl
  right_tri := fun _ _ => rfl

def vrMap {X Y : NatMetricSpace} (F : X.Carrier → Y.Carrier) (s : ShiftMap)
    (hF : ∀ x1 x2, Y.dist (F x1) (F x2) ≤ s.toFun (X.dist x1 x2)) :
    PersHom (vrPi0 X) ((vrPi0 Y).shift s) where
  app := fun t => Quotient.lift (fun x => Quotient.mk (vrSetoid Y (s.toFun t)) (F x)) (by
    intro a b hab
    apply Quotient.sound
    induction hab with
    | refl a => exact VRRel.refl _
    | step hd _ ih => exact VRRel.step (Nat.le_trans (hF _ _) (s.mono hd)) ih)
  nat := fun _ q => Quotient.inductionOn q (fun _ => rfl)

def vrIl (X Y : NatMetricSpace) (rho theta : ShiftMap) (c : Nat)
    (E : CoarseEquiv X Y rho theta c) :
    Interleaving (vrPi0 X) (vrPi0 Y)
        (ShiftMap.comp (ShiftMap.add c) rho)
        (ShiftMap.comp (ShiftMap.add c) theta) where
  toW := vrMap E.toY _ (fun a b => Nat.le_trans (E.ctrlY a b) (Nat.le_add_right _ _))
  toV := vrMap E.toX _ (fun a b => Nat.le_trans (E.ctrlX a b) (Nat.le_add_right _ _))
  left_tri := fun t q => by
    induction q using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      exact VRRel.step (Nat.le_trans (E.closeX x) (Nat.le_add_left _ _)) (VRRel.refl _)
  right_tri := fun t q => by
    induction q using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      exact VRRel.step (Nat.le_trans (E.closeY x) (Nat.le_add_left _ _)) (VRRel.refl _)

def bd (d : Nat) (a b : Bool) : Nat := if a = b then 0 else d

def twoPt (d : Nat) : NatMetricSpace where
  Carrier := Bool
  dist := bd d
  dist_self x := by simp [bd]
  dist_symm x y := by cases x <;> cases y <;> simp [bd]
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp [bd]

theorem twoPt_rel {d t : Nat} (ht : t < d) {a b : (twoPt d).Carrier} (h : VRRel (twoPt d) t a b) : a = b := by
  induction h with
  | refl _ => rfl
  | @step x y z hd _ ih =>
    have hd' : bd d x y ≤ t := hd
    cases x <;> cases y <;> simp [bd] at hd' <;> first | exact ih | omega

def qi2 (n : Nat) : QuasiIsometry (twoPt n) (twoPt (2 * n)) 2 0 0 (by decide) where
  toY := id
  toX := id
  ctrlY a b := by
    show bd (2 * n) a b ≤ 2 * bd n a b + 0
    cases a <;> cases b <;> simp [bd]
  ctrlX a b := by
    show bd n a b ≤ 2 * bd (2 * n) a b + 0
    cases a <;> cases b <;> simp [bd] <;> omega
  closeX x := (twoPt n).dist_self x ▸ Nat.le_refl 0
  closeY x := (twoPt (2 * n)).dist_self x ▸ Nat.le_refl 0

theorem noAddIl (delta : Nat) :
    ¬ Nonempty (Interleaving (vrPi0 (twoPt (delta + 1))) (vrPi0 (twoPt (2 * (delta + 1))))
          (ShiftMap.add delta) (ShiftMap.add delta)) := by
  rintro ⟨I⟩
  have key : ∀ b : (twoPt (2 * (delta + 1))).Carrier,
      I.toW.app (1 + delta) (I.toV.app 1 (Quotient.mk (vrSetoid _ 1) b)) =
      Quotient.mk (vrSetoid _ (1 + delta + delta)) b := fun b => I.right_tri 1 _
  have hcollapse : ∀ q : (vrPi0 (twoPt (delta + 1))).obj (1 + delta),
      q = Quotient.mk (vrSetoid _ (1 + delta)) true := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      cases a
      · refine VRRel.step ?_ (VRRel.refl _)
        show bd (delta + 1) false true ≤ 1 + delta
        unfold bd; rw [if_neg (by decide)]; omega
      · exact VRRel.refl _
  have e1 := key true
  have e2 := key false
  have hv : I.toV.app 1 (Quotient.mk (vrSetoid _ 1) true) =
      I.toV.app 1 (Quotient.mk (vrSetoid _ 1) false) :=
    (hcollapse _).trans (hcollapse _).symm
  rw [hv, e2] at e1
  have := twoPt_rel (d := 2 * (delta + 1)) (t := 1 + delta + delta) (by omega) (Quotient.exact e1)
  exact Bool.false_ne_true this

end OMA.S_mo_346011

open OMA.S_mo_346011 in
theorem OMA.solution : type_of% @OMA.S_mo_346011.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro V W U f1 g1 f2 g2 ⟨I1⟩ ⟨I2⟩
    exact ⟨ilComp I1 I2⟩
  · intro V W f g I
    refine ⟨colimInv I, ?_⟩
    intro y
    induction y using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      refine ⟨f.toFun (g.toFun p.1), Nat.le_refl _, (ShiftMap.comp f g).ge_id p.1, ?_⟩
      exact (W.trans_id _ _).trans (I.right_tri p.1 p.2)
  · intro X f g rho theta h1 h2
    exact ⟨sublevelIl X f g rho theta h1 h2⟩
  · rintro X Y rho theta c ⟨E⟩
    exact ⟨vrIl X Y rho theta c E⟩
  · rintro X Y A B c hA ⟨E⟩
    have he : ShiftMap.comp (ShiftMap.add c) (ShiftMap.affine A B hA) = ShiftMap.affine A (B + c) hA :=
      shiftMap_ext' (funext fun t => Nat.add_assoc _ _ _)
    have := vrIl X Y _ _ c E
    rw [he] at this
    exact ⟨this⟩
  · refine ⟨fun n => twoPt n, fun n => twoPt (2 * n), fun n => ⟨qi2 n⟩, ?_, ?_⟩
    · intro n
      exact ⟨vrIl _ _ _ _ 0 (qi2 n)⟩
    · intro delta
      exact ⟨delta + 1, noAddIl delta⟩
  · refine ⟨constPersMod Unit, constPersMod Bool, ⟨()⟩, ⟨true⟩, ?_⟩
    intro f g ⟨I⟩
    have h1 : I.toW.app (g.toFun 0) (I.toV.app 0 true) = true := I.right_tri 0 true
    have h2 : I.toW.app (g.toFun 0) (I.toV.app 0 false) = false := I.right_tri 0 false
    have : I.toV.app 0 true = I.toV.app 0 false := rfl
    rw [this, h2] at h1
    exact Bool.false_ne_true h1

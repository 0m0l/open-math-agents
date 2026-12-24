import OMAStatements.S_mo_142126
import Mathlib

-- Problem: mo-142126
-- Upstream: https://mathoverflow.net/questions/142126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_142126
open OMA.S_mo_142126

variable {Y : CosimplicialTop} {X : OMA.S_mo_142126.SSet} {L : OMA.S_mo_142126.Frame} {Z T : TopSpace}

lemma fe {A B : OMA.S_mo_142126.Frame} {f g : OMA.S_mo_142126.FrameHom A B} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

lemma ce {f g : ContMap T Z} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

lemma se {B : OMA.S_mo_142126.SSet} {f g : SSetHom X B} (h : ∀ n (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f
  cases g
  cases funext (fun n => funext (h n))
  rfl

def inc (Y : CosimplicialTop) (X : OMA.S_mo_142126.SSet) {n : Nat} (x : X.obj n) :
    ContMap (Y.obj n) (geomReal Y X) :=
  ⟨fun y => Quot.mk _ ⟨n,x,y⟩, fun h => h n x⟩

lemma oe {U V : (openFrame (geomReal Y X)).Carrier}
    (h : ∀ n (x : X.obj n), (openFrameMap (inc Y X x)).toFun U =
      (openFrameMap (inc Y X x)).toFun V) : U = V := by
  apply Subtype.ext
  funext q
  exact Quot.inductionOn q fun p => congrArg (fun W => W.1 p.pt) (h p.deg p.simplex)

def glue (U : CompatOpen Y X) : (openFrame (geomReal Y X)).Carrier :=
  ⟨Quot.lift (fun p : RealPt Y X => (U.openAt p.deg p.simplex).1 p.pt) (by
    intro a b r
    cases r with
    | step α x y => exact propext (U.compat α x y).symm), fun n x => (U.openAt n x).2⟩

def restrictOpen (U : (openFrame (geomReal Y X)).Carrier) : CompatOpen Y X where
  openAt _ x := (openFrameMap (inc Y X x)).toFun U
  compat α x y := Iff.of_eq (congrArg U.1 (Quot.sound (RealRel.step α x y)).symm)

lemma re {U V : CompatOpen Y X} (h : ∀ n x, U.openAt n x = V.openAt n x) : U = V := by
  cases U
  cases V
  cases funext (fun n => funext (h n))
  rfl

def iso (Y : CosimplicialTop) (X : OMA.S_mo_142126.SSet) :
    OMA.S_mo_142126.FrameIso (openFrame (geomReal Y X)) (realFrame Y X) where
  toHom := {
    toFun := restrictOpen
    map_top := rfl
    map_inf _ _ := rfl
    map_sSup S := by
      apply re
      intro n x
      apply Subtype.ext
      funext y
      apply propext
      constructor
      · rintro ⟨U,h,u⟩
        exact ⟨_, ⟨_, ⟨U,h,rfl⟩,rfl⟩,u⟩
      · rintro ⟨_,⟨_,⟨U,h,rfl⟩,rfl⟩,u⟩
        exact ⟨U,h,u⟩ }
  invHom := {
    toFun := glue
    map_top := oe fun _ _ => rfl
    map_inf _ _ := oe fun _ _ => rfl
    map_sSup S := by
      apply oe
      intro n x
      apply Subtype.ext
      funext y
      apply propext
      constructor
      · rintro ⟨_,⟨U,h,rfl⟩,u⟩
        exact ⟨_,⟨U,h,rfl⟩,u⟩
      · rintro ⟨_,⟨U,h,rfl⟩,u⟩
        exact ⟨_,⟨U,h,rfl⟩,u⟩ }
  left_inv _ := oe fun _ _ => rfl
  right_inv _ := rfl

def forward (f : OMA.S_mo_142126.FrameHom L (openFrame (geomReal Y X))) : SSetHom X (locNerve Y L) where
  app x := OMA.S_mo_142126.FrameHom.comp (openFrameMap (inc Y X x)) f
  natural α x := fe fun a => Subtype.ext (funext fun y =>
    congrArg (f.toFun a).1 (Quot.sound (RealRel.step α x y)))

def backward (g : SSetHom X (locNerve Y L)) : OMA.S_mo_142126.FrameHom L (openFrame (geomReal Y X)) where
  toFun a := glue {
    openAt _ x := (g.app x).toFun a
    compat := by
      intro m n α x y
      exact Iff.of_eq (congrArg (fun f : OMA.S_mo_142126.FrameHom L (openFrame (Y.obj m)) =>
        (f.toFun a).1 y) (g.natural α x).symm) }
  map_top := oe fun _ x => (g.app x).map_top
  map_inf a b := oe fun _ x => (g.app x).map_inf a b
  map_sSup S := by
    apply oe
    intro n x
    refine ((g.app x).map_sSup S).trans ?_
    apply Subtype.ext
    funext y
    apply propext
    constructor
    · rintro ⟨_,⟨a,h,rfl⟩,u⟩
      exact ⟨_,⟨a,h,rfl⟩,u⟩
    · rintro ⟨_,⟨a,h,rfl⟩,u⟩
      exact ⟨_,⟨a,h,rfl⟩,u⟩

def sing (f : ContMap (geomReal Y X) Z) : SSetHom X (singSSet Y Z) where
  app x := ContMap.comp f (inc Y X x)
  natural α x := ce fun y => congrArg f.toFun (Quot.sound (RealRel.step α x y))

def realize (g : SSetHom X (singSSet Y Z)) : ContMap (geomReal Y X) Z where
  toFun := Quot.lift (fun p : RealPt Y X => (g.app p.simplex).toFun p.pt) (by
    intro a b r
    cases r with
    | step α x y => exact congrArg (fun f => f.toFun y) (g.natural α x))
  isOpen_preimage h _ x := (g.app x).isOpen_preimage h

def yon (Y : CosimplicialTop) (k : Nat) :
    OMA.S_mo_142126.Homeo (geomReal Y (representableSSet k)) (Y.obj k) where
  toMap := realize {
    app := fun α => Y.map α
    natural := fun α β => ce (Y.map_comp β α) }
  invMap := inc Y (representableSSet k) (simplexId k)
  left_inv q := Quot.inductionOn q fun p =>
    (Quot.sound (RealRel.step (X := representableSSet k) (Y := Y) p.simplex (simplexId k) p.pt)).symm
  right_inv := Y.map_id k

def dual (e : OMA.S_mo_142126.Homeo T Z) : OMA.S_mo_142126.FrameIso (openFrame T) (openFrame Z) where
  toHom := openFrameMap e.invMap
  invHom := openFrameMap e.toMap
  left_inv U := Subtype.ext (funext fun x => congrArg U.1 (e.left_inv x))
  right_inv U := Subtype.ext (funext fun x => congrArg U.1 (e.right_inv x))

def ev (T : TopSpace) (x : T.Carrier) : OMA.S_mo_142126.FrameHom (openFrame T) propFrame where
  toFun U := U.1 x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := propext
    ⟨fun ⟨U,h,u⟩ => ⟨_,⟨U,h,rfl⟩,u⟩, by
      rintro ⟨_,⟨U,h,rfl⟩,u⟩
      exact ⟨U,h,u⟩⟩

lemma inj (h : OMA.S_mo_142126.IsSober Z) (f g : ContMap T Z) (e : openFrameMap f = openFrameMap g) :
    f = g := by
  apply ce
  intro x
  obtain ⟨z,_,u⟩ := h (ev Z (f.toFun x))
  exact (u _ (fun _ => Iff.rfl)).trans (u (g.toFun x) fun U =>
    Iff.of_eq (congrArg (fun F => (F.toFun U).1 x) e)).symm

lemma surj (h : OMA.S_mo_142126.IsSober Z) (φ : OMA.S_mo_142126.FrameHom (openFrame Z) (openFrame T)) :
    ∃ f : ContMap T Z, openFrameMap f = φ := by
  let f := fun x => Classical.choose (h (OMA.S_mo_142126.FrameHom.comp (ev T x) φ))
  have eq (U : (openFrame Z).Carrier) : (fun x => U.1 (f x)) = (φ.toFun U).1 :=
    funext fun x => propext ((Classical.choose_spec
      (h (OMA.S_mo_142126.FrameHom.comp (ev T x) φ))).1 U).symm
  exact ⟨⟨f, fun {U} hu => (eq ⟨U,hu⟩).symm ▸ (φ.toFun ⟨U,hu⟩).2⟩,
    fe fun U => Subtype.ext (eq U)⟩

lemma bad : ¬ OMA.S_mo_142126.IsSober indiscreteBool := by
  intro h
  obtain ⟨z,_,u⟩ := h (ev indiscreteBool false)
  have e : false = true := (u false (fun _ => Iff.rfl)).trans (u true (fun U => U.2)).symm
  cases e

def constB (b : Bool) : ContMap (stdOrderCosimp.obj 0) indiscreteBool :=
  ⟨fun _ => b, fun _ _ _ _ h => h⟩

lemma good : OMA.S_mo_142126.IsSober (alexandrovSimplex 1) := by
  classical
  intro φ
  let D := openFrame (alexandrovSimplex 1)
  let A : D.Carrier := ⟨fun i => i = (1 : Fin 2), by
    change ∀ i j : Fin 2, i ≤ j → i = 1 → j = 1
    intros
    omega⟩
  let P : Prop := φ.toFun A
  let z : Fin 2 := if P then 1 else 0
  have hz : P ↔ z = 1 := by
    unfold z
    split
    · exact iff_of_true ‹P› rfl
    · exact iff_of_false ‹¬ P› (by decide)
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  refine ⟨z, ?_, ?_⟩
  · intro U
    by_cases h : U.1 (0 : Fin 2)
    · have e : U = D.top := Subtype.ext (funext fun i =>
        propext (iff_of_true (U.2 (0 : Fin 2) i (Nat.zero_le _) h) trivial))
      rw [e, φ.map_top]
      exact Iff.rfl
    by_cases k : U.1 (1 : Fin 2)
    · have e : U = A := by
        apply Subtype.ext
        funext i
        change U.1 i = (i = (1 : Fin 2))
        rcases two i with rfl | rfl
        · exact propext (iff_of_false h (show (0 : Fin 2) ≠ 1 by omega))
        · exact propext (iff_of_true k rfl)
      rw [e]
      exact hz
    · have no (i : Fin 2) : ¬ U.1 i := by
        rcases two i with rfl | rfl
        · exact h
        · exact k
      have e : U = D.sSup (fun _ => False) := by
        apply Subtype.ext
        funext i
        apply propext
        exact iff_of_false (no i) (fun ⟨_,hf,_⟩ => hf)
      apply iff_of_false _ (no z)
      rw [e, φ.map_sSup]
      exact fun ⟨_,⟨_,hf,_⟩,_⟩ => hf
  · intro w hw
    change Fin 2 at w
    have e : (w : Fin 2) = 1 ↔ z = 1 := (hw A).symm.trans hz
    change (w : Fin 2) = z
    omega

end OMA.Aux_mo_142126

open OMA.S_mo_142126 OMA.Aux_mo_142126

theorem OMA.solution : type_of% @OMA.S_mo_142126.main := by
  refine ⟨fun Y X => ⟨iso Y X⟩, ?_, ?_, fun Y k => ⟨⟨yon Y k⟩, ⟨dual (yon Y k)⟩⟩,
    fun _ _ h _ => ⟨fun f g => inj h f g, fun φ => surj h φ⟩, good, bad,
    constB false, constB true, ?_, ?_⟩
  · intro Y
    exact ⟨fun _ _ => forward, fun _ _ => backward,
      fun _ _ _ => fe fun _ => oe fun _ _ => rfl,
      fun _ _ _ => se fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ {_ _} _ _ => rfl⟩
  · intro Y X Z
    exact ⟨sing, realize, fun _ => ce fun q => Quot.inductionOn q fun _ => rfl,
      fun _ => se fun _ _ => rfl⟩
  · intro e
    have eq : false = true := congrArg (fun f => f.toFun (0 : Fin 1)) e
    cases eq
  · exact fe fun U => Subtype.ext (funext fun _ => propext U.2)

import OMAStatements.S_mo_107332
import Mathlib

open OMA.S_mo_107332

namespace OMA.P_mo_107332

@[local simp] theorem idc (A : SmallGpd) {x y} (f : A.Hom x y) : A.comp (A.id y) f = f := A.id_comp f
@[local simp] theorem cid (A : SmallGpd) {x y} (f : A.Hom x y) : A.comp f (A.id x) = f := A.comp_id f
@[local simp] theorem asc (A : SmallGpd) {w x y z} (h : A.Hom y z) (g : A.Hom x y) (f : A.Hom w x) : A.comp (A.comp h g) f = A.comp h (A.comp g f) := A.comp_assoc h g f
@[local simp] theorem ic (A : SmallGpd) {x y} (f : A.Hom x y) : A.comp (A.inv f) f = A.id x := A.inv_comp f
@[local simp] theorem ci (A : SmallGpd) {x y} (f : A.Hom x y) : A.comp f (A.inv f) = A.id y := A.comp_inv f
@[local simp] theorem mid {A B} (K : GpdFunctor A B) (x) : K.map (A.id x) = B.id (K.obj x) := K.map_id x
@[local simp] theorem mc {A B} (K : GpdFunctor A B) {x y z} (g : A.Hom y z) (f : A.Hom x y) : K.map (A.comp g f) = B.comp (K.map g) (K.map f) := K.map_comp g f

theorem cancel (A : SmallGpd) {x y z} (f : A.Hom x y) (g h : A.Hom y z)
    (e : A.comp g f = A.comp h f) : g = h := by
  have t := congrArg (fun m => A.comp m (A.inv f)) e
  simpa using t

abbrev pull (A : SmallGpd) (X : Type) (v : X → A.Ob) : SmallGpd where
  Ob := X
  Hom x y := A.Hom (v x) (v y)
  id x := A.id (v x)
  comp := A.comp
  inv := A.inv
  id_comp := A.id_comp
  comp_id := A.comp_id
  comp_assoc := A.comp_assoc
  inv_comp := A.inv_comp
  comp_inv := A.comp_inv

def eval (A : SmallGpd) (X : Type) (v : X → A.Ob) : GpdFunctor (pull A X v) A where
  obj := v
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev lift {A B : SmallGpd} {X Y : Type} {u : X → A.Ob} {v : Y → B.Ob}
    (K : GpdFunctor A B) (q : X → Y) (t : ∀ x, B.Hom (K.obj (u x)) (v (q x))) :
    GpdFunctor (pull A X u) (pull B Y v) where
  obj := q
  map {x y} f := B.comp (t y) (B.comp (K.map f) (B.inv (t x)))
  map_id x := by change B.comp (t x) (B.comp (K.map (A.id (u x))) (B.inv (t x))) = _; simp [pull]
  map_comp {x y z} g f := by
    change B.comp (t z) (B.comp (K.map (A.comp g f)) (B.inv (t x))) =
      B.comp (B.comp (t z) (B.comp (K.map g) (B.inv (t y)))) (B.comp (t y) (B.comp (K.map f) (B.inv (t x))))
    simp only [mc, asc]
    rw [← B.comp_assoc (B.inv (t y)), B.inv_comp, B.id_comp]

theorem square {A B : SmallGpd} {X Y : Type} {u : X → A.Ob} {v : Y → B.Ob}
    (K : GpdFunctor A B) (q : X → Y) (t : ∀ x, B.Hom (K.obj (u x)) (v (q x))) {x y : X}
    (f : A.Hom (u x) (u y)) :
    B.comp ((lift K q t).map f) (t x) = B.comp (t y) (K.map f) := by
  change B.comp (B.comp (t y) (B.comp (K.map f) (B.inv (t x)))) (t x) = _
  simp

theorem ext {A B X Y u v} (F G : GpdFunctor (pull A X u) (pull B Y v))
    (e : ∀ x, F.obj x = G.obj x)
    (h : ∀ {x y} (f : A.Hom (u x) (u y)),
      B.comp (G.map f) (eqHom (congrArg v (e x))) =
      B.comp (eqHom (congrArg v (e y))) (F.map f)) : F = G := by
  cases F with
  | mk fo fm fi fc =>
    cases G with
    | mk go gm gi gc =>
      dsimp at e h
      have eq : fo = go := funext e
      subst go
      have eqm : @fm = @gm := by
        funext x y f
        have j := h f
        simpa [eqHom] using j.symm
      subst gm
      rfl

variable {Γ : SmallGpd} (P : PseudoGpdFunctor Γ)

abbrev X (x : Γ.Ob) := Σ y : Γ.Ob, Γ.Hom y x × (P.obj y).Ob
abbrev v {x : Γ.Ob} (a : X P x) := (P.map a.2.1).obj a.2.2
abbrev fiber (x : Γ.Ob) := pull (P.obj x) (X P x) (v P)
abbrev q {x y : Γ.Ob} (f : Γ.Hom x y) (a : X P x) : X P y := ⟨a.1, Γ.comp f a.2.1, a.2.2⟩
abbrev t {x y : Γ.Ob} (f : Γ.Hom x y) (a : X P x) : (P.obj y).Hom ((P.map f).obj (v P a)) (v P (q P f a)) := (P.compIso f a.2.1).app a.2.2
abbrev M {x y : Γ.Ob} (f : Γ.Hom x y) : GpdFunctor (fiber P x) (fiber P y) := lift (P.map f) (q P f) (t P f)

theorem tr {x y : Γ.Ob} {f g : Γ.Hom x y} (e : f = g) (a : X P x) :
    eqHom (congrArg (v P) (congrArg (fun k => q P k a) e)) =
    eqHom (congrArg (fun k => (P.map k).obj a.2.2) (congrArg (fun k => Γ.comp k a.2.1) e)) := by
  subst g
  rfl

abbrev F (Γ : SmallGpd) (P : PseudoGpdFunctor Γ) : StrictGpdFunctor Γ where
  obj := fiber P
  map := M P
  map_id x := by
    let e : ∀ a : X P x, (M P (Γ.id x)).obj a = a := fun a =>
      congrArg (fun k => (⟨a.1, k, a.2.2⟩ : X P x)) (Γ.id_comp a.2.1)
    apply ext _ _ e
    intro a b f
    have ha := P.lunit a.2.1 a.2.2
    have hb := P.lunit b.2.1 b.2.2
    have hn := (P.unitor x).nat f
    change (P.obj x).comp f (eqHom (congrArg (v P) (e a))) =
      (P.obj x).comp (eqHom (congrArg (v P) (e b))) ((M P (Γ.id x)).map f)
    let C := P.obj x
    let E (a : X P x) := eqHom (congrArg (v P) (e a))
    let T (a : X P x) := t P (Γ.id x) a
    let U (a : X P x) : C.Hom (v P a) ((P.map (Γ.id x)).obj (v P a)) := (P.unitor x).app (v P a)
    change C.comp f (E a) = C.comp (E b) ((M P (Γ.id x)).map f)
    change C.comp (E a) (C.comp (T a) (U a)) = C.id (v P a) at ha
    change C.comp (E b) (C.comp (T b) (U b)) = C.id (v P b) at hb
    change C.comp ((P.map (Γ.id x)).map f) (U a) = C.comp (U b) f at hn
    apply cancel C (C.comp (T a) (U a))
    refine Eq.trans (b := f) ?_ ?_
    · rw [asc, ha, cid]
    refine Eq.trans (b := C.comp (C.comp (E b) (C.comp (T b) (U b))) f) ?_ ?_
    · rw [hb, idc]
    refine Eq.trans (b := C.comp (E b) (C.comp (T b) (C.comp ((P.map (Γ.id x)).map f) (U a)))) ?_ ?_
    · simp only [asc, hn]
    have hs : C.comp ((M P (Γ.id x)).map f) (T a) = C.comp (T b) ((P.map (Γ.id x)).map f) := square (P.map (Γ.id x)) (q P (Γ.id x)) (t P (Γ.id x)) f
    rw [← asc C (T b), ← hs]
    simp only [asc C]
  map_comp {x y z} g f := by
    let e : ∀ a : X P _, q P (Γ.comp g f) a = q P g (q P f a) :=
      fun a => congrArg (fun k => (⟨a.1, k, a.2.2⟩ : X P _)) (Γ.comp_assoc g f a.2.1)
    apply ext _ _ e
    intro a b m
    have ha := P.assoc g f a.2.1 a.2.2
    have hb := P.assoc g f b.2.1 b.2.2
    have hn := (P.compIso g f).nat m
    change (P.obj _).comp ((M P g).map ((M P f).map m)) (eqHom (congrArg (v P) (e a))) =
      (P.obj _).comp (eqHom (congrArg (v P) (e b))) ((M P (Γ.comp g f)).map m)
    let C := P.obj z
    let E (a : X P x) := eqHom (congrArg (v P) (e a))
    let T (a : X P x) := t P (Γ.comp g f) a
    let U (a : X P x) : C.Hom ((P.map g).obj ((P.map f).obj (v P a))) ((P.map (Γ.comp g f)).obj (v P a)) := (P.compIso g f).app (v P a)
    let V (a : X P x) := t P g (q P f a)
    let W (a : X P x) := (P.map g).map (t P f a)
    let L := M P (Γ.comp g f)
    let G := M P g
    let H := M P f
    change C.comp (G.map (H.map m)) (E a) = C.comp (E b) (L.map m)
    change C.comp (E a) (C.comp (T a) (U a)) = C.comp (V a) (W a) at ha
    change C.comp (E b) (C.comp (T b) (U b)) = C.comp (V b) (W b) at hb
    change C.comp ((P.map (Γ.comp g f)).map m) (U a) =
      C.comp (U b) ((P.map g).map ((P.map f).map m)) at hn
    apply cancel C (C.comp (T a) (U a))
    refine Eq.trans (b := C.comp (G.map (H.map m)) (C.comp (V a) (W a))) ?_ ?_
    · rw [asc, ha]
    refine Eq.trans (b := C.comp (C.comp (G.map (H.map m)) (V a)) (W a)) ?_ ?_
    · exact (asc _ _ _ _).symm
    refine Eq.trans (b := C.comp (C.comp (V b) ((P.map g).map (H.map m))) (W a)) ?_ ?_
    · rw [show C.comp (G.map (H.map m)) (V a) = _ from square (P.map g) (q P g) (t P g) (H.map m)]
    refine Eq.trans (b := C.comp (V b) ((P.map g).map ((P.obj _).comp (H.map m) (t P f a)))) ?_ ?_
    · simp only [asc, mc]; rfl
    refine Eq.trans (b := C.comp (V b) ((P.map g).map ((P.obj _).comp (t P f b) ((P.map f).map m)))) ?_ ?_
    · rw [square]
    refine Eq.trans (b := C.comp (C.comp (V b) (W b)) ((P.map g).map ((P.map f).map m))) ?_ ?_
    · simp only [asc, mc]; rfl
    refine Eq.trans (b := C.comp (C.comp (E b) (C.comp (T b) (U b))) ((P.map g).map ((P.map f).map m))) ?_ ?_
    · rw [hb]
    refine Eq.trans (b := C.comp (E b) (C.comp (T b) (C.comp ((P.map (Γ.comp g f)).map m) (U a)))) ?_ ?_
    · simp only [asc, hn]
    have hs : C.comp (L.map m) (T a) = C.comp (T b) ((P.map (Γ.comp g f)).map m) := square (u := v P) (v := v P) (P.map (Γ.comp g f)) (q P (Γ.comp g f)) (t P (Γ.comp g f)) m
    rw [← asc C (T b), ← hs]
    simp only [asc C]

theorem invsquare (A : SmallGpd) {a b c d : A.Ob} (f : A.Hom a b) (g : A.Hom c d)
    (u : A.Hom a c) (v : A.Hom b d) (h : A.comp g u = A.comp v f) :
    A.comp f (A.inv u) = A.comp (A.inv v) g := by
  apply cancel A u
  simp [h]
  rw [← asc, ic, idc]

abbrev j (x : Γ.Ob) (a : (P.obj x).Ob) : X P x := ⟨x, Γ.id x, a⟩

def back (x : Γ.Ob) : GpdFunctor (P.obj x) (fiber P x) :=
  lift (u := id) (v := v P) (gpdFunctorId (P.obj x)) (j P x) ((P.unitor x).app)

theorem backSquare (x : Γ.Ob) {a b : (P.obj x).Ob} (f : (P.obj x).Hom a b) :
    (P.obj x).comp ((back P x).map f) ((P.unitor x).app a) =
      (P.obj x).comp ((P.unitor x).app b) f :=
  square (u := id) (v := v P) (gpdFunctorId (P.obj x)) (j P x) ((P.unitor x).app) f

def E (x : Γ.Ob) : GpdEquiv (fiber P x) (P.obj x) where
  toFun := eval _ _ (v P)
  invFun := back P x
  leftIso :=
    { app := fun a => (P.obj x).inv ((P.unitor x).app (v P a))
      nat := fun f => invsquare _ f ((back P x).map f) _ _ (backSquare P x f) }
  rightIso :=
    { app := fun a => (P.obj x).inv ((P.unitor x).app a)
      nat := fun f => invsquare _ f ((back P x).map f) _ _ (backSquare P x f) }

theorem isoapp {A B : SmallGpd} {K L : GpdFunctor A B} (h : K = L) (a : A.Ob) :
    (eqFunctorNatIso h).app a = eqHom (congrArg (fun M => M.obj a) h) := by
  cases h
  rfl

theorem evalHom {A : SmallGpd} {X : Type} (v : X → A.Ob) {a b : X} (h : a = b) :
    (eval A X v).map (eqHom h) = eqHom (congrArg v h) := by
  cases h
  rfl

theorem moveHom (A : SmallGpd) {a b c : A.Ob} (e : b = c) (f : A.Hom a b) (g : A.Hom a c)
    (h : A.comp (eqHom e) f = g) : f = A.comp (eqHom e.symm) g := by
  cases e
  simpa [eqHom] using h

def NE (Γ : SmallGpd) (P : PseudoGpdFunctor Γ) : PseudoNatEquiv (ofStrict (F Γ P)) P where
  comp := E P
  natIso f := { app := t P f, nat := fun m => square (P.map f) (q P f) (t P f) m }
  natIso_id x a := by
    change X P x at a
    change (P.obj x).comp (t P (Γ.id x) a) ((P.unitor x).app (v P a)) =
      (eval _ _ (v P)).map ((eqFunctorNatIso ((F Γ P).map_id x).symm).app a)
    rw [isoapp, evalHom]
    have h := moveHom _ _ _ _ (P.lunit a.2.1 a.2.2)
    exact h.trans ((P.obj x).comp_id _)
  natIso_comp {x y z} g f a := by
    change X P x at a
    change (P.obj z).comp (t P (Γ.comp g f) a) ((P.compIso g f).app (v P a)) =
      (P.obj z).comp ((eval _ _ (v P)).map ((eqFunctorNatIso ((F Γ P).map_comp g f).symm).app a))
        ((P.obj z).comp (t P g (q P f a)) ((P.map g).map (t P f a)))
    rw [isoapp, evalHom]
    exact moveHom _ _ _ _ (P.assoc g f a.2.1 a.2.2)

def B : SmallGpd where
  Ob := Bool
  Hom _ _ := Bool
  id _ := false
  comp g f := Bool.xor g f
  inv f := f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

def K : GpdFunctor B B where
  obj _ := false
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def N : PseudoGpdFunctor B where
  obj _ := B
  map _ := K
  unitor _ := { app := fun _ => false, nat := by intros; apply Bool.xor_comm }
  compIso _ _ := { app := fun _ => false, nat := by intros; apply Bool.xor_comm }
  lunit := by intros; rfl
  runit := by intros; rfl
  assoc := by intros; rfl

def constF : StrictGpdFunctor B where
  obj _ := B
  map _ := gpdFunctorId B
  map_id _ := rfl
  map_comp _ _ := rfl

end OMA.P_mo_107332

open OMA.P_mo_107332

theorem OMA.solution : type_of% @OMA.S_mo_107332.main := by
  refine ⟨fun Γ P => ⟨F Γ P, ⟨NE Γ P⟩⟩, fun Γ F => ⟨F.map_id, F.map_comp⟩, ⟨B, N, ?_⟩, ⟨B, false, true, constF, false, true, by change true ≠ false; decide, by change false ≠ true; decide⟩⟩
  intro h
  have he := congrArg (fun k : GpdFunctor B B => k.obj true) (h.1 true)
  exact Bool.false_ne_true he

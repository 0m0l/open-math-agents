import OMAStatements.S_mo_38993
import Mathlib.Data.Quot

open OMA.S_mo_38993

namespace Groth

variable {R : CRing} {C : LocFinCat} {D E : DGCat R}

lemma az (M : DGMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma mz {M N : DGMod R} (f : M.Carrier → N.Carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) : f M.zero = N.zero := by
  have e := h M.zero M.zero
  rw [M.zero_add] at e
  have t := congrArg (fun x => N.add x (N.neg (f M.zero))) e
  rw [N.add_assoc, N.add_neg, az] at t
  exact t.symm

lemma mn {M N : DGMod R} (f : M.Carrier → N.Carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) (x : M.Carrier) :
    f (M.neg x) = N.neg (f x) := by
  have e := h x (M.neg x)
  rw [M.add_neg, mz f h] at e
  have t := congrArg (N.add (N.neg (f x))) e
  rw [az, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add] at t
  exact t.symm

lemma zc {X Y Z : D.Obj} (f : (D.Hom X Y).Carrier) :
    D.comp (D.Hom Y Z).zero f = (D.Hom X Z).zero :=
  mz (M := D.Hom Y Z) (N := D.Hom X Z) (fun g => D.comp g f)
    (fun a b => D.comp_add_left a b f)

lemma cz {X Y Z : D.Obj} (g : (D.Hom Y Z).Carrier) :
    D.comp g (D.Hom X Y).zero = (D.Hom X Z).zero :=
  mz (M := D.Hom X Y) (N := D.Hom X Z) (D.comp g) (D.comp_add_right g)

variable (F : DGDiagram R C)

abbrev Ob := Σ c : C.Obj, (F.obj c).Obj

inductive Word : Ob F → Ob F → Type
  | leg (c : C.Obj) {x y : (F.obj c).Obj} (f : ((F.obj c).Hom x y).Carrier) :
      Word ⟨c,x⟩ ⟨c,y⟩
  | tr {c b : C.Obj} (u : C.Hom c b) (x : (F.obj c).Obj) :
      Word ⟨c,x⟩ ⟨b,(F.map u).obj x⟩
  | id (X) : Word X X
  | comp {X Y Z} (g : Word Y Z) (f : Word X Y) : Word X Z
  | zero {X Y} : Word X Y
  | add {X Y} (f g : Word X Y) : Word X Y
  | neg {X Y} (f : Word X Y) : Word X Y
  | smul {X Y} (a : R.Carrier) (f : Word X Y) : Word X Y
  | d {X Y} (f : Word X Y) : Word X Y
  | eps {X Y} (f : Word X Y) : Word X Y

variable {F} {X Y Z : Ob F}

def pt (k : LaxCocone F E) (x : Ob F) := (k.leg x.1).obj x.2

def ev (k : LaxCocone F E) {X Y : Ob F} (w : Word F X Y) :
    (E.Hom (pt k X) (pt k Y)).Carrier :=
  match w with
  | .leg c f => (k.leg c).map f
  | .tr u x => k.trans u x
  | .id _ => E.id _
  | .comp g f => E.comp (ev k g) (ev k f)
  | .zero => (E.Hom _ _).zero
  | .add f g => (E.Hom _ _).add (ev k f) (ev k g)
  | .neg f => (E.Hom _ _).neg (ev k f)
  | .smul a f => (E.Hom _ _).smul a (ev k f)
  | .d f => (E.Hom _ _).d (ev k f)
  | .eps f => (E.Hom _ _).eps (ev k f)

def rel (X Y : Ob F) : Setoid (Word F X Y) where
  r f g := ∀ (E : DGCat R) (k : LaxCocone F E), ev k f = ev k g
  iseqv := ⟨fun _ _ _ => rfl, fun h _ k => (h _ k).symm,
    fun h j _ k => (h _ k).trans (j _ k)⟩

abbrev Q (X Y : Ob F) := Quotient (rel X Y)
abbrev mk (w : Word F X Y) : Q X Y := Quotient.mk _ w

def add : Q X Y → Q X Y → Q X Y :=
  Quotient.map₂ Word.add fun _ _ h _ _ j E k =>
    congrArg₂ (E.Hom (pt k X) (pt k Y)).add (h _ k) (j _ k)

def neg : Q X Y → Q X Y :=
  Quotient.map Word.neg fun _ _ h E k => congrArg (E.Hom _ _).neg (h E k)

def smul (a : R.Carrier) : Q X Y → Q X Y :=
  Quotient.map (Word.smul a) fun _ _ h E k => congrArg ((E.Hom _ _).smul a) (h E k)

def d : Q X Y → Q X Y :=
  Quotient.map Word.d fun _ _ h E k => congrArg (E.Hom _ _).d (h E k)

def eps : Q X Y → Q X Y :=
  Quotient.map Word.eps fun _ _ h E k => congrArg (E.Hom _ _).eps (h E k)

def comp : Q Y Z → Q X Y → Q X Z :=
  Quotient.map₂ Word.comp fun _ _ h _ _ j E k => congrArg₂ E.comp (h E k) (j E k)

def modQ (X Y : Ob F) : DGMod R where
  Carrier := Q X Y
  zero := mk .zero
  add := add
  neg := neg
  smul := smul
  d := d
  eps := eps
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun _ _ _ =>
    Quotient.sound fun E _ => (E.Hom _ _).add_assoc _ _ _
  zero_add := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).zero_add _
  add_neg := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).add_neg _
  add_comm := fun x y => Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound fun E _ => (E.Hom _ _).add_comm _ _
  one_smul := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).one_smul _
  mul_smul := fun a b x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).mul_smul a b _
  smul_add := fun a x y => Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound fun E _ => (E.Hom _ _).smul_add a _ _
  add_smul := fun a b x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).add_smul a b _
  d_add := fun x y => Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound fun E _ => (E.Hom _ _).d_add _ _
  d_smul := fun a x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).d_smul a _
  d_d := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).d_d _
  eps_add := fun x y => Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound fun E _ => (E.Hom _ _).eps_add _ _
  eps_smul := fun a x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).eps_smul a _
  eps_eps := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).eps_eps _
  eps_d := fun x => Quotient.inductionOn x fun _ =>
    Quotient.sound fun E _ => (E.Hom _ _).eps_d _

def total (F : DGDiagram R C) : DGCat R where
  Obj := Ob F
  Hom := modQ
  id := fun X => mk (.id X)
  comp := comp
  id_comp := fun f => Quotient.inductionOn f fun _ =>
    Quotient.sound fun E _ => E.id_comp _
  comp_id := fun f => Quotient.inductionOn f fun _ =>
    Quotient.sound fun E _ => E.comp_id _
  comp_assoc := fun h g f => Quotient.inductionOn₃ h g f fun _ _ _ =>
    Quotient.sound fun E _ => E.comp_assoc _ _ _
  comp_add_left := fun g h f => Quotient.inductionOn₃ g h f fun _ _ _ =>
    Quotient.sound fun E _ => E.comp_add_left _ _ _
  comp_add_right := fun g h f => Quotient.inductionOn₃ g h f fun _ _ _ =>
    Quotient.sound fun E _ => E.comp_add_right _ _ _
  comp_smul_left := fun a g f => Quotient.inductionOn₂ g f fun _ _ =>
    Quotient.sound fun E _ => E.comp_smul_left a _ _
  comp_smul_right := fun a g f => Quotient.inductionOn₂ g f fun _ _ =>
    Quotient.sound fun E _ => E.comp_smul_right a _ _
  d_id := fun _ => Quotient.sound fun E _ => E.d_id _
  eps_id := fun _ => Quotient.sound fun E _ => E.eps_id _
  d_comp := fun g f => Quotient.inductionOn₂ g f fun _ _ =>
    Quotient.sound fun E _ => E.d_comp _ _
  eps_comp := fun g f => Quotient.inductionOn₂ g f fun _ _ =>
    Quotient.sound fun E _ => E.eps_comp _ _

def inc (F : DGDiagram R C) (c : C.Obj) : DGFunctor (F.obj c) (total F) where
  obj := fun x => ⟨c,x⟩
  map := fun f => mk (.leg c f)
  map_id := fun x => Quotient.sound fun _ k => (k.leg c).map_id x
  map_comp := fun g f => Quotient.sound fun _ k => (k.leg c).map_comp g f
  map_add := fun g f => Quotient.sound fun _ k => (k.leg c).map_add g f
  map_smul := fun a f => Quotient.sound fun _ k => (k.leg c).map_smul a f
  map_d := fun f => Quotient.sound fun _ k => (k.leg c).map_d f
  map_eps := fun f => Quotient.sound fun _ k => (k.leg c).map_eps f

def extend (k : LaxCocone F E) : DGFunctor (total F) E where
  obj := pt k
  map := Quotient.lift (ev k) fun _ _ h => h E k
  map_id := fun _ => rfl
  map_comp := fun g f => Quotient.inductionOn₂ g f fun _ _ => rfl
  map_add := fun g f => Quotient.inductionOn₂ g f fun _ _ => rfl
  map_smul := fun _ f => Quotient.inductionOn f fun _ => rfl
  map_d := fun f => Quotient.inductionOn f fun _ => rfl
  map_eps := fun f => Quotient.inductionOn f fun _ => rfl

lemma separate {f g : ((total F).Hom X Y).Carrier}
    (h : ∀ (E : DGCat R) (k : LaxCocone F E), (extend k).map f = (extend k).map g) :
    f = g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  exact Quotient.sound h

def shift {I : Type} (p : I → D.Obj) {i j : I} (e : i = j)
    {A : D.Obj} (f : (D.Hom A (p i)).Carrier) : (D.Hom A (p j)).Carrier :=
  Eq.rec (motive := fun Z _ => (D.Hom A (p Z)).Carrier) f e

lemma mapShift (T : DGFunctor D E) {I : Type} (p : I → D.Obj) {i j : I} (e : i = j)
    {A : D.Obj} (f : (D.Hom A (p i)).Carrier) :
    T.map (shift p e f) = shift (fun x => T.obj (p x)) e (T.map f) := by
  cases e
  rfl

def univ (F : DGDiagram R C) : LaxCocone F (total F) where
  leg := inc F
  trans := fun u x => mk (Word.tr (F := F) u x)
  trans_closed_even := fun u x =>
    ⟨Quotient.sound fun _ k => (k.trans_closed_even u x).1,
     Quotient.sound fun _ k => (k.trans_closed_even u x).2⟩
  trans_nat := fun {_ _} u {_ _} f => Quotient.sound fun _ k => k.trans_nat u f
  trans_id := by
    intro c x
    apply separate
    intro E k
    exact (k.trans_id c x).trans (mapShift (extend k) (inc F c).obj
      (congrArg (fun G => DGFunctor.obj G x) (F.map_id c).symm) ((total F).id _)).symm
  trans_comp := by
    intro a b c v u x
    apply separate
    intro E k
    exact (k.trans_comp v u x).trans (mapShift (extend k) (inc F c).obj
      (congrArg (fun G => DGFunctor.obj G x) (F.map_comp v u).symm)
      ((total F).comp (mk (Word.tr (F := F) v ((F.map u).obj x))) (mk (Word.tr (F := F) u x)))).symm

lemma mapZ (T : DGFunctor D E) (x y : D.Obj) :
    T.map (D.Hom x y).zero = (E.Hom (T.obj x) (T.obj y)).zero :=
  mz T.map T.map_add

def post (k : LaxCocone F D) (T : DGFunctor D E) : LaxCocone F E where
  leg := fun c => dgFunctorComp T (k.leg c)
  trans := fun u x => T.map (k.trans u x)
  trans_closed_even := fun u x => by
    dsimp only [dgFunctorComp]
    constructor
    · rw [← T.map_d, (k.trans_closed_even u x).1, mapZ]
    · rw [← T.map_eps, (k.trans_closed_even u x).2]
  trans_nat := fun {_ _} u {_ _} f => by
    simp only [dgFunctorComp, ← T.map_comp, k.trans_nat]
  trans_id := fun c x => by
    rw [k.trans_id c x]
    refine (mapShift T (k.leg c).obj (congrArg (fun G => DGFunctor.obj G x) (F.map_id c).symm)
      (D.id _)).trans ?_
    rw [T.map_id]
    rfl
  trans_comp := by
    intro a b c v u x
    rw [k.trans_comp v u x]
    refine (mapShift T (k.leg c).obj (congrArg (fun G => DGFunctor.obj G x) (F.map_comp v u).symm)
      (D.comp (k.trans v _) (k.trans u x))).trans ?_
    erw [T.map_comp]
    <;> rfl

lemma evPost (T : DGFunctor (total F) E) (w : Word F X Y) :
    ev (post (univ F) T) w = T.map (mk w) := by
  induction w with
  | leg | tr => rfl
  | id X => exact (T.map_id X).symm
  | comp g f ih jh =>
    exact (congrArg₂ E.comp ih jh).trans (T.map_comp (mk g) (mk f)).symm
  | zero => exact (mapZ T _ _).symm
  | add g f ih jh =>
    exact (congrArg₂ (E.Hom _ _).add ih jh).trans (T.map_add (mk g) (mk f)).symm
  | neg f ih =>
    exact (congrArg (E.Hom _ _).neg ih).trans (mn T.map T.map_add (mk f)).symm
  | smul a f ih =>
    exact (congrArg ((E.Hom _ _).smul a) ih).trans (T.map_smul a (mk f)).symm
  | d f ih =>
    exact (congrArg (E.Hom _ _).d ih).trans (T.map_d (mk f)).symm
  | eps f ih =>
    exact (congrArg (E.Hom _ _).eps ih).trans (T.map_eps (mk f)).symm

lemma funEq {S T : DGFunctor D E} (h : S.obj = T.obj) (m : HEq (@S.map) (@T.map)) :
    S = T := by
  cases S
  cases T
  cases h
  cases m
  rfl

lemma recover (T : DGFunctor (total F) E) : extend (post (univ F) T) = T := by
  refine funEq rfl ?_
  apply heq_of_eq
  funext X Y f
  induction f using Quotient.inductionOn with
  | _ w => exact evPost T w

lemma recoverK (k : LaxCocone F E) : post (univ F) (extend k) = k := by
  rfl

def mulHom {X Y : D.Obj} {f : (D.Hom X Y).Carrier} (h : IsClosedEven D f)
    (Z : D.Obj) : DGModHom (D.Hom Z X) (D.Hom Z Y) where
  fn := D.comp f
  fn_add := D.comp_add_right f
  fn_smul := fun a g => D.comp_smul_right a f g
  fn_d := fun g => by rw [D.d_comp, h.1, h.2, zc, DGMod.zero_add]
  fn_eps := fun g => by rw [D.eps_comp, h.2]

lemma invert {X Y : D.Obj} {f : (D.Hom X Y).Carrier} (h : IsClosedEven D f)
    (p : ∀ Z, ∃ i : DGModIso (D.Hom Z X) (D.Hom Z Y), ∀ g, i.toHom.fn g = D.comp f g) :
    IsClosedEvenIso D f := by
  obtain ⟨i, hi⟩ := p Y
  obtain ⟨j, hj⟩ := p X
  let g := i.invHom.fn (D.id Y)
  have e : D.comp f g = D.id Y := (hi g).symm.trans (i.right_inv _)
  refine ⟨h, g, ⟨?_, ?_⟩, ?_, e⟩
  · unfold g
    rw [← i.invHom.fn_d, D.d_id]
    exact mz i.invHom.fn i.invHom.fn_add
  · unfold g
    rw [← i.invHom.fn_eps, D.eps_id]
  · have eq : j.toHom.fn (D.comp g f) = j.toHom.fn (D.id X) := by
      rw [hj, hj, ← D.comp_assoc, e, D.id_comp, D.comp_id]
    exact (j.left_inv _).symm.trans ((congrArg j.invHom.fn eq).trans (j.left_inv _))

lemma cart {c b : C.Obj} (u : C.Hom c b) (x : (F.obj c).Obj) (y : (F.obj b).Obj)
    (f : ((F.obj b).Hom ((F.map u).obj x) y).Carrier) :
    IsDGCartesian F u x y f ↔ IsClosedEvenIso (F.obj b) f := by
  constructor
  · exact fun h => invert h.1 h.2
  · rintro ⟨hf, g, hg, gf, fg⟩
    refine ⟨hf, fun z => ⟨⟨mulHom hf z, mulHom hg z, ?_, ?_⟩, fun _ => rfl⟩⟩
    · intro t
      dsimp only [mulHom]
      rw [← DGCat.comp_assoc, gf, DGCat.id_comp]
    · intro t
      dsimp only [mulHom]
      rw [← DGCat.comp_assoc, fg, DGCat.id_comp]

structure Arrow (s t : CartSection F) where
  atC : ∀ c, ((F.obj c).Hom (s.sec c) (t.sec c)).Carrier
  nat : ∀ {c b} (u : C.Hom c b),
    (F.obj b).comp (t.coh u) ((F.map u).map (atC c)) =
    (F.obj b).comp (atC b) (s.coh u)

variable {s t w : CartSection F}

lemma ae {f g : Arrow s t} (h : ∀ c, f.atC c = g.atC c) : f = g := by
  have e := funext h
  cases f
  cases g
  cases e
  rfl

def sectionMod (s t : CartSection F) : DGMod R where
  Carrier := Arrow s t
  zero := ⟨fun c => ((F.obj c).Hom _ _).zero, by
    intro c b u
    rw [mapZ, cz, zc]⟩
  add := fun f g => ⟨fun c => ((F.obj c).Hom _ _).add (f.atC c) (g.atC c), by
    intro c b u
    rw [DGFunctor.map_add, DGCat.comp_add_left, DGCat.comp_add_right, f.nat, g.nat]⟩
  neg := fun f => ⟨fun c => ((F.obj c).Hom _ _).neg (f.atC c), by
    intro c b u
    rw [mn (F.map u).map (F.map u).map_add,
        mn ((F.obj b).comp (t.coh u)) ((F.obj b).comp_add_right _),
        mn (fun a => (F.obj b).comp a (s.coh u))
          (fun a d => (F.obj b).comp_add_left a d (s.coh u)), f.nat]⟩
  smul := fun a f => ⟨fun c => ((F.obj c).Hom _ _).smul a (f.atC c), by
    intro c b u
    rw [DGFunctor.map_smul, DGCat.comp_smul_left, DGCat.comp_smul_right, f.nat]⟩
  d := fun f => ⟨fun c => ((F.obj c).Hom _ _).d (f.atC c), by
    intro c b u
    have e := congrArg ((F.obj b).Hom _ _).d (f.nat u)
    rw [DGCat.d_comp, DGCat.d_comp, (t.coh_iso u).1.1, (t.coh_iso u).1.2,
      (s.coh_iso u).1.1, zc, cz, DGMod.zero_add, az] at e
    rw [DGFunctor.map_d]
    exact e⟩
  eps := fun f => ⟨fun c => ((F.obj c).Hom _ _).eps (f.atC c), by
    intro c b u
    have e := congrArg ((F.obj b).Hom _ _).eps (f.nat u)
    rw [DGCat.eps_comp, DGCat.eps_comp, (t.coh_iso u).1.2, (s.coh_iso u).1.2] at e
    rw [DGFunctor.map_eps]
    exact e⟩
  add_assoc := fun _ _ _ => ae fun c => ((F.obj c).Hom _ _).add_assoc _ _ _
  zero_add := fun _ => ae fun c => ((F.obj c).Hom _ _).zero_add _
  add_neg := fun _ => ae fun c => ((F.obj c).Hom _ _).add_neg _
  add_comm := fun _ _ => ae fun c => ((F.obj c).Hom _ _).add_comm _ _
  one_smul := fun _ => ae fun c => ((F.obj c).Hom _ _).one_smul _
  mul_smul := fun _ _ _ => ae fun c => ((F.obj c).Hom _ _).mul_smul _ _ _
  smul_add := fun _ _ _ => ae fun c => ((F.obj c).Hom _ _).smul_add _ _ _
  add_smul := fun _ _ _ => ae fun c => ((F.obj c).Hom _ _).add_smul _ _ _
  d_add := fun _ _ => ae fun c => ((F.obj c).Hom _ _).d_add _ _
  d_smul := fun _ _ => ae fun c => ((F.obj c).Hom _ _).d_smul _ _
  d_d := fun _ => ae fun c => ((F.obj c).Hom _ _).d_d _
  eps_add := fun _ _ => ae fun c => ((F.obj c).Hom _ _).eps_add _ _
  eps_smul := fun _ _ => ae fun c => ((F.obj c).Hom _ _).eps_smul _ _
  eps_eps := fun _ => ae fun c => ((F.obj c).Hom _ _).eps_eps _
  eps_d := fun _ => ae fun c => ((F.obj c).Hom _ _).eps_d _

def sections (F : DGDiagram R C) : DGCat R where
  Obj := CartSection F
  Hom := sectionMod
  id := fun s => ⟨fun c => (F.obj c).id (s.sec c), by
    intro c b u
    rw [DGFunctor.map_id, DGCat.comp_id, DGCat.id_comp]⟩
  comp := fun g f => ⟨fun c => (F.obj c).comp (g.atC c) (f.atC c), by
    intro c b u
    rw [DGFunctor.map_comp, ← DGCat.comp_assoc, g.nat, DGCat.comp_assoc, f.nat,
      DGCat.comp_assoc]⟩
  id_comp := fun _ => ae fun c => (F.obj c).id_comp _
  comp_id := fun _ => ae fun c => (F.obj c).comp_id _
  comp_assoc := fun _ _ _ => ae fun c => (F.obj c).comp_assoc _ _ _
  comp_add_left := fun _ _ _ => ae fun c => (F.obj c).comp_add_left _ _ _
  comp_add_right := fun _ _ _ => ae fun c => (F.obj c).comp_add_right _ _ _
  comp_smul_left := fun _ _ _ => ae fun c => (F.obj c).comp_smul_left _ _ _
  comp_smul_right := fun _ _ _ => ae fun c => (F.obj c).comp_smul_right _ _ _
  d_id := fun _ => ae fun c => (F.obj c).d_id _
  eps_id := fun _ => ae fun c => (F.obj c).eps_id _
  d_comp := fun _ _ => ae fun c => (F.obj c).d_comp _ _
  eps_comp := fun _ _ => ae fun c => (F.obj c).eps_comp _ _

def proj (F : DGDiagram R C) (c : C.Obj) : DGFunctor (sections F) (F.obj c) where
  obj := fun s => s.sec c
  map := fun f => f.atC c
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl

def cone (T : DGFunctor D (sections F)) : PseudoCone D F where
  leg := fun c => dgFunctorComp (proj F c) T
  coh := fun u a => (T.obj a).coh u
  coh_iso := fun u a => (T.obj a).coh_iso u
  coh_nat := fun {_ _} u {_ _} f => (T.map f).nat u
  coh_id := fun c a => (T.obj a).coh_id c
  coh_comp := fun v u a => (T.obj a).coh_comp v u

def liftCone (k : PseudoCone D F) : DGFunctor D (sections F) where
  obj := fun a =>
    { sec := fun c => (k.leg c).obj a
      coh := fun u => k.coh u a
      coh_iso := fun u => k.coh_iso u a
      coh_id := fun c => k.coh_id c a
      coh_comp := fun v u => k.coh_comp v u a }
  map := fun f => ⟨fun c => (k.leg c).map f, fun u => k.coh_nat u f⟩
  map_id := fun a => ae fun c => (k.leg c).map_id a
  map_comp := fun g f => ae fun c => (k.leg c).map_comp g f
  map_add := fun g f => ae fun c => (k.leg c).map_add g f
  map_smul := fun a f => ae fun c => (k.leg c).map_smul a f
  map_d := fun f => ae fun c => (k.leg c).map_d f
  map_eps := fun f => ae fun c => (k.leg c).map_eps f

lemma ceZero (D : DGCat R) (x y : D.Obj) : IsClosedEven D (D.Hom x y).zero :=
  ⟨mz _ (D.Hom x y).d_add, mz _ (D.Hom x y).eps_add⟩

lemma ceMap (T : DGFunctor D E) {x y : D.Obj} {f : (D.Hom x y).Carrier}
    (h : IsClosedEven D f) : IsClosedEven E (T.map f) := by
  constructor
  · rw [← T.map_d, h.1, mapZ]
  · rw [← T.map_eps, h.2]

lemma degree (k : LaxCocone (constUnitDiagram R C) E)
    {x y : Ob (constUnitDiagram R C)} (w : Word (constUnitDiagram R C) x y) :
    IsClosedEven E (ev k w) := by
  induction w with
  | leg c f => exact ceMap (k.leg c) (f := f) ⟨rfl, rfl⟩
  | tr u x => exact k.trans_closed_even u x
  | id X => exact ⟨E.d_id _, E.eps_id _⟩
  | zero => exact ceZero E _ _
  | comp g f ih jh =>
    change IsClosedEven E (E.comp (ev k g) (ev k f))
    constructor
    · rw [E.d_comp, ih.1, jh.1, zc, cz, DGMod.zero_add]
    · rw [E.eps_comp, ih.2, jh.2]
  | add g f ih jh =>
    change IsClosedEven E ((E.Hom _ _).add (ev k g) (ev k f))
    constructor
    · rw [DGMod.d_add, ih.1, jh.1, DGMod.zero_add]
    · rw [DGMod.eps_add, ih.2, jh.2]
  | @neg x y f ih =>
    let M := E.Hom (pt k x) (pt k y)
    change IsClosedEven E (M.neg (ev k f))
    constructor
    · rw [mn M.d M.d_add, ih.1]
      exact (M.zero_add _).symm.trans (M.add_neg _)
    · rw [mn M.eps M.eps_add, ih.2]
  | smul a f ih =>
    change IsClosedEven E ((E.Hom _ _).smul a (ev k f))
    constructor
    · rw [DGMod.d_smul, ih.1]
      exact mz _ ((E.Hom _ _).smul_add a)
    · rw [DGMod.eps_smul, ih.2]
  | d f ih =>
    change IsClosedEven E ((E.Hom _ _).d (ev k f))
    rw [ih.1]
    exact ceZero E _ _
  | eps f ih =>
    change IsClosedEven E ((E.Hom _ _).eps (ev k f))
    rw [ih.2]
    exact ih

lemma allDegree (R : CRing) (C : LocFinCat) (x y : (total (constUnitDiagram R C)).Obj)
    (f : ((total (constUnitDiagram R C)).Hom x y).Carrier) :
    IsClosedEven (total (constUnitDiagram R C)) f := by
  induction f using Quotient.inductionOn with
  | _ w =>
    exact ⟨Quotient.sound fun _ k => (degree k w).1,
           Quotient.sound fun _ k => (degree k w).2⟩

def pull {I : Type} (D : DGCat R) (p : I → D.Obj) : DGCat R where
  Obj := I
  Hom := fun x y => D.Hom (p x) (p y)
  id := fun x => D.id (p x)
  comp := D.comp
  id_comp := D.id_comp
  comp_id := D.comp_id
  comp_assoc := D.comp_assoc
  comp_add_left := D.comp_add_left
  comp_add_right := D.comp_add_right
  comp_smul_left := D.comp_smul_left
  comp_smul_right := D.comp_smul_right
  d_id := fun x => D.d_id (p x)
  eps_id := fun x => D.eps_id (p x)
  d_comp := D.d_comp
  eps_comp := D.eps_comp

abbrev free (R : CRing) (C : LocFinCat) :=
  pull (total (constUnitDiagram R C)) (fun c : C.Obj => ⟨c, PUnit.unit⟩)

def freeIso (R : CRing) (C : LocFinCat) :
    DGCatIso (total (constUnitDiagram R C)) (free R C) where
  toFun :=
    { obj := fun x => x.1
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_d := fun _ => rfl
      map_eps := fun _ => rfl }
  invFun :=
    { obj := fun c => ⟨c, PUnit.unit⟩
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_d := fun _ => rfl
      map_eps := fun _ => rfl }
  left_inv := rfl
  right_inv := rfl

end Groth

open Groth

theorem OMA.solution : type_of% @OMA.S_mo_38993.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R C F
    exact ⟨total F, rfl, fun _ => ⟨post (univ F), extend, recover, recoverK⟩⟩
  · intro R C F c b u x y f
    exact cart u x y f
  · intro R C F
    exact ⟨sections F, rfl, fun _ => ⟨cone, liftCone, fun _ => rfl, fun _ => rfl⟩⟩
  · intro R C
    let F := constUnitDiagram R C
    refine ⟨free R C, total F, rfl, ?_, rfl,
      fun _ => ⟨post (univ F), extend, recover, recoverK⟩, ⟨freeIso R C⟩⟩
    exact fun x y f => allDegree R C ⟨x, PUnit.unit⟩ ⟨y, PUnit.unit⟩ f

import OMAStatements.S_mo_515429
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_515429.Sol
section
variable {V : VBase} {C : SmallCat}
structure Gr (V : VBase) (C : SmallCat) where
  O : C.Obj → Type
  H : ∀ {a b}, C.Hom a b → O a → O b → V.Obj
  i : ∀ a x, V.Hom V.unit (H (C.id a) x x)
  m : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) (x : O a) (y : O b) (z : O c),
    V.Hom (V.tensor (H g y z) (H f x y)) (H (C.comp g f) x z)

def Gr.p (D : Gr V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) {k : C.Hom a c}
    (e : C.comp g f = k) (x : D.O a) (y : D.O b) (z : D.O c) :
    V.Hom (V.tensor (D.H g y z) (D.H f x y)) (D.H k x z) :=
  Eq.ndrec (motive := fun h => V.Hom _ (D.H h x z)) (D.m g f x y z) e

structure Laws (D : Gr V C) : Prop where
  l : ∀ {a b} (f : C.Hom a b) (x : D.O a) (y : D.O b),
    V.comp (D.p _ _ (C.id_comp f) x y y) (V.tensorHom (D.i b y) (V.id _)) = V.lunit _
  r : ∀ {a b} (f : C.Hom a b) (x : D.O a) (y : D.O b),
    V.comp (D.p _ _ (C.comp_id f) x x y) (V.tensorHom (V.id _) (D.i a x)) = V.runit _
  s : ∀ {a b c d} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b)
    {u : C.Hom a c} {v : C.Hom b d} {t : C.Hom a d}
    (e : C.comp g f = u) (j : C.comp h g = v) (q : C.comp h u = t) (r : C.comp v f = t)
    (w : D.O a) (x : D.O b) (y : D.O c) (z : D.O d),
    V.comp (V.comp (D.p h u q w y z) (V.tensorHom (V.id _) (D.p g f e w x y))) (V.assoc _ _ _) =
    V.comp (D.p v f r w x z) (V.tensorHom (D.p h g j x y z) (V.id _))

abbrev raw (F : GradedVFibration V C) : Gr V C := ⟨F.FiberOb, F.hom, F.id, F.comp⟩

lemma move {α : Type} {X : α → V.Obj} {i j : α} (e : i = j) {A B : V.Obj}
    (f : V.Hom B (X i)) (g : V.Hom A B) :
    V.comp (Eq.ndrec (motive := fun k => V.Hom B (X k)) f e) g =
      Eq.ndrec (motive := fun k => V.Hom A (X k)) (V.comp f g) e := by cases e; rfl

lemma back {α : Type} {X : α → Type} {i j : α} (e : i = j) (f : X j) :
    Eq.ndrec (motive := X) (Eq.ndrec (motive := X) f e.symm) e = f := by cases e; rfl

lemma rawLaw (F : GradedVFibration V C) : Laws (raw F) where
  l f x y := by
    unfold Gr.p raw; dsimp
    rw [move (X := fun k => F.hom k x y), F.id_comp]
    exact back (X := fun k => V.Hom (V.tensor V.unit (F.hom f x y)) (F.hom k x y)) _ _
  r f x y := by
    unfold Gr.p raw; dsimp
    rw [move (X := fun k => F.hom k x y), F.comp_id]
    exact back (X := fun k => V.Hom (V.tensor (F.hom f x y) V.unit) (F.hom k x y)) _ _
  s h g f _ _ _ e j q r w x y z := by
    cases e; cases j; cases q
    unfold Gr.p raw; dsimp
    rw [move (X := fun k => F.hom k w z)]
    exact F.comp_assoc h g f w x y z

def fiber (D : Gr V C) (h : Laws D) (a : C.Obj) : VCat V where
  Ob := D.O a
  hom := D.H (C.id a)
  id := D.i a
  comp := D.p _ _ (C.id_comp (C.id a))
  id_comp := h.l _
  comp_id := h.r _
  comp_assoc := h.s _ _ _ (C.id_comp (C.id a)) (C.id_comp (C.id a))
    (C.id_comp _) (C.id_comp _)

lemma cancel {X Y Z : V.Obj} (i : VIso V X Y) {f g : V.Hom Z X}
    (h : V.comp i.hom f = V.comp i.hom g) : f = g := by
  simpa only [← V.comp_assoc, i.inv_hom, V.id_comp] using congrArg (V.comp i.inv) h

lemma pull (D B : Gr V C) (h : Laws B) (o : ∀ a, D.O a → B.O a)
    (u : ∀ {a b} (f : C.Hom a b) x y, VIso V (D.H f x y) (B.H f (o a x) (o b y)))
    (hi : ∀ a x, V.comp (u (C.id a) x x).hom (D.i a x) = B.i a (o a x))
    (hm : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) x y z,
      V.comp (B.m g f (o a x) (o b y) (o c z)) (V.tensorHom (u g y z).hom (u f x y).hom) =
      V.comp (u (C.comp g f) x z).hom (D.m g f x y z)) : Laws D := by
  have hp : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) {k} (e : C.comp g f = k) x y z,
      V.comp (u k x z).hom (D.p g f e x y z) =
      V.comp (B.p g f e (o a x) (o b y) (o c z)) (V.tensorHom (u g y z).hom (u f x y).hom) := by
    intro a b c g f k e x y z; cases e; exact (hm g f x y z).symm
  constructor
  · intro a b f x y
    apply cancel (u f x y)
    rw [← V.comp_assoc, hp, V.comp_assoc, ← V.tensor_comp, hi, V.comp_id, V.lunit_nat,
      ← h.l f (o a x) (o b y), V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp]
  · intro a b f x y
    apply cancel (u f x y)
    rw [← V.comp_assoc, hp, V.comp_assoc, ← V.tensor_comp, hi, V.comp_id, V.runit_nat,
      ← h.r f (o a x) (o b y), V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp]
  · intro a b c d k g f i j t e l q r w x y z
    apply cancel (u t w z)
    have H := congrArg (fun m => V.comp m (V.tensorHom
      (V.tensorHom (u k y z).hom (u g x y).hom) (u f w x).hom))
      (h.s k g f e l q r (o a w) (o b x) (o c y) (o d z))
    rw [V.comp_assoc, ← V.assoc_nat, ← V.comp_assoc, V.comp_assoc (B.p k i q _ _ _),
      ← V.tensor_comp, V.id_comp, V.comp_assoc (B.p j f r _ _ _), ← V.tensor_comp, V.id_comp] at H
    rw [← V.comp_assoc, ← V.comp_assoc, hp, V.comp_assoc (B.p k i q _ _ _), ← V.tensor_comp,
      V.comp_id, hp, ← V.comp_assoc (u t w z).hom, hp, V.comp_assoc (B.p j f r _ _ _),
      ← V.tensor_comp, V.comp_id, hp]
    exact H

section Act
variable (A : VCat V) {X Y : V.Obj}
def act {y z : A.Ob} (u : V.Hom X (A.hom y z)) (x : A.Ob) :=
  V.comp (A.comp x y z) (V.tensorHom u (V.id (A.hom x y)))

lemma ev {y z : A.Ob} (u : V.Hom X (A.hom y z)) :
    V.comp (act A u y) (V.comp (V.tensorHom (V.id X) (A.id y)) (V.runitInv X)) = u := by
  unfold act
  rw [← V.comp_assoc, V.comp_assoc (A.comp y y z), ← V.tensor_comp, V.comp_id, V.id_comp]
  have h := congrArg (fun m => V.comp m (V.tensorHom u (V.id V.unit))) (A.comp_id y z)
  rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, V.comp_id] at h
  rw [h, ← V.runit_nat, V.comp_assoc, V.runit_inv_hom, V.comp_id]

lemma actInj {y z : A.Ob} {u v : V.Hom X (A.hom y z)} (e : act A u y = act A v y) : u = v := by
  rw [← ev A u, ← ev A v, e]

lemma ins {y z : A.Ob} (u : V.Hom X (A.hom y z)) (v : V.Hom Y X) (w : A.Ob) :
    V.comp (act A u w) (V.tensorHom v (V.id _)) = act A (V.comp u v) w := by
  unfold act; rw [V.comp_assoc, ← V.tensor_comp, V.id_comp]

lemma chain {x y z : A.Ob} (u : V.Hom X (A.hom y z)) (v : V.Hom Y (A.hom x y)) (w : A.Ob) :
    V.comp (V.comp (act A u w) (V.tensorHom (V.id _) (act A v w))) (V.assoc _ _ _) =
    act A (V.comp (A.comp x y z) (V.tensorHom u v)) w := by
  have h := congrArg (fun m => V.comp m (V.tensorHom (V.tensorHom u v) (V.id (A.hom w x))))
    (A.comp_assoc w x y z)
  rw [V.comp_assoc, ← V.assoc_nat, ← V.comp_assoc, V.comp_assoc (A.comp w y z), ← V.tensor_comp,
    V.id_comp, V.comp_assoc (A.comp w x z), ← V.tensor_comp, V.id_comp] at h
  unfold act
  rw [V.comp_assoc (A.comp w y z), ← V.tensor_comp, V.comp_id, V.id_comp]
  exact h

def sh {x y z : A.Ob} (e : y = z) (u : V.Hom X (A.hom x y)) : V.Hom X (A.hom x z) :=
  Eq.ndrec (motive := fun t => V.Hom X (A.hom x t)) u e

lemma ash {x y z : A.Ob} (e : y = z) (u : V.Hom X (A.hom x y)) (w : A.Ob) :
    act A (sh A e u) w = sh A e (act A u w) := by cases e; rfl
end Act

structure Data (V : VBase) (C : SmallCat) where
  B : C.Obj → VCat V
  o : ∀ {a b}, C.Hom a b → (B b).Ob → (B a).Ob
  i : ∀ a x, o (C.id a) x = x
  j : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) z, o (C.comp g f) z = o f (o g z)
  m : ∀ {a b} (f : C.Hom a b) x y, V.Hom ((B b).hom x y) ((B a).hom (o f x) (o f y))

namespace Data
variable (D : Data V C)
def U {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) {k} (e : C.comp g f = k)
    (y : (D.B b).Ob) (z : (D.B c).Ob) :=
  sh (D.B a) ((D.j g f z).symm.trans (congrArg (fun h => D.o h z) e)) (D.m f y (D.o g z))

abbrev gr : Gr V C where
  O a := (D.B a).Ob
  H f x y := (D.B _).hom x (D.o f y)
  i a x := sh (D.B a) (D.i a x).symm ((D.B a).id x)
  m g f x y z := act _ (D.U g f rfl y z) x

lemma prod {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) {k} (e : C.comp g f = k) (x y z) :
    D.gr.p g f e x y z = act (D.B a) (D.U g f e y z) x := by cases e; rfl
end Data

def tr (A : VCat V) {X : V.Obj} {x y x' y' : A.Ob}
    (e : x = x') (j : y = y') (u : V.Hom X (A.hom x y)) :
    V.Hom X (A.hom x' y') := by cases e; cases j; exact u

abbrev Maps (A B : VCat V) (o : B.Ob → A.Ob) :=
  ∀ x y, V.Hom (B.hom x y) (A.hom (o x) (o y))

lemma left (A B : VCat V) (o : B.Ob → A.Ob) (m : Maps A B o) (x : A.Ob) (y z : B.Ob)
    (e : y = z) (j : o z = o y) :
    V.comp (act A (sh A j (m y z)) x)
      (V.tensorHom (sh B e (B.id y)) (V.id _)) = V.lunit _ ↔
    act A (V.comp (m y y) (B.id y)) x = act A (A.id (o y)) x := by
  cases e
  change V.comp (act A (m y y) x) _ = _ ↔ _
  rw [ins]
  change act A (V.comp _ (B.id y)) x = _ ↔ _
  rw [show act A (A.id (o y)) x = _ from A.id_comp x (o y)]

lemma right (A : VCat V) (x y u v : A.Ob) (e : x = u) (j : v = y)
    (m : V.Hom (A.hom x y) (A.hom u v)) :
    V.comp (act A (sh A j m) x) (V.tensorHom (V.id _) (sh A e (A.id x))) = V.runit _ ↔
    tr A e.symm j m = V.id _ := by
  cases e; cases j
  change V.comp (act A m x) (V.tensorHom (V.id _) (A.id x)) = _ ↔ m = _
  constructor
  · intro h; rw [← ev A m, ← V.comp_assoc, h, V.runit_inv_hom]
  · rintro rfl; unfold act; rw [V.tensor_id, V.comp_id, A.comp_id]

lemma mixAux (A B : VCat V) {X : V.Obj} (o : B.Ob → A.Ob) (m : Maps A B o) (x y z : B.Ob)
    {Y' Z' W : A.Ob} (e : Y' = o y) (j : Z' = o z) (q : Z' = W) (r : o z = W)
    (u : V.Hom X (A.hom Y' Z')) (v : V.Hom X (B.hom y z)) (t : B.Ob) (p : z = t)
    (s : o t = W) :
    V.comp (A.comp (o x) Y' W) (V.tensorHom (sh A q u) (sh A e.symm (m x y))) =
      V.comp (sh A s (m x t)) (act B (sh B p v) x) ↔
    V.comp (A.comp (o x) (o y) (o z)) (V.tensorHom (tr A e j u) (m x y)) =
      V.comp (m x z) (act B v x) := by
  subst Y' Z' W t; rfl

namespace Data
variable (D : Data V C)
def Mix {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) {u} (e : C.comp g f = u)
    (x : (D.B b).Ob) (y z : (D.B c).Ob) :=
  let p := fun w => (congrArg (fun h => D.o h w) e.symm).trans (D.j g f w)
  V.comp ((D.B a).comp (D.o f x) (D.o f (D.o g y)) (D.o f (D.o g z)))
    (V.tensorHom (tr (D.B a) (p y) (p z) (D.m u y z)) (D.m f x (D.o g y))) =
    V.comp (D.m f x (D.o g z)) (act (D.B b) (D.m g y z) x)

lemma mixIff {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b)
    {u v t} (e : C.comp g f = u) (j : C.comp h g = v) (q : C.comp h u = t)
    (r : C.comp v f = t) (x y z) :
    V.comp ((D.B a).comp (D.o f x) (D.o u y) (D.o t z))
      (V.tensorHom (D.U h u q y z) (D.U g f e x y)) =
    V.comp (D.U v f r x z) (act (D.B b) (D.U h g j y z) x) ↔ D.Mix g f e x y (D.o h z) :=
  mixAux (D.B a) (D.B b) (D.o f) (D.m f) x (D.o g y) (D.o g (D.o h z))
    ((congrArg (fun k => D.o k y) e.symm).trans (D.j g f y))
    ((congrArg (fun k => D.o k (D.o h z)) e.symm).trans (D.j g f _))
    ((D.j h u z).symm.trans (congrArg (fun k => D.o k z) q))
    (by rw [← D.j h g, j, ← D.j v f, r])
    (D.m u y (D.o h z)) (D.m g y (D.o h z)) (D.o v z)
    ((D.j h g z).symm.trans (congrArg (fun k => D.o k z) j))
    ((D.j v f z).symm.trans (congrArg (fun k => D.o k z) r))

def Ids := ∀ a (x y : (D.B a).Ob),
  tr (D.B a) (D.i a x) (D.i a y) (D.m (C.id a) x y) = V.id _
def Pres := ∀ {a b} (f : C.Hom a b) y, V.comp (D.m f y y) ((D.B b).id y) = (D.B a).id _
def Mixes := ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) x y z, D.Mix g f rfl x y z

lemma laws : Laws D.gr ↔ D.Pres ∧ D.Ids ∧ D.Mixes := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro a b f y
      apply actInj (D.B a)
      apply (left (D.B a) (D.B b) (D.o f) (D.m f) (D.o f y) y _ (D.i b y).symm
        (congrArg (D.o f) (D.i b y))).mp
      have l := H.l f (D.o f y) y
      rw [prod] at l; exact l
    · intro a x z
      have h := H.r (C.id a) x z
      rw [prod] at h
      have k := (right (D.B a) x _ _ _ (D.i a x).symm (D.i a (D.o (C.id a) z))
        (D.m (C.id a) x (D.o (C.id a) z))).mp h
      exact Eq.mp (congrArg (fun t => tr (D.B a) (D.i a x) (D.i a t)
        (D.m (C.id a) x t) = V.id _) (D.i a z)) k
    · intro a b c g f x y z
      have k := H.s (C.id c) g f rfl (C.id_comp g) (C.id_comp _) rfl (D.o f x) x y z
      rw [prod, prod, prod, prod, chain, ins] at k
      have w := (D.mixIff (C.id c) g f rfl (C.id_comp g) (C.id_comp _) rfl x y z).mp
        (actInj _ k)
      rw [D.i c z] at w
      exact w
  · rintro ⟨P,I,M⟩
    constructor
    · intro a b f x y
      rw [prod]
      apply (left (D.B a) (D.B b) (D.o f) (D.m f) x y _ (D.i b y).symm
        (congrArg (D.o f) (D.i b y))).mpr
      rw [P f y]
    · intro a b f x y
      rw [prod]
      exact (right (D.B a) x _ _ _ (D.i a x).symm (D.i a (D.o f y))
        (D.m (C.id a) x (D.o f y))).mpr (I _ _ _)
    · intro a b c d h g f u v t e j q r w x y z
      rw [prod, prod, prod, prod, chain, ins, (D.mixIff h g f e j q r x y z).mpr (by
        cases e; exact M _ _ _ _ _)]

lemma mixed (A B : VCat V) (F : VFunctor B A) {X : V.Obj} {y z : B.Ob}
    (v : V.Hom X (B.hom y z)) (x : B.Ob) :
    V.comp (F.map x z) (act B v x) =
    V.comp (A.comp (F.obj x) (F.obj y) (F.obj z))
      (V.tensorHom (V.comp (F.map y z) v) (F.map x y)) := by
  unfold act
  rw [← V.comp_assoc, F.map_comp, V.comp_assoc, ← V.tensor_comp, V.comp_id]

lemma mapAux (A B : VCat V) (o : B.Ob → A.Ob) (m : Maps A B o)
    (x y z u v : B.Ob) (e : u = y) (j : v = z)
    (n : V.Hom (B.hom y z) (B.hom u v)) (hn : tr B e j n = V.id _)
    (h : V.comp (A.comp (o x) (o u) (o v))
      (V.tensorHom (tr A (congrArg o e.symm) (congrArg o j.symm) (m y z)) (m x u)) =
        V.comp (m x v) (act B n x)) :
    V.comp (m x z) (B.comp x y z) =
      V.comp (A.comp (o x) (o y) (o z)) (V.tensorHom (m y z) (m x y)) := by
  subst u v
  change n = _ at hn
  subst n
  unfold act at h
  rw [V.tensor_id, V.comp_id] at h
  exact h.symm

def functor (H : Laws D.gr) {a b : C.Obj} (f : C.Hom a b) : VFunctor (D.B b) (D.B a) where
  obj := D.o f
  map := D.m f
  map_id := (D.laws.mp H).1 f
  map_comp x y z := by
    have M : D.Mix (C.id b) f (C.id_comp f) x y z := by
      exact (show ∀ u (e : C.comp (C.id b) f = u), D.Mix (C.id b) f e x y z from by
        intro u e; cases e; exact (D.laws.mp H).2.2 _ _ _ _ _) _ _
    exact mapAux (D.B a) (D.B b) (D.o f) (D.m f) x y z _ _ (D.i b y) (D.i b z)
      _ ((D.laws.mp H).2.1 b y z) M

lemma trEq (A B : VCat V) {F G : VFunctor B A} (h : F = G) (x y : B.Ob) :
    tr A (congrArg (fun k => k.obj x) h) (congrArg (fun k => k.obj y) h) (F.map x y) =
      G.map x y := by cases h; rfl

lemma fe (A B : VCat V) {F G : VFunctor B A} (e : ∀ x, F.obj x = G.obj x)
    (h : ∀ x y, tr A (e x) (e y) (F.map x y) = G.map x y) : F = G := by
  cases F; cases G
  have p := funext e
  dsimp at p
  cases p
  congr
  exact funext fun x => funext fun y => h x y

lemma mapCancel (A : VCat V) {X Y : V.Obj} {y z : A.Ob}
    (m : V.Hom Y (A.hom y y)) (i : V.Hom V.unit Y) (p : V.comp m i = A.id y)
    {u v : V.Hom X (A.hom y z)}
    (h : V.comp (A.comp y y z) (V.tensorHom u m) = V.comp (A.comp y y z) (V.tensorHom v m)) :
    u = v := by
  have t := congrArg (fun k => V.comp k (V.tensorHom (V.id X) i)) h
  rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, p, V.comp_assoc, ← V.tensor_comp,
    V.comp_id, p] at t
  rw [← ev A u, ← ev A v]
  unfold act
  simp only [← V.comp_assoc]
  rw [V.comp_assoc (A.comp _ _ _), ← V.tensor_comp, V.comp_id, V.id_comp, t,
    V.comp_assoc (A.comp _ _ _) (V.tensorHom v (V.id _)), ← V.tensor_comp, V.comp_id, V.id_comp]

def idx (H : Laws D.gr) : IndexedVCat V C where
  fiber := D.B
  reindex := D.functor H
  reindex_id a := fe _ _ (D.i a) ((D.laws.mp H).2.1 a)
  reindex_comp {a b c} g f := by
    apply fe _ _ (D.j g f)
    intro y z
    let x := D.o g y
    have k := (D.laws.mp H).2.2 g f x y z
    unfold Mix at k
    dsimp only at k
    have l := mixed _ _ (D.functor H f) (D.m g y z) x
    have w := k.trans l
    have p := (D.laws.mp H).1 f x
    dsimp only [functor] at w
    exact mapCancel (D.B a) _ _ p w

def cv (A : VCat V) (x y : A.Ob) (p : A.Ob → A.Ob) (e : ∀ t, p t = t) :
    VIso V (A.hom x (p y)) (A.hom x y) := by
  have E : p = id := funext e
  subst p
  exact ⟨V.id _, V.id _, V.id_comp _, V.id_comp _⟩

lemma cvSelf (A : VCat V) (x y : A.Ob) (p : A.Ob → A.Ob) (e : ∀ t, p t = t) :
    (cv A x (p y) p e).hom =
      Eq.ndrec (motive := fun z => V.Hom (A.hom x (p z)) (A.hom x (p y)))
        (V.id _) (e y).symm := by
  have E : p = id := funext e
  subst p; rfl

abbrev ci {a b : C.Obj} (f : C.Hom a b) (x y) :=
  cv (D.B a) x (D.o f y) (D.o (C.id a)) (D.i a)

lemma peAux (A : VCat V) (x y z : A.Ob) (p : A.Ob → A.Ob) (e : ∀ t, p t = t)
    (m : Maps A A p) (h : ∀ s t, tr A (e s) (e t) (m s t) = V.id _) :
    HEq (act A (sh A (e (p z)) (m y (p z))) x) (A.comp x y z) := by
  have E : p = id := funext e
  subst p
  have k : m y z = V.id _ := h y z
  change HEq (act A (m y z) x) _
  rw [k]; unfold act; rw [V.tensor_id, V.comp_id]; rfl

lemma pe (H : Laws D.gr) (a : C.Obj) (x y z : (D.B a).Ob) :
    HEq (D.gr.p _ _ (C.id_comp (C.id a)) x y z) ((D.B a).comp x y z) := by
  rw [prod]
  exact peAux (D.B a) x y z _ (D.i a) _ ((D.laws.mp H).2.1 a)

def get {a b : C.Obj} (f : C.Hom a b) (x y : (D.B b).Ob) :=
  V.comp (D.ci f (D.o f x) y).inv
    (V.comp (D.gr.p _ _ (C.id_comp f) (D.o f x) x y)
      (V.comp (V.tensorHom (V.id _) (V.comp (D.ci f (D.o f x) x).hom (D.gr.i _ (D.o f x))))
        (V.runitInv _)))

lemma getAux (A B : VCat V) (o : B.Ob → A.Ob) (m : Maps A B o) (x y : B.Ob)
    (p : A.Ob → A.Ob) (e : ∀ t, p t = t) (q : B.Ob → B.Ob) (j : ∀ t, q t = t) :
    HEq (V.comp (cv A (o x) (o y) p e).inv
      (V.comp (act A (sh A (congrArg o (j y)) (m x (q y))) (o x))
        (V.comp (V.tensorHom (V.id _) (V.comp (cv A (o x) (o x) p e).hom
          (sh A (e (o x)).symm (A.id (o x))))) (V.runitInv _)))) (m x y) := by
  have E : p = id := funext e
  have J : q = id := funext j
  subst p q
  change HEq (V.comp (V.id _) (V.comp (act A (m x y) (o x))
    (V.comp (V.tensorHom (V.id _) (V.comp (V.id _) (A.id (o x)))) (V.runitInv _)))) _
  rw [V.id_comp, V.id_comp, ev]

lemma getEq {a b : C.Obj} (f : C.Hom a b) (x y : (D.B b).Ob) :
    HEq (D.get f x y) (D.m f x y) := by
  unfold get; rw [prod]
  exact getAux (D.B a) (D.B b) (D.o f) (D.m f) x y _ (D.i a) _ (D.i b)

lemma compat (A B : VCat V) (o : B.Ob → A.Ob) (m : Maps A B o) (x : A.Ob) (y z : B.Ob)
    (w : A.Ob) (s : o z = w) (p : A.Ob → A.Ob) (e : ∀ t, p t = t) (q : B.Ob → B.Ob) (j : ∀ t, q t = t)
    (a : V.Hom (V.tensor (A.hom (o y) (p (o z))) (A.hom x (p (o y)))) (A.hom x (p (o z))))
    (b : V.Hom (B.hom y (q z)) (A.hom (o y) (p (o z))))
    (ha : HEq a (A.comp x (o y) (o z))) (hb : HEq b (m y z)) :
    V.comp (act A (sh A s (m y z)) x)
      (V.tensorHom (cv B y z q j).hom (cv A x (o y) p e).hom) =
    V.comp (cv A x w p e).hom
      (Eq.ndrec (motive := fun t => V.Hom (V.tensor (B.hom y (q z)) (A.hom x (p (o y)))) (A.hom x (p t)))
        (V.comp a (V.tensorHom b (V.id _))) s) := by
  have E : p = id := funext e
  have J : q = id := funext j
  subst p q w
  cases ha; cases hb
  change V.comp (act A (m y z) x) (V.tensorHom (V.id _) (V.id _)) =
    V.comp (V.id _) (act A (m y z) x)
  rw [V.tensor_id, V.comp_id, V.id_comp]

lemma unmove {α : Type} {X : α → Type} {i j : α} (e : i = j) (u : X i) (v : X j)
    (h : Eq.ndrec (motive := X) u e = v) : u = Eq.ndrec (motive := X) v e.symm := by
  cases e; exact h

def build (H : Laws D.gr) : GradedVFibration V C where
  FiberOb := D.gr.O
  hom := D.gr.H
  id := D.gr.i
  comp := D.gr.m
  id_comp {a b} f x y := by
    have e := H.l f x y
    unfold Gr.p at e
    rw [move (X := fun k => D.gr.H k x y)] at e
    exact unmove (X := fun k => V.Hom (V.tensor V.unit (D.gr.H f x y)) (D.gr.H k x y)) _ _ _ e
  comp_id {a b} f x y := by
    have e := H.r f x y
    unfold Gr.p at e
    rw [move (X := fun k => D.gr.H k x y)] at e
    exact unmove (X := fun k => V.Hom (V.tensor (D.gr.H f x y) V.unit) (D.gr.H k x y)) _ _ _ e
  comp_assoc h g f w x y z := by
    have e := H.s h g f rfl rfl rfl (C.comp_assoc h g f) w x y z
    unfold Gr.p at e
    rw [move (X := fun k => D.gr.H k w z) (C.comp_assoc h g f)] at e
    exact e
  pb := D.o
  pb_id := D.i
  pb_comp := D.j
  cartIso := D.ci
  cartIso_id a x y := cvSelf (D.B a) x y _ (D.i a)
  cartIso_comp {a b c} g f x y z := compat (D.B a) (D.B b) (D.o f) (D.m f) x y (D.o g z) _
    (D.j g f z).symm _ (D.i a) _ (D.i b) _ _ (D.pe H _ _ _ _) (D.getEq f y _)
end Data

abbrev restore (F : GradedVFibration V C) : Data V C where
  B := fiber (raw F) (rawLaw F)
  o := F.pb
  i := F.pb_id
  j := F.pb_comp
  m {_ _} f x y := V.comp (F.cartIso f (F.pb f x) y).inv
    (V.comp ((raw F).p _ _ (C.id_comp f) (F.pb f x) x y)
      (V.comp (V.tensorHom (V.id _) (V.comp (F.cartIso f (F.pb f x) x).hom (F.id _ (F.pb f x))))
        (V.runitInv _)))

lemma ciBack (A : VCat V) (x y : A.Ob) (e : y = x) :
    V.comp (Eq.ndrec (motive := fun z => V.Hom (A.hom x z) (A.hom x x))
      (V.id _) e.symm) (sh A e.symm (A.id x)) = A.id x := by cases e; exact V.id_comp _

lemma rid (F : GradedVFibration V C) (a : C.Obj) (x : F.FiberOb a) :
    V.comp (F.cartIso (C.id a) x x).hom ((restore F).gr.i a x) = F.id a x := by
  rw [F.cartIso_id]
  exact ciBack ((restore F).B a) x _ (F.pb_id a x)

lemma rcomp (F : GradedVFibration V C) {a b c : C.Obj}
    (g : C.Hom b c) (f : C.Hom a b) (x y z) :
    V.comp (F.comp g f x y z) (V.tensorHom (F.cartIso g y z).hom (F.cartIso f x y).hom) =
    V.comp (F.cartIso (C.comp g f) x z).hom ((restore F).gr.m g f x y z) := by
  rw [F.cartIso_comp]
  change _ = V.comp _ (act ((restore F).B a) ((restore F).U g f rfl y z) x)
  unfold Data.U
  exact congrArg (V.comp (F.cartIso (C.comp g f) x z).hom)
    (ash ((restore F).B a) (F.pb_comp g f z).symm ((restore F).m f y (F.pb g z)) x).symm

lemma rl (F : GradedVFibration V C) : Laws (restore F).gr :=
  pull _ (raw F) (rawLaw F) (fun _ x => x) F.cartIso (rid F) (rcomp F)

universe u
lemma hf {α : Type*} {β γ : α → Type u} {f : ∀ i, β i} {g : ∀ i, γ i}
    (h : ∀ i, HEq (f i) (g i)) : HEq f g := by
  have e : β = γ := funext fun i => type_eq_of_heq (h i)
  cases e
  exact heq_of_eq (funext fun i => eq_of_heq (h i))

lemma catEq {A B : VCat V} (o : A.Ob = B.Ob) (h : HEq A.hom B.hom)
    (i : HEq A.id B.id) (m : HEq A.comp B.comp) : A = B := by
  cases A; cases B; cases o; cases h; cases i; cases m; rfl

lemma dataEq {D K : Data V C} (h : D.B = K.B) (o : HEq (@D.o) (@K.o))
    (m : HEq (@D.m) (@K.m)) : D = K := by
  cases D; cases K; cases h; cases o; cases m; rfl

lemma round (D : Data V C) (H : Laws D.gr) : restore (D.build H) = D := by
  apply dataEq
  · funext a
    apply catEq
    · rfl
    · apply hf; intro x; apply hf; intro y
      exact heq_of_eq (congrArg ((D.B a).hom x) (D.i a y))
    · apply hf; intro x
      exact (show ∀ y (e : x = y), HEq (sh (D.B a) e ((D.B a).id x)) ((D.B a).id x) by
        intro y e; cases e; rfl) _ (D.i a x).symm
    · apply hf; intro x; apply hf; intro y; apply hf; intro z
      exact D.pe H a x y z
  · rfl
  · apply hf; intro a; apply hf; intro b; apply hf; intro f
    apply hf; intro x; apply hf; intro y
    exact D.getEq f x y

abbrev fromI (F : IndexedVCat V C) : Data V C where
  B := F.fiber
  o f := (F.reindex f).obj
  i a x := congrArg (fun f => f.obj x) (F.reindex_id a)
  j g f z := congrArg (fun k => k.obj z) (F.reindex_comp g f)
  m f := (F.reindex f).map

lemma good (F : IndexedVCat V C) : Laws (fromI F).gr := by
  apply ((fromI F).laws).mpr
  refine ⟨fun f => (F.reindex f).map_id, fun a => Data.trEq _ _ (F.reindex_id a), ?_⟩
  intro a b c g f x y z
  unfold Data.Mix
  dsimp only [fromI]
  have h := Data.trEq _ _ (F.reindex_comp g f) y z
  erw [h]
  exact (Data.mixed _ _ (F.reindex f) ((F.reindex g).map y z) x).symm

def gro (F : IndexedVCat V C) := (fromI F).build (good F)
def ung (E : GradedVFibration V C) := (restore E).idx (rl E)

lemma retract (F : IndexedVCat V C) : ung (gro F) = F := by
  unfold ung gro
  have l (D : Data V C) (k : Laws D.gr) (e : D = fromI F) : D.idx k = F := by
    subst D; rfl
  exact l _ _ (round _ _)

lemma sectionIso (E : GradedVFibration V C) : Nonempty (GradedVFibIso (gro (ung E)) E) :=
  ⟨⟨rfl, E.cartIso, rid E, rcomp E⟩⟩
end

section
variable (V : VBaseWithCoprod) {C : SmallCat} (D : Gr V.toVBase C)
abbrev P := Σ c, D.O c
abbrev H (p q : P V D) (f : C.Hom p.1 q.1) := D.H f p.2 q.2
abbrev S (p q : P V D) := V.coprod _ (H V D p q)
abbrev J (p q : P V D) (f : C.Hom p.1 q.1) := V.inj (X := H V D p q) f
abbrev M (p q r : P V D) : V.Hom (V.tensor (S V D q r) (S V D p q)) (S V D p r) :=
  V.tensorDesc (fun g f => V.comp (J V D p r (C.comp g f)) (D.m g f p.2 q.2 r.2))

lemma MJ (p q r : P V D) (g : C.Hom q.1 r.1) (f : C.Hom p.1 q.1)
    {k} (e : C.comp g f = k) {A B : V.Obj}
    (a : V.Hom A (H V D q r g)) (b : V.Hom B (H V D p q f)) :
    V.comp (M V D p q r) (V.tensorHom (V.comp (J V D q r g) a) (V.comp (J V D p q f) b)) =
    V.comp (J V D p r k) (V.comp (D.p g f e p.2 q.2 r.2) (V.tensorHom a b)) := by
  cases e
  unfold M J
  rw [V.tensor_comp, ← V.comp_assoc, V.tensorDesc_inj, V.comp_assoc]
  rfl

lemma MJ' (p q r : P V D) (g : C.Hom q.1 r.1) (f : C.Hom p.1 q.1) :
    V.comp (M V D p q r) (V.tensorHom (J V D q r g) (J V D p q f)) =
    V.comp (J V D p r (C.comp g f)) (D.p g f rfl p.2 q.2 r.2) :=
  V.tensorDesc_inj _ g f

abbrev total (L : Laws D) : VCat V.toVBase where
  Ob := P V D
  hom := S V D
  id p := V.comp (J V D p p (C.id _)) (D.i _ p.2)
  comp := M V D
  id_comp p q := by
    apply V.tensorLeft_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, ← V.lunit_nat]
    have k := MJ V D p q q _ _ (C.id_comp f) (D.i _ q.2) (V.id _)
    rw [V.comp_id, L.l] at k
    exact k
  comp_id p q := by
    apply V.tensorRight_uniq
    intro f
    rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, ← V.runit_nat]
    have k := MJ V D p p q _ _ (C.comp_id f) (V.id _) (D.i _ p.2)
    rw [V.comp_id, L.r] at k
    exact k
  comp_assoc w x y z := by
    apply V.tensor3_uniq
    intro h g f
    rw [V.comp_assoc, ← V.assoc_nat, ← V.comp_assoc, V.comp_assoc (M V D w y z),
      ← V.tensor_comp, V.id_comp, MJ', V.comp_assoc (M V D w x z), ← V.tensor_comp, V.id_comp, MJ']
    have l := MJ V D w y z h (C.comp g f) rfl (V.id _) (D.p g f rfl w.2 x.2 y.2)
    have r := MJ V D w x z _ _ (C.comp_assoc h g f) (D.p h g rfl x.2 y.2 z.2) (V.id _)
    rw [V.comp_id] at l r
    rw [l, r, V.comp_assoc, L.s h g f rfl rfl rfl (C.comp_assoc h g f)]

abbrev oneGr (B : VBase) (K : SmallCat) : Gr B K where
  O _ := PUnit
  H _ _ _ := B.unit
  i _ _ := B.id B.unit
  m _ _ _ _ _ := B.lunit B.unit

lemma oneP (B : VBase) (K : SmallCat) {a b c} (g : K.Hom b c) (f : K.Hom a b)
    {k} (e : K.comp g f = k) (x y z) :
    (oneGr B K).p g f e x y z = B.lunit B.unit := by cases e; rfl

lemma oneLaw (B : VBase) (K : SmallCat) : Laws (oneGr B K) where
  l f _ _ := by rw [oneP]; dsimp [oneGr]; rw [B.tensor_id, B.comp_id]
  r f _ _ := by rw [oneP]; dsimp [oneGr]; rw [B.tensor_id, B.comp_id, B.lunit_unit]
  s h g f _ _ _ e j q r _ _ _ _ := by
    rw [oneP, oneP, oneP, oneP]; dsimp [oneGr]
    rw [B.comp_assoc, B.triangle, ← B.lunit_unit]

abbrev baseP (p : P V D) : P V (oneGr V.toVBase C) := ⟨p.1, PUnit.unit⟩
abbrev proj (t : ∀ X, V.Hom X V.unit) (p q : P V D) :
    V.Hom (S V D p q) (S V (oneGr V.toVBase C) (baseP V D p) (baseP V D q)) :=
  V.desc (fun f => V.comp (J V (oneGr V.toVBase C) (baseP V D p) (baseP V D q) f) (t _))

def projection (L : Laws D) (t : ∀ X, V.Hom X V.unit)
    (u : ∀ {X} (a b : V.Hom X V.unit), a = b) :
    VFunctor (total V D L) (total V (oneGr _ C) (oneLaw _ C)) where
  obj := baseP V D
  map := proj V D t
  map_id p := by
    dsimp only [total, proj, J]
    rw [← V.comp_assoc, V.desc_inj, V.comp_assoc]
    exact congrArg (V.comp _) (u _ _)
  map_comp p q r := by
    dsimp only [total]
    apply V.tensorDesc_uniq
    intro g f
    rw [V.comp_assoc, MJ', ← V.comp_assoc]
    unfold proj J
    rw [V.desc_inj, V.comp_assoc, V.comp_assoc (M _ _ _ _ _), ← V.tensor_comp,
      V.desc_inj, V.desc_inj, MJ _ _ _ _ _ _ _ rfl]
    exact congrArg (V.comp _) (u _ _)
end

abbrev Mat (n m : Nat) := Fin n → Fin m → Bool
def b2 (b : Bool) : ZMod 2 := if b then 1 else 0
lemma bx (a b : Bool) : b2 (xor a b) = b2 a + b2 b := by cases a <;> cases b <;> decide
lemma ba (a b : Bool) : b2 (a && b) = b2 a * b2 b := by cases a <;> cases b <;> decide

lemma bs : ∀ {n : Nat} (f : Fin n → Bool), b2 (xorSum f) = ∑ i, b2 (f i)
  | 0, _ => by simp [xorSum, b2]
  | n + 1, f => by rw [xorSum, bx, bs, Fin.sum_univ_succ]; rfl

variable {n m k l u v : Nat}
lemma me {A B : Mat n m} (h : ∀ i j, b2 (A i j) = b2 (B i j)) : A = B := by
  funext i j
  specialize h i j
  cases ha : A i j <;> cases hb : B i j <;> simp_all [b2]

lemma bi (i j : Fin n) : b2 (f2IdMat n i j) = if i = j then 1 else 0 := by
  simp [f2IdMat, b2]

lemma bm (A : Mat m k) (B : Mat n m) (i : Fin n) (j : Fin k) :
    b2 (f2MatMul A B i j) = ∑ r, b2 (B i r) * b2 (A r j) := by
  simp only [f2MatMul, bs, ba]

lemma ml (A : Mat n m) : f2MatMul (f2IdMat m) A = A := by
  apply me; intro i j; simp [bm, bi]

lemma mr (A : Mat n m) : f2MatMul A (f2IdMat n) = A := by
  apply me; intro i j; simp [bm, bi]

lemma ma (R : Mat m k) (B : Mat n m) (A : Mat l n) :
    f2MatMul (f2MatMul R B) A = f2MatMul R (f2MatMul B A) := by
  apply me; intro i j
  simp only [bm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma kron (A : Mat n m) (B : Mat k l) (i : Fin (n*k)) (j : Fin (m*l)) :
    f2Kron A B i j =
      (A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 &&
       B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) := by
  unfold f2Kron
  split
  · next h => subst k; exact Fin.elim0 i
  split
  · next h => subst l; exact Fin.elim0 j
  rfl

abbrev pair (i : Fin n) (j : Fin m) := finProdFinEquiv (i,j)
lemma kp (A : Mat n m) (B : Mat k l) (i : Fin n) (j : Fin k) (x : Fin m) (y : Fin l) :
    f2Kron A B (pair i j) (pair x y) = (A i x && B j y) := by
  simp only [kron, pair, Equiv.symm_apply_apply]

lemma ki (n m : Nat) : f2Kron (f2IdMat n) (f2IdMat m) = f2IdMat (n*m) := by
  funext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [kp]
  simp [f2IdMat]

lemma km (g : Mat m k) (f : Mat n m) (h : Mat u v) (r : Mat l u) :
    f2Kron (f2MatMul g f) (f2MatMul h r) = f2MatMul (f2Kron g h) (f2Kron f r) := by
  apply me; intro i j
  rw [bm, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kron, Equiv.symm_apply_apply, ba, bm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

def cm (_ : n = m) : Mat n m := fun i j => decide (i.val = j.val)

lemma ci (e : n = n) : cm e = f2IdMat n := by
  funext i j; simp [cm, f2IdMat, Fin.ext_iff]

lemma cl (e : m = k) (A : Mat n m) :
    f2MatMul (cm e) A = fun i j => A i (Fin.cast e.symm j) := by
  subst k; rw [ci, ml]; rfl

lemma cr (e : n = m) (A : Mat m k) :
    f2MatMul A (cm e) = fun i j => A (Fin.cast e i) j := by
  subst m; rw [ci, mr]; rfl

lemma cc (e : n = m) (h : m = k) :
    f2MatMul (cm h) (cm e) = cm (e.trans h) := by
  subst m k; rw [ci, ml]

lemma kc (e : n = m) (h : k = l) :
    f2Kron (cm e) (cm h) = cm (congrArg₂ Nat.mul e h) := by
  subst m l; rw [ci, ci, ki, ci]; rfl

lemma pa (i : Fin n) (j : Fin m) (s : Fin k) :
    Fin.cast (Nat.mul_assoc n m k) (pair (pair i j) s) = pair i (pair j s) := by
  apply Fin.ext
  simp [pair, finProdFinEquiv]
  ring

lemma ka (A : Mat n m) (B : Mat k l) (R : Mat u v) :
    f2MatMul (f2Kron A (f2Kron B R)) (cm (Nat.mul_assoc n k u)) =
    f2MatMul (cm (Nat.mul_assoc m l v)) (f2Kron (f2Kron A B) R) := by
  rw [cr, cl]
  funext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨z,t⟩,rfl⟩ := finProdFinEquiv.surjective y
  have E : Fin.cast (Nat.mul_assoc m l v).symm (pair x (pair z t)) = pair (pair x z) t := by
    rw [← pa, Fin.cast_cast]; rfl
  change f2Kron A (f2Kron B R) (Fin.cast _ (pair (pair c d) b)) (pair x (pair z t)) =
    f2Kron (f2Kron A B) R (pair (pair c d) b) (Fin.cast _ (pair x (pair z t)))
  rw [pa, E, kp, kp, kp, kp, Bool.and_assoc]

lemma kl (A : Mat n m) :
    f2MatMul A (cm (Nat.one_mul n)) = f2MatMul (cm (Nat.one_mul m)) (f2Kron (f2IdMat 1) A) := by
  rw [cr, cl]
  funext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have E (x : Fin n) : Fin.cast (Nat.one_mul n) (pair a x) = x := by
    apply Fin.ext; simp [pair, finProdFinEquiv, show a = 0 from Subsingleton.elim _ _]
  have F : Fin.cast (Nat.one_mul m).symm j = pair a j := by
    apply Fin.ext; simp [pair, finProdFinEquiv, show a = 0 from Subsingleton.elim _ _]
  rw [E, F, kp]; simp [f2IdMat]

lemma kr (A : Mat n m) :
    f2MatMul A (cm (Nat.mul_one n)) = f2MatMul (cm (Nat.mul_one m)) (f2Kron A (f2IdMat 1)) := by
  rw [cr, cl]
  funext i j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have E : Fin.cast (Nat.mul_one n) (pair a b) = a := by
    apply Fin.ext; simp [pair, finProdFinEquiv, show b = 0 from Subsingleton.elim _ _]
  have F : Fin.cast (Nat.mul_one m).symm j = pair j b := by
    apply Fin.ext; simp [pair, finProdFinEquiv, show b = 0 from Subsingleton.elim _ _]
  rw [E, F, kp]; simp [f2IdMat]

abbrev vect : VBase where
  Obj := ULift.{1} Nat
  Hom X Y := Mat X.down Y.down
  id X := f2IdMat X.down
  comp := f2MatMul
  id_comp := ml
  comp_id := mr
  comp_assoc := ma
  unit := ULift.up 1
  tensor X Y := ULift.up (X.down * Y.down)
  tensorHom := f2Kron
  tensor_id X Y := ki X.down Y.down
  tensor_comp := km
  lunit X := cm (Nat.one_mul X.down)
  runit X := cm (Nat.mul_one X.down)
  runitInv X := cm (Nat.mul_one X.down).symm
  runit_inv_hom X := by rw [cc, ci]
  runit_hom_inv X := by rw [cc, ci]
  assoc X Y Z := cm (Nat.mul_assoc X.down Y.down Z.down)
  assocInv X Y Z := cm (Nat.mul_assoc X.down Y.down Z.down).symm
  assoc_inv_hom X Y Z := by rw [cc, ci]
  assoc_hom_inv X Y Z := by rw [cc, ci]
  lunit_nat := kl
  runit_nat := kr
  assoc_nat := ka
  lunit_unit := rfl
  triangle X Y := by
    rw [← ci (rfl : X.down = X.down), ← ci (rfl : Y.down = Y.down), kc, cc, kc]
  runit_tensor X Y := by
    rw [← ci (rfl : X.down = X.down), kc, cc]

lemma spec : IsFinVectF2 vect :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma nt : ¬ IsTerminalUnit vect := by
  intro h
  have E := (h (ULift.up 1)).2 (fun _ _ => true) (fun _ _ => false)
  exact (by decide : true ≠ false) (congrFun (congrFun E 0) 0)

abbrev zeroCat : VCat vect where
  Ob := PUnit
  hom _ _ := ULift.up 0
  id _ _ j := Fin.elim0 j
  comp _ _ _ _ j := Fin.elim0 j
  id_comp _ _ := funext fun _ => funext fun j => Fin.elim0 j
  comp_id _ _ := funext fun _ => funext fun j => Fin.elim0 j
  comp_assoc _ _ _ _ := funext fun _ => funext fun j => Fin.elim0 j

abbrev unitCat := fiber (oneGr vect unitSmallCat) (oneLaw _ _) PUnit.unit

lemma noMap : ¬ Nonempty (VFunctor zeroCat unitCat) := by
  rintro ⟨F⟩
  exact (by decide : false ≠ true) (congrFun (congrFun (F.map_id PUnit.unit) (0 : Fin 1)) (0 : Fin 1))

lemma inhabitedGr : Nonempty (GradedVFibration vect unitSmallCat) := by
  let F : IndexedVCat vect unitSmallCat := {
    fiber := fun _ => unitCat
    reindex := fun _ => VFunctor.id unitCat
    reindex_id := fun _ => rfl
    reindex_comp := fun _ _ => by
      refine Data.fe unitCat unitCat (fun _ => rfl) ?_
      intro x y
      exact (vect.id_comp _).symm }
  exact ⟨gro F⟩

end OMA.S_mo_515429.Sol

open OMA.S_mo_515429 OMA.S_mo_515429.Sol

theorem OMA.solution : type_of% @OMA.S_mo_515429.main := by
  refine ⟨fun V C => ⟨gro, ung, retract, sectionIso⟩, ?_, ?_⟩
  · intro V C F
    refine ⟨total V (fromI F).gr (good F), total V (oneGr _ C) (oneLaw _ C),
      ⟨id, id, fun _ => rfl, fun _ => rfl⟩,
      ⟨Sigma.fst, fun c => ⟨c, PUnit.unit⟩, fun ⟨_, PUnit.unit⟩ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro h
    exact ⟨projection V (fromI F).gr (good F) (fun X => (h X).1.some)
      (fun {_} => (h _).2), fun _ => rfl⟩
  · refine ⟨fun _ => ⟨⟨fun _ => PUnit.unit⟩, fun _ _ => funext fun _ => rfl⟩,
      vect, spec, nt, zeroCat, unitCat, rfl, rfl, ?_, fun _ _ => rfl, inhabitedGr, noMap⟩
    exact fun _ _ h => Nat.zero_ne_one (congrArg ULift.down h)

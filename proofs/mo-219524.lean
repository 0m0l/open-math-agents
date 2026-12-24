import OMAStatements.S_mo_219524
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_219524

namespace HHR

private def bi : CatIso (fun _ _ : Unit => Bool) (fun _ => true)
    (fun a b => a && b) () () := ⟨true, true, rfl, rfl⟩

private def cat : ClosedSymMonCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun a b => a && b
  id_comp := by intros; simp
  comp_id := by intros; simp
  comp_assoc := by intros; simp [Bool.and_assoc]
  tensorObj := fun _ _ => ()
  tensorMap := fun a b => a && b
  tensor_id := fun _ _ => rfl
  tensor_comp := fun a b c d => by cases a <;> cases b <;> cases c <;> cases d <;> rfl
  unit := ()
  assoc := fun _ _ _ => bi
  assoc_nat := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  leftUnitor := fun _ => bi
  leftUnitor_nat := fun a => by cases a <;> rfl
  rightUnitor := fun _ => bi
  rightUnitor_nat := fun a => by cases a <;> rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl
  braiding := fun _ _ => bi
  braiding_nat := fun a b => by cases a <;> cases b <;> rfl
  braiding_symm := fun _ _ => rfl
  ihom := fun _ _ => ()
  ev := fun _ _ => true
  curry := fun f => f
  ev_curry := fun a => by cases a <;> rfl
  curry_ev := fun a => by cases a <;> rfl

private def ident : StrongSymMonFunctor cat cat where
  obj := id
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eps := bi
  mu := fun _ _ => bi
  mu_nat := fun a b => by cases a <;> cases b <;> rfl
  mu_assoc := fun _ _ _ => rfl
  mu_leftUnitor := fun _ => rfl
  mu_rightUnitor := fun _ => rfl
  mu_braiding := fun _ _ => rfl

private def dual : IsDualizable cat () := ⟨(), true, true, rfl, rfl⟩

section
variable (C : ClosedSymMonCat)

private lemma cancel {A B Z : C.Obj} (e : CatIso C.Hom C.id C.comp B Z)
    {f g : C.Hom A B} (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have t := congrArg (C.comp e.inv) h
  simpa only [← C.comp_assoc, e.inv_hom, C.id_comp] using t

private lemma pre {A B Z T : C.Obj} {f : C.Hom B Z} {g : C.Hom A B}
    {k : C.Hom A Z} (h : C.comp f g = k) (t : C.Hom T A) :
    C.comp f (C.comp g t) = C.comp k t := by rw [← C.comp_assoc, h]

private lemma tr {A B Z : C.Obj} (f : C.Hom B Z) (g : C.Hom A B) (X : C.Obj) :
    C.tensorMap (C.comp f g) (C.id X) =
    C.comp (C.tensorMap f (C.id X)) (C.tensorMap g (C.id X)) := by
  rw [← C.tensor_comp, C.id_comp]

private lemma tl (X : C.Obj) {A B Z : C.Obj} (f : C.Hom B Z) (g : C.Hom A B) :
    C.tensorMap (C.id X) (C.comp f g) =
    C.comp (C.tensorMap (C.id X) f) (C.tensorMap (C.id X) g) := by
  rw [← C.tensor_comp, C.id_comp]

private lemma slide {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) :
    C.comp (C.tensorMap (C.id B) g) (C.tensorMap f (C.id X)) =
    C.comp (C.tensorMap f (C.id Y)) (C.tensorMap (C.id A) g) := by
  simp only [← C.tensor_comp, C.id_comp, C.comp_id]

private lemma rho (A B : C.Obj) :
    (C.rightUnitor (C.tensorObj A B)).hom =
      C.comp (C.tensorMap (C.id A) (C.rightUnitor B).hom) (C.assoc A B C.unit).hom := by
  suffices ∀ f g : C.Hom (C.tensorObj (C.tensorObj A B) C.unit) (C.tensorObj A B),
      C.tensorMap f (C.id C.unit) = C.tensorMap g (C.id C.unit) → f = g by
    apply this
    apply cancel C (C.assoc A B C.unit)
    have h := congrArg
      (C.comp (C.tensorMap (C.id A) (C.tensorMap (C.id B) (C.leftUnitor C.unit).hom)))
      (C.pentagon A B C.unit C.unit)
    rw [← C.comp_assoc, ← C.assoc_nat, C.tensor_id, C.comp_assoc, C.triangle,
        ← C.comp_assoc (C.tensorMap (C.id A) _), ← tl, C.triangle,
        ← C.comp_assoc (C.tensorMap (C.id A) _), ← C.assoc_nat, C.comp_assoc, ← tr] at h
    exact h
  intro f g h
  have k := congrArg (C.comp (C.rightUnitor (C.tensorObj A B)).hom) h
  rw [C.rightUnitor_nat, C.rightUnitor_nat] at k
  have p := congrArg (fun z => C.comp z (C.rightUnitor _).inv) k
  simpa only [C.comp_assoc, CatIso.hom_inv, C.comp_id] using p

variable {C} {X Y : C.Obj}

private def ins (u : C.Hom C.unit (C.tensorObj X Y)) (A : C.Obj) :=
  C.comp (C.assoc A X Y).inv
    (C.comp (C.tensorMap (C.id A) u) (C.rightUnitor A).inv)

private def out (v : C.Hom (C.tensorObj Y X) C.unit) (A : C.Obj) :=
  C.comp (C.rightUnitor A).hom
    (C.comp (C.tensorMap (C.id A) v) (C.assoc A Y X).hom)

private lemma ins_eq (u : C.Hom C.unit (C.tensorObj X Y)) (A : C.Obj) :
    C.comp (C.assoc A X Y).hom (ins u A) =
      C.comp (C.tensorMap (C.id A) u) (C.rightUnitor A).inv := by
  rw [ins, ← C.comp_assoc, (C.assoc A X Y).hom_inv, C.id_comp]

private lemma ins_nat (u : C.Hom C.unit (C.tensorObj X Y)) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (ins u B) f =
      C.comp (C.tensorMap (C.tensorMap f (C.id X)) (C.id Y)) (ins u A) := by
  have r : C.comp (C.rightUnitor B).inv f =
      C.comp (C.tensorMap f (C.id C.unit)) (C.rightUnitor A).inv := by
    apply cancel C (C.rightUnitor B)
    rw [← C.comp_assoc, (C.rightUnitor B).hom_inv, C.id_comp,
      pre C (C.rightUnitor_nat f), C.comp_assoc, (C.rightUnitor A).hom_inv, C.comp_id]
  apply cancel C (C.assoc B X Y)
  rw [pre C (ins_eq u B), C.comp_assoc, r, pre C (slide C f u), C.comp_assoc,
      pre C (C.assoc_nat f (C.id X) (C.id Y)), C.tensor_id, C.comp_assoc, ins_eq]

private lemma out_nat (v : C.Hom (C.tensorObj Y X) C.unit) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (out v B) (C.tensorMap (C.tensorMap f (C.id Y)) (C.id X)) =
      C.comp f (out v A) := by
  unfold out
  rw [C.comp_assoc, C.comp_assoc, C.assoc_nat, C.tensor_id, pre C (slide C f v), C.comp_assoc,
    pre C (C.rightUnitor_nat f), C.comp_assoc]

private lemma snake (u : C.Hom C.unit (C.tensorObj X Y))
    (v : C.Hom (C.tensorObj Y X) C.unit)
    (zig : C.comp (out v X) (C.tensorMap u (C.id X)) = (C.leftUnitor X).hom)
    (A : C.Obj) :
    C.comp (out v (C.tensorObj A X)) (C.tensorMap (ins u A) (C.id X)) =
      C.id (C.tensorObj A X) := by
  have n := C.assoc_nat (C.id A) (C.id X) v
  rw [C.tensor_id] at n
  have p := C.pentagon A X Y X
  have t := C.triangle A X
  unfold out at zig ⊢
  rw [rho C, C.comp_assoc, C.comp_assoc (C.tensorMap _ v),
    C.comp_assoc (C.tensorMap (C.id A) _), pre C n, C.comp_assoc (C.tensorMap _ (C.tensorMap _ v)),
    pre C p]
  simp only [C.comp_assoc]
  rw [← tr, ins_eq, tr]
  rw [pre C (C.assoc_nat (C.id A) u (C.id X))]
  simp only [C.comp_assoc] at zig ⊢
  rw [← C.comp_assoc (C.tensorMap (C.id A) (C.assoc X Y X).hom), ← tl,
      ← C.comp_assoc (C.tensorMap (C.id A) (C.tensorMap (C.id X) v)), ← tl,
      ← C.comp_assoc, ← tl, zig, ← C.comp_assoc, t, ← tr, (C.rightUnitor A).hom_inv, C.tensor_id]

variable {D : ClosedSymMonCat} (N : StrongSymMonFunctor C D)

private def cup (u : C.Hom C.unit (C.tensorObj X Y)) :=
  D.comp (N.mu X Y).inv (D.comp (N.map u) N.eps.hom)

private def cap (v : C.Hom (C.tensorObj Y X) C.unit) :=
  D.comp N.eps.inv (D.comp (N.map v) (N.mu Y X).hom)

private lemma muR {A B : C.Obj} (f : C.Hom A B) (Z : C.Obj) :
    D.comp (N.mu B Z).hom (D.tensorMap (N.map f) (D.id (N.obj Z))) =
    D.comp (N.map (C.tensorMap f (C.id Z))) (N.mu A Z).hom := by
  simpa only [N.map_id] using N.mu_nat f (C.id Z)

private lemma muL (Z : C.Obj) {A B : C.Obj} (f : C.Hom A B) :
    D.comp (N.mu Z B).hom (D.tensorMap (D.id (N.obj Z)) (N.map f)) =
    D.comp (N.map (C.tensorMap (C.id Z) f)) (N.mu Z A).hom := by
  simpa only [N.map_id] using N.mu_nat (C.id Z) f

private lemma map_out (v : C.Hom (C.tensorObj Y X) C.unit) (A : C.Obj) :
    D.comp (N.map (out v A)) (D.comp (N.mu (C.tensorObj A Y) X).hom
      (D.tensorMap (N.mu A Y).hom (D.id (N.obj X)))) = out (cap N v) (N.obj A) := by
  unfold out cap
  rw [← N.mu_rightUnitor]
  simp only [N.map_comp, tl D, D.comp_assoc]
  rw [N.mu_assoc, pre D (muL N A v).symm, D.comp_assoc,
    ← D.comp_assoc (D.tensorMap _ N.eps.hom), ← tl, N.eps.hom_inv, D.tensor_id, D.id_comp]

private lemma zig_eq (d : IsDualizable C X) :
    C.comp (out d.eval X) (C.tensorMap d.coev (C.id X)) = (C.leftUnitor X).hom := by
  have h := congrArg (fun k => C.comp k (C.leftUnitor X).hom) d.zig
  simpa only [out, C.comp_assoc, (C.leftUnitor X).inv_hom, C.comp_id, C.id_comp] using h

private lemma map_zig (d : IsDualizable C X) :
    D.comp (out (cap N d.eval) (N.obj X)) (D.tensorMap (cup N d.coev) (D.id (N.obj X))) =
      (D.leftUnitor (N.obj X)).hom := by
  rw [← map_out, cup, D.comp_assoc, D.comp_assoc (N.mu _ _).hom, ← tr,
    ← D.comp_assoc (N.mu X d.dual).hom, (N.mu X d.dual).hom_inv, D.id_comp,
    tr, pre D (muR N d.coev X), D.comp_assoc, ← D.comp_assoc, ← N.map_comp, zig_eq,
    N.mu_leftUnitor]

private lemma map_ins (u : C.Hom C.unit (C.tensorObj X Y)) (A : C.Obj) :
    D.comp (N.mu (C.tensorObj A X) Y).hom
      (D.comp (D.tensorMap (N.mu A X).hom (D.id (N.obj Y))) (ins (cup N u) (N.obj A))) =
    N.map (ins u A) := by
  have r : D.comp (N.mu A C.unit).hom
      (D.comp (D.tensorMap (D.id (N.obj A)) N.eps.hom) (D.rightUnitor (N.obj A)).inv) =
      N.map (C.rightUnitor A).inv := by
    have e := N.mu_rightUnitor A
    have h := congrArg (fun k => D.comp (N.map (C.rightUnitor A).inv)
      (D.comp k (D.rightUnitor (N.obj A)).inv)) e
    rw [← D.comp_assoc (N.map _), ← D.comp_assoc (N.map _), ← N.map_comp,
        (C.rightUnitor A).inv_hom, N.map_id, D.id_comp, D.comp_assoc,
        (D.rightUnitor (N.obj A)).hom_inv, D.comp_id] at h
    exact h
  have a := N.mu_assoc A X Y
  have h : D.comp (N.map (C.assoc A X Y).hom)
      (D.comp (N.mu (C.tensorObj A X) Y).hom
        (D.comp (D.tensorMap (N.mu A X).hom (D.id (N.obj Y))) (ins (cup N u) (N.obj A)))) =
      D.comp (N.map (C.assoc A X Y).hom) (N.map (ins u A)) := by
    rw [← D.comp_assoc (N.mu _ _).hom, pre D a, D.comp_assoc,
      D.comp_assoc (D.tensorMap _ _), ins_eq, ← D.comp_assoc (D.tensorMap _ _), ← tl,
      cup, ← D.comp_assoc (N.mu X Y).hom, (N.mu X Y).hom_inv, D.id_comp, tl,
      D.comp_assoc (D.tensorMap _ _), pre D (muL N A u), D.comp_assoc, r,
      ← N.map_comp, ← N.map_comp, ins_eq]
  exact cancel D ⟨N.map (C.assoc A X Y).hom, N.map (C.assoc A X Y).inv,
    by rw [← N.map_comp, (C.assoc A X Y).inv_hom, N.map_id],
    by rw [← N.map_comp, (C.assoc A X Y).hom_inv, N.map_id]⟩ h

private def back (u : C.Hom C.unit (C.tensorObj X Y)) (E : C.Obj) :=
  C.comp (C.tensorMap (C.ev X E) (C.id Y)) (ins u (C.ihom X E))

private lemma unc {E A B : C.Obj} (f : C.Hom (C.tensorObj B X) E) (g : C.Hom A B) :
    C.comp (C.curry f) g = C.curry (C.comp f (C.tensorMap g (C.id X))) := by
  have h := C.curry_ev (C.comp (C.curry f) g)
  rw [tr, ← C.comp_assoc, C.ev_curry] at h
  exact h.symm

private lemma retract (u : C.Hom C.unit (C.tensorObj X Y))
    (v : C.Hom (C.tensorObj Y X) C.unit)
    (zig : C.comp (out v X) (C.tensorMap u (C.id X)) = (C.leftUnitor X).hom)
    (E : C.Obj) : C.comp (C.curry (out v E)) (back u E) = C.id (C.ihom X E) := by
  rw [unc, back, tr, pre C (out_nat v (C.ev X E)), C.comp_assoc, snake u v zig,
    C.comp_id]
  have h := C.curry_ev (C.id (C.ihom X E))
  rw [C.tensor_id, C.comp_id] at h
  exact h

private lemma comparison (d : IsDualizable C X) (E : C.Obj) :
    D.comp (hhrPhi C D N X E)
      (D.comp (N.map (C.curry (out d.eval E))) (N.mu E d.dual).hom) =
      D.curry (out (cap N d.eval) (N.obj E)) := by
  rw [hhrPhi, unc, tr, D.comp_assoc, pre D (muR N _ X), D.comp_assoc,
    ← D.comp_assoc, ← N.map_comp, C.ev_curry, map_out]

private lemma map_back (d : IsDualizable C X) (E : C.Obj) :
    D.comp (N.mu E d.dual).hom
      (D.comp (back (cup N d.coev) (N.obj E)) (hhrPhi C D N X E)) = N.map (back d.coev E) := by
  unfold back
  rw [D.comp_assoc (D.tensorMap _ _), ins_nat, ← D.comp_assoc (D.tensorMap _ _),
    ← tr, hhrPhi, D.ev_curry, tr, D.comp_assoc (D.tensorMap _ _),
    pre D (muR N _ d.dual), D.comp_assoc, map_ins, ← N.map_comp]

private lemma iso (X E : C.Obj) (d : IsDualizable C X) :
    IsIso D (hhrPhi C D N X E) := by
  refine ⟨D.comp (D.comp (N.map (C.curry (out d.eval E))) (N.mu E d.dual).hom)
    (back (cup N d.coev) (N.obj E)), ?_, ?_⟩
  · rw [D.comp_assoc, D.comp_assoc, map_back, ← N.map_comp, retract _ _ (zig_eq d), N.map_id]
  · rw [← D.comp_assoc, comparison, retract _ _ (map_zig N d)]

end

private lemma equivariant (I : Type) (V : F2Vec) (t : F2Tensor (f2Prod I V) (f2Prod I V)) :
    normPhi I V (swapTensor t) = swapProd I V (normPhi I V t) := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨f,g⟩ := p
      funext q
      have s (a b : V.Carrier) (x : F2Tensor V V) :
          swapTensor (f2TensorAdd (pureTensor a b) x) =
          f2TensorAdd (pureTensor b a) (swapTensor x) := by
        induction x using Quot.ind with
        | _ r => rfl
      change f2TensorAdd (pureTensor (g q.1) (f q.2))
          (normPhi I V (swapTensor (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) l)) q) =
        swapTensor (f2TensorAdd (pureTensor (f q.2) (g q.1))
          (normPhi I V (Quot.mk (TensorRel (f2Prod I V) (f2Prod I V)) l) (q.2,q.1)))
      rw [s, ih]
      rfl

private abbrev G := F2Tensor f2Ground f2Ground

private def bit : G → Bool :=
  liftBilinear (A := f2Ground) (B := f2Ground) (Z := f2Ground)
    (fun a b => a && b)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun _ => rfl) (fun a => by cases a <;> rfl)

private def gen (b : Bool) : G :=
  if b then pureTensor true true else Quot.mk (TensorRel f2Ground f2Ground) []

private lemma gen_bit (x : G) : gen (bit x) = x := by
  have ha (a b : Bool) : gen (xor a b) = f2TensorAdd (gen a) (gen b) := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exact Quot.sound (TensorRel.symm (TensorRel.dup_self (A := f2Ground) (B := f2Ground) (true,true)))
  have hb (a b : Bool) : gen (a && b) = pureTensor (A := f2Ground) (B := f2Ground) a b := by
    cases a <;> cases b
    · exact Quot.sound (TensorRel.symm (TensorRel.zero_left (A := f2Ground) (B := f2Ground) false))
    · exact Quot.sound (TensorRel.symm (TensorRel.zero_left (A := f2Ground) (B := f2Ground) true))
    · exact Quot.sound (TensorRel.symm (TensorRel.zero_right (A := f2Ground) (B := f2Ground) true))
    · rfl
  induction x using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨a,b⟩ := p
      change gen (xor (a && b) (bit (Quot.mk (TensorRel f2Ground f2Ground) l))) =
        f2TensorAdd (pureTensor a b) (Quot.mk (TensorRel f2Ground f2Ground) l)
      rw [ha, ih]
      exact congrArg (fun z => f2TensorAdd z (Quot.mk (TensorRel f2Ground f2Ground) l)) (hb a b)

private abbrev P (I : Type) := f2Prod I f2Ground
private abbrev T (I : Type) := F2Tensor (P I) (P I)

variable {I : Type}

private def outer (f g : I → Bool) : T I := pureTensor (A := P I) (B := P I) f g
private def entry (t : T I) (i j : I) := bit (normPhi I f2Ground t (i,j))

local instance : Zero (T I) := ⟨(f2TensorVec (P I) (P I)).zero⟩
local instance : Add (T I) := ⟨f2TensorAdd⟩

local instance tensorMonoid : AddCommMonoid (T I) where
  add_assoc := (f2TensorVec (P I) (P I)).add_assoc
  add_comm := (f2TensorVec (P I) (P I)).add_comm
  zero_add := (f2TensorVec (P I) (P I)).zero_add
  add_zero := fun x => ((f2TensorVec (P I) (P I)).add_comm x _).trans
    ((f2TensorVec (P I) (P I)).zero_add x)
  nsmul := nsmulRec

private lemma entry_cons (f g : I → Bool) (x : T I) (i j : I) :
    entry (outer f g + x) i j = xor (f i && g j) (entry x i j) := by
  induction x using Quot.ind with
  | _ l =>
    change bit (f2TensorAdd (pureTensor (A := f2Ground) (B := f2Ground) (f i) (g j))
        (normPhi I f2Ground (Quot.mk (TensorRel (P I) (P I)) l) (i,j))) =
      xor (f i && g j) (bit (normPhi I f2Ground (Quot.mk (TensorRel (P I) (P I)) l) (i,j)))
    generalize normPhi I f2Ground (Quot.mk (TensorRel (P I) (P I)) l) (i,j) = y
    induction y using Quot.ind with
    | _ r => rfl

private lemma outer_left (f g h : I → Bool) :
    outer (fun i => xor (f i) (g i)) h = outer f h + outer g h :=
  Quot.sound (TensorRel.add_left (A := P I) (B := P I) f g h)

private lemma outer_right (f g h : I → Bool) :
    outer f (fun i => xor (g i) (h i)) = outer f g + outer f h :=
  Quot.sound (TensorRel.add_right (A := P I) (B := P I) f g h)

private lemma outer_zero (f : I → Bool) : outer f (fun _ => false) = 0 :=
  Quot.sound (TensorRel.zero_right (A := P I) (B := P I) f)

private lemma zero_outer (f : I → Bool) : outer (fun _ => false) f = 0 :=
  Quot.sound (TensorRel.zero_left (A := P I) (B := P I) f)

section
variable [DecidableEq I]

private def basis (i : I) (j : I) := decide (i = j)

private def rows (s : Finset I) (M : I → I → Bool) : T I :=
  ∑ i ∈ s, outer (basis i) (M i)

private lemma rows_entry (s : Finset I) (M : I → I → Bool) (a b : I) :
    entry (rows s M) a b = if a ∈ s then M a b else false := by
  unfold rows
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, if_neg (Finset.notMem_empty a)]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, entry_cons, ih]
    by_cases h : i = a
    · subst i
      simp [basis, hi]
    · simp [basis, h, Ne.symm h]

private lemma pure_rows (s : Finset I) (f g : I → Bool) :
    rows s (fun i j => f i && g j) =
      outer (fun i => if i ∈ s then f i else false) g := by
  unfold rows
  induction s using Finset.induction_on with
  | empty => simp [zero_outer]
  | @insert i s hi ih =>
    have e : outer (basis i) (fun j => f i && g j) =
        outer (fun j => basis i j && f i) g := by
      cases f i <;> simp [outer_zero, zero_outer]
    rw [Finset.sum_insert hi, ih, e, ← outer_left]
    apply congrArg (fun k => outer k g)
    funext j
    by_cases h : i = j
    · subst j
      simp [basis, hi]
    · simp [basis, h, Ne.symm h]

private lemma rows_cons (s : Finset I) (f g : I → Bool) (t : T I) :
    rows s (entry (outer f g + t)) =
      rows s (fun i j => f i && g j) + rows s (entry t) := by
  unfold rows
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← outer_right]
  exact congrArg (outer (basis i)) (funext fun j => entry_cons f g t i j)

private lemma rebuild [Fintype I] (t : T I) : rows Finset.univ (entry t) = t := by
  induction t using Quot.ind with
  | _ l =>
    induction l with
    | nil =>
      change rows Finset.univ (fun _ _ : I => false) = (0 : T I)
      simp [rows, outer_zero]
    | cons p l ih =>
      obtain ⟨f,g⟩ := p
      change I → Bool at f g
      let x : T I := Quot.mk (TensorRel (P I) (P I)) l
      change rows Finset.univ (entry (outer f g + x)) = outer f g + x
      rw [rows_cons, pure_rows]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact congrArg (fun y => outer f g + y) ih

private lemma finite (n : Nat) :
    (∀ x y, normPhi (Fin n) f2Ground x = normPhi (Fin n) f2Ground y → x = y) ∧
    (∀ M, ∃ t, normPhi (Fin n) f2Ground t = M) := by
  constructor
  · intro x y h
    have e : entry x = entry y := by unfold entry; rw [h]
    exact (rebuild x).symm.trans ((congrArg (rows Finset.univ) e).trans (rebuild y))
  · intro M
    let m := fun i j => bit (M (i,j))
    refine ⟨rows Finset.univ m, ?_⟩
    funext ⟨i,j⟩
    have e : entry (rows Finset.univ m) i j = bit (M (i,j)) := by
      rw [rows_entry, if_pos (Finset.mem_univ i)]
    exact (gen_bit _).symm.trans ((congrArg gen e).trans (gen_bit _))

end

private abbrev pairs := List ((P Nat).Carrier × (P Nat).Carrier)

private def matrix (l : pairs) := normPhi Nat f2Ground (Quot.mk (TensorRel (P Nat) (P Nat)) l)

private lemma same_row (l : pairs) (i k j : Nat)
    (h : ∀ p ∈ l, p.1 i = p.1 k) : matrix l (i,j) = matrix l (k,j) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have e := h p (List.mem_cons_self ..)
    have r := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change f2TensorAdd (pureTensor (A := f2Ground) (B := f2Ground) (p.1 i) (p.2 j))
        (matrix l (i,j)) =
      f2TensorAdd (pureTensor (A := f2Ground) (B := f2Ground) (p.1 k) (p.2 j))
        (matrix l (k,j))
    rw [e, r]

private lemma infinite_case :
    swapProd Nat f2Ground kroneckerDelta = kroneckerDelta ∧
    ¬ ∃ t, normPhi Nat f2Ground t = kroneckerDelta := by
  constructor
  · funext ⟨a,b⟩
    simp only [swapProd, kroneckerDelta]
    by_cases h : a = b
    · rw [if_pos h.symm, if_pos h]; rfl
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
  · rintro ⟨t, ht⟩
    induction t using Quot.ind with
    | _ l =>
      change matrix l = kroneckerDelta at ht
      let code : Nat → Fin l.length → Bool := fun i r => (l.get r).1 i
      apply not_injective_infinite_finite code
      intro i k he
      have e : matrix l (i,i) = matrix l (k,i) := by
        apply same_row
        intro p hp
        obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
        exact congrFun he r
      by_contra h
      rw [ht] at e
      simp only [kroneckerDelta, if_neg (Ne.symm h)] at e
      exact Bool.noConfusion (show true = false from congrArg bit e)

end HHR

theorem OMA.solution : type_of% @OMA.S_mo_219524.main :=
  ⟨⟨HHR.cat, HHR.cat, HHR.ident, (), ⟨HHR.dual⟩, true, false, by exact Bool.noConfusion⟩,
    fun _ _ N X E d => HHR.iso N X E d,
    HHR.equivariant, HHR.finite, HHR.infinite_case⟩

import OMAStatements.S_mo_483387
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_483387
namespace Graded

variable (C : PointedShiftCat)

abbrev M (X Y : C.Obj) (n : Nat) := C.Hom X (iterSusp C n Y)

def z (X Y : C.Obj) := C.comp (C.fromZero Y) (C.toZero X)

lemma zl {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (z C Y Z) f = z C X Z := by
  unfold z
  rw [← C.comp_assoc, C.toZero_unique (C.comp _ _)]

lemma zr {X Y Z : C.Obj} (f : C.Hom Y Z) :
    C.comp f (z C X Y) = z C X Z := by
  unfold z
  rw [C.comp_assoc, C.fromZero_unique (C.comp _ _)]

lemma terminal (n : Nat) (X : C.Obj) (f g : M C X C.zero n) : f = g := by
  induction n generalizing X with
  | zero => exact (C.toZero_unique f).trans (C.toZero_unique g).symm
  | succ n ih =>
    let Y := iterSusp C n C.zero
    have h : C.comp (C.unitInv Y) (C.loopMap f) =
        C.comp (C.unitInv Y) (C.loopMap g) := ih _ _ _
    have l := congrArg (C.comp (C.unit Y)) h
    rw [C.comp_assoc, C.comp_assoc, C.inv_unit, C.id_comp, C.id_comp] at l
    change C.Hom X (C.suspObj Y) at f g
    have t : C.comp f (C.counit X) = C.comp g (C.counit X) := by
      rw [C.counit_nat, C.counit_nat, l]
    have u := congrArg (fun a => C.comp a (C.counitInv X)) t
    simp only [← C.comp_assoc, C.counit_inv, C.comp_id] at u
    exact u

lemma sz {X Y : C.Obj} : C.suspMap (z C X Y) = z C _ _ := by
  have t : C.suspMap (C.toZero X) = z C _ _ := terminal C 1 _ _ _
  unfold z at *
  rw [C.susp_comp, t, C.comp_assoc, C.fromZero_unique (C.comp _ _)]

variable {C} {W X Y Z : C.Obj} {k n m : Nat}

def liftG (g : M C Y Z n) : (m : Nat) →
    C.Hom (iterSusp C m Y) (iterSusp C (n + m) Z)
  | 0 => g
  | m+1 => C.suspMap (liftG g m)

def mul (g : M C Y Z n) (f : M C X Y m) : M C X Z (n+m) :=
  C.comp (liftG g m) f

lemma assoc (h : M C Y Z k) (g : M C X Y n) (f : M C W X m) :
    mul h (mul g f) = cast (congrArg (M C W Z) (Nat.add_assoc k n m))
      (mul (mul h g) f) := by
  have e : C.comp (liftG h (n+m)) (liftG g m) =
      cast (congrArg (M C (iterSusp C m X) Z) (Nat.add_assoc k n m))
        (liftG (mul h g) m) := by
    clear f
    induction m with
    | zero => rfl
    | succ m ih =>
      erw [← C.susp_comp (liftG h (n+m)) (liftG g m), ih]
      exact (show ∀ {i j} (p : i = j) (a : M C (iterSusp C m X) Z i),
        C.suspMap (cast (congrArg (M C (iterSusp C m X) Z) p) a) =
        cast (congrArg (M C (iterSusp C (m+1) X) Z) (congrArg Nat.succ p))
          (C.suspMap a) from by intro i j p a; cases p; rfl)
          (Nat.add_assoc k n m) (liftG (mul h g) m)
  unfold mul
  rw [C.comp_assoc, e]
  exact (show ∀ {i j} (p : i = j) (a : M C (iterSusp C m X) Z i),
    C.comp (cast (congrArg (M C (iterSusp C m X) Z) p) a) f =
    cast (congrArg (M C W Z) p) (C.comp a f) from by
      intro i j p a; cases p; rfl) (Nat.add_assoc k n m) (liftG (mul h g) m)

lemma lid (X : C.Obj) (m : Nat) :
    HEq (liftG (C:=C) (Y:=X) (Z:=X) (n:=0) (C.id X) m)
      (C.id (iterSusp C m X)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have aux : ∀ {A B D : C.Obj} (p : B = D) (a : C.Hom A B) (b : C.Hom A D),
        HEq a b → HEq (C.suspMap a) (C.suspMap b) := by
      intro A B D p a b h
      cases p
      rw [eq_of_heq h]
    erw [← C.susp_id (iterSusp C m X)]
    exact aux (congrArg (fun i => iterSusp C i X) (Nat.zero_add m)) _ _ ih

lemma hc {A B D : C.Obj} (p : B = D) {a : C.Hom A B} {b : C.Hom A D}
    (h : HEq a b) (f : C.Hom X A) : HEq (C.comp a f) (C.comp b f) := by
  cases p
  rw [eq_of_heq h]

lemma left (f : M C X Y m) :
    cast (congrArg (M C X Y) (Nat.zero_add m)) (mul (C.id Y : M C Y Y 0) f) = f := by
  apply eq_of_heq
  exact (cast_heq _ _).trans ((hc (congrArg (fun i => iterSusp C i Y)
    (Nat.zero_add m)) (lid Y m) f).trans (heq_of_eq (C.id_comp f)))

lemma shiftEq (Y : C.Obj) (n : Nat) :
    iterSusp C n (C.suspObj Y) = iterSusp C (n+1) Y := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg C.suspObj ih

def sh (X Y : C.Obj) (n : Nat) : M C X (C.suspObj Y) n ≃ M C X Y (n+1) :=
  Equiv.cast (congrArg (C.Hom X) (shiftEq Y n))

lemma shH (g : M C X (C.suspObj Y) n) :
    HEq (sh X Y n g) g := cast_heq _ _

lemma shiftNat (g : M C X (C.suspObj Y) n) (f : M C W X m) :
    sh W Y (n+m) (mul g f) =
      cast (congrArg (M C W Y) (Nat.succ_add n m)) (mul (sh X Y n g) f) := by
  have p (i : Nat) : iterSusp C (n+i) (C.suspObj Y) = iterSusp C (n+1+i) Y :=
    (shiftEq Y _).trans (congrArg (fun j => iterSusp C j Y) (Nat.succ_add n i).symm)
  have h : HEq (liftG g m) (liftG (sh X Y n g) m) := by
    clear f
    induction m with
    | zero => exact (shH g).symm
    | succ m ih =>
      exact (show ∀ {A B D : C.Obj}, B = D → ∀ (a : C.Hom A B) (b : C.Hom A D),
        HEq a b → HEq (C.suspMap a) (C.suspMap b) from by
          intro A B D e a b t
          cases e
          rw [eq_of_heq t]) (p m) _ _ ih
  exact eq_of_heq ((shH (mul g f)).trans ((hc (p m) h f).trans (cast_heq _ _).symm))

def pt (C : PointedShiftCat) (X Y : C.Obj) (n : Nat) : M C X Y n :=
  z C X _

lemma pl (f : M C X Y m) : mul (pt C Y Z n) f = pt C X Z (n+m) := by
  have h : liftG (pt C Y Z n) m = z C _ _ := by
    clear f
    induction m with
    | zero => rfl
    | succ m ih => rw [liftG, ih]; exact sz C
  unfold mul
  rw [h]
  exact zl C f

lemma pr (g : M C Y Z n) : mul g (pt C X Y m) = pt C X Z (n+m) :=
  zr C _

def extend (F : C.Obj → C.Obj) (L : ∀ {A B}, C.Hom A B → C.Hom (F A) (F B)) :
    ∀ {A B i}, M C A B i → M C (F A) (F B) i
  | _, _, 0, f => L f
  | A, B, i+1, _ => pt C (F A) (F B) (i+1)

lemma extComp (F : C.Obj → C.Obj) (L : ∀ {A B}, C.Hom A B → C.Hom (F A) (F B))
    (law : ∀ {A B D} (g : C.Hom B D) (f : C.Hom A B),
      L (C.comp g f) = C.comp (L g) (L f))
    (g : M C Y Z n) (f : M C X Y m) :
    extend F L (mul g f) = mul (extend F L g) (extend F L f) := by
  cases m with
  | succ m => exact (pr (X:=F X) (m:=m+1) (extend F L g)).symm
  | zero =>
    cases n with
    | zero => exact law g f
    | succ n => exact (pl (Z:=F Z) (n:=n+1) (extend F L f)).symm

def enrich (C : PointedShiftCat) : SpecEnrichedCat where
  Obj := C.Obj
  Map := M C
  pt := pt C
  id := C.id
  comp := mul
  id_comp := left
  comp_id := fun f => C.comp_id f
  comp_assoc := assoc
  comp_pt_left := pl
  comp_pt_right := pr
  zero := C.zero
  toZero_unique := fun f => terminal C _ _ f _
  fromZero_unique := fun f => (C.fromZero_unique f).trans (C.fromZero_unique _).symm
  suspObj := C.suspObj
  suspMap := extend C.suspObj C.suspMap
  susp_id := C.susp_id
  susp_comp := extComp C.suspObj C.suspMap C.susp_comp
  loopObj := C.loopObj
  loopMap := extend C.loopObj C.loopMap
  loop_id := C.loop_id
  loop_comp := extComp C.loopObj C.loopMap C.loop_comp
  unit := C.unit
  unitInv := C.unitInv
  unit_inv := C.unit_inv
  inv_unit := C.inv_unit
  unit_nat := C.unit_nat
  counit := C.counit
  counitInv := C.counitInv
  counit_inv := C.counit_inv
  inv_counit := C.inv_counit
  counit_nat := C.counit_nat
  shiftFwd := fun {A B i} => sh A B i
  shiftBwd := fun {A B i} => (sh A B i).symm
  shift_bwd_fwd := fun f => (sh _ _ _).symm_apply_apply f
  shift_fwd_bwd := fun f => (sh _ _ _).apply_symm_apply f
  shift_nat_left := shiftNat

def sub (S : PointedShiftCat) (U : FullShiftSubcat S) : PointedShiftCat where
  Obj := { X // U.P X }
  Hom := fun X Y => S.Hom X.1 Y.1
  id := fun X => S.id X.1
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  comp_assoc := S.comp_assoc
  zero := ⟨_, U.zero_mem⟩
  toZero := fun X => S.toZero X.1
  fromZero := fun X => S.fromZero X.1
  toZero_unique := S.toZero_unique
  fromZero_unique := S.fromZero_unique
  suspObj := fun X => ⟨_, U.susp_mem X.2⟩
  suspMap := S.suspMap
  susp_id := fun X => S.susp_id X.1
  susp_comp := S.susp_comp
  loopObj := fun X => ⟨_, U.loop_mem X.2⟩
  loopMap := S.loopMap
  loop_id := fun X => S.loop_id X.1
  loop_comp := S.loop_comp
  unit := fun X => S.unit X.1
  unitInv := fun X => S.unitInv X.1
  unit_inv := fun X => S.unit_inv X.1
  inv_unit := fun X => S.inv_unit X.1
  unit_nat := S.unit_nat
  counit := fun X => S.counit X.1
  counitInv := fun X => S.counitInv X.1
  counit_inv := fun X => S.counit_inv X.1
  inv_counit := fun X => S.inv_counit X.1
  counit_nat := S.counit_nat

def base (E : SpecEnrichedCat) : PointedShiftCat where
  Obj := E.Obj
  Hom := fun X Y => E.Map X Y 0
  id := E.id
  comp := fun g f => E.comp g f
  id_comp := fun f => E.id_comp f
  comp_id := E.comp_id
  comp_assoc := fun h g f => E.comp_assoc h g f
  zero := E.zero
  toZero := fun X => E.pt X E.zero 0
  fromZero := fun X => E.pt E.zero X 0
  toZero_unique := E.toZero_unique
  fromZero_unique := E.fromZero_unique
  suspObj := E.suspObj
  suspMap := E.suspMap
  susp_id := E.susp_id
  susp_comp := E.susp_comp
  loopObj := E.loopObj
  loopMap := E.loopMap
  loop_id := E.loop_id
  loop_comp := E.loop_comp
  unit := E.unit
  unitInv := E.unitInv
  unit_inv := E.unit_inv
  inv_unit := E.inv_unit
  unit_nat := E.unit_nat
  counit := E.counit
  counitInv := E.counitInv
  counit_inv := E.counit_inv
  inv_counit := E.inv_counit
  counit_nat := E.counit_nat

def steps (E : SpecEnrichedCat) (X Y : E.Obj) : (i j : Nat) →
    E.Map X (specIterSusp E i Y) j ≃ E.Map X Y (j+i)
  | 0, _ => Equiv.refl _
  | i+1, j =>
    let e : E.Map X (E.suspObj (specIterSusp E i Y)) j ≃
        E.Map X (specIterSusp E i Y) (j+1) :=
      ⟨E.shiftFwd, E.shiftBwd, E.shift_bwd_fwd, E.shift_fwd_bwd⟩
    (e.trans (steps E X Y i (j+1))).trans
      (Equiv.cast (congrArg (E.Map X Y) (Nat.succ_add j i)))

def bij (E : SpecEnrichedCat) (X Y : E.Obj) (i : Nat) :
    E.Map X (specIterSusp E i Y) 0 ≃ E.Map X Y i :=
  (steps E X Y i 0).trans (Equiv.cast (congrArg (E.Map X Y) (Nat.zero_add i)))

def y (X : C.Obj) : SpecPresheaf C where
  val := fun A => M C A X
  pt := fun A => pt C A X
  gmap := fun f x => mul x f
  gmap_id := fun _ _ x => C.comp_id x
  gmap_comp := fun g f x => C.comp_assoc x g f
  gmap_pt := pl

def get (a : SpecPresheafHom (y X) (y Y)) : C.Hom X Y :=
  a.app X 0 (C.id X)

def post (g : C.Hom X Y) : SpecPresheafHom (y X) (y Y) where
  app := fun A i x => cast (congrArg (M C A Y) (Nat.zero_add i))
    ((enrich C).comp (X:=A) (Y:=X) (Z:=Y) (m:=i) (n:=0) g x)
  nat := by
    intro A B m n f x
    let E := enrich C
    change cast (congrArg (E.Map A Y) (Nat.zero_add (n+m)))
      (E.comp (n:=0) (Y:=X) g (E.comp (Y:=B) (n:=n) (m:=m) x f)) =
      E.comp (Y:=B) (m:=m) (n:=n)
        (cast (congrArg (E.Map B Y) (Nat.zero_add n)) (E.comp (Y:=X) (n:=0) g x)) f
    erw [E.comp_assoc]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    exact (show ∀ {i j} (p : i = j) (a : E.Map B Y i),
      HEq (E.comp (m:=m) a f) (E.comp (m:=m) (cast (congrArg (E.Map B Y) p) a) f)
      from by intro i j p a; cases p; rfl) (Nat.zero_add n) _
  pres_pt := by
    intro A n
    change cast _ (mul (n:=0) (Y:=X) (Z:=Y) g (pt C A X n)) = pt C A Y n
    erw [pr]
    exact (show ∀ {i j} (p : i = j),
      cast (congrArg (M C A Y) p) (pt C A Y i) = pt C A Y j from by
        intro i j p; cases p; rfl) (Nat.zero_add n)

lemma homEq {F G : SpecPresheaf C} (a b : SpecPresheafHom F G)
    (h : ∀ A n x, a.app A n x = b.app A n x) : a = b := by
  cases a
  cases b
  congr
  exact funext fun A => funext fun n => funext (h A n)

lemma recover (a : SpecPresheafHom (y X) (y Y)) : post (get a) = a := by
  apply homEq
  intro A n x
  have t := a.nat (A:=A) (B:=X) (m:=n) (n:=0) x (C.id X)
  have aux : ∀ {i j} (p : i = j) (u : M C A X i),
      cast (congrArg (M C A Y) p) (a.app A i u) =
      a.app A j (cast (congrArg (M C A X) p) u) := by
    intro i j p u
    cases p
    rfl
  change cast (congrArg (M C A Y) (Nat.zero_add n))
    ((y Y).gmap (m:=n) (B:=X) (n:=0) x (a.app X 0 (C.id X))) = _
  erw [← t, aux (Nat.zero_add n)]
  exact congrArg (a.app A n) (left (C:=C) (Y:=X) (m:=n) x)

lemma postId (X A : C.Obj) (n : Nat) (x : (y X).val A n) :
    (post (C.id X)).app A n x = x := left (C:=C) (Y:=X) (m:=n) x

lemma postComp (g : C.Hom Y Z) (f : C.Hom X Y) (A : C.Obj) (n : Nat)
    (x : (y X).val A n) :
    (post (C.comp g f)).app A n x = (post g).app A n ((post f).app A n x) := by
  let a : SpecPresheafHom (y X) (y Z) :=
    { app := fun B i u => (post g).app B i ((post f).app B i u)
      nat := by intros; rw [(post f).nat, (post g).nat]
      pres_pt := by intros; rw [(post f).pres_pt, (post g).pres_pt] }
  have e : get a = C.comp g f := congrArg (C.comp g) (C.comp_id f)
  rw [← e, recover]

lemma isoOf {F G : SpecPresheaf C} (a : SpecPresheafHom F G)
    (b : ∀ A n, G.val A n → F.val A n)
    (l : ∀ A n x, b A n (a.app A n x) = x)
    (r : ∀ A n x, a.app A n (b A n x) = x) : SpecPresheafIso F G := by
  refine ⟨a, { app := b, nat := ?_, pres_pt := ?_ }, l, r⟩
  · intro A B m n f x
    have t := a.nat f (b B n x)
    rw [r] at t
    rw [← t, l]
  · intro A n
    rw [← a.pres_pt, l]

lemma shiftIso (X : C.Obj) : SpecPresheafIso (y (C.suspObj X)) (shiftPresheaf (y X)) := by
  let a : SpecPresheafHom (y (C.suspObj X)) (shiftPresheaf (y X)) :=
    { app := fun A n => sh A X n
      nat := fun f x => shiftNat x f
      pres_pt := by
        intro A n
        apply eq_of_heq
        refine (shH (pt C A (C.suspObj X) n)).trans ?_
        exact (show ∀ {B D : C.Obj}, B = D → HEq (z C A B) (z C A D) from by
          intro B D p; cases p; rfl) (shiftEq X n) }
  exact isoOf a (fun A n => (sh A X n).symm)
    (fun A n => (sh A X n).symm_apply_apply)
    (fun A n => (sh A X n).apply_symm_apply)

def chain {F G H : SpecPresheaf C} (a : SpecPresheafHom F G)
    (b : SpecPresheafHom G H) : SpecPresheafHom F H where
  app := fun A n x => b.app A n (a.app A n x)
  nat := by intros; rw [a.nat, b.nat]
  pres_pt := by intros; rw [a.pres_pt, b.pres_pt]

lemma loopIso (X : C.Obj) : SpecPresheafIso (shiftPresheaf (y (C.loopObj X))) (y X) := by
  obtain ⟨a,b,l,r⟩ := shiftIso (C.loopObj X)
  refine ⟨chain b (post (C.counit X)), chain (post (C.counitInv X)) a, ?_, ?_⟩
  · intro A n x
    simp only [chain, ← postComp, C.inv_counit, postId, r]
  · intro A n x
    simp only [chain, l, ← postComp, C.counit_inv, postId]

lemma zeroIso (C : PointedShiftCat) : SpecPresheafIso (y C.zero) (zeroPresheaf C) := by
  exact isoOf { app := fun _ _ _ => PUnit.unit, nat := by intros; rfl,
                pres_pt := by intros; rfl }
    (fun A n _ => pt C A C.zero n) (fun A n x => terminal C n A _ x)
    (fun _ _ _ => rfl)

end Graded
open Graded

theorem OMA.solution : type_of% @OMA.S_mo_483387.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S U
    exact ⟨sub S U, rfl, fun _ _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
  · intro C
    exact ⟨enrich C, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  · intro E
    exact ⟨base E, rfl, fun X Y i => bij E X Y i, fun X Y i => (bij E X Y i).symm,
      fun _ _ => rfl, fun _ => rfl, fun X Y i => (bij E X Y i).symm_apply_apply,
      fun X Y i => (bij E X Y i).apply_symm_apply⟩
  · intro C
    exact ⟨y, get, post, recover, fun f => C.comp_id f, postId, postComp,
      zeroIso C, shiftIso, loopIso⟩

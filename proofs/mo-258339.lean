import OMAStatements.S_mo_258339
import Mathlib

-- Credit: @pankajarm
-- Proof: term-model free path DGA (quotient of a term algebra by the DGA congruence), matrix
-- endomorphism DGA for Part 2, and explicit finite dg-categories over ZMod 2 for Parts 3 and 4.

namespace OMA.X155MO258339

open OMA.S_mo_258339

section Free

variable {R : CRing} {n : Nat} (Q : DGQuiver R n)

inductive Tm : Type
  | zero : Tm
  | one : Tm
  | add : Tm → Tm → Tm
  | neg : Tm → Tm
  | smul : R.Carrier → Tm → Tm
  | mul : Tm → Tm → Tm
  | arr : (i j : Fin n) → Q.Arr i j → Tm
  | idem : Fin n → Tm
  | par : Tm → Tm
  | d : Tm → Tm

inductive TDeg : Int → Tm Q → Prop
  | zero (k : Int) : TDeg k (Tm.zero)
  | add {k : Int} {x y : Tm Q} : TDeg k x → TDeg k y → TDeg k (Tm.add x y)
  | neg {k : Int} {x : Tm Q} : TDeg k x → TDeg k (Tm.neg x)
  | smul {k : Int} (r : R.Carrier) {x : Tm Q} : TDeg k x → TDeg k (Tm.smul r x)
  | one : TDeg 0 Tm.one
  | mul {k l : Int} {x y : Tm Q} : TDeg k x → TDeg l y → TDeg (k + l) (Tm.mul x y)
  | arr {k : Int} {i j : Fin n} {a : Q.Arr i j} : Q.InDeg k a → TDeg k (Tm.arr i j a)
  | idem (i : Fin n) : TDeg 0 (Tm.idem i)
  | d {k : Int} {x : Tm Q} : TDeg k x → TDeg (k + 1) (Tm.d x)

inductive Rel : Tm Q → Tm Q → Prop
  | refl (x : Tm Q) : Rel x x
  | symm {x y : Tm Q} : Rel x y → Rel y x
  | trans {x y z : Tm Q} : Rel x y → Rel y z → Rel x z
  | c_add {x x' y y' : Tm Q} : Rel x x' → Rel y y' → Rel (Tm.add x y) (Tm.add x' y')
  | c_neg {x x' : Tm Q} : Rel x x' → Rel (Tm.neg x) (Tm.neg x')
  | c_smul (r : R.Carrier) {x x' : Tm Q} : Rel x x' → Rel (Tm.smul r x) (Tm.smul r x')
  | c_mul {x x' y y' : Tm Q} : Rel x x' → Rel y y' → Rel (Tm.mul x y) (Tm.mul x' y')
  | c_par {x x' : Tm Q} : Rel x x' → Rel (Tm.par x) (Tm.par x')
  | c_d {x x' : Tm Q} : Rel x x' → Rel (Tm.d x) (Tm.d x')
  | add_assoc (x y z : Tm Q) : Rel (Tm.add (Tm.add x y) z) (Tm.add x (Tm.add y z))
  | add_comm (x y : Tm Q) : Rel (Tm.add x y) (Tm.add y x)
  | zero_add (x : Tm Q) : Rel (Tm.add Tm.zero x) x
  | add_neg (x : Tm Q) : Rel (Tm.add x (Tm.neg x)) Tm.zero
  | smul_add (r : R.Carrier) (x y : Tm Q) :
      Rel (Tm.smul r (Tm.add x y)) (Tm.add (Tm.smul r x) (Tm.smul r y))
  | add_smul (r s : R.Carrier) (x : Tm Q) :
      Rel (Tm.smul (R.add r s) x) (Tm.add (Tm.smul r x) (Tm.smul s x))
  | mul_smul (r s : R.Carrier) (x : Tm Q) :
      Rel (Tm.smul (R.mul r s) x) (Tm.smul r (Tm.smul s x))
  | one_smul (x : Tm Q) : Rel (Tm.smul R.one x) x
  | mul_assoc (x y z : Tm Q) : Rel (Tm.mul (Tm.mul x y) z) (Tm.mul x (Tm.mul y z))
  | one_mul (x : Tm Q) : Rel (Tm.mul Tm.one x) x
  | mul_one (x : Tm Q) : Rel (Tm.mul x Tm.one) x
  | mul_add (x y z : Tm Q) : Rel (Tm.mul x (Tm.add y z)) (Tm.add (Tm.mul x y) (Tm.mul x z))
  | add_mul (x y z : Tm Q) : Rel (Tm.mul (Tm.add x y) z) (Tm.add (Tm.mul x z) (Tm.mul y z))
  | mul_smul_right (r : R.Carrier) (x y : Tm Q) :
      Rel (Tm.mul x (Tm.smul r y)) (Tm.smul r (Tm.mul x y))
  | smul_mul_left (r : R.Carrier) (x y : Tm Q) :
      Rel (Tm.mul (Tm.smul r x) y) (Tm.smul r (Tm.mul x y))
  | parity_add (x y : Tm Q) : Rel (Tm.par (Tm.add x y)) (Tm.add (Tm.par x) (Tm.par y))
  | parity_smul (r : R.Carrier) (x : Tm Q) : Rel (Tm.par (Tm.smul r x)) (Tm.smul r (Tm.par x))
  | parity_parity (x : Tm Q) : Rel (Tm.par (Tm.par x)) x
  | parity_one : Rel (Tm.par Tm.one) Tm.one
  | parity_mul (x y : Tm Q) : Rel (Tm.par (Tm.mul x y)) (Tm.mul (Tm.par x) (Tm.par y))
  | parity_inDeg {k : Int} {x : Tm Q} : TDeg Q k x → Rel (Tm.par x) (Tm.smul (signPow R k) x)
  | d_add (x y : Tm Q) : Rel (Tm.d (Tm.add x y)) (Tm.add (Tm.d x) (Tm.d y))
  | d_smul (r : R.Carrier) (x : Tm Q) : Rel (Tm.d (Tm.smul r x)) (Tm.smul r (Tm.d x))
  | d_d (x : Tm Q) : Rel (Tm.d (Tm.d x)) Tm.zero
  | d_one : Rel (Tm.d Tm.one) Tm.zero
  | d_parity (x : Tm Q) : Rel (Tm.d (Tm.par x)) (Tm.neg (Tm.par (Tm.d x)))
  | d_mul (x y : Tm Q) :
      Rel (Tm.d (Tm.mul x y)) (Tm.add (Tm.mul (Tm.d x) y) (Tm.mul (Tm.par x) (Tm.d y)))
  | arr_zero (i j : Fin n) : Rel (Tm.arr i j Q.zero) Tm.zero
  | arr_add {i j : Fin n} (a b : Q.Arr i j) :
      Rel (Tm.arr i j (Q.add a b)) (Tm.add (Tm.arr i j a) (Tm.arr i j b))
  | arr_smul {i j : Fin n} (r : R.Carrier) (a : Q.Arr i j) :
      Rel (Tm.arr i j (Q.smul r a)) (Tm.smul r (Tm.arr i j a))
  | arr_par {i j : Fin n} (a : Q.Arr i j) : Rel (Tm.arr i j (Q.parity a)) (Tm.par (Tm.arr i j a))
  | arr_d {i j : Fin n} (a : Q.Arr i j) : Rel (Tm.arr i j (Q.d a)) (Tm.d (Tm.arr i j a))
  | left_idem {i j : Fin n} (a : Q.Arr i j) : Rel (Tm.mul (Tm.idem j) (Tm.arr i j a)) (Tm.arr i j a)
  | right_idem {i j : Fin n} (a : Q.Arr i j) :
      Rel (Tm.mul (Tm.arr i j a) (Tm.idem i)) (Tm.arr i j a)
  | d_idem (i : Fin n) : Rel (Tm.d (Tm.idem i)) Tm.zero
  | idem_idem (i : Fin n) : Rel (Tm.mul (Tm.idem i) (Tm.idem i)) (Tm.idem i)
  | orth (i j : Fin n) : i ≠ j → Rel (Tm.mul (Tm.idem i) (Tm.idem j)) Tm.zero
  | sum_one : Rel (finSum Tm.zero Tm.add (fun i : Fin n => Tm.idem (Q := Q) i)) Tm.one

def tmSetoid : Setoid (Tm Q) where
  r := Rel Q
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

abbrev PC := Quotient (tmSetoid Q)

def mkP (t : Tm Q) : PC Q := Quotient.mk (tmSetoid Q) t

theorem mkP_sound {x y : Tm Q} (h : Rel Q x y) : mkP Q x = mkP Q y := Quotient.sound h

def pAdd : PC Q → PC Q → PC Q :=
  Quotient.map₂ Tm.add (fun _ _ h1 _ _ h2 => Rel.c_add h1 h2)
def pMul : PC Q → PC Q → PC Q :=
  Quotient.map₂ Tm.mul (fun _ _ h1 _ _ h2 => Rel.c_mul h1 h2)
def pNeg : PC Q → PC Q := Quotient.map Tm.neg (fun _ _ h => Rel.c_neg h)
def pSmul (r : R.Carrier) : PC Q → PC Q := Quotient.map (Tm.smul r) (fun _ _ h => Rel.c_smul r h)
def pPar : PC Q → PC Q := Quotient.map Tm.par (fun _ _ h => Rel.c_par h)
def pD : PC Q → PC Q := Quotient.map Tm.d (fun _ _ h => Rel.c_d h)

def pDeg (k : Int) (x : PC Q) : Prop := ∃ t, mkP Q t = x ∧ TDeg Q k t

theorem pDeg_mk {k : Int} {t : Tm Q} (h : TDeg Q k t) : pDeg Q k (mkP Q t) := ⟨t, rfl, h⟩

def freeDGA : DGA R where
  Carrier := PC Q
  zero := mkP Q Tm.zero
  one := mkP Q Tm.one
  add := pAdd Q
  neg := pNeg Q
  smul := pSmul Q
  mul := pMul Q
  add_assoc := by
    intro x y z; induction x using Quotient.ind; induction y using Quotient.ind
    induction z using Quotient.ind; exact Quotient.sound (Rel.add_assoc _ _ _)
  add_comm := by
    intro x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.add_comm _ _)
  zero_add := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.zero_add _)
  add_neg := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.add_neg _)
  smul_add := by
    intro r x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.smul_add _ _ _)
  add_smul := by
    intro r s x; induction x using Quotient.ind; exact Quotient.sound (Rel.add_smul _ _ _)
  mul_smul := by
    intro r s x; induction x using Quotient.ind; exact Quotient.sound (Rel.mul_smul _ _ _)
  one_smul := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.one_smul _)
  mul_assoc := by
    intro x y z; induction x using Quotient.ind; induction y using Quotient.ind
    induction z using Quotient.ind; exact Quotient.sound (Rel.mul_assoc _ _ _)
  one_mul := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.one_mul _)
  mul_one := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.mul_one _)
  mul_add := by
    intro x y z; induction x using Quotient.ind; induction y using Quotient.ind
    induction z using Quotient.ind; exact Quotient.sound (Rel.mul_add _ _ _)
  add_mul := by
    intro x y z; induction x using Quotient.ind; induction y using Quotient.ind
    induction z using Quotient.ind; exact Quotient.sound (Rel.add_mul _ _ _)
  mul_smul_right := by
    intro r x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.mul_smul_right _ _ _)
  smul_mul_left := by
    intro r x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.smul_mul_left _ _ _)
  InDeg := pDeg Q
  inDeg_zero := fun k => pDeg_mk Q (TDeg.zero k)
  inDeg_add := by
    rintro k _ _ ⟨t, rfl, ht⟩ ⟨s, rfl, hs⟩; exact pDeg_mk Q (TDeg.add ht hs)
  inDeg_neg := by
    rintro k _ ⟨t, rfl, ht⟩; exact pDeg_mk Q (TDeg.neg ht)
  inDeg_smul := by
    rintro k r _ ⟨t, rfl, ht⟩; exact pDeg_mk Q (TDeg.smul r ht)
  inDeg_one := pDeg_mk Q TDeg.one
  inDeg_mul := by
    rintro k l _ _ ⟨t, rfl, ht⟩ ⟨s, rfl, hs⟩; exact pDeg_mk Q (TDeg.mul ht hs)
  parity := pPar Q
  parity_add := by
    intro x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.parity_add _ _)
  parity_smul := by
    intro r x; induction x using Quotient.ind; exact Quotient.sound (Rel.parity_smul _ _)
  parity_parity := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.parity_parity _)
  parity_one := Quotient.sound Rel.parity_one
  parity_mul := by
    intro x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.parity_mul _ _)
  parity_inDeg := by
    rintro k _ ⟨t, rfl, ht⟩; exact Quotient.sound (Rel.parity_inDeg ht)
  d := pD Q
  d_add := by
    intro x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.d_add _ _)
  d_smul := by
    intro r x; induction x using Quotient.ind; exact Quotient.sound (Rel.d_smul _ _)
  d_d := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.d_d _)
  d_one := Quotient.sound Rel.d_one
  d_inDeg := by
    rintro k _ ⟨t, rfl, ht⟩; exact pDeg_mk Q (TDeg.d ht)
  d_parity := by
    intro x; induction x using Quotient.ind; exact Quotient.sound (Rel.d_parity _)
  d_mul := by
    intro x y; induction x using Quotient.ind; induction y using Quotient.ind
    exact Quotient.sound (Rel.d_mul _ _)

theorem finSum_mk (m : Nat) (f : Fin m → Tm Q) :
    finSum (freeDGA Q).zero (freeDGA Q).add (fun i => mkP Q (f i)) =
      mkP Q (finSum Tm.zero Tm.add f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show pAdd Q _ _ = _
    rw [ih]; rfl

def freeIdems : OrthDGIdempotents (freeDGA Q) n where
  e i := mkP Q (Tm.idem i)
  inDeg i := pDeg_mk Q (TDeg.idem i)
  d_e i := Quotient.sound (Rel.d_idem i)
  idem i := Quotient.sound (Rel.idem_idem i)
  orth i j h := Quotient.sound (Rel.orth i j h)
  sum_one := by
    rw [finSum_mk Q n (fun i => Tm.idem i)]; exact Quotient.sound Rel.sum_one

def freeIncl : DGQuiverRep Q (freeDGA Q) (freeIdems Q) where
  mapArr {i j} a := mkP Q (Tm.arr i j a)
  map_zero := Quotient.sound (Rel.arr_zero _ _)
  map_add a b := Quotient.sound (Rel.arr_add a b)
  map_smul r a := Quotient.sound (Rel.arr_smul r a)
  map_inDeg h := pDeg_mk Q (TDeg.arr h)
  map_parity a := Quotient.sound (Rel.arr_par a)
  map_d a := Quotient.sound (Rel.arr_d a)
  left_idem a := Quotient.sound (Rel.left_idem a)
  right_idem a := Quotient.sound (Rel.right_idem a)

variable {Q}
variable (A : DGA R) (E : OrthDGIdempotents A n) (ρ : DGQuiverRep Q A E)

def eval : Tm Q → A.Carrier
  | Tm.zero => A.zero
  | Tm.one => A.one
  | Tm.add x y => A.add (eval x) (eval y)
  | Tm.neg x => A.neg (eval x)
  | Tm.smul r x => A.smul r (eval x)
  | Tm.mul x y => A.mul (eval x) (eval y)
  | Tm.arr _ _ a => ρ.mapArr a
  | Tm.idem i => E.e i
  | Tm.par x => A.parity (eval x)
  | Tm.d x => A.d (eval x)

theorem eval_deg {k : Int} {t : Tm Q} (h : TDeg Q k t) : A.InDeg k (eval A E ρ t) := by
  induction h with
  | zero k => exact A.inDeg_zero k
  | add _ _ h1 h2 => exact A.inDeg_add h1 h2
  | neg _ h1 => exact A.inDeg_neg h1
  | smul r _ h1 => exact A.inDeg_smul r h1
  | one => exact A.inDeg_one
  | mul _ _ h1 h2 => exact A.inDeg_mul h1 h2
  | arr h => exact ρ.map_inDeg h
  | idem i => exact E.inDeg i
  | d _ h1 => exact A.d_inDeg h1

theorem eval_finSum (m : Nat) (f : Fin m → Tm Q) :
    eval A E ρ (finSum Tm.zero Tm.add f) = finSum A.zero A.add (fun i => eval A E ρ (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show A.add _ _ = A.add _ _
    rw [ih]

theorem dga_neg_unique (x y : A.Carrier) (h : A.add x y = A.zero) : y = A.neg x := by
  have h1 : A.add (A.add x y) (A.neg x) = A.add A.zero (A.neg x) := by rw [h]
  rw [A.add_assoc, A.add_comm y, ← A.add_assoc, A.add_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem dga_add_zero (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem eval_sound {x y : Tm Q} (h : Rel Q x y) : eval A E ρ x = eval A E ρ y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | c_add _ _ ih1 ih2 => simp only [eval]; rw [ih1, ih2]
  | c_neg _ ih1 => simp only [eval]; rw [ih1]
  | c_smul r _ ih1 => simp only [eval]; rw [ih1]
  | c_mul _ _ ih1 ih2 => simp only [eval]; rw [ih1, ih2]
  | c_par _ ih1 => simp only [eval]; rw [ih1]
  | c_d _ ih1 => simp only [eval]; rw [ih1]
  | add_assoc => exact A.add_assoc _ _ _
  | add_comm => exact A.add_comm _ _
  | zero_add => exact A.zero_add _
  | add_neg => exact A.add_neg _
  | smul_add => exact A.smul_add _ _ _
  | add_smul => exact A.add_smul _ _ _
  | mul_smul => exact A.mul_smul _ _ _
  | one_smul => exact A.one_smul _
  | mul_assoc => exact A.mul_assoc _ _ _
  | one_mul => exact A.one_mul _
  | mul_one => exact A.mul_one _
  | mul_add => exact A.mul_add _ _ _
  | add_mul => exact A.add_mul _ _ _
  | mul_smul_right => exact A.mul_smul_right _ _ _
  | smul_mul_left => exact A.smul_mul_left _ _ _
  | parity_add => exact A.parity_add _ _
  | parity_smul => exact A.parity_smul _ _
  | parity_parity => exact A.parity_parity _
  | parity_one => exact A.parity_one
  | parity_mul => exact A.parity_mul _ _
  | parity_inDeg h => exact A.parity_inDeg (eval_deg A E ρ h)
  | d_add => exact A.d_add _ _
  | d_smul => exact A.d_smul _ _
  | d_d => exact A.d_d _
  | d_one => exact A.d_one
  | d_parity => exact A.d_parity _
  | d_mul => exact A.d_mul _ _
  | arr_zero => exact ρ.map_zero
  | arr_add a b => exact ρ.map_add a b
  | arr_smul r a => exact ρ.map_smul r a
  | arr_par a => exact ρ.map_parity a
  | arr_d a => exact ρ.map_d a
  | left_idem a => exact ρ.left_idem a
  | right_idem a => exact ρ.right_idem a
  | d_idem i => exact E.d_e i
  | idem_idem i => exact E.idem i
  | orth i j h => exact E.orth i j h
  | sum_one => rw [eval_finSum]; exact E.sum_one

def freeExtend : DGAlgHom (freeDGA Q) A where
  toFun := Quotient.lift (eval A E ρ) (fun _ _ h => eval_sound A E ρ h)
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    induction x using Quotient.ind; induction y using Quotient.ind; rfl
  map_neg x := by induction x using Quotient.ind; rfl
  map_smul r x := by induction x using Quotient.ind; rfl
  map_mul x y := by
    induction x using Quotient.ind; induction y using Quotient.ind; rfl
  map_inDeg := by
    rintro k _ ⟨t, rfl, ht⟩; exact eval_deg A E ρ ht
  map_parity x := by induction x using Quotient.ind; rfl
  map_d x := by induction x using Quotient.ind; rfl

theorem freeExtend_unique (Φ : DGAlgHom (freeDGA Q) A)
    (h1 : ∀ i, Φ.toFun ((freeIdems Q).e i) = E.e i)
    (h2 : ∀ {i j} (a : Q.Arr i j), Φ.toFun ((freeIncl Q).mapArr a) = ρ.mapArr a) :
    ∀ x, Φ.toFun x = (freeExtend A E ρ).toFun x := by
  intro x
  induction x using Quotient.ind with
  | _ t =>
  show Φ.toFun (mkP Q t) = eval A E ρ t
  induction t with
  | zero => exact Φ.map_zero
  | one => exact Φ.map_one
  | add x y ih1 ih2 =>
    have h := Φ.map_add (mkP Q x) (mkP Q y); rw [ih1, ih2] at h; exact h
  | neg x ih1 =>
    have h := Φ.map_neg (mkP Q x); rw [ih1] at h; exact h
  | smul r x ih1 =>
    have h := Φ.map_smul r (mkP Q x); rw [ih1] at h; exact h
  | mul x y ih1 ih2 =>
    have h := Φ.map_mul (mkP Q x) (mkP Q y); rw [ih1, ih2] at h; exact h
  | arr i j a => exact h2 a
  | idem i => exact h1 i
  | par x ih1 =>
    have h := Φ.map_parity (mkP Q x); rw [ih1] at h; exact h
  | d x ih1 =>
    have h := Φ.map_d (mkP Q x); rw [ih1] at h; exact h

variable (Q) in
def freeIsFree : IsFreePathDGA Q (freeDGA Q) where
  idems := freeIdems Q
  incl := freeIncl Q
  extend A E ρ := freeExtend A E ρ
  extend_idem _ _ _ _ := rfl
  extend_arr _ _ _ _ _ _ := rfl
  extend_unique A E ρ Φ h1 h2 := freeExtend_unique A E ρ Φ h1 h2

end Free

section Mat

variable {R : CRing} (C : DGCategory R)

instance homAdd (X Y : C.Obj) : Add (C.Hom X Y) := ⟨C.add⟩
instance homZero (X Y : C.Obj) : Zero (C.Hom X Y) := ⟨C.zero⟩
instance homNeg (X Y : C.Obj) : Neg (C.Hom X Y) := ⟨C.neg⟩

instance homACG (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero f := (C.add_comm f C.zero).trans (C.zero_add f)
  add_comm := C.add_comm
  neg_add_cancel f := (C.add_comm _ _).trans (C.add_neg f)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem hom_add_def {X Y : C.Obj} (f g : C.Hom X Y) : C.add f g = f + g := rfl
theorem hom_zero_def {X Y : C.Obj} : (C.zero : C.Hom X Y) = 0 := rfl
theorem hom_neg_def {X Y : C.Obj} (f : C.Hom X Y) : C.neg f = -f := rfl

def compL {X Y Z : C.Obj} (g : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp g) (C.comp_add g)
def compR {X Y Z : C.Obj} (f : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun g => C.comp g f) (fun a b => C.add_comp a b f)
def smulH {X Y : C.Obj} (r : R.Carrier) : C.Hom X Y →+ C.Hom X Y :=
  AddMonoidHom.mk' (C.smul r) (C.smul_add r)
def dH {X Y : C.Obj} : C.Hom X Y →+ C.Hom X Y :=
  AddMonoidHom.mk' C.d C.d_add
def parH {X Y : C.Obj} : C.Hom X Y →+ C.Hom X Y :=
  AddMonoidHom.mk' C.parity C.parity_add

theorem comp_zero' {X Y Z : C.Obj} (g : C.Hom Y Z) : C.comp g (0 : C.Hom X Y) = 0 :=
  (compL C g).map_zero
theorem zero_comp' {X Y Z : C.Obj} (f : C.Hom X Y) : C.comp (0 : C.Hom Y Z) f = 0 :=
  (compR C f).map_zero
theorem smul_zero' {X Y : C.Obj} (r : R.Carrier) : C.smul r (0 : C.Hom X Y) = 0 :=
  (smulH C r).map_zero
theorem d_zero' {X Y : C.Obj} : C.d (0 : C.Hom X Y) = 0 := (dH C).map_zero
theorem par_zero' {X Y : C.Obj} : C.parity (0 : C.Hom X Y) = 0 := (parH C).map_zero

theorem comp_sum_l {X Y Z : C.Obj} {ι : Type} (s : Finset ι) (g : C.Hom Y Z)
    (f : ι → C.Hom X Y) : C.comp g (∑ i ∈ s, f i) = ∑ i ∈ s, C.comp g (f i) :=
  map_sum (compL C g) f s
theorem comp_sum_r {X Y Z : C.Obj} {ι : Type} (s : Finset ι) (g : ι → C.Hom Y Z)
    (f : C.Hom X Y) : C.comp (∑ i ∈ s, g i) f = ∑ i ∈ s, C.comp (g i) f :=
  map_sum (compR C f) g s
theorem smul_sum' {X Y : C.Obj} {ι : Type} (s : Finset ι) (r : R.Carrier)
    (f : ι → C.Hom X Y) : C.smul r (∑ i ∈ s, f i) = ∑ i ∈ s, C.smul r (f i) :=
  map_sum (smulH C r) f s
theorem d_sum' {X Y : C.Obj} {ι : Type} (s : Finset ι)
    (f : ι → C.Hom X Y) : C.d (∑ i ∈ s, f i) = ∑ i ∈ s, C.d (f i) :=
  map_sum (dH C) f s
theorem par_sum' {X Y : C.Obj} {ι : Type} (s : Finset ι)
    (f : ι → C.Hom X Y) : C.parity (∑ i ∈ s, f i) = ∑ i ∈ s, C.parity (f i) :=
  map_sum (parH C) f s
theorem inDeg_sum' {X Y : C.Obj} {ι : Type} (s : Finset ι) (k : Int)
    (f : ι → C.Hom X Y) (h : ∀ i ∈ s, C.InDeg k (f i)) : C.InDeg k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (C.InDeg k) (fun _ _ h1 h2 => C.inDeg_add h1 h2) (C.inDeg_zero k) h

variable {n : Nat} (L : Fin n → C.Obj)

abbrev MC := ∀ p q : Fin n, C.Hom (L p) (L q)

def single (i j : Fin n) (f : C.Hom (L i) (L j)) : MC C L := fun p q =>
  if h : i = p ∧ j = q then cast (congrArg₂ (fun a b => C.Hom (L a) (L b)) h.1 h.2) f else 0

theorem single_same (i j : Fin n) (f : C.Hom (L i) (L j)) : single C L i j f i j = f := by
  rw [single, dif_pos ⟨rfl, rfl⟩]; rfl

theorem single_ne (i j : Fin n) (f : C.Hom (L i) (L j)) (p q : Fin n) (h : ¬ (i = p ∧ j = q)) :
    single C L i j f p q = 0 := by
  simp only [single]; rw [dif_neg h]

theorem single_map (φ : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom X Y)
    (hφ : ∀ {X Y : C.Obj}, φ (0 : C.Hom X Y) = 0) (i j : Fin n) (f : C.Hom (L i) (L j))
    (p q : Fin n) : φ (single C L i j f p q) = single C L i j (φ f) p q := by
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; rw [single_same, single_same]
  · rw [single_ne C L _ _ _ _ _ h, single_ne C L _ _ _ _ _ h, hφ]

theorem single_add (i j : Fin n) (f g : C.Hom (L i) (L j)) :
    single C L i j (f + g) = single C L i j f + single C L i j g := by
  funext p q
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; simp only [Pi.add_apply, single_same]
  · simp only [Pi.add_apply, single_ne C L _ _ _ _ _ h, add_zero]

theorem single_zero (i j : Fin n) : single C L i j 0 = 0 := by
  funext p q
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; simp only [single_same, Pi.zero_apply]
  · simp only [single_ne C L _ _ _ _ _ h, Pi.zero_apply]

theorem single_inDeg (k : Int) (i j : Fin n) (f : C.Hom (L i) (L j)) (hf : C.InDeg k f)
    (p q : Fin n) : C.InDeg k (single C L i j f p q) := by
  by_cases h : i = p ∧ j = q
  · obtain ⟨rfl, rfl⟩ := h; rw [single_same]; exact hf
  · rw [single_ne C L _ _ _ _ _ h]; exact C.inDeg_zero k

def mOne : MC C L := fun p q => single C L p p (C.id (L p)) p q

def mMul (x y : MC C L) : MC C L := fun i k => ∑ j, C.comp (x j k) (y i j)

theorem mMul_single (i j k : Fin n) (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)) :
    mMul C L (single C L j k g) (single C L i j f) = single C L i k (C.comp g f) := by
  funext p q
  simp only [mMul]
  by_cases h : i = p ∧ k = q
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_same, Finset.sum_eq_single j]
    · rw [single_same, single_same]
    · intro m _ hm
      rw [single_ne C L j k g m k (fun h' => hm h'.1.symm), zero_comp']
    · simp
  · rw [single_ne C L _ _ _ _ _ h]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : j = m
    · subst hm
      by_cases hp : i = p
      · rw [single_ne C L j k g j q (fun h' => h ⟨hp, h'.2⟩), zero_comp']
      · rw [single_ne C L i j f p j (fun h' => hp h'.1), comp_zero']
    · rw [single_ne C L j k g m q (fun h' => hm h'.1), zero_comp']

theorem mMul_single_ne (i j j' k : Fin n) (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j'))
    (hj : j ≠ j') : mMul C L (single C L j k g) (single C L i j' f) = 0 := by
  funext p q
  simp only [mMul, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : j = m
  · subst hm; rw [single_ne C L i j' f p j (fun h' => hj h'.2.symm), comp_zero']
  · rw [single_ne C L j k g m q (fun h' => hm h'.1), zero_comp']

theorem mOne_apply_ne (p q : Fin n) (h : p ≠ q) : mOne C L p q = 0 :=
  single_ne C L _ _ _ _ _ (by tauto)
theorem mOne_apply_same (p : Fin n) : mOne C L p p = C.id (L p) := single_same C L _ _ _

theorem finSum_eq {α : Type} [AddCommMonoid α] (m : Nat) (f : Fin m → α) :
    finSum 0 (· + ·) f = ∑ i, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show finSum 0 (· + ·) _ + _ = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

def matDGA : DGA R where
  Carrier := MC C L
  zero := 0
  one := mOne C L
  add := (· + ·)
  neg := fun x => -x
  smul r x := fun p q => C.smul r (x p q)
  mul := mMul C L
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add r x y := by funext p q; exact C.smul_add r _ _
  add_smul r s x := by funext p q; exact C.add_smul r s _
  mul_smul r s x := by funext p q; exact C.mul_smul r s _
  one_smul x := by funext p q; exact C.one_smul _
  mul_assoc x y z := by
    funext i k
    simp only [mMul, comp_sum_l, comp_sum_r, C.comp_assoc]
    exact Finset.sum_comm
  one_mul x := by
    funext i k
    simp only [mMul]
    rw [Finset.sum_eq_single k]
    · rw [mOne_apply_same, C.id_comp]
    · intro m _ hm; rw [mOne_apply_ne C L m k hm, zero_comp']
    · simp
  mul_one x := by
    funext i k
    simp only [mMul]
    rw [Finset.sum_eq_single i]
    · rw [mOne_apply_same, C.comp_id]
    · intro m _ hm; rw [mOne_apply_ne C L i m (Ne.symm hm), comp_zero']
    · simp
  mul_add x y z := by
    funext i k
    simp only [mMul, Pi.add_apply, ← hom_add_def, C.comp_add]
    simp only [hom_add_def]; exact Finset.sum_add_distrib
  add_mul x y z := by
    funext i k
    simp only [mMul, Pi.add_apply, ← hom_add_def, C.add_comp]
    simp only [hom_add_def]; exact Finset.sum_add_distrib
  mul_smul_right r x y := by
    funext i k
    simp only [mMul, C.comp_smul, smul_sum']
  smul_mul_left r x y := by
    funext i k
    simp only [mMul, C.smul_comp, smul_sum']
  InDeg k x := ∀ p q, C.InDeg k (x p q)
  inDeg_zero k p q := C.inDeg_zero k
  inDeg_add h1 h2 p q := C.inDeg_add (h1 p q) (h2 p q)
  inDeg_neg h1 p q := C.inDeg_neg (h1 p q)
  inDeg_smul := @fun _ r _ h1 p q => C.inDeg_smul r (h1 p q)
  inDeg_one p q := single_inDeg C L 0 _ _ _ (C.inDeg_id _) p q
  inDeg_mul h1 h2 p q := inDeg_sum' C _ _ _ (fun j _ => C.inDeg_comp (h1 j q) (h2 p j))
  parity x := fun p q => C.parity (x p q)
  parity_add x y := by funext p q; exact C.parity_add _ _
  parity_smul r x := by funext p q; exact C.parity_smul r _
  parity_parity x := by funext p q; exact C.parity_parity _
  parity_one := by
    funext p q
    show C.parity (single C L p p (C.id (L p)) p q) = single C L p p (C.id (L p)) p q
    rw [single_map C L (fun f => C.parity f) (par_zero' C), C.parity_id]
  parity_mul x y := by
    funext i k
    simp only [mMul, par_sum', C.parity_comp]
  parity_inDeg h := by funext p q; exact C.parity_inDeg (h p q)
  d x := fun p q => C.d (x p q)
  d_add x y := by funext p q; exact C.d_add _ _
  d_smul r x := by funext p q; exact C.d_smul r _
  d_d x := by funext p q; exact C.d_d _
  d_one := by
    funext p q
    show C.d (single C L p p (C.id (L p)) p q) = 0
    rw [single_map C L (fun f => C.d f) (d_zero' C), C.d_id, hom_zero_def, single_zero]; rfl
  d_inDeg h p q := C.d_inDeg (h p q)
  d_parity x := by funext p q; exact C.d_parity _
  d_mul x y := by
    funext i k
    simp only [mMul, d_sum', C.d_comp, Pi.add_apply]
    simp only [hom_add_def]; exact Finset.sum_add_distrib

instance matCarrierACG : AddCommGroup (matDGA C L).Carrier :=
  inferInstanceAs (AddCommGroup (MC C L))

theorem mat_finSum (m : Nat) (f : Fin m → MC C L) :
    finSum (matDGA C L).zero (matDGA C L).add f = ∑ i, f i := finSum_eq m f

def matIdems : OrthDGIdempotents (matDGA C L) n where
  e i := single C L i i (C.id (L i))
  inDeg i := single_inDeg C L 0 _ _ _ (C.inDeg_id _)
  d_e i := by
    funext p q
    show C.d (single C L i i (C.id (L i)) p q) = 0
    rw [single_map C L (fun f => C.d f) (d_zero' C), C.d_id, hom_zero_def, single_zero]; rfl
  idem i := by
    show mMul C L _ _ = _
    rw [mMul_single, C.id_comp]
  orth i j h := mMul_single_ne C L _ _ _ _ _ _ h
  sum_one := by
    rw [mat_finSum]
    funext p q
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases h : p = q
    · subst h
      rw [Finset.sum_eq_single p]
      · rfl
      · intro m _ hm; exact single_ne C L _ _ _ _ _ (by tauto)
      · simp
    · rw [Finset.sum_eq_zero]
      · exact (mOne_apply_ne C L p q h).symm
      · intro m _; exact single_ne C L _ _ _ _ _ (fun h' => h (h'.1.symm.trans h'.2))

def matEnd : IsEndDGA C L (matDGA C L) where
  idems := matIdems C L
  entry i j x := x i j
  embed i j f := single C L i j f
  entry_embed_same i j f := single_same C L i j f
  entry_embed_diff i j i' j' f h := single_ne C L i j f i' j' (by tauto)
  ext x y h := funext fun i => funext fun j => h i j
  entry_zero i j := rfl
  entry_add i j x y := rfl
  entry_smul i j r x := rfl
  entry_d i j x := rfl
  entry_parity i j x := rfl
  inDeg_iff k x := Iff.rfl
  entry_idems_same i := single_same C L i i _
  entry_idems_diff i p q h := single_ne C L i i _ p q (by tauto)
  embed_comp i j k g f := mMul_single C L i j k g f
  embed_id i := rfl

end Mat

section Gen

variable {R : CRing}

theorem dga_cancel (A : DGA R) (x : A.Carrier) (h : x = A.add x x) : x = A.zero := by
  have h1 : A.add x (A.neg x) = A.add (A.add x x) (A.neg x) := by rw [← h]
  rw [A.add_neg, A.add_assoc, A.add_neg, A.add_comm, A.zero_add] at h1
  exact h1.symm

theorem dga_d_zero (A : DGA R) : A.d A.zero = A.zero := by
  apply dga_cancel
  rw [← A.d_add, A.zero_add]

theorem cob_zero (A : DGA R) (k : Int) : IsCoboundary A k A.zero :=
  ⟨A.inDeg_zero k, A.zero, A.inDeg_zero _, dga_d_zero A⟩

theorem cob_self (A : DGA R) (x : A.Carrier) : IsCoboundary A 0 (A.add x (A.neg x)) := by
  rw [A.add_neg]; exact cob_zero A 0

def h0Id (A : DGA R) : H0AlgIso A A where
  fwd x := x
  bwd x := x
  fwd_resp _ _ h := h
  bwd_resp _ _ h := h
  bwd_fwd x := cob_self A x.1
  fwd_bwd x := cob_self A x.1
  map_one := cob_self A A.one
  map_add _ _ := cob_self A _
  map_smul _ _ := cob_self A _
  map_mul _ _ := cob_self A _

def homId (A : DGA R) : DGAlgHom A A where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_neg _ := rfl
  map_smul _ _ := rfl
  map_mul _ _ := rfl
  map_inDeg h := h
  map_parity _ := rfl
  map_d _ := rfl

def isoId (A : DGA R) : DGAlgIso A A where
  fwd := homId A
  bwd := homId A
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl

theorem hom_finSum {A B : DGA R} (f : DGAlgHom A B) (m : Nat) (g : Fin m → A.Carrier) :
    f.toFun (finSum A.zero A.add g) = finSum B.zero B.add (fun i => f.toFun (g i)) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih =>
    show f.toFun (A.add _ _) = B.add _ _
    rw [f.map_add, ih]

theorem finSum_inDeg (A : DGA R) (k : Int) (m : Nat) (g : Fin m → A.Carrier)
    (h : ∀ i, A.InDeg k (g i)) : A.InDeg k (finSum A.zero A.add g) := by
  induction m with
  | zero => exact A.inDeg_zero k
  | succ m ih =>
    exact A.inDeg_add (ih _ (fun i => h _)) (h _)

end Gen

section Part2

variable {R : CRing} (C : DGCategory R) {n : Nat} (L : Fin n → C.Obj)

def matRep : DGQuiverRep (sectionDGQuiver C L) (matDGA C L) (matIdems C L) where
  mapArr {i j} a := single C L i j a
  map_zero := single_zero C L _ _
  map_add a b := single_add C L _ _ a b
  map_smul r a := by
    funext p q
    exact (single_map C L (fun f => C.smul r f) (smul_zero' C r) _ _ a p q).symm
  map_inDeg h := single_inDeg C L _ _ _ _ h
  map_parity a := by
    funext p q
    exact (single_map C L (fun f => C.parity f) (par_zero' C) _ _ a p q).symm
  map_d a := by
    funext p q
    exact (single_map C L (fun f => C.d f) (d_zero' C) _ _ a p q).symm
  left_idem := @fun i j a =>
    (mMul_single C L i j j (C.id (L j)) a).trans (congrArg _ (C.id_comp (show C.Hom (L i) (L j) from a)))
  right_idem := @fun i j a =>
    (mMul_single C L i i j a (C.id (L i))).trans (congrArg _ (C.comp_id (show C.Hom (L i) (L j) from a)))

theorem mMul_zero (x : MC C L) : mMul C L x 0 = 0 := by
  funext i k; simp only [mMul, Pi.zero_apply, comp_zero', Finset.sum_const_zero]

theorem zero_mMul (x : MC C L) : mMul C L 0 x = 0 := by
  funext i k; simp only [mMul, Pi.zero_apply, zero_comp', Finset.sum_const_zero]

theorem mat_decomp (y : MC C L) : y = ∑ i, ∑ j, single C L i j (y i j) := by
  funext p q
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [single_same]
    · intro m _ hm; exact single_ne C L _ _ _ _ _ (fun h => hm h.2)
    · simp
  · intro m _ hm
    apply Finset.sum_eq_zero
    intro j _; exact single_ne C L _ _ _ _ _ (fun h => hm h.1)
  · simp

abbrev SQ := sectionDGQuiver C L

def projH : DGAlgHom (freeDGA (SQ C L)) (matDGA C L) :=
  freeExtend (matDGA C L) (matIdems C L) (matRep C L)

def kerI : DGIdeal (freeDGA (SQ C L)) where
  mem x := (projH C L).toFun x = (matDGA C L).zero
  zero_mem := (projH C L).map_zero
  add_mem {x y} hx hy := by
    rw [(projH C L).map_add, hx, hy]; exact (matDGA C L).zero_add _
  neg_mem {x} hx := by
    rw [(projH C L).map_neg, hx]; exact neg_zero (G := MC C L)
  smul_mem r {x} hx := by
    rw [(projH C L).map_smul, hx]; funext p q; exact smul_zero' C r
  mul_left_mem x {y} hy := by
    rw [(projH C L).map_mul, hy]; exact mMul_zero C L _
  mul_right_mem {x} y hx := by
    rw [(projH C L).map_mul, hx]; exact zero_mMul C L _
  parity_mem {x} hx := by
    rw [(projH C L).map_parity, hx]; funext p q; exact par_zero' C
  d_mem {x} hx := by
    rw [(projH C L).map_d, hx]; funext p q; exact d_zero' C

theorem projH_arr {i j : Fin n} (a : C.Hom (L i) (L j)) :
    (projH C L).toFun ((freeIncl (SQ C L)).mapArr (i := i) (j := j) a) = single C L i j a := rfl

def dsum (y : MC C L) : (freeDGA (SQ C L)).Carrier :=
  finSum (freeDGA (SQ C L)).zero (freeDGA (SQ C L)).add (fun i =>
      finSum (freeDGA (SQ C L)).zero (freeDGA (SQ C L)).add (fun j =>
        (freeIncl (SQ C L)).mapArr (i := i) (j := j) (show (SQ C L).Arr i j from y i j)))

theorem projH_dsum (y : MC C L) : (projH C L).toFun (dsum C L y) = y := by
  rw [dsum, hom_finSum]
  refine (mat_finSum C L n _).trans ?_
  conv_rhs => rw [mat_decomp C L y]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (hom_finSum _ _ _).trans (mat_finSum C L n _)

theorem dsum_inDeg (k : Int) (y : MC C L) (hy : ∀ p q, C.InDeg k (y p q)) :
    (freeDGA (SQ C L)).InDeg k (dsum C L y) :=
  finSum_inDeg _ _ _ _ (fun i => finSum_inDeg _ _ _ _
    (fun j => (freeIncl (SQ C L)).map_inDeg (show C.InDeg k (y i j) from hy i j)))

def quotQ : IsQuotDGA (freeDGA (SQ C L)) (kerI C L) (matDGA C L) where
  proj := projH C L
  proj_surj := fun (y : MC C L) => ⟨dsum C L y, projH_dsum C L y⟩
  proj_ker _ := Iff.rfl
  proj_inDeg := @fun k (y : MC C L) hy => ⟨dsum C L y, dsum_inDeg C L k y hy, projH_dsum C L y⟩

theorem part2 : ∃ (Λ : DGA R) (hΛ : IsEndDGA C L Λ)
        (P : DGA R) (hP : IsFreePathDGA (sectionDGQuiver C L) P)
        (I : DGIdeal P) (QAlg : DGA R) (hQ : IsQuotDGA P I QAlg)
        (iso : DGAlgIso QAlg Λ),
        (∀ i j k (g : C.Hom (L j) (L k)) (f : C.Hom (L i) (L j)),
          I.mem (P.add (P.mul (hP.incl.mapArr g) (hP.incl.mapArr f))
            (P.neg (hP.incl.mapArr (C.comp g f))))) ∧
        (∀ i, I.mem (P.add (hP.incl.mapArr (C.id (L i))) (P.neg (hP.idems.e i)))) ∧
        (∀ i, iso.fwd.toFun (hQ.proj.toFun (hP.idems.e i)) = hΛ.idems.e i) ∧
        Nonempty (H0AlgIso QAlg Λ) := by
  refine ⟨matDGA C L, matEnd C L, freeDGA (SQ C L), freeIsFree (SQ C L), kerI C L,
    matDGA C L, quotQ C L, isoId _, ?_, ?_, fun i => rfl, ⟨h0Id _⟩⟩
  · intro i j k g f
    show (projH C L).toFun _ = _
    rw [(projH C L).map_add, (projH C L).map_mul, (projH C L).map_neg]
    show mMul C L (single C L j k g) (single C L i j f) + -(single C L i k (C.comp g f)) =
      (0 : MC C L)
    rw [mMul_single, add_neg_cancel]
  · intro i
    show (projH C L).toFun _ = _
    rw [(projH C L).map_add, (projH C L).map_neg]
    show single C L i i (C.id (L i)) + -(single C L i i (C.id (L i))) = (0 : MC C L)
    exact add_neg_cancel _

end Part2

section Concrete

abbrev Z2 : CRing where
  Carrier := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun x => -x
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

theorem signPow_Z2 (k : Int) : signPow Z2 k = (1 : ZMod 2) := by
  unfold signPow
  split
  · rfl
  · rfl

theorem z2_neg (x : ZMod 2) : -x = x := by revert x; decide

def C1 : DGCategory Z2 where
  Obj := Unit
  Hom _ _ := ZMod 2
  zero := 0
  add := (· + ·)
  neg := fun x => -x
  smul r f := (show ZMod 2 from r) * f
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul
  id _ := 1
  comp g f := g * f
  comp_assoc := mul_assoc
  id_comp := one_mul
  comp_id := mul_one
  comp_add := mul_add
  add_comp := add_mul
  comp_smul r g f := by ring
  smul_comp r g f := mul_assoc r g f
  InDeg _ _ := True
  inDeg_zero := by intros; trivial
  inDeg_add := by intros; trivial
  inDeg_neg := by intros; trivial
  inDeg_smul := by intros; trivial
  inDeg_id := by intros; trivial
  inDeg_comp := by intros; trivial
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg := by intros; rw [signPow_Z2]; exact (one_mul _).symm
  d _ := 0
  d_add _ _ := (add_zero 0).symm
  d_smul r _ := (mul_zero r).symm
  d_d _ := rfl
  d_id _ := rfl
  d_inDeg := by intros; trivial
  d_parity _ := neg_zero.symm
  d_comp g f := by simp

def C2 : DGCategory Z2 where
  Obj := Unit
  Hom _ _ := ZMod 2
  zero := 0
  add := (· + ·)
  neg := fun x => -x
  smul r f := (show ZMod 2 from r) * f
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul
  id _ := 1
  comp g f := g * f
  comp_assoc := mul_assoc
  id_comp := one_mul
  comp_id := mul_one
  comp_add := mul_add
  add_comp := add_mul
  comp_smul r g f := by ring
  smul_comp r g f := mul_assoc r g f
  InDeg k f := k = 0 ∨ f = 0
  inDeg_zero _ := Or.inr rfl
  inDeg_add := by
    rintro _ _ _ f g (h | h) (h' | h')
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl h'
    · right; subst h; subst h'; rfl
  inDeg_neg := by
    rintro _ _ _ f (h | h)
    · exact Or.inl h
    · right; subst h; rfl
  inDeg_smul := by
    rintro _ _ _ r f (h | h)
    · exact Or.inl h
    · right; subst h; exact mul_zero r
  inDeg_id _ := Or.inl rfl
  inDeg_comp := by
    rintro _ _ _ _ _ g f (h | h) (h' | h')
    · left; rw [h, h']; rfl
    · right; subst h'; exact mul_zero g
    · right; subst h; exact zero_mul f
    · right; subst h; exact zero_mul f
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg := by intros; rw [signPow_Z2]; exact (one_mul _).symm
  d _ := 0
  d_add _ _ := (add_zero 0).symm
  d_smul r _ := (mul_zero r).symm
  d_d _ := rfl
  d_id _ := rfl
  d_inDeg _ := Or.inr rfl
  d_parity _ := neg_zero.symm
  d_comp g f := by simp

def L1 : Fin 2 → C1.Obj := fun _ => ()
def L2 : Fin 2 → C2.Obj := fun _ => ()

abbrev Λ1 := matDGA C1 L1
abbrev Λ2 := matDGA C2 L2

def h0_12 : H0AlgIso Λ1 Λ2 where
  fwd x := ⟨x.1, fun _ _ => Or.inl rfl, rfl⟩
  bwd y := ⟨y.1, fun _ _ => trivial, rfl⟩
  fwd_resp x₁ x₂ h := by
    obtain ⟨_, y, _, hy⟩ := h
    exact ⟨fun _ _ => Or.inl rfl, Λ2.zero, fun _ _ => Or.inr rfl, hy⟩
  bwd_resp y₁ y₂ h := by
    obtain ⟨_, y, _, hy⟩ := h
    exact ⟨fun _ _ => trivial, Λ1.zero, fun _ _ => trivial, hy⟩
  bwd_fwd x := cob_self Λ1 x.1
  fwd_bwd y := cob_self Λ2 y.1
  map_one := cob_self Λ2 Λ2.one
  map_add x₁ x₂ := cob_self Λ2 (Λ2.add x₁.1 x₂.1)
  map_smul r x := cob_self Λ2 (Λ2.smul r x.1)
  map_mul x₁ x₂ := cob_self Λ2 (Λ2.mul x₁.1 x₂.1)

theorem part3 : ∃ (R : CRing) (C₁ C₂ : DGCategory R) (L₁ : Fin 2 → C₁.Obj) (L₂ : Fin 2 → C₂.Obj)
       (Λ₁ Λ₂ : DGA R),
      Nonempty (IsEndDGA C₁ L₁ Λ₁) ∧
      Nonempty (IsEndDGA C₂ L₂ Λ₂) ∧
      Nonempty (H0AlgIso Λ₁ Λ₂) ∧
      (∀ f : DGAlgHom Λ₁ Λ₂, ¬ IsQuasiIso f) ∧
      (∀ g : DGAlgHom Λ₂ Λ₁, ¬ IsQuasiIso g) := by
  refine ⟨Z2, C1, C2, L1, L2, Λ1, Λ2, ⟨matEnd C1 L1⟩, ⟨matEnd C2 L2⟩, ⟨h0_12⟩, ?_, ?_⟩
  · intro f _
    have h := f.map_inDeg (k := 1) (x := Λ1.one) (fun _ _ => trivial)
    rw [f.map_one] at h
    rcases h 0 0 with h1 | h1
    · exact one_ne_zero h1
    · have h2 : mOne C2 L2 0 0 = (1 : ZMod 2) := mOne_apply_same C2 L2 0
      have h3 : mOne C2 L2 0 0 = (0 : ZMod 2) := h1
      rw [h2] at h3
      exact absurd h3 (by decide : ¬ ((1 : ZMod 2) = 0))
  · intro g hg
    obtain ⟨x, ⟨hx, _⟩, ⟨_, y, _, hy⟩⟩ := (hg 1).1 Λ1.one ⟨fun _ _ => trivial, rfl⟩
    have hx0 : x = Λ2.zero := by
      funext p q
      rcases hx p q with h | h
      · exact absurd h one_ne_zero
      · exact h
    rw [hx0, g.map_zero] at hy
    have h1 := congrFun (congrFun hy 0) 0
    have h2 : mOne C1 L1 0 0 = (1 : ZMod 2) := mOne_apply_same C1 L1 0
    have h3 : (0 : ZMod 2) = 0 + -(show ZMod 2 from mOne C1 L1 0 0) := h1
    have h4 : (0 : ZMod 2) = 0 + -(1 : ZMod 2) := h3.trans (congrArg (fun t : ZMod 2 => 0 + -t) h2)
    exact absurd h4 (by decide)

end Concrete

section Part4

structure D4 where
  a : ZMod 2
  t : ZMod 2
  s : ZMod 2
  w : ZMod 2

theorem D4.ext' {x y : D4} (h1 : x.a = y.a) (h2 : x.t = y.t) (h3 : x.s = y.s)
    (h4 : x.w = y.w) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl

def D4.add (f g : D4) : D4 := ⟨f.a + g.a, f.t + g.t, f.s + g.s, f.w + g.w⟩
def D4.comp (g f : D4) : D4 :=
  ⟨g.a * f.a, g.a * f.t + g.t * f.a, g.a * f.s + g.s * f.a, g.a * f.w + g.w * f.a⟩
def D4.deg (k : Int) (f : D4) : Prop :=
  (k ≠ 0 → f.a = 0 ∧ f.t = 0) ∧ (k ≠ 1 → f.s = 0 ∧ f.w = 0)

def C4 : DGCategory Z2 where
  Obj := Unit
  Hom _ _ := D4
  zero := ⟨0, 0, 0, 0⟩
  add := D4.add
  neg f := ⟨-f.a, -f.t, -f.s, -f.w⟩
  smul r f := ⟨(show ZMod 2 from r) * f.a, (show ZMod 2 from r) * f.t,
    (show ZMod 2 from r) * f.s, (show ZMod 2 from r) * f.w⟩
  add_assoc := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  add_comm := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  zero_add := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  add_neg := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  smul_add := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  add_smul := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  mul_smul := by intros; apply D4.ext' <;> ring
  one_smul := by intros; apply D4.ext' <;> ring
  id _ := ⟨1, 0, 0, 0⟩
  comp := D4.comp
  comp_assoc := by intros; apply D4.ext' <;> simp only [D4.comp] <;> ring
  id_comp := by intros; apply D4.ext' <;> simp only [D4.comp] <;> ring
  comp_id := by intros; apply D4.ext' <;> simp only [D4.comp] <;> ring
  comp_add := by intros; apply D4.ext' <;> simp only [D4.comp, D4.add] <;> ring
  add_comp := by intros; apply D4.ext' <;> simp only [D4.comp, D4.add] <;> ring
  comp_smul := by intros; apply D4.ext' <;> simp only [D4.comp] <;> ring
  smul_comp := by intros; apply D4.ext' <;> simp only [D4.comp] <;> ring
  InDeg k f := D4.deg k f
  inDeg_zero _ := ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  inDeg_add := by
    rintro _ _ k f g ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨e1, e2⟩ := h1 hk; obtain ⟨e3, e4⟩ := h3 hk
      simp only [D4.add, e1, e2, e3, e4, add_zero, and_self]
    · obtain ⟨e1, e2⟩ := h2 hk; obtain ⟨e3, e4⟩ := h4 hk
      simp only [D4.add, e1, e2, e3, e4, add_zero, and_self]
  inDeg_neg := by
    rintro _ _ k f ⟨h1, h2⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨e1, e2⟩ := h1 hk
      simp only [e1, e2, neg_zero, and_self]
    · obtain ⟨e1, e2⟩ := h2 hk
      simp only [e1, e2, neg_zero, and_self]
  inDeg_smul := by
    rintro _ _ k r f ⟨h1, h2⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨e1, e2⟩ := h1 hk
      simp only [e1, e2, mul_zero, and_self]
    · obtain ⟨e1, e2⟩ := h2 hk
      simp only [e1, e2, mul_zero, and_self]
  inDeg_id _ := ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩
  inDeg_comp := by
    rintro _ _ _ k l g f ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · by_cases hk0 : k = 0
      · obtain ⟨e1, e2⟩ := h3 (by omega)
        simp only [D4.comp, e1, e2, mul_zero, add_zero, and_self]
      · obtain ⟨e1, e2⟩ := h1 hk0
        simp only [D4.comp, e1, e2, zero_mul, add_zero, and_self]
    · by_cases hl1 : l = 1
      · obtain ⟨e1, e2⟩ := h3 (by omega)
        obtain ⟨e3, e4⟩ := h1 (by omega)
        simp only [D4.comp, e1, e2, e3, e4, mul_zero, zero_mul, add_zero, and_self]
      · obtain ⟨e1, e2⟩ := h4 hl1
        by_cases hk1 : k = 1
        · obtain ⟨e3, e4⟩ := h3 (by omega)
          simp only [D4.comp, e1, e2, e3, e4, mul_zero, add_zero, and_self]
        · obtain ⟨e3, e4⟩ := h2 hk1
          simp only [D4.comp, e1, e2, e3, e4, mul_zero, zero_mul, add_zero, and_self]
  parity f := f
  parity_add _ _ := rfl
  parity_smul _ _ := rfl
  parity_parity _ := rfl
  parity_id _ := rfl
  parity_comp _ _ := rfl
  parity_inDeg := by
    intros; rw [signPow_Z2]; apply D4.ext' <;> exact (one_mul _).symm
  d f := ⟨0, 0, f.t, 0⟩
  d_add := by intros; apply D4.ext' <;> simp only [D4.add] <;> ring
  d_smul := by intros; apply D4.ext' <;> ring
  d_d _ := rfl
  d_id _ := rfl
  d_inDeg := by
    rintro _ _ k f ⟨h1, _⟩
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun hk => ⟨(h1 (by omega)).2, rfl⟩⟩
  d_parity := by intros; apply D4.ext' <;> exact (z2_neg _).symm
  d_comp := by intros; apply D4.ext' <;> simp only [D4.comp, D4.add] <;> ring

def L4 : Fin 2 → C4.Obj := fun _ => ()

abbrev Λ4 := matDGA C4 L4

def T4 (i j : Fin 2) : C4.Hom (L4 i) (L4 j) := (⟨0, 1, 0, 0⟩ : D4)
def O4 (i j : Fin 2) : C4.Hom (L4 i) (L4 j) := (⟨1, 0, 0, 0⟩ : D4)
def W4 (i j : Fin 2) : C4.Hom (L4 i) (L4 j) := (⟨0, 0, 0, 1⟩ : D4)

theorem part4 : ∃ (R : CRing) (C : DGCategory R) (L : Fin 2 → C.Obj) (Λ : DGA R)
      (hΛ : IsEndDGA C L Λ),
      (∃ x, Λ.InDeg 0 x ∧ Λ.d x ≠ Λ.zero) ∧
      (∃ x y, Λ.InDeg 0 x ∧ Λ.InDeg 0 y ∧ Λ.mul x y ≠ Λ.mul y x) ∧
      (∃ x, IsCocycle Λ 0 x ∧ ¬ IsCoboundary Λ 0 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x) ∧
      (∃ x, IsCocycle Λ 1 x ∧ ¬ IsCoboundary Λ 1 x ∧
        Λ.mul (hΛ.idems.e ⟨1, Nat.lt_succ_self 1⟩)
          (Λ.mul x (hΛ.idems.e ⟨0, Nat.zero_lt_succ 1⟩)) = x) := by
  refine ⟨Z2, C4, L4, Λ4, matEnd C4 L4, ?_, ?_, ?_, ?_⟩
  · refine ⟨single C4 L4 0 0 (T4 0 0),
      single_inDeg C4 L4 0 0 0 (T4 0 0) ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩, fun h => ?_⟩
    have h1 := congrArg D4.s (congrFun (congrFun h 0) 0)
    have h2 : C4.d (single C4 L4 0 0 (T4 0 0) 0 0) = C4.d (T4 0 0) := by rw [single_same]
    have h3 : (C4.d (single C4 L4 0 0 (T4 0 0) 0 0)).s = 0 := h1
    rw [h2] at h3
    exact absurd h3 (by decide)
  · refine ⟨single C4 L4 1 1 (C4.id (L4 1)), single C4 L4 0 1 (O4 0 1),
      single_inDeg C4 L4 0 1 1 _ (C4.inDeg_id _),
      single_inDeg C4 L4 0 0 1 (O4 0 1) ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩, fun h => ?_⟩
    have e1 : Λ4.mul (single C4 L4 1 1 (C4.id (L4 1))) (single C4 L4 0 1 (O4 0 1)) =
        single C4 L4 0 1 (C4.comp (C4.id (L4 1)) (O4 0 1)) := mMul_single C4 L4 0 1 1 _ _
    have e2 : Λ4.mul (single C4 L4 0 1 (O4 0 1)) (single C4 L4 1 1 (C4.id (L4 1))) = 0 :=
      mMul_single_ne C4 L4 1 0 1 1 _ _ (by decide)
    rw [e1, e2, C4.id_comp] at h
    have h1 := congrArg D4.a (congrFun (congrFun h 0) 1)
    rw [single_same] at h1
    exact absurd h1 (by decide)
  · refine ⟨single C4 L4 0 1 (O4 0 1), ⟨single_inDeg C4 L4 0 0 1 (O4 0 1)
      ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩, ?_, ?_⟩
    · funext p q
      show C4.d (single C4 L4 0 1 (O4 0 1) p q) = 0
      rw [single_map C4 L4 (fun f => C4.d f) (d_zero' C4)]
      exact congrFun (congrFun (single_zero C4 L4 0 1) p) q
    · rintro ⟨_, y, _, hy⟩
      have h1 := congrArg D4.a (congrFun (congrFun hy 0) 1)
      rw [single_same] at h1
      have h2 : (1 : ZMod 2) = 0 := h1.symm
      exact absurd h2 (by decide)
    · show mMul C4 L4 (single C4 L4 1 1 (C4.id (L4 1)))
        (mMul C4 L4 (single C4 L4 0 1 (O4 0 1)) (single C4 L4 0 0 (C4.id (L4 0)))) = _
      rw [mMul_single, mMul_single, C4.id_comp, C4.comp_id]
  · refine ⟨single C4 L4 0 1 (W4 0 1), ⟨single_inDeg C4 L4 1 0 1 (W4 0 1)
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩, ?_⟩, ?_, ?_⟩
    · funext p q
      show C4.d (single C4 L4 0 1 (W4 0 1) p q) = 0
      rw [single_map C4 L4 (fun f => C4.d f) (d_zero' C4)]
      exact congrFun (congrFun (single_zero C4 L4 0 1) p) q
    · rintro ⟨_, y, _, hy⟩
      have h1 := congrArg D4.w (congrFun (congrFun hy 0) 1)
      rw [single_same] at h1
      have h2 : (1 : ZMod 2) = 0 := h1.symm
      exact absurd h2 (by decide)
    · show mMul C4 L4 (single C4 L4 1 1 (C4.id (L4 1)))
        (mMul C4 L4 (single C4 L4 0 1 (W4 0 1)) (single C4 L4 0 0 (C4.id (L4 0)))) = _
      rw [mMul_single, mMul_single, C4.id_comp, C4.comp_id]

end Part4

end OMA.X155MO258339

theorem OMA.solution : type_of% @OMA.S_mo_258339.main :=
  ⟨fun _ _ Q => ⟨OMA.X155MO258339.freeDGA Q, ⟨OMA.X155MO258339.freeIsFree Q⟩⟩,
    fun _ C _ L => OMA.X155MO258339.part2 C L, OMA.X155MO258339.part3,
    OMA.X155MO258339.part4⟩


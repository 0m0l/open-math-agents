import OMAStatements.S_mo_512737
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_512737

namespace CobProof

section Paths
variable {C : SmallCat} {A B D E : C.Obj}

abbrev cls (p : ZigZag C A B) : Pi1 C A B := Quot.mk _ p

lemma assoc (r : Pi1 C D E) (q : Pi1 C B D) (p : Pi1 C A B) :
    pi1Comp (pi1Comp r q) p = pi1Comp r (pi1Comp q p) := by
  induction r using Quot.ind with | _ r =>
  induction q using Quot.ind with | _ q =>
  induction p using Quot.ind with | _ p =>
  change cls (zzComp (zzComp r q) p) = cls (zzComp r (zzComp q p))
  apply congrArg cls
  induction r <;> simp_all [zzComp]

lemma lid (p : Pi1 C A B) : pi1Comp (pi1Id C B) p = p := by
  induction p using Quot.ind with | _ p => rfl

lemma rid (p : Pi1 C A B) : pi1Comp p (pi1Id C A) = p := by
  induction p using Quot.ind with | _ p =>
  change cls (zzComp p (.nil A)) = cls p
  apply congrArg cls
  induction p <;> simp_all [zzComp]

lemma edgeId (X : C.Obj) : pi1OfHom (C.id X) = pi1Id C X :=
  Quot.sound (Pi1Rel.id_elim (.nil X))

lemma edgeComp (g : C.Hom B D) (f : C.Hom A B) :
    pi1OfHom (C.comp g f) = pi1Comp (pi1OfHom g) (pi1OfHom f) :=
  Quot.sound (Pi1Rel.comp_law g f (.nil A))

lemma fw (f : C.Hom B D) (p : ZigZag C A B) :
    cls (.fwd f p) = pi1Comp (pi1OfHom f) (cls p) := rfl

lemma bw (f : C.Hom D B) (p : ZigZag C A B) :
    cls (.bwd f p) = pi1Comp (pi1Inv (pi1OfHom f)) (cls p) := rfl

lemma leftE (f : C.Hom A B) (p : Pi1 C D A) :
    pi1Comp (pi1Inv (pi1OfHom f)) (pi1Comp (pi1OfHom f) p) = p := by
  induction p using Quot.ind with | _ p => exact Quot.sound (Pi1Rel.invL f p)

lemma rightE (f : C.Hom A B) (p : Pi1 C D B) :
    pi1Comp (pi1OfHom f) (pi1Comp (pi1Inv (pi1OfHom f)) p) = p := by
  induction p using Quot.ind with | _ p => exact Quot.sound (Pi1Rel.invR f p)

lemma cancel (f : C.Hom B D) {p q : Pi1 C A B}
    (h : pi1Comp (pi1OfHom f) p = pi1Comp (pi1OfHom f) q) : p = q := by
  simpa only [leftE] using congrArg (pi1Comp (pi1Inv (pi1OfHom f))) h

lemma leftInv (p : Pi1 C A B) : pi1Comp (pi1Inv p) p = pi1Id C A := by
  induction p using Quot.ind with | _ p =>
  induction p with
  | nil => rfl
  | fwd f p ih =>
    change pi1Comp (pi1Comp (pi1Inv (cls p)) (pi1Inv (pi1OfHom f)))
      (cls (.fwd f p)) = _
    rw [fw, assoc, leftE]
    exact ih
  | bwd f p ih =>
    change pi1Comp (pi1Comp (pi1Inv (cls p)) (pi1OfHom f)) (cls (.bwd f p)) = _
    rw [bw, assoc, rightE]
    exact ih

end Paths

local instance loops (C : SmallCat) (A : C.Obj) : Group (Pi1 C A A) where
  mul := pi1Comp
  one := pi1Id C A
  inv := pi1Inv
  mul_assoc := assoc
  one_mul := lid
  mul_one := rid
  inv_mul_cancel := leftInv

section Tensor
variable (C : StrictMonCat)
abbrev P (X Y : C.Obj) := Pi1 C.toSmallCat X Y

def move {A B A' B' : C.Obj} (h : A = A') (k : B = B') (p : P C A B) : P C A' B' :=
  h ▸ k ▸ p

lemma moveComp {A B D A' B' D' : C.Obj} (h : A = A') (k : B = B') (l : D = D')
    (p : P C B D) (q : P C A B) :
    move C h l (pi1Comp p q) = pi1Comp (move C k l p) (move C h k q) := by
  cases h; cases k; cases l; rfl

lemma moveEdge {A B A' B' : C.Obj} (h : A = A') (k : B = B') (f : C.Hom A B) :
    move C h k (pi1OfHom f) = pi1OfHom (C.toSmallCat.homCast h k f) := by
  cases h; cases k; rfl

lemma moveInv {A B A' B' : C.Obj} (h : A = A') (k : B = B') (p : P C A B) :
    move C k h (pi1Inv p) = pi1Inv (move C h k p) := by
  cases h; cases k; rfl

lemma moveId {A B : C.Obj} (h : A = B) :
    move C h h (pi1Id _ A) = pi1Id _ B := by
  cases h; rfl

lemma interchange {A B D E : C.Obj} (f : C.Hom A B) (g : C.Hom D E) :
    C.comp (C.tensorHom f (C.id E)) (C.tensorHom (C.id A) g) = C.tensorHom f g ∧
    C.comp (C.tensorHom (C.id B) g) (C.tensorHom f (C.id D)) = C.tensorHom f g := by
  simp only [← C.tensor_comp, C.id_comp, C.comp_id, and_self]

lemma tensorPath {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    ∃ t : ∀ X, P C (C.tensorObj A X) (C.tensorObj B X),
      move C (C.tensor_unit A) (C.tensor_unit B) (t C.unit) = cls p ∧
      ∀ {X Y} (g : C.Hom X Y),
        pi1Comp (t Y) (pi1OfHom (C.tensorHom (C.id A) g)) =
        pi1Comp (pi1OfHom (C.tensorHom (C.id B) g)) (t X) := by
  induction p with
  | nil =>
    refine ⟨fun _ => pi1Id _ _, moveId C _, ?_⟩
    intro X Y g
    rw [lid, rid]
  | @fwd B D f p ih =>
    obtain ⟨t, ht, nt⟩ := ih
    refine ⟨fun X => pi1Comp (pi1OfHom (C.tensorHom f (C.id X))) (t X), ?_, ?_⟩
    · rw [moveComp C _ (C.tensor_unit B), ht, moveEdge, C.tensor_unit_hom, fw]
    · intro X Y g
      rw [assoc, nt, ← assoc, ← edgeComp, (interchange C f g).1,
        ← assoc, ← edgeComp, (interchange C f g).2]
  | @bwd B D f p ih =>
    obtain ⟨t, ht, nt⟩ := ih
    refine ⟨fun X => pi1Comp (pi1Inv (pi1OfHom (C.tensorHom f (C.id X)))) (t X), ?_, ?_⟩
    · rw [moveComp C _ (C.tensor_unit B), ht, moveInv, moveEdge, C.tensor_unit_hom, bw]
    · intro X Y g
      apply cancel (C.tensorHom f (C.id Y))
      rw [assoc, rightE, nt, ← assoc, ← edgeComp, (interchange C f g).1,
        ← (interchange C f g).2, edgeComp, assoc, rightE]

lemma central (t : ∀ X, P C X X)
    (nt : ∀ {X Y} (g : C.Hom X Y),
      pi1Comp (t Y) (pi1OfHom g) = pi1Comp (pi1OfHom g) (t X))
    {A B : C.Obj} (q : P C A B) :
    pi1Comp (t B) q = pi1Comp q (t A) := by
  induction q using Quot.ind with | _ q =>
  induction q with
  | nil => change pi1Comp _ (pi1Id _ A) = pi1Comp (pi1Id _ A) _; rw [lid, rid]
  | fwd f p ih =>
    change pi1Comp _ (cls (.fwd f p)) = pi1Comp (cls (.fwd f p)) _
    rw [fw, ← assoc, nt, assoc, assoc, ih]
  | bwd f p ih =>
    change pi1Comp _ (cls (.bwd f p)) = pi1Comp (cls (.bwd f p)) _
    apply cancel f
    rw [bw, ← assoc, ← nt, assoc, rightE, ← assoc, rightE, ih]

lemma comm (p q : P C C.unit C.unit) : pi1Comp p q = pi1Comp q p := by
  induction p using Quot.ind with | _ p =>
  obtain ⟨t, ht, nt⟩ := tensorPath C p
  change pi1Comp (cls p) q = pi1Comp q (cls p)
  rw [← ht]
  apply central C (fun X => move C (C.unit_tensor X) (C.unit_tensor X) (t X)) _ q
  intro X Y g
  have h := congrArg (move C (C.unit_tensor X) (C.unit_tensor Y)) (nt g)
  rw [moveComp C _ (C.unit_tensor Y), moveComp C _ (C.unit_tensor X),
    moveEdge, C.unit_tensor_hom] at h
  exact h

lemma closed (f g : C.Hom C.unit C.unit) :
    pi1OfHom (C.comp f g) = pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit)
      (C.unit_tensor C.unit) (C.tensorHom f g)) := by
  rw [← moveEdge, ← (interchange C f g).1, edgeComp, edgeComp, moveComp C _ (C.unit_tensor C.unit),
    moveEdge, moveEdge, C.unit_tensor_hom, C.tensor_unit_hom]

abbrev EndU := C.Hom C.unit C.unit
variable (dag : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A)

include dag in
lemma clearDen {A : C.Obj} (p : ZigZag C.toSmallCat C.unit A) :
    ∃ (f : C.Hom C.unit A) (w : EndU C), pi1Comp (cls p) (pi1OfHom w) = pi1OfHom f := by
  induction p with
  | nil => exact ⟨C.id _, C.id _, lid _⟩
  | fwd g p ih =>
    obtain ⟨f,w,h⟩ := ih
    exact ⟨C.comp g f,w, by rw [fw, assoc, h, edgeComp]⟩
  | bwd g p ih =>
    obtain ⟨f,w,h⟩ := ih
    let b := C.comp (dag g) f
    let u := C.comp (dag f) (C.comp g b)
    let v := C.comp (dag f) f
    refine ⟨C.comp b v, C.comp w u, ?_⟩
    apply cancel g
    rw [bw, ← assoc, rightE, edgeComp w, ← assoc, h]
    apply cancel (dag f)
    rw [← assoc, ← edgeComp, edgeComp b, ← assoc (pi1OfHom g), ← assoc (pi1OfHom (dag f)), ← edgeComp g, ← edgeComp (dag f)]
    exact comm C (pi1OfHom v) (pi1OfHom u)

include dag in
lemma fraction (p : P C C.unit C.unit) :
    ∃ f w : EndU C, p = pi1Comp (pi1OfHom f) (pi1Inv (pi1OfHom w)) := by
  induction p using Quot.ind with | _ p =>
  obtain ⟨f,w,h⟩ := clearDen C dag p
  refine ⟨f,w,?_⟩
  change cls p = pi1OfHom f * (pi1OfHom w)⁻¹
  rw [← h]
  exact (mul_inv_cancel_right (cls p) (pi1OfHom w)).symm

include dag in
lemma represent (hi : ∀ w : EndU C, ∃ v : EndU C,
    pi1Comp (pi1OfHom w) (pi1OfHom v) = pi1Id _ C.unit) (p : P C C.unit C.unit) :
    ∃ f : EndU C, p = pi1OfHom f := by
  obtain ⟨f,w,h⟩ := fraction C dag p
  obtain ⟨v,hv⟩ := hi w
  refine ⟨C.comp f v, ?_⟩
  have he : pi1Inv (pi1OfHom w) = pi1OfHom v := by
    rw [← rid (pi1Inv _), ← hv, leftE]
  rw [h, he, edgeComp]

end Tensor

abbrev Path (a b : Nat) := Pi1 cob2Cat.toSmallCat a b
abbrev mk {a b : Nat} (e : Cob2Expr a b) : cob2Cat.Hom a b := Quot.mk _ e
abbrev edge {a b : Nat} (e : Cob2Expr a b) : Path a b := pi1OfHom (mk e)

open Cob2Expr

variable {a b c d : Nat}

lemma eqEdge {x y : Cob2Expr a b} (h : Cob2Rel x y) : edge x = edge y :=
  congrArg (fun f : cob2Cat.Hom a b => pi1OfHom f) (Quot.sound h)

lemma seq (x : Cob2Expr b c) (y : Cob2Expr a b) :
    edge (comp x y) = pi1Comp (edge x) (edge y) := edgeComp (mk x) (mk y)

lemma eid (a : Nat) : edge (.id a) = pi1Id cob2Cat.toSmallCat a :=
  edgeId (C := cob2Cat.toSmallCat) a

def cups : (n : Nat) → Cob2Expr 0 n
  | 0 => .id 0
  | n+1 => tensor (cups n) cup

lemma cups_add (a b : Nat) : Cob2Rel (tensor (cups a) (cups b)) (cups (a+b)) := by
  induction b with
  | zero => exact Cob2Rel.tensor_unit_hom _
  | succ b ih =>
    exact .trans (.symm (Cob2Rel.tensor_assoc (cups a) (cups b) cup))
      (.congrTensor ih (.refl _))

lemma cups1 : Cob2Rel (cups 1) cup := Cob2Rel.unit_tensor_hom _

lemma castMid (h : b = d) (x : Cob2Expr b c) (y : Cob2Expr a b) :
    comp (x.cast h rfl) (y.cast rfl h) = comp x y := by
  cases h; rfl

lemma split1 (x : Cob2Expr 0 a) (y : Cob2Expr 0 b) :
    edge (tensor x y) = pi1Comp (edge (tensor (.id a) y)) (edge x) := by
  erw [← seq]
  apply eqEdge
  refine .trans ?_ (.congrComp (.refl _) (Cob2Rel.tensor_unit_hom x))
  exact .trans (.congrTensor (.symm (.id_comp x)) (.symm (.comp_id y))) (.tensor_comp ..)

lemma split2 (x : Cob2Expr 0 a) (y : Cob2Expr 0 b) :
    edge (tensor x y) =
      pi1Comp (edge ((tensor x (.id b)).cast (Nat.zero_add b) rfl)) (edge y) := by
  erw [← seq]
  apply eqEdge
  refine .trans ?_ (.congrComp (.refl _) (Cob2Rel.unit_tensor_hom y))
  erw [castMid]
  exact .trans (.congrTensor (.symm (.comp_id x)) (.symm (.id_comp y))) (.tensor_comp ..)

local instance sphereGroup : Group (Path 0 0) := loops cob2Cat.toSmallCat cob2Cat.unit

def S : Path 0 0 := pi1OfHom s2Cob

lemma powers (m n : Int) :
    pi1Comp (S ^ m) (S ^ n) = S ^ (m+n) := (zpow_add S m n).symm

def Normal (x : Cob2Expr a b) (n : Int) : Prop :=
  pi1Comp (edge x) (edge (cups a)) = pi1Comp (edge (cups b)) (S ^ n)

lemma normalComp {x : Cob2Expr b c} {y : Cob2Expr a b} {i j : Int}
    (hx : Normal x i) (hy : Normal y j) : Normal (comp x y) (i+j) := by
  unfold Normal at *
  erw [seq, assoc, hy, ← assoc, hx, assoc, powers]

lemma normalTensor {x : Cob2Expr a b} {y : Cob2Expr c d} {i j : Int}
    (hx : Normal x i) (hy : Normal y j) : Normal (tensor x y) (i+j) := by
  have hx' : edge (comp x (cups a)) = pi1Comp (edge (cups b)) (S ^ i) :=
    (seq _ _).trans hx
  have hy' : edge (comp y (cups c)) = pi1Comp (edge (cups d)) (S ^ j) :=
    (seq _ _).trans hy
  unfold Normal
  erw [← eqEdge (cups_add a c), ← seq, ← eqEdge (.tensor_comp x (cups a) y (cups c)),
    split1, hx', ← assoc, ← split1, split2, hy', ← assoc, ← split2,
    eqEdge (cups_add b d), assoc, powers, Int.add_comm j i]

lemma pzero : S ^ (0 : Int) = pi1Id cob2Cat.toSmallCat (0 : Nat) := zpow_zero S

lemma normalId (a : Nat) : Normal (.id a) 0 := by
  unfold Normal
  erw [eid, pzero, lid]

lemma normalCup : Normal cup 0 := by
  unfold Normal
  erw [eqEdge cups1, pzero, show cups 0 = .id 0 from rfl, eid]

lemma normalCap : Normal cap 1 := by
  unfold Normal
  erw [eqEdge cups1, show cups 0 = .id 0 from rfl, eid, lid, zpow_one, ← seq]
  rfl

lemma normalPair : Normal pair 0 := by
  have h : Normal (tensor cup (.id 1)) 0 := normalTensor normalCup (normalId 1)
  have he : edge (comp pair (tensor cup (.id 1))) = edge (.id 1) :=
    eqEdge Cob2Rel.unit_law
  unfold Normal at *
  erw [pzero, rid] at h
  erw [pzero, rid, ← h, ← assoc, ← seq, he, eid, lid]

lemma normalCopair : Normal copair (-1) := by
  have h : Normal (tensor cap (.id 1)) 1 := normalTensor normalCap (normalId 1)
  have he : edge (comp (tensor cap (.id 1)) copair) = edge (.id 1) :=
    eqEdge Cob2Rel.counit_law
  unfold Normal at *
  apply cancel (mk (tensor cap (.id 1)))
  change pi1Comp (edge (tensor cap (.id 1))) _ = pi1Comp (edge (tensor cap (.id 1))) _
  erw [← assoc, ← seq, he, eid, lid, ← assoc, h, assoc, powers,
    show (1 : Int) + -1 = 0 from rfl, pzero, rid]

lemma normalExpr (x : Cob2Expr a b) :
    ∃ i : Int, Normal x i ∧ 2*i = chiExpr x + a - b := by
  induction x with
  | id n => exact ⟨0, normalId n, by simp [chiExpr]⟩
  | cup => exact ⟨0, normalCup, rfl⟩
  | cap => exact ⟨1, normalCap, rfl⟩
  | pair => exact ⟨0, normalPair, rfl⟩
  | copair => exact ⟨-1, normalCopair, rfl⟩
  | comp x y hx hy =>
    obtain ⟨i,hi,ei⟩ := hx
    obtain ⟨j,hj,ej⟩ := hy
    exact ⟨i+j, normalComp hi hj, by rw [chiExpr]; omega⟩
  | tensor x y hx hy =>
    obtain ⟨i,hi,ei⟩ := hx
    obtain ⟨j,hj,ej⟩ := hy
    exact ⟨i+j, normalTensor hi hj, by rw [chiExpr]; omega⟩

lemma chiCast {a' b' : Nat} (h : a = a') (k : b = b') (x : Cob2Expr a b) :
    chiExpr (x.cast h k) = chiExpr x := by
  cases h; cases k; rfl

lemma chiRel {x y : Cob2Expr a b} (h : Cob2Rel x y) : chiExpr x = chiExpr y := by
  induction h <;> (try simp only [chiCast, chiExpr]) <;> omega

def weight (f : cob2Cat.Hom a b) : Int :=
  Quot.lift (@chiExpr a b) (fun _ _ h => chiRel h) f

lemma weightComp {a b c : cob2Cat.Obj} (g : cob2Cat.Hom b c) (f : cob2Cat.Hom a b) :
    weight (cob2Cat.comp g f) = weight g + weight f := by
  induction g using Quot.ind with | _ g =>
  induction f using Quot.ind with | _ f => rfl

def count : {a b : cob2Cat.Obj} → ZigZag cob2Cat.toSmallCat a b → Int
  | _, _, .nil _ => 0
  | _, _, .fwd f p => weight f + count p
  | _, _, .bwd f p => count p - weight f

lemma countRel {a b : cob2Cat.Obj} {x y : ZigZag cob2Cat.toSmallCat a b}
    (h : Pi1Rel cob2Cat.toSmallCat x y) : count x = count y := by
  have hid (n : cob2Cat.Obj) : weight (cob2Cat.id n) = 0 := rfl
  induction h <;> (try simp only [count, hid, weightComp]) <;> omega

def total (p : Path a b) : Int :=
  Quot.lift count (fun _ _ h => countRel h) p

lemma countComp {a b c : cob2Cat.Obj} (q : ZigZag cob2Cat.toSmallCat b c) (p : ZigZag cob2Cat.toSmallCat a b) :
    count (zzComp q p) = count q + count p := by
  induction q <;> (try simp only [zzComp, count]) <;> omega

lemma totalComp (q : Path b c) (p : Path a b) :
    total (pi1Comp q p) = total q + total p := by
  induction q using Quot.ind with | _ q =>
  induction p using Quot.ind with | _ p => exact countComp q p

lemma normalHom (f : cob2Cat.Hom a b) :
    ∃ i : Int, pi1Comp (pi1OfHom f) (edge (cups a)) = pi1Comp (edge (cups b)) (S ^ i) ∧
      2*i = weight f + a - b := by
  induction f using Quot.ind with | _ x => exact normalExpr x

abbrev ic (n : Nat) : Int := n

lemma normalPath {a b : cob2Cat.Obj} (p : ZigZag cob2Cat.toSmallCat a b) :
    ∃ i : Int, pi1Comp (cls p) (edge (cups a)) = pi1Comp (edge (cups b)) (S ^ i) ∧
      2*i = count p + ic a - ic b := by
  induction p with
  | nil =>
    refine ⟨0, ?_, by rw [count]; unfold ic at *; omega⟩
    change pi1Comp (pi1Id _ _) _ = _
    erw [pzero, lid]
  | fwd f p ih =>
    obtain ⟨i,hi,ei⟩ := ih
    obtain ⟨j,hj,ej⟩ := normalHom f
    refine ⟨j+i, ?_, by rw [count]; unfold ic at *; omega⟩
    erw [fw, assoc, hi, ← assoc, hj, assoc, powers]
  | bwd f p ih =>
    obtain ⟨i,hi,ei⟩ := ih
    obtain ⟨j,hj,ej⟩ := normalHom f
    refine ⟨i-j, ?_, by rw [count]; unfold ic at *; omega⟩
    apply cancel f
    erw [bw, ← assoc, rightE, hi, ← assoc, hj, assoc, powers, show j + (i-j) = i by omega]

def phi (p : Path 0 0) : Int := total p / 2

lemma classify (p : Path 0 0) : p = S ^ (phi p) ∧ 2 * phi p = total p := by
  induction p using Quot.ind with | _ p =>
  obtain ⟨i,hi,ei⟩ := normalPath p
  change 2*i = count p + ((0 : Nat) : Int) - (0 : Nat) at ei
  change cls p = S ^ (count p / 2) ∧ 2 * (count p / 2) = count p
  erw [show cups 0 = .id 0 from rfl, eid, rid, lid] at hi
  rw [show count p / 2 = i by omega]
  exact ⟨hi, by omega⟩

lemma phiAdd (p q : Path 0 0) : phi (pi1Comp p q) = phi p + phi q := by
  have hp := (classify p).2
  have hq := (classify q).2
  have h := (classify (pi1Comp p q)).2
  rw [totalComp] at h
  omega

lemma inj (p q : Path 0 0) (h : phi p = phi q) : p = q :=
  (classify p).1.trans ((congrArg (fun n : Int => S ^ n) h).trans (classify q).1.symm)

lemma chiPhi (x : Cob2Expr 0 0) : 2 * phi (edge x) = chiExpr x := by
  rw [(classify (edge x)).2]
  change count (.fwd (mk x) (.nil _)) = chiExpr x
  erw [count, count, Int.add_zero]
  rfl

lemma chiHandle (n : Nat) : chiExpr (handlePow n) = -2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [handlePow, chiExpr, ih, chiExpr, chiExpr, chiExpr]
    omega

lemma genus (n : Nat) : phi (pi1OfHom (genusSurf n)) = 1 - Int.ofNat n := by
  have h := chiPhi (comp cap (comp (handlePow n) cup))
  rw [chiExpr, chiExpr, chiHandle, chiExpr, chiExpr] at h
  change phi (edge (comp cap (comp (handlePow n) cup))) = 1 - (n : Int)
  omega

lemma sphere : phi (pi1OfHom s2Cob) = 1 := by
  have h := chiPhi (comp cap cup)
  rw [chiExpr, chiExpr, chiExpr] at h
  change phi (edge (comp cap cup)) = 1
  omega

lemma phiId : phi (pi1Id cob2Cat.toSmallCat cob2Cat.unit) = 0 := by
  have h := phiAdd (pi1Id cob2Cat.toSmallCat cob2Cat.unit) S
  erw [lid] at h
  omega

lemma positive (n : Nat) : ∃ f : EndU cob2Cat, phi (pi1OfHom f) = n := by
  induction n with
  | zero =>
    refine ⟨cob2Cat.id _, ?_⟩
    erw [edgeId]
    exact phiId
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨cob2Cat.comp f s2Cob, ?_⟩
    erw [edgeComp, phiAdd, h, sphere]
    omega

lemma allInts (k : Int) : ∃ f : EndU cob2Cat, phi (pi1OfHom f) = k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨f,h⟩ := positive k.toNat
    exact ⟨f, by omega⟩
  · refine ⟨genusSurf (1-k).toNat, ?_⟩
    rw [genus]
    change 1 - ((1-k).toNat : Int) = k
    omega

lemma torus : phi (pi1OfHom (genusSurf 1)) = 0 := (genus 1).trans rfl

lemma two : pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob) =
    pi1Id cob2Cat.toSmallCat cob2Cat.unit := by
  apply inj
  erw [phiAdd, genus, sphere, phiId]
  rfl

end CobProof

open CobProof

theorem OMA.solution : type_of% @OMA.S_mo_512737.main := by
  refine ⟨fun C => ⟨comm C, closed C⟩,
    fun C dag => ⟨fraction C dag, represent C dag⟩,
    inj _ _ (torus.trans phiId.symm), two, ?_,
    phi, phiAdd, inj, ?_, sphere, torus, genus, chiPhi⟩
  · intro p
    obtain ⟨f,h⟩ := allInts (phi p)
    exact ⟨f, inj _ _ h.symm⟩
  · intro k
    obtain ⟨f,h⟩ := allInts k
    exact ⟨pi1OfHom f, h⟩

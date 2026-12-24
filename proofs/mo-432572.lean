import OMAStatements.S_mo_432572
import Mathlib

-- Problem: mo-432572
-- Upstream: https://mathoverflow.net/questions/432572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_432572
namespace OMA.Aux_mo_432572
variable {C D : LexCat}

structure PF (C D : LexCat) where
  obj : C.toCat.Obj → D.toCat.Obj
  map : ∀ {X Y}, C.toCat.Hom X Y → D.toCat.Hom (obj X) (obj Y)
  mi : ∀ X, map (C.toCat.id X) = D.toCat.id _
  mc : ∀ {X Y Z} (f : C.toCat.Hom X Y) (g : C.toCat.Hom Y Z),
    map (C.toCat.comp f g) = D.toCat.comp (map f) (map g)
  unit : D.toCat.Hom D.term (obj C.term)
  uniq : ∀ {W} (p q : D.toCat.Hom W (obj C.term)), p = q
  pair : ∀ {W X Y}, D.toCat.Hom W (obj X) → D.toCat.Hom W (obj Y) →
    D.toCat.Hom W (obj (binProd C X Y))
  fst : ∀ {W X Y} (p : D.toCat.Hom W (obj X)) (q : D.toCat.Hom W (obj Y)),
    D.toCat.comp (pair p q) (map (prodProj1 C X Y)) = p
  snd : ∀ {W X Y} (p : D.toCat.Hom W (obj X)) (q : D.toCat.Hom W (obj Y)),
    D.toCat.comp (pair p q) (map (prodProj2 C X Y)) = q
  ext : ∀ {W X Y} (p q : D.toCat.Hom W (obj (binProd C X Y))),
    D.toCat.comp p (map (prodProj1 C X Y)) = D.toCat.comp q (map (prodProj1 C X Y)) →
    D.toCat.comp p (map (prodProj2 C X Y)) = D.toCat.comp q (map (prodProj2 C X Y)) → p = q

namespace PF
variable (F : PF C D) {X Y Z W : C.toCat.Obj}

def cmp (X Y : C.toCat.Obj) :=
  F.pair (prodProj1 D (F.obj X) (F.obj Y)) (prodProj2 D (F.obj X) (F.obj Y))

theorem cancel {T : D.toCat.Obj} (p q : D.toCat.Hom (binProd D (F.obj X) (F.obj Y)) T)
    (h : D.toCat.comp (prodPair D (F.map (prodProj1 C X Y)) (F.map (prodProj2 C X Y))) p =
      D.toCat.comp (prodPair D (F.map (prodProj1 C X Y)) (F.map (prodProj2 C X Y))) q) : p = q := by
  let k := prodPair D (F.map (prodProj1 C X Y)) (F.map (prodProj2 C X Y))
  have e : D.toCat.comp (F.cmp X Y) k = D.toCat.id _ := by
    apply D.pbLift_unique (D.toTerm _) (D.toTerm _)
    · rw [D.toCat.comp_assoc, D.toCat.id_left]
      unfold k prodPair cmp
      rw [D.pbLift_proj1, F.fst]
    · rw [D.toCat.comp_assoc, D.toCat.id_left]
      unfold k prodPair cmp
      rw [D.pbLift_proj2, F.snd]
  change D.toCat.comp k p = D.toCat.comp k q at h
  simpa only [← D.toCat.comp_assoc, e, D.toCat.id_left] using
    congrArg (D.toCat.comp (F.cmp X Y)) h

theorem paircomp {T U V S : D.toCat.Obj} (a : D.toCat.Hom T U)
    (b : D.toCat.Hom U V) (c : D.toCat.Hom U S) :
    D.toCat.comp a (prodPair D b c) = prodPair D (D.toCat.comp a b) (D.toCat.comp a c) := by
  apply D.pbLift_unique (D.toTerm _) (D.toTerm _) <;>
    simp only [prodPair, D.toCat.comp_assoc, D.pbLift_proj1, D.pbLift_proj2]

theorem pc (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    D.toCat.comp (prodPair D (F.map p) (F.map q)) (F.cmp X Y) = F.map (prodPair C p q) := by
  apply F.ext
  · rw [D.toCat.comp_assoc, cmp, F.fst, ← F.mc]
    unfold prodPair prodProj1
    rw [D.pbLift_proj1, C.pbLift_proj1]
  · rw [D.toCat.comp_assoc, cmp, F.snd, ← F.mc]
    unfold prodPair prodProj2
    rw [D.pbLift_proj2, C.pbLift_proj2]

theorem tu (X : C.toCat.Obj) :
    D.toCat.comp (D.toTerm (F.obj X)) F.unit = F.map (C.toTerm X) := F.uniq _ _

theorem fp {T U V : D.toCat.Obj} (p : D.toCat.Hom T U) (q : D.toCat.Hom T V) :
    D.toCat.comp (prodPair D p q) (prodProj1 D U V) = p := D.pbLift_proj1 _ _ _ _ _
theorem sp {T U V : D.toCat.Obj} (p : D.toCat.Hom T U) (q : D.toCat.Hom T V) :
    D.toCat.comp (prodPair D p q) (prodProj2 D U V) = q := D.pbLift_proj2 _ _ _ _ _

theorem natpair {T U : D.toCat.Obj} (a : D.toCat.Hom T U)
    (b : D.toCat.Hom U (F.obj X)) (c : D.toCat.Hom U (F.obj Y)) :
    D.toCat.comp a (F.pair b c) = F.pair (D.toCat.comp a b) (D.toCat.comp a c) := by
  apply F.ext <;> simp only [D.toCat.comp_assoc, F.fst, F.snd]

theorem mp (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    F.map (prodPair C p q) = F.pair (F.map p) (F.map q) := by
  rw [← F.pc, cmp, F.natpair, fp, sp]

theorem ac (E : AbGroupObj C) :
    let X := E.carrier
    let A := F.obj X
    let m := D.toCat.comp (F.cmp X X) (F.map E.add)
    let p := prodProj1 D (binProd D A A) A
    let q := prodProj2 D (binProd D A A) A
    D.toCat.comp (prodPair D (D.toCat.comp p m) q) m =
      D.toCat.comp (prodPair D (D.toCat.comp p (prodProj1 D A A))
        (D.toCat.comp (prodPair D (D.toCat.comp p (prodProj2 D A A)) q) m)) m := by
  intro X A m p q
  have h := congrArg (D.toCat.comp (F.pair (D.toCat.comp p (F.cmp X X)) q))
    (congrArg (fun t => F.map t) E.add_assoc)
  dsimp only [m, A, X, p, q, cmp] at h ⊢
  simp only [F.mc, F.mp, ← D.toCat.comp_assoc, F.natpair, F.fst, F.snd,
    fp, sp] at h ⊢
  exact h

def send (E : AbGroupObj C) : AbGroupObj D where
  carrier := F.obj E.carrier
  zero := D.toCat.comp F.unit (F.map E.zero)
  add := D.toCat.comp (F.cmp _ _) (F.map E.add)
  inv := F.map E.inv
  add_assoc := F.ac E
  add_zero_left := by
    rw [← D.toCat.comp_assoc _ F.unit, F.tu, ← F.mc, ← F.mi, ← D.toCat.comp_assoc, F.pc,
      ← F.mc, E.add_zero_left, F.mi]
  add_zero_right := by
    rw [← D.toCat.comp_assoc _ F.unit, F.tu, ← F.mc, ← F.mi, ← D.toCat.comp_assoc, F.pc,
      ← F.mc, E.add_zero_right, F.mi]
  add_inv_left := by
    rw [← F.mi, ← D.toCat.comp_assoc, F.pc, ← F.mc, E.add_inv_left,
      ← D.toCat.comp_assoc, F.tu, F.mc]
  add_comm := by
    apply F.cancel
    simp only [← D.toCat.comp_assoc, paircomp, fp, sp, F.pc, ← F.mc, E.add_comm]

    have e : prodPair C (prodProj1 C E.carrier E.carrier) (prodProj2 C E.carrier E.carrier) =
        C.toCat.id _ := by
      apply C.pbLift_unique (C.toTerm _) (C.toTerm _) <;>
        simp only [prodPair, C.pbLift_proj1, C.pbLift_proj2, C.toCat.id_left]
    rw [e, C.toCat.id_left]

def sendHom {E H : AbGroupObj C} (i : AbGroupHom E H) : AbGroupHom (F.send E) (F.send H) where
  hom := F.map i.hom
  map_zero := by dsimp [send]; rw [D.toCat.comp_assoc, ← F.mc, i.map_zero]
  map_inv := by dsimp [send]; rw [← F.mc, i.map_inv, F.mc]
  map_add := by
    dsimp only [send]
    rw [D.toCat.comp_assoc, ← F.mc, i.map_add]
    simp only [prodMap, F.mc, F.mp, cmp, ← D.toCat.comp_assoc, F.natpair, F.fst, F.snd, fp, sp]

theorem iso {E H : AbGroupObj C} (i : Nonempty (AbGroupIso E H)) :
    Nonempty (AbGroupIso (F.send E) (F.send H)) := by
  obtain ⟨i⟩ := i
  refine ⟨F.sendHom i.toHom, F.sendHom i.invHom, ?_, ?_⟩
  · dsimp only [sendHom, send]; rw [← F.mc, i.left_inv, F.mi]
  · dsimp only [sendHom, send]; rw [← F.mc, i.right_inv, F.mi]
end PF

theorem trivialIso (E : AbGroupObj C)
    (u : ∀ {W} (p q : C.toCat.Hom W E.carrier), p = q) :
    Nonempty (AbGroupIso E (ZeroAbGroup C)) :=
  ⟨⟨C.toTerm _, C.toTerm_unique _ _, C.toTerm_unique _ _, C.toTerm_unique _ _⟩,
    ⟨E.zero, u _ _, u _ _, u _ _⟩, u _ _, C.toTerm_unique _ _⟩

theorem sext {K : Cat} {B : K.Obj} {X Y : SliceObj K B} {p q : SliceHom X Y}
    (h : p.hom = q.hom) : p = q := by
  cases p; cases q; congr

theorem collapse (G : Groupoid) (M : G.toCat.Obj) (E : AbGroupObj (groupoidSliceLexCat G M)) :
    Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M))) := by
  apply trivialIso
  intro W p q
  apply sext
  have h := congrArg (fun t => G.toCat.comp t (G.inv E.carrier.proj))
    (p.comm.trans q.comm.symm)
  simpa only [G.toCat.comp_assoc, G.comp_inv_right, G.toCat.id_right] using h

def direct (F : LexFunctor C D) (B : C.toCat.Obj) :
    PF (sliceLexCat C B) (sliceLexCat D (F.obj B)) where
  obj X := ⟨F.obj X.dom, F.map X.proj⟩
  map p := ⟨F.map p.hom, by rw [← F.map_comp, p.comm]⟩
  mi X := sext (F.map_id X.dom)
  mc p q := sext (F.map_comp p.hom q.hom)
  unit := ⟨D.toCat.id _, by dsimp only [sliceLexCat, sliceCat]; rw [D.toCat.id_left, F.map_id]⟩
  uniq p q := by
    apply sext
    have h := p.comm.trans q.comm.symm
    dsimp only [sliceLexCat, sliceCat] at h
    generalize p.hom = a, q.hom = b at h ⊢
    rw [F.map_id] at h
    exact (D.toCat.id_right a).symm.trans (h.trans (D.toCat.id_right b))
  pair {W X Y} p q :=
    ⟨F.presPbLift X.proj Y.proj p.hom q.hom (p.comm.trans q.comm.symm), by
      dsimp only [binProd, sliceLexCat, sliceCat]
      rw [F.map_comp, ← D.toCat.comp_assoc, F.presPbLift_proj1, p.comm]⟩
  fst {W X Y} p q := sext (F.presPbLift_proj1 X.proj Y.proj p.hom q.hom _)
  snd {W X Y} p q := sext (F.presPbLift_proj2 X.proj Y.proj p.hom q.hom _)
  ext {W X Y} p q h k := sext (F.presPbLift_unique X.proj Y.proj p.hom q.hom
    (congrArg SliceHom.hom h) (congrArg SliceHom.hom k))

structure Adj (K L : LexCat) where
  l : L.toCat.Obj → K.toCat.Obj
  r : K.toCat.Obj → L.toCat.Obj
  down : ∀ {W X}, L.toCat.Hom W (r X) → K.toCat.Hom (l W) X
  up : ∀ {W X}, K.toCat.Hom (l W) X → L.toCat.Hom W (r X)
  du : ∀ {W X} (p : K.toCat.Hom (l W) X), down (up p) = p
  inj : ∀ {W X} (p q : L.toCat.Hom W (r X)), down p = down q → p = q
  nat : ∀ {W X Y} (p : L.toCat.Hom W (r X)) (f : K.toCat.Hom X Y),
    down (L.toCat.comp p (up (K.toCat.comp (down (L.toCat.id (r X))) f))) =
      K.toCat.comp (down p) f

def rightPF (a : Adj C D) : PF C D where
  obj := a.r
  map f := a.up (C.toCat.comp (a.down (D.toCat.id _)) f)
  mi X := by apply a.inj; rw [a.du, C.toCat.id_right]
  mc f g := by apply a.inj; rw [a.nat, a.du, a.du, C.toCat.comp_assoc]
  unit := a.up (C.toTerm _)
  uniq p q := a.inj p q (C.toTerm_unique _ _)
  pair p q := a.up (prodPair C (a.down p) (a.down q))
  fst p q := by apply a.inj; rw [a.nat, a.du, PF.fp]
  snd p q := by apply a.inj; rw [a.nat, a.du, PF.sp]
  ext p q h k := by
    apply a.inj
    apply C.pbLift_unique (C.toTerm _) (C.toTerm _)
    · simpa only [a.nat] using congrArg (fun t => a.down t) h
    · simpa only [a.nat] using congrArg (fun t => a.down t) k

variable {A B : C.toCat.Obj} (f : C.toCat.Hom A B)
abbrev post (W : SliceObj C.toCat A) : SliceObj C.toCat B :=
  ⟨W.dom, C.toCat.comp W.proj f⟩
abbrev pull (X : SliceObj C.toCat B) : SliceObj C.toCat A :=
  ⟨C.pb X.proj f, C.pbProj2 X.proj f⟩
variable {W : SliceObj C.toCat A} {X Y : SliceObj C.toCat B}
def down (p : SliceHom W (pull f X)) : SliceHom (post f W) X :=
  ⟨C.toCat.comp p.hom (C.pbProj1 X.proj f), by
    rw [C.toCat.comp_assoc, C.pbComm, ← C.toCat.comp_assoc]
    exact congrArg (fun t => C.toCat.comp t f) p.comm⟩
def up (p : SliceHom (post f W) X) : SliceHom W (pull f X) :=
  ⟨C.pbLift X.proj f p.hom W.proj p.comm, C.pbLift_proj2 _ _ _ _ _⟩

def base : Adj (sliceLexCat C B) (sliceLexCat C A) where
  l := post f
  r := pull f
  down := down f
  up := up f
  du p := sext (C.pbLift_proj1 _ _ _ _ _)
  inj {W X} p q h := sext (C.pbLift_unique X.proj f p.hom q.hom
    (congrArg SliceHom.hom h) (p.comm.trans q.comm.symm))
  nat p g := by
    apply sext
    dsimp only [sliceLexCat, sliceCat, down, up, pull, post]
    rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.id_left, C.toCat.comp_assoc]

inductive Tree where
  | bit : Bool → Tree
  | node : Tree → Tree → Tree

abbrev Space := Tree → Prop
abbrev El (X : Space) := {t // X t}

def sets : Cat where
  Obj := Space
  Hom X Y := El X → El Y
  id _ x := x
  comp f g x := g (f x)
  id_left _ := rfl
  id_right _ := rfl
  comp_assoc _ _ _ := rfl

section
variable {U V T : Space} (g : El U → El T) (k : El V → El T)
def wedge : Space
  | .bit _ => False
  | .node a b => ∃ (ha : U a) (hb : V b), g ⟨a, ha⟩ = k ⟨b, hb⟩

def splitPair (x : El (wedge g k)) : {p : El U × El V // g p.1 = k p.2} :=
  match x with
  | ⟨.bit _, h⟩ => False.elim h
  | ⟨.node a b, h⟩ => ⟨(⟨a, h.choose⟩, ⟨b, h.choose_spec.choose⟩), h.choose_spec.choose_spec⟩

theorem reconstruct (x : El (wedge g k)) :
    Tree.node (splitPair g k x).val.1.val (splitPair g k x).val.2.val = x.val := by
  match x with
  | ⟨.bit _, h⟩ => exact False.elim h
  | ⟨.node _ _, _⟩ => rfl
end

def one : Space := fun t => t = .bit false
def small : LexCat where
  toCat := sets
  term := one
  toTerm _ _ := ⟨.bit false, rfl⟩
  toTerm_unique p q := by funext x; exact Subtype.ext ((p x).property.trans (q x).property.symm)
  pb g k := wedge g k
  pbProj1 g k x := (splitPair g k x).val.1
  pbProj2 g k x := (splitPair g k x).val.2
  pbComm g k := funext fun x => (splitPair g k x).property
  pbLift _ _ p q h x := ⟨.node (p x).val (q x).val,
    (show ∃ _ _, _ from ⟨(p x).property, (q x).property, congrFun h x⟩)⟩
  pbLift_proj1 _ _ _ _ _ := rfl
  pbLift_proj2 _ _ _ _ _ := rfl
  pbLift_unique g k p q h j := by
    funext x
    apply Subtype.ext
    exact (reconstruct g k (p x)).symm.trans ((congr (congrArg Tree.node
      (congrArg Subtype.val (congrFun h x))) (congrArg Subtype.val (congrFun j x))).trans
      (reconstruct g k (q x)))

def bits : Space
  | .bit _ => True
  | .node _ _ => False
def enc (b : Bool) : El bits := ⟨.bit b, True.intro⟩
def dec : El bits → Bool
  | ⟨.bit b, _⟩ => b
  | ⟨.node _ _, h⟩ => False.elim h

theorem encdec (x : El bits) : enc (dec x) = x := by
  match x with
  | ⟨.bit _, _⟩ => rfl
  | ⟨.node _ _, h⟩ => exact False.elim h

abbrev S := sliceLexCat small small.term
def obj : SliceObj small.toCat small.term := ⟨bits, small.toTerm bits⟩
def plus (x y : El bits) := enc (dec x ^^ dec y)
def addMap : SliceHom (binProd S obj obj) obj :=
  ⟨fun x => plus ((prodProj1 S obj obj).hom x) ((prodProj2 S obj obj).hom x), rfl⟩

theorem plusAssoc (x y z : El bits) : plus (plus x y) z = plus x (plus y z) := by
  change enc ((dec x ^^ dec y) ^^ dec z) = enc (dec x ^^ (dec y ^^ dec z))
  cases dec x <;> cases dec y <;> cases dec z <;> rfl
theorem plusL (x : El bits) : plus (enc false) x = x := by
  unfold plus
  change enc (false ^^ dec x) = x
  rw [Bool.false_xor, encdec]
theorem plusR (x : El bits) : plus x (enc false) = x := by
  change enc (dec x ^^ false) = x
  rw [Bool.xor_false, encdec]
theorem plusI (x : El bits) : plus x x = enc false := by
  unfold plus
  cases dec x <;> rfl
theorem plusC (x y : El bits) : plus y x = plus x y := by
  unfold plus
  cases dec x <;> cases dec y <;> rfl

def exampleGroup : AbGroupObj S where
  carrier := obj
  zero := ⟨fun _ => enc false, small.toTerm_unique _ _⟩
  add := addMap
  inv := S.toCat.id obj
  add_assoc := by
    apply sext
    funext x
    let p := (prodProj1 S (binProd S obj obj) obj).hom x
    exact plusAssoc ((prodProj1 S obj obj).hom p) ((prodProj2 S obj obj).hom p)
      ((prodProj2 S (binProd S obj obj) obj).hom x)
  add_zero_left := by apply sext; funext x; exact plusL x
  add_zero_right := by apply sext; funext x; exact plusR x
  add_inv_left := by apply sext; funext x; exact plusI x
  add_comm := by
    apply sext
    funext x
    exact plusC ((prodProj1 S obj obj).hom x) ((prodProj2 S obj obj).hom x)

theorem noRet (p : El bits → El one) (q : El one → El bits)
    (h : (fun x => q (p x)) = fun x => x) : False := by
  have e : p (enc false) = p (enc true) :=
    Subtype.ext ((p _).property.trans (p _).property.symm)
  have eq := (congrFun h (enc false)).symm.trans ((congrArg q e).trans (congrFun h (enc true)))
  exact Bool.false_ne_true (congrArg dec eq)

theorem nonzero : ¬ Nonempty (AbGroupIso exampleGroup (ZeroAbGroup S)) := by
  rintro ⟨i⟩
  exact noRet i.toHom.hom.hom i.invHom.hom.hom (congrArg SliceHom.hom i.left_inv)

def loops : OMA.S_mo_432572.Groupoid where
  toCat := {
    Obj := Unit
    Hom := fun _ _ => Bool
    id := fun _ => false
    comp := fun x y => x ^^ y
    id_left := by intro _ _ x; cases x <;> rfl
    id_right := by intro _ _ x; cases x <;> rfl
    comp_assoc := by intro _ _ _ _ x y z; cases x <;> cases y <;> cases z <;> rfl }
  inv x := x
  comp_inv_right := by intro _ _ x; cases x <;> rfl
  comp_inv_left := by intro _ _ x; cases x <;> rfl

end OMA.Aux_mo_432572
open OMA.Aux_mo_432572

theorem OMA.solution : type_of% @OMA.S_mo_432572.main := by
  refine ⟨?_, ?_, collapse, ?_, ?_⟩
  · intro C D F B
    let P := direct F B
    exact ⟨P.send, fun _ => rfl, trivialIso _ (fun p q => P.uniq p q), fun _ _ => P.iso⟩
  · intro C A B f
    let P := rightPF (base f)
    exact ⟨P.send, fun _ => rfl, trivialIso _ (fun p q => P.uniq p q), fun _ _ => P.iso⟩
  · refine ⟨small, loops, ⟨(), true, ?_⟩, collapse loops, exampleGroup,
      ⟨fun _ => enc false, ?_⟩, nonzero⟩
    · exact Ne.symm Bool.false_ne_true
    · intro h
      exact Bool.false_ne_true (congrArg dec (congrFun h (enc true)))
  · refine ⟨small, ⟨bits, one, small.toTerm bits, ?_⟩, exampleGroup, nonzero⟩
    rintro ⟨g, h, _⟩
    exact noRet (small.toTerm bits) g h

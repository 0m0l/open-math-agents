import OMAStatements.S_mo_201791
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_201791
namespace Periodic
variable {R : Type} [CommRing R] {A B D : RMod R}

lemma mz (f : LinMap A B) : f.toFun A.zero = B.zero := by
  simpa only [RMod.zero_smul] using f.map_smul 0 A.zero

def tr (h : A = B) : LinMap A B := h ▸ LinMap.id A

lemma tt (h : A = B) (k : B = D) (x : A.carrier) :
    (tr k).toFun ((tr h).toFun x) = (tr (h.trans k)).toFun x := by
  subst B D
  rfl

lemma ti (h : A = A) (x : A.carrier) : (tr h).toFun x = x := rfl

variable (M : Per2Complex R)
def obj (n : Int) := if n % 2 = 0 then M.even else M.odd

lemma ev {n : Int} (h : n % 2 = 0) : obj M n = M.even := if_pos h
lemma od {n : Int} (h : n % 2 ≠ 0) : obj M n = M.odd := if_neg h
lemma same (n : Int) : obj M n = obj M (n+2) := by
  unfold obj
  rw [show (n+2)%2 = n%2 by omega]

def df (n : Int) : LinMap (obj M n) (obj M (n-1)) :=
  if h : n % 2 = 0 then
    (tr (od M (n := n-1) (by omega)).symm).comp (M.d0.comp (tr (ev M h)))
  else
    (tr (ev M (n := n-1) (by omega)).symm).comp (M.d1.comp (tr (od M h)))

lemma move (C : Int → RMod R) {i j : Int} (h : i = j) (x : (C i).carrier) :
    (h ▸ x : (C j).carrier) = (tr (congrArg C h)).toFun x := by
  subst j
  rfl

def unfoldP : BottDGMod R where
  obj := obj M
  diff := df M
  diff_sq n x := by
    by_cases h : n % 2 = 0
    · simp only [df, dif_pos h, dif_neg (show (n-1)%2 ≠ 0 by omega),
        LinMap.comp, tt, ti, M.d1_d0, mz]
    · simp only [df, dif_neg h, dif_pos (show (n-1)%2 = 0 by omega),
        LinMap.comp, tt, ti, M.d0_d1, mz]
  beta n := tr (same M n)
  betaInv n := tr (same M n).symm
  beta_left_inv n x := by rw [tt, ti]
  beta_right_inv n x := by rw [tt, ti]
  beta_comm n x := by
    rw [move (obj M)]
    by_cases h : n % 2 = 0
    · simp only [df, dif_pos h, dif_pos (show (n+2)%2 = 0 by omega), LinMap.comp, tt]
    · simp only [df, dif_neg h, dif_neg (show (n+2)%2 ≠ 0 by omega), LinMap.comp, tt]

variable (C : BottDGMod R)
def foldP : Per2Complex R where
  even := C.obj 0
  odd := C.obj 1
  d0 := (C.beta (-1)).comp (C.diff 0)
  d1 := C.diff 1
  d1_d0 x := by
    change (C.diff (-1+2)).toFun ((C.beta (-1)).toFun _) = _
    rw [C.beta_comm]
    exact (congrArg (C.beta (-2)).toFun (C.diff_sq 0 x)).trans (mz _)
  d0_d1 x := by
    change (C.beta (-1)).toFun ((C.diff (1-1)).toFun ((C.diff 1).toFun x)) = _
    rw [C.diff_sq]
    exact mz (C.beta (-1))

lemma retract : foldP (unfoldP M) = M := by rfl

structure Iso (A B : RMod R) where
  f : LinMap A B
  g : LinMap B A
  l : ∀ x, g.toFun (f.toFun x) = x
  r : ∀ y, f.toFun (g.toFun y) = y

variable (P : BottDGMod R)
abbrev I (n : Int) := Iso (P.obj n) (C.obj n)

def up {n m : Int} (h : n+2 = m) (e : I C P n) : I C P m := by
  subst m
  exact ⟨(C.beta n).comp (e.f.comp (P.betaInv n)),
    (P.beta n).comp (e.g.comp (C.betaInv n)),
    fun x => by simp only [LinMap.comp, C.beta_left_inv, e.l, P.beta_right_inv],
    fun y => by simp only [LinMap.comp, P.beta_left_inv, e.r, C.beta_right_inv]⟩

def down {n m : Int} (h : n+2 = m) (e : I C P m) : I C P n := by
  subst m
  exact ⟨(C.betaInv n).comp (e.f.comp (P.beta n)),
    (P.betaInv n).comp (e.g.comp (C.beta n)),
    fun x => by simp only [LinMap.comp, C.beta_right_inv, e.l, P.beta_left_inv],
    fun y => by simp only [LinMap.comp, P.beta_right_inv, e.r, C.beta_left_inv]⟩

variable (a : I C P 0) (b : I C P 1)
def extend (n : Int) : I C P n :=
  if h : n < 0 then down C P rfl (extend (n+2))
  else if k : 2 ≤ n then up C P (n := n-2) (by omega) (extend (n-2))
  else if u : n = 0 then u.symm ▸ a
  else (show (1:Int) = n by omega) ▸ b
termination_by (2*n-1).natAbs
decreasing_by all_goals omega

lemma betaE (n : Int) (x : (P.obj n).carrier) :
    (C.beta n).toFun ((extend C P a b n).f.toFun x) =
    (extend C P a b (n+2)).f.toFun ((P.beta n).toFun x) := by
  by_cases h : n < 0
  · rw [extend, dif_pos h]
    exact C.beta_right_inv n _
  · have step : ∀ m : Int, n+2 = m → extend C P a b m =
        up C P (n := m-2) (by omega) (extend C P a b (m-2)) := by
      intro m hm
      rw [extend, dif_neg (by omega), dif_pos (by omega)]
    rw [step _ rfl]
    have aux (i : Int) (hi : i+2 = n+2) :
        (C.beta n).toFun ((extend C P a b n).f.toFun x) =
        (up C P hi (extend C P a b i)).f.toFun ((P.beta n).toFun x) := by
      have : i = n := by omega
      subst i
      simp only [up, LinMap.comp, P.beta_left_inv]
    exact aux _ _

def OK (n : Int) : Prop := ∀ x, (C.diff n).toFun ((extend C P a b n).f.toFun x) =
    (extend C P a b (n-1)).f.toFun ((P.diff n).toFun x)

lemma natural (f : ∀ n, LinMap (P.obj n) (C.obj n)) {i j : Int} (h : i = j)
    (x : (P.obj i).carrier) :
    (f j).toFun ((tr (congrArg P.obj h)).toFun x) =
      (tr (congrArg C.obj h)).toFun ((f i).toFun x) := by subst j; rfl

lemma cycle (n : Int) : OK C P a b (n+2) ↔ OK C P a b n := by
  have eqn (x : (P.obj n).carrier) :
      ((C.diff (n+2)).toFun ((extend C P a b (n+2)).f.toFun ((P.beta n).toFun x)) =
       (extend C P a b (n+2-1)).f.toFun ((P.diff (n+2)).toFun ((P.beta n).toFun x))) ↔
      ((C.diff n).toFun ((extend C P a b n).f.toFun x) =
       (extend C P a b (n-1)).f.toFun ((P.diff n).toFun x)) := by
    rw [← betaE, C.beta_comm, P.beta_comm, move C.obj, move P.obj,
      natural C P (fun i => (extend C P a b i).f) (show n-1+2 = n+2-1 by omega), ← betaE]
    constructor
    · intro he
      have ht := congrArg (tr (congrArg C.obj (show n-1+2 = n+2-1 by omega)).symm).toFun he
      simp only [tt, ti] at ht
      simpa only [C.beta_left_inv] using congrArg (C.betaInv (n-1)).toFun ht
    · intro he
      rw [he]
  constructor
  · exact fun h x => (eqn x).mp (h _)
  · intro h y
    simpa only [P.beta_right_inv] using (eqn ((P.betaInv n).toFun y)).mpr (h _)

lemma allOK (h₀ : OK C P a b 0) (h₁ : OK C P a b 1) (n : Int) :
    OK C P a b n := by
  if h : n < 0 then exact (cycle C P a b n).mp (allOK h₀ h₁ (n+2))
  else if k : 2 ≤ n then
    have t := (cycle C P a b (n-2)).mpr (allOK h₀ h₁ (n-2))
    rwa [show n-2+2 = n by omega] at t
  else
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> assumption
termination_by (2*n-1).natAbs
decreasing_by all_goals omega

def ident (A : RMod R) : Iso A A :=
  ⟨LinMap.id A, LinMap.id A, fun _ => rfl, fun _ => rfl⟩

def recover : BottDGIso (unfoldP (foldP C)) C := by
  let Q := unfoldP (foldP C)
  let u : I C Q 0 := ident (C.obj 0)
  let v : I C Q 1 := ident (C.obj 1)
  have e0 : extend C Q u v 0 = u := by rw [extend]; simp
  have e1 : extend C Q u v 1 = v := by rw [extend]; simp
  refine ⟨fun i => (extend C Q u v i).f, fun i => (extend C Q u v i).g,
    fun i => (extend C Q u v i).l, fun i => (extend C Q u v i).r,
    allOK C Q u v ?_ ?_, betaE C Q u v⟩
  · intro x
    rw [e0]
    have t := betaE C Q u v (0-1) ((Q.diff 0).toFun x)
    have ev' : extend C Q u v (0-1+2) = v := e1
    rw [ev'] at t
    have z := congrArg (C.betaInv (0-1)).toFun t
    rw [C.beta_left_inv] at z
    rw [z]
    exact (C.beta_left_inv (0-1) ((C.diff 0).toFun x)).symm
  · intro x
    have eu : extend C Q u v (1-1) = u := e0
    rw [e1, eu]
    rfl

lemma sz (A : RMod R) (r : R) : A.smul r A.zero = A.zero := by
  simpa only [RMod.zero_smul, mul_zero] using (A.mul_smul r 0 A.zero).symm

lemma combine (f : LinMap A D) (g : LinMap B D)
    (sur : ∀ z, ∃ x y, D.add (f.toFun x) (g.toFun y) = z)
    (ha : CountablySpanned A) (hb : CountablySpanned B) : CountablySpanned D := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  let s := fun n => if (Nat.unpair n).1 = 0 then f.toFun (p (Nat.unpair n).2)
    else g.toFun (q (Nat.unpair n).2)
  have liftComb {E : RMod R} (k : LinMap E D) (u : Nat → E.carrier)
      (i : Nat) (h : ∀ j, s (Nat.pair i j) = k.toFun (u j))
      (l t : List (R × Nat)) :
      linComb D s (l.map (fun v => (v.1, Nat.pair i v.2)) ++ t) =
      D.add (k.toFun (linComb E u l)) (linComb D s t) := by
    induction l with
    | nil => simp only [List.map_nil, List.nil_append, linComb, List.foldr_nil, mz, D.zero_add]
    | cons v l ih =>
      unfold linComb at *
      simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, h,
        k.map_add, k.map_smul, D.add_assoc]
  refine ⟨s, fun z => ?_⟩
  obtain ⟨x,y,rfl⟩ := sur z
  obtain ⟨l,rfl⟩ := hp x
  obtain ⟨t,rfl⟩ := hq y
  exact ⟨_, (liftComb f p 0 (by simp [s]) l
    (t.map (fun v => (v.1, Nat.pair 1 v.2)) ++ [])).trans
    (congrArg (D.add _) ((liftComb g q 1 (by simp [s]) t []).trans (D.add_zero _)))⟩

lemma product (ha : CountablySpanned A) (hb : CountablySpanned B) :
    CountablySpanned (A.prod B) := by
  refine combine ⟨fun x => (x,B.zero), fun _ _ => Prod.ext rfl (B.zero_add _).symm,
    fun r _ => Prod.ext rfl (sz B r).symm⟩
    ⟨fun y => (A.zero,y), fun _ _ => Prod.ext (A.zero_add _).symm rfl,
    fun r _ => Prod.ext (sz A r).symm rfl⟩ ?_ ha hb
  exact fun z => ⟨z.1,z.2,Prod.ext (A.add_zero _) (B.zero_add _)⟩

lemma power (ha : CountablySpanned A) (n : Nat) : CountablySpanned (A.pow n) := by
  induction n with
  | zero => exact ⟨fun _ => (A.pow 0).zero, fun x => ⟨[], funext fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let f : LinMap A (A.pow (n+1)) :=
      ⟨fun x => Fin.cases x (fun _ => A.zero),
       fun x y => funext (Fin.cases (by rfl) (fun i => by simp [ A.zero_add])),
       fun r x => funext (Fin.cases (by rfl) (fun i => by simp [ sz]))⟩
    let g : LinMap (A.pow n) (A.pow (n+1)) :=
      ⟨fun y => Fin.cases A.zero y,
       fun x y => funext (Fin.cases (by exact (A.zero_add _).symm) (fun i => by simp)),
       fun r x => funext (Fin.cases (by exact (sz A r).symm) (fun i => by simp))⟩
    refine combine f g (fun z => ⟨z 0, fun i => z i.succ, ?_⟩) ha ih
    funext i
    cases i using Fin.cases <;> simp [f,g,A.zero_add,A.add_zero]

lemma cancel (A : RMod R) (x : A.carrier) : A.add x (A.neg x) = A.zero :=
  (A.add_comm _ _).trans (A.neg_add_cancel _)

lemma uniq {x y : A.carrier} (h : A.add x y = A.zero) : A.neg x = y := by
  have t := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add, A.add_zero] at t
  exact t.symm

lemma nn (A : RMod R) (x : A.carrier) : A.neg (A.neg x) = x := uniq (A.neg_add_cancel _)
lemma nz (A : RMod R) : A.neg A.zero = A.zero := uniq (A.zero_add _)
lemma na (A : RMod R) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply uniq
  rw [A.add_assoc, A.add_comm (A.neg x), ← A.add_assoc y, cancel, A.zero_add, cancel]

lemma mn (f : LinMap A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  symm
  apply uniq
  rw [← f.map_add, cancel, mz]

def zeroMap (A B : RMod R) : LinMap A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm, fun r _ => (sz B r).symm⟩

def trivialHtpy : Per2Homotopy (Per2Hom.id M) (Per2Hom.id M) :=
  ⟨zeroMap _ _, zeroMap _ _, by simp [zeroMap, Per2Hom.id, LinMap.id, cancel, mz, RMod.zero_add],
    by simp [zeroMap, Per2Hom.id, LinMap.id, cancel, mz, RMod.zero_add]⟩

lemma twice : Per2Shift (Per2Shift M) = M := by
  unfold Per2Shift
  dsimp only
  simp only [nn]

def inc (A B : RMod R) : LinMap A (A.prod (A.prod B)) :=
  ⟨fun x => (x,A.zero,B.zero),
    fun _ _ => Prod.ext rfl (Prod.ext (A.zero_add _).symm (B.zero_add _).symm),
    fun r _ => Prod.ext rfl (Prod.ext (sz A r).symm (sz B r).symm)⟩

def hom (A B : RMod R) : LinMap (A.prod (A.prod B)) (B.prod (B.prod A)) :=
  ⟨fun x => (B.zero,B.zero,A.neg x.2.1),
    fun _ _ => Prod.ext (B.zero_add _).symm (Prod.ext (B.zero_add _).symm (na A _ _)),
    fun r x => Prod.ext (sz B r).symm (Prod.ext (sz B r).symm
      (uniq (by rw [← A.smul_add, cancel, sz])))⟩

def tilt : Per2HomotopyEquiv (tiltComplex M) M where
  toFun := ⟨⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun x => x.1, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  invFun := ⟨inc _ _, inc _ _, by simp [inc, tiltComplex, mz, nz, RMod.zero_add],
    by simp [inc, tiltComplex, mz, nz, RMod.zero_add]⟩
  leftHtpy := by
    refine ⟨hom _ _, hom _ _, ?_, ?_⟩ <;>
      intro x <;> simp only [Per2Hom.comp, Per2Hom.id, LinMap.comp, LinMap.id, tiltComplex,
        inc, hom, RMod.prod, cancel, mz, RMod.zero_add, RMod.add_zero, mn, nn, na,
        ← RMod.add_assoc]
  rightHtpy := trivialHtpy M

def preserve (F : Per2ExactFunctor R) {L N : Per2Complex R}
    (e : Per2HomotopyEquiv L N) : Per2HomotopyEquiv (F.mapObj L) (F.mapObj N) :=
  ⟨F.mapHom e.toFun, F.mapHom e.invFun,
   by rw [← F.map_comp, ← F.map_id]; exact F.map_htpy e.leftHtpy,
   by rw [← F.map_comp, ← F.map_id]; exact F.map_htpy e.rightHtpy⟩

end Periodic
open Periodic

theorem OMA.solution : type_of% @OMA.S_mo_201791.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R inst
    exact ⟨unfoldP, foldP, retract, fun C => ⟨recover C⟩⟩
  · intro R inst M
    rw [twice]
    exact ⟨⟨Per2Hom.id M, Per2Hom.id M, trivialHtpy M, trivialHtpy M⟩⟩
  · intro R inst F M N h
    exact h.map (preserve F)
  · intro R inst r s M h k
    exact ⟨product (power h r) (power k s), product (power k r) (power h s)⟩
  · intro R inst M
    exact ⟨⟨tilt M⟩, fun h k => ⟨product h (product h k), product k (product k h)⟩⟩

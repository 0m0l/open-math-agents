import OMAStatements.S_mo_313189
import Mathlib

-- Problem: mo-313189
-- Upstream: https://mathoverflow.net/questions/313189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_313189
namespace OMA.Aux_mo_313189

theorem az (G : AbGrp) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem cancel (G : AbGrp) {a b : G.Carrier} :
    G.add a (G.neg b) = G.zero ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (fun z => G.add z b) h
    rwa [G.add_assoc, G.neg_add_cancel, az, G.zero_add] at e
  · rintro rfl
    rw [G.add_comm, G.neg_add_cancel]

theorem mz {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at e
  exact e.symm

theorem nz (G : AbGrp) : G.neg G.zero = G.zero := by
  exact (az G _).symm.trans (G.neg_add_cancel _)

def cone (a : Int) : ChainCpx where
  obj
    | 0 | 1 => intAbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => ⟨fun (x : Int) => a * x, Int.mul_add a⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => Int.mul_zero _
    | 1, _ => rfl
    | _ + 2, _ => rfl

def incl : ChainMap Z0 (cone 2) where
  f
    | 0 => ⟨fun x => x, fun _ _ => rfl⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

def proj : ChainMap (cone 2) (cone 0) where
  f
    | 0 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | 1 => ⟨fun x => x, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => Int.zero_mul _
    | 1, _ => rfl
    | _ + 2, _ => rfl

theorem trivH {X Y : ChainCpx} (f : ChainMap X Y)
    (hf : ∀ n x, (f.f n).toFun x = (Y.obj n).zero) :
    ChainHomotopic f (chainZero X Y) := by
  refine ⟨fun n => ⟨fun _ => (Y.obj (n+1)).zero, fun _ _ => ((Y.obj _).zero_add _).symm⟩, ?_, ?_⟩
  · intro x
    simp only [chainZero, hf, nz, mz, AbGrp.zero_add]
  · intro n x
    simp only [chainZero, hf, nz, mz, AbGrp.zero_add]

def asInt (x : Int) : Int := x

theorem obstruction : ¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q := by
  rintro ⟨Q,q,⟨h,h₀,_⟩,univ⟩
  have hi : ChainHomotopic (chainComp incl mulTwoZ0) (chainZero Z0 (cone 2)) := by
    refine ⟨(fun
      | 0 => ⟨fun x => x, fun _ _ => rfl⟩
      | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩), ?_, ?_⟩
    · intro x
      change Int at x
      change x + x + -(0 : Int) = 2 * x
      omega
    · rintro (_|n) x <;> rfl
  obtain ⟨u,t,t₀,_⟩ := (univ _ incl hi).1
  let z := chainZero Z0 (cone 0)
  have hz : ChainHomotopic (chainComp z mulTwoZ0) z := trivH _ (fun _ _ => rfl)
  obtain ⟨s,_,s₁⟩ := (univ _ z hz).2 (chainComp proj u) (chainZero Q _)
    (trivH _ (by rintro (_|(_|n)) x
                 · rfl
                 ·
                     show (u.f 1).toFun ((q.f 1).toFun x) = ((cone 2).obj 1).zero
                     rw [show x = (Z0.obj 1).zero from rfl, mz, mz]
                 · rfl))
    (trivH _ (fun _ _ => rfl))
  let b := (q.f 0).toFun (1 : Int)
  let c := (h 0).toFun (1 : Int)
  have hc : (Q.d 0).toFun c = (Q.obj 0).add b b := by
    have e := h₀ (1 : Int)
    dsimp only [chainComp, chainZero] at e
    rw [nz, az] at e
    exact e.symm.trans ((q.f 0).map_add (1 : Int) (1 : Int))
  have e := u.comm 0 c
  rw [hc, AbHom.map_add] at e
  change 2 * (asInt ((u.f 1).toFun c)) = (asInt ((u.f 0).toFun b)) + (asInt ((u.f 0).toFun b)) at e
  have d := s₁ 0 c
  rw [hc, AbHom.map_add] at d
  change (asInt ((u.f 1).toFun c)) + -0 = 0 + ((asInt ((s 0).toFun b)) + (asInt ((s 0).toFun b))) at d
  have a := t₀ (1 : Int)
  change (asInt ((u.f 0).toFun b)) + -1 = 2 * (asInt ((t 0).toFun (1 : Int))) at a
  omega

variable {C D : AddCat}

theorem zl (B : AddCat) {X Y Z : B.Obj} (f : (B.Hom X Y).Carrier) :
    B.comp (B.Hom Y Z).zero f = (B.Hom X Z).zero :=
  mz (A := B.Hom Y Z) (B := B.Hom X Z) ⟨fun g => B.comp g f, fun _ _ => B.comp_add_left _ _ f⟩

theorem zr (B : AddCat) {X Y Z : B.Obj} (g : (B.Hom Y Z).Carrier) :
    B.comp g (B.Hom X Y).zero = (B.Hom X Z).zero :=
  mz (A := B.Hom X Y) (B := B.Hom X Z) ⟨B.comp g, B.comp_add_right g⟩

theorem vanish (G : AbGrp) {a b : G.Carrier} (h : G.add a b = b) : a = G.zero := by
  have e := congrArg (fun z => G.add z (G.neg b)) h
  rw [G.add_assoc, (cancel G).mpr rfl, az] at e
  exact e

theorem splitId (B : AddCat) {X : B.Obj} (p q : (B.Hom X X).Carrier)
    (pp : B.comp p p = p) (pq : B.comp p q = (B.Hom X X).zero)
    (qp : B.comp q p = (B.Hom X X).zero) (qq : B.comp q q = q) :
    let G := B.Hom X X
    let e := G.add (B.id X) (G.neg (G.add p q))
    B.comp e e = e ∧ B.comp p e = G.zero ∧ B.comp e p = G.zero ∧
    B.comp q e = G.zero ∧ B.comp e q = G.zero := by
  intro G e
  have h : G.add e (G.add p q) = B.id X := by
    unfold e
    rw [G.add_assoc, G.neg_add_cancel, az]
  have pe : B.comp p e = G.zero := by
    have a := congrArg (B.comp p) h
    rw [B.comp_add_right, B.comp_add_right _ p q, pp, pq, az, B.comp_id] at a
    exact vanish G a
  have qe : B.comp q e = G.zero := by
    have a := congrArg (B.comp q) h
    rw [B.comp_add_right, B.comp_add_right _ p q, qp, qq, G.zero_add, B.comp_id] at a
    exact vanish G a
  refine ⟨?_, pe, ?_, qe, ?_⟩
  · have a := congrArg (fun z => B.comp z e) h
    rw [B.comp_add_left, B.comp_add_left p q, pe, qe, G.zero_add, az, B.id_comp] at a
    exact a
  · have a := congrArg (fun z => B.comp z p) h
    rw [B.comp_add_left, B.comp_add_left p q, pp, qp, az, B.id_comp] at a
    exact vanish G a
  · have a := congrArg (fun z => B.comp z q) h
    rw [B.comp_add_left, B.comp_add_left p q, pq, qq, G.zero_add, B.id_comp] at a
    exact vanish G a

theorem additive (F : ReducedFunctor C D)
    (h : ∀ X Y, crossEffectIdem F X Y = (D.Hom _ _).zero) : IsAdditiveFunctor F := by
  intro X Y f g
  let L := C.biproduct X X
  let a := (C.Hom X L).add (C.inl X X) (C.inr X X)
  let b := (C.Hom L Y).add (C.comp f (C.fst X X)) (C.comp g (C.snd X X))
  have fa : C.comp (C.fst X X) a = C.id X := by
    unfold a
    rw [C.comp_add_right, C.fst_inl, C.fst_inr, az]
  have sa : C.comp (C.snd X X) a = C.id X := by
    unfold a
    rw [C.comp_add_right, C.snd_inl, C.snd_inr, AbGrp.zero_add]
  have ba : C.comp b a = (C.Hom X Y).add f g := by
    unfold b
    rw [C.comp_add_left, C.comp_assoc, C.comp_assoc, fa, sa, C.comp_id, C.comp_id]
  have bf : C.comp b (C.inl X X) = f := by
    unfold b
    rw [C.comp_add_left, C.comp_assoc, C.comp_assoc, C.fst_inl, C.snd_inl, zr, az, C.comp_id]
  have bs : C.comp b (C.inr X X) = g := by
    unfold b
    rw [C.comp_add_left, C.comp_assoc, C.comp_assoc, C.fst_inr, C.snd_inr, zr, AbGrp.zero_add, C.comp_id]
  have t := (cancel _).mp (h X X)
  rw [← ba, F.map_comp, ← D.id_comp (F.map a), t, D.comp_add_left, D.comp_add_right,
    ← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
    C.comp_assoc (C.inl X X), C.comp_assoc (C.inr X X), fa, sa,
    C.comp_id, C.comp_id, bf, bs]

theorem homExt {G H : AbGrp} {a b : AbHom G H} (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

theorem extMap {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f
  cases g
  congr 1
  funext n
  specialize h n
  exact homExt h

theorem jm (F : ChFunctor) (X : ChainCpx)
    (h : chCrossEffectIdem F X X = chainZero _ _) (n : Nat) : JM1IsIdentityAt F X n := by
  intro w
  unfold jmCounit
  rw [h]
  exact mz _

theorem loops (k : Nat) {X Y : ChainCpx} (f : ChainMap X Y)
    (h : ∀ n, IsBijective (f.f n).toFun) (n : Nat) :
    IsBijective ((iterLoopMap k f).f n).toFun := by
  induction k generalizing X Y with
  | zero => exact h n
  | succ k ih => exact ih (chLoopMap f) (fun i => h (i+1))

def trivialA (F : ChFunctor) : GoodwillieAssembly F where
  α _ := chainZero _ _
  nat _ := extMap (fun _ _ => mz _)

theorem loopZ (k : Nat) (X Y : ChainCpx) (n : Nat) (x : ((iterLoop k X).obj n).Carrier) :
    ((iterLoopMap k (chainZero X Y)).f n).toFun x = ((iterLoop k Y).obj n).zero := by
  induction k generalizing X Y with
  | zero => rfl
  | succ k ih => exact ih (chLoop X) (chLoop Y) x

theorem gw (F : ChFunctor) (X : ChainCpx) (n : Nat) : G1VanishesAt F (trivialA F) X n := by
  intro k y
  exact ⟨1, loopZ k _ _ n y⟩

def ident : ChFunctor where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero _ _ := rfl

theorem identE (X Y : ChainCpx) : chCrossEffectIdem ident X Y = chainZero _ _ := by
  apply extMap
  intro n x
  apply (cancel ((chBiprod X Y).obj n)).mpr
  exact Prod.ext (az _ _).symm ((Y.obj n).zero_add _).symm

def tests (G : AbGrp) := AbHom G intAbGrp

def origin (G : AbGrp) : tests G := ⟨fun _ => (0 : Int), fun _ _ => rfl⟩

def dual (G : AbGrp) : AbGrp where
  Carrier := {f : tests G → Int // f (origin G) = 0}
  zero := ⟨fun _ => 0, rfl⟩
  add f g := ⟨fun x => f.val x + g.val x, by dsimp only; rw [f.property, g.property]; rfl⟩
  neg f := ⟨fun x => -f.val x, by dsimp only; rw [f.property]; rfl⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => Int.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (funext fun _ => Int.add_comm _ _)
  zero_add _ := Subtype.ext (funext fun _ => Int.zero_add _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => Int.add_left_neg _)

def pull {G H : AbGrp} (f : AbHom G H) (t : tests H) : tests G :=
  ⟨fun x => t.toFun (f.toFun x), fun x y => by rw [f.map_add, t.map_add]⟩

def dualMap {G H : AbGrp} (f : AbHom G H) : AbHom (dual G) (dual H) :=
  ⟨fun y => ⟨fun t => y.val (pull f t), y.property⟩, fun _ _ => rfl⟩

def testFunctor : ChFunctor where
  obj X := {
    obj := fun n => dual (X.obj n)
    d := fun n => dualMap (X.d n)
    d_sq := by
      intro n y
      apply Subtype.ext
      funext t
      change y.val (pull _ (pull _ t)) = 0
      refine Eq.trans (congrArg y.val ?_) y.property
      apply homExt
      intro x
      change t.toFun ((X.d n).toFun ((X.d (n+1)).toFun x)) = _
      rw [X.d_sq]
      exact mz t }
  map f := {
    f := fun n => dualMap (f.f n)
    comm := by
      intro n y
      apply Subtype.ext
      funext t
      apply congrArg y.val
      apply homExt
      intro x
      simp only [pull, f.comm] }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero X Y := by
    apply extMap
    intro n y
    apply Subtype.ext
    funext t
    refine Eq.trans (congrArg y.val ?_) y.property
    apply homExt
    intro x
    exact mz t

theorem onto (X : ChainCpx) (n : Nat) : JM1VanishesAt testFunctor X n := by
  classical
  intro y
  let G := X.obj n
  let l := (chInl X X).f n
  let r := (chInr X X).f n
  let m := (chFold X).f n
  let p := (chainComp (chInl X X) (chFst X X)).f n
  let q := (chainComp (chInr X X) (chSnd X X)).f n
  let w := fun t : tests ((chBiprod X X).obj n) =>
    if pull r t = origin G then (0 : Int) else y.val (pull l t)
  refine ⟨⟨w, if_pos rfl⟩, ?_⟩
  apply Subtype.ext
  funext t
  change w (pull m t) + -(w (pull p (pull m t)) + w (pull q (pull m t))) = y.val t
  have a : pull l (pull m t) = t := homExt (fun x => congrArg t.toFun (az G x))
  have b : pull r (pull m t) = t := homExt (fun x => congrArg t.toFun (G.zero_add x))
  have c : pull r (pull p (pull m t)) = origin G := by
    apply homExt
    intro x
    change t.toFun (G.add G.zero G.zero) = _
    rw [G.zero_add]
    exact mz t
  have d : pull l (pull q (pull m t)) = origin G := by
    apply homExt
    intro x
    change t.toFun (G.add G.zero G.zero) = _
    rw [G.zero_add]
    exact mz t
  unfold w
  rw [a,b,if_pos c,d,y.property]
  by_cases h : t = origin G
  · rw [if_pos h,h,y.property]
    split <;> rfl
  · rw [if_neg h]
    split <;> omega

theorem nonzero : ¬ JM1IsIdentityAt testFunctor Z0 0 := by
  intro h
  let y : (dual intAbGrp).Carrier := ⟨fun t => t.toFun (1 : Int), rfl⟩
  obtain ⟨w,hw⟩ := onto Z0 0 y
  have e : y = (dual intAbGrp).zero := hw.symm.trans (h w)
  have f := congrArg (fun z : (dual intAbGrp).Carrier =>
    z.val ⟨fun x => x, fun _ _ => rfl⟩) e
  exact Int.one_ne_zero f

end OMA.Aux_mo_313189
open OMA.Aux_mo_313189

theorem OMA.solution : type_of% @OMA.S_mo_313189.main := by
  refine ⟨?_, obstruction, ?_, ?_, ?_⟩
  · intro C D F
    refine ⟨?_, ?_, additive F⟩
    · intro X Y
      apply splitId
      · rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inl, C.id_comp]
      · rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inr, zl, zr, F.map_zero]
      · rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inl, zl, zr, F.map_zero]
      · rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inr, C.id_comp]
    · intro h X Y
      apply (cancel _).mpr
      rw [← h, C.biprod_id, F.map_id]
  · intro F A h b X n
    exact ⟨jm F X (h X X) n, fun k => loops k _ (b _) n⟩
  · refine ⟨testFunctor, trivialA _, ?_, fun X n => ⟨onto X n, gw _ X n⟩⟩
    intro h
    exact nonzero (jm _ _ h 0)
  · refine ⟨ident, trivialA _, identE, fun X => jm _ X (identE X X), ?_, gw _ _ _⟩
    intro h
    obtain ⟨w,hw⟩ := h (1 : Int)
    exact Int.one_ne_zero (hw.symm.trans (jm _ _ (identE Z0 Z0) 0 w))

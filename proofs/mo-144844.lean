import OMAStatements.S_mo_144844
import Mathlib

open OMA.S_mo_144844

namespace OMA.P_mo_144844

variable {G : Grp} {C D : Cat} (A : CatAction G C)

lemma hc {X X' Y Z : C.Obj} (e : X = X') (b : C.Hom Y Z)
    {a : C.Hom X Y} {a' : C.Hom X' Y} (h : HEq a a') :
    HEq (C.comp b a) (C.comp b a') := by
  subst X'; rw [eq_of_heq h]

abbrev oh (X Y : C.Obj) := Σ g : G.G, C.Hom ((A.F g).obj X) Y

def oc {X Y Z : C.Obj} (b : oh A Y Z) (a : oh A X Y) : oh A X Z :=
  ⟨G.mul b.1 a.1, C.comp b.2 (C.comp ((A.F b.1).map a.2) (A.i b.1 a.1 X))⟩

def oi {X Y : C.Obj} (a : C.Hom X Y) : oh A X Y := ⟨G.one, C.comp a (A.u X)⟩

lemma oc_left {X Y Z : C.Obj} (b : C.Hom Y Z) (a : oh A X Y) :
    oc A (oi A b) a = ⟨a.1, C.comp b a.2⟩ := by
  obtain ⟨g,f⟩ := a
  apply Sigma.ext (G.one_mul g)
  change HEq (C.comp (C.comp b (A.u Y)) (C.comp ((A.F G.one).map f) (A.i G.one g X))) (C.comp b f)
  rw [C.comp_assoc, ← C.comp_assoc (A.u Y), A.u_nat, C.comp_assoc]
  have h := hc (congrArg (fun k => (A.F k).obj X) (G.one_mul g)) f (A.i_unit_left g X)
  rw [C.comp_id] at h
  exact hc (congrArg (fun k => (A.F k).obj X) (G.one_mul g)) b h

lemma oc_right {X Y Z : C.Obj} (b : oh A Y Z) (a : C.Hom X Y) :
    oc A b (oi A a) = ⟨b.1, C.comp b.2 ((A.F b.1).map a)⟩ := by
  obtain ⟨g,f⟩ := b
  apply Sigma.ext (G.mul_one g)
  change HEq (C.comp f (C.comp ((A.F g).map (C.comp a (A.u X))) (A.i g G.one X))) _
  rw [(A.F g).map_comp, C.comp_assoc]
  have h := hc (congrArg (fun k => (A.F k).obj X) (G.mul_one g)) ((A.F g).map a) (A.i_unit_right g X)
  rw [C.comp_id] at h
  exact hc (congrArg (fun k => (A.F k).obj X) (G.mul_one g)) f h

abbrev orbit : Cat where
  Obj := C.Obj
  Hom := oh A
  id X := oi A (C.id X)
  comp := oc A
  id_comp := by intro X Y f; rw [oc_left, C.id_comp]
  comp_id := by intro X Y f; rw [oc_right, (A.F f.1).map_id, C.comp_id]
  comp_assoc := by
    intro W X Y Z c b a
    obtain ⟨k,c⟩ := c
    obtain ⟨h,b⟩ := b
    obtain ⟨g,a⟩ := a
    apply Sigma.ext (G.mul_assoc k h g)
    change HEq (C.comp (C.comp c (C.comp ((A.F k).map b) (A.i k h X))) (C.comp ((A.F (G.mul k h)).map a) (A.i (G.mul k h) g W)))
      (C.comp c (C.comp ((A.F k).map (C.comp b (C.comp ((A.F h).map a) (A.i h g W)))) (A.i k (G.mul h g) W)))
    simp only [C.comp_assoc, (A.F k).map_comp]
    rw [← C.comp_assoc (A.i k h X), A.i_nat, C.comp_assoc]
    apply hc (congrArg (fun l => (A.F l).obj W) (G.mul_assoc k h g))
    apply hc (congrArg (fun l => (A.F l).obj W) (G.mul_assoc k h g))
    exact hc (congrArg (fun l => (A.F l).obj W) (G.mul_assoc k h g)) ((A.F k).map ((A.F h).map a)) (A.i_cocycle k h g W)

abbrev inc : Functor C (orbit A) where
  obj X := X
  map := oi A
  map_id := by intros; rfl
  map_comp := by intro X Y Z b a; change oi A (C.comp b a) = oc A (oi A b) (oi A a); rw [oc_left]; simp [oi, C.comp_assoc]

def jj (g : G.G) (X : C.Obj) : oh A X ((A.F g).obj X) := ⟨g, C.id _⟩

lemma factor {X Y : C.Obj} (a : oh A X Y) :
    oc A (oi A a.2) (jj A a.1 X) = a := by
  rw [oc_left]; simp [jj, C.comp_id]

lemma jone (X : C.Obj) : oc A (oi A (A.u X)) (jj A G.one X) = (orbit A).id X := by
  rw [oc_left]; simp [jj, C.comp_id, orbit, oi, C.id_comp]

lemma jnat (g : G.G) {X Y : C.Obj} (a : C.Hom X Y) :
    oc A (oi A ((A.F g).map a)) (jj A g X) = oc A (jj A g Y) (oi A a) := by
  rw [oc_left, oc_right]; simp [jj, C.id_comp, C.comp_id]

lemma jmul (h g : G.G) (X : C.Obj) :
    oc A (oi A (A.i h g X)) (jj A (G.mul h g) X) = oc A (jj A h ((A.F g).obj X)) (jj A g X) := by
  rw [oc_left]; simp [jj, oc, (A.F h).map_id, C.id_comp, C.comp_id]

lemma jcomp {X Y : C.Obj} (g : G.G) (b : oh A ((A.F g).obj X) Y) :
    oc A b (jj A g X) = ⟨G.mul b.1 g, C.comp b.2 (A.i b.1 g X)⟩ := by
  simp [oc, jj, (A.F b.1).map_id, C.id_comp]

lemma jiso (g : G.G) (X : C.Obj) : IsIso (orbit A) (jj A g X) := by
  let u := cast (congrArg (fun k => C.Hom ((A.F k).obj X) X) (G.inv_mul g).symm) (A.u X)
  let b : oh A ((A.F g).obj X) X := ⟨G.inv g, C.comp u (A.iInv (G.inv g) g X)⟩
  have hb : oc A b (jj A g X) = (orbit A).id X := by
    rw [jcomp]
    apply Sigma.ext (G.inv_mul g)
    change HEq (C.comp (C.comp u (A.iInv (G.inv g) g X)) (A.i (G.inv g) g X)) (C.comp (C.id X) (A.u X))
    rw [C.comp_assoc, A.i_inv_left, C.comp_id, C.id_comp]
    exact cast_heq _ _
  refine ⟨b, hb, ?_⟩
  have inj : Function.Injective (fun a : oh A ((A.F g).obj X) ((A.F g).obj X) => oc A a (jj A g X)) := by
    intro a d e
    change oc A a (jj A g X) = oc A d (jj A g X) at e
    rw [jcomp, jcomp] at e
    obtain ⟨h,a⟩ := a
    obtain ⟨k,d⟩ := d
    have e₁ : G.mul h g = G.mul k g := congrArg Sigma.fst e
    have e₂ := congrArg (fun l => G.mul l (G.inv g)) e₁
    simp only [G.mul_assoc, G.mul_inv, G.mul_one] at e₂
    subst k
    have e₃ : C.comp a (A.i h g X) = C.comp d (A.i h g X) := eq_of_heq (Sigma.ext_iff.mp e).2
    have e₄ := congrArg (fun l => C.comp l (A.iInv h g X)) e₃
    simp only [C.comp_assoc, A.i_inv_right, C.comp_id] at e₄
    cases e₄; rfl
  apply inj
  change (orbit A).comp b (jj A g X) = (orbit A).id X at hb
  change (orbit A).comp ((orbit A).comp (jj A g X) b) (jj A g X) = (orbit A).comp ((orbit A).id _) (jj A g X)
  rw [(orbit A).comp_assoc, hb, (orbit A).comp_id, (orbit A).id_comp]

def extract (K : Functor (orbit A) D) : EquivCocone A D where
  H := { obj := K.obj, map := fun f => K.map (oi A f),
         map_id := fun X => K.map_id X,
         map_comp := fun b a => by change K.map ((inc A).map (C.comp b a)) = _; rw [(inc A).map_comp, K.map_comp] }
  eta g X := K.map (jj A g X)
  eta_nat := by intro g X Y f; change D.comp (K.map (oi A _)) _ = _; rw [← K.map_comp, ← K.map_comp]; exact congrArg K.map (jnat A g f)
  eta_one := by
    intro X
    change D.comp (K.map (oi A _)) _ = _
    rw [← K.map_comp]
    change K.map (oc A (oi A (A.u X)) (jj A G.one X)) = D.id (K.obj X)
    rw [jone, K.map_id]
  eta_mul := by intro h g X; change D.comp (K.map (oi A _)) _ = _; rw [← K.map_comp, ← K.map_comp]; exact congrArg K.map (jmul A h g X)

def extend (H : EquivCocone A D) : Functor (orbit A) D where
  obj := H.H.obj
  map a := D.comp (H.H.map a.2) (H.eta a.1 _)
  map_id := by intro X; change D.comp (H.H.map (C.comp (C.id X) (A.u X))) (H.eta G.one X) = _; rw [C.id_comp, H.eta_one]
  map_comp := by
    intro X Y Z b a
    obtain ⟨h,b⟩ := b
    obtain ⟨g,a⟩ := a
    change D.comp (H.H.map (C.comp b (C.comp ((A.F h).map a) (A.i h g X)))) (H.eta (G.mul h g) X) =
      D.comp (D.comp (H.H.map b) (H.eta h Y)) (D.comp (H.H.map a) (H.eta g X))
    simp only [H.H.map_comp, D.comp_assoc]
    rw [H.eta_mul, ← D.comp_assoc (H.H.map ((A.F h).map a)), H.eta_nat, D.comp_assoc]

lemma extend_inc (H : EquivCocone A D) {X Y : C.Obj} (f : C.Hom X Y) :
    (extend A H).map (oi A f) = H.H.map f := by
  change D.comp (H.H.map (C.comp f (A.u X))) (H.eta G.one X) = _
  rw [H.H.map_comp, D.comp_assoc, H.eta_one, D.comp_id]

lemma functor_ext_same {B T : Cat} (K L : Functor B T) (h : K.obj = L.obj)
    (hm : HEq (@K.map) (@L.map)) : K = L := by
  cases K
  cases L
  cases h
  cases eq_of_heq hm
  rfl

lemma cocone_ext (K L : EquivCocone A D) (h : K.H = L.H)
    (hm : HEq K.eta L.eta) : K = L := by
  cases K
  cases L
  cases h
  cases eq_of_heq hm
  rfl

def universal (D : Cat) : Functor (orbit A) D ≃ EquivCocone A D where
  toFun := extract A
  invFun := extend A
  left_inv K := by
    apply functor_ext_same (extend A (extract A K)) K rfl
    apply heq_of_eq
    funext X Y a
    change D.comp (K.map (oi A a.2)) (K.map (jj A a.1 X)) = K.map a
    rw [← K.map_comp]
    change K.map (oc A (oi A a.2) (jj A a.1 X)) = K.map a
    rw [factor]
  right_inv H := by
    apply cocone_ext A
    · apply functor_ext_same (extract A (extend A H)).H H.H rfl
      apply heq_of_eq
      funext X Y f
      exact extend_inc A H f
    · apply heq_of_eq
      funext g X
      change D.comp (H.H.map (C.id _)) (H.eta g X) = _
      rw [H.H.map_id, D.id_comp]

lemma hom_ext {X Y : EquivObj A} {a b : EquivHom X Y} (h : a.f = b.f) : a = b := by cases a; cases b; cases h; rfl

abbrev equivCat : Cat where
  Obj := EquivObj A
  Hom X Y := EquivHom X Y
  id X := ⟨C.id X.X, fun g => by rw [(A.F g).map_id, C.comp_id, C.id_comp]⟩
  comp b a := ⟨C.comp b.f a.f, fun g => by rw [(A.F g).map_comp, ← C.comp_assoc, b.comm, C.comp_assoc, a.comm, ← C.comp_assoc]⟩
  id_comp := by intros; apply hom_ext; apply C.id_comp
  comp_id := by intros; apply hom_ext; apply C.comp_id
  comp_assoc := by intros; apply hom_ext; apply C.comp_assoc

def forget : Functor (equivCat A) C where
  obj X := X.X
  map f := f.f
  map_id := by intros; rfl
  map_comp := by intros; rfl

lemma neg_unique (P : PreAddCat) {X Y : P.Obj} (a b : P.Hom X Y)
    (h : P.add a b = P.zero X Y) : a = P.neg b := by
  have t := congrArg (fun x => P.add (P.neg b) x) (h)
  rw [P.add_zero, P.add_comm a b, ← P.add_assoc, P.add_left_neg, P.zero_add] at t
  exact t

abbrev equivAdd {P : PreAddCat} (A : CatAction G P.toCat) (h : ∀ g, IsAdditiveFunctor (A.F g)) : PreAddCat where
  toCat := equivCat A
  zero X Y := ⟨P.zero X.X Y.X, fun g => by rw [(h g).1, P.comp_zero, P.zero_comp]⟩
  add a b := ⟨P.add a.f b.f, fun g => by rw [(h g).2, P.comp_add, P.add_comp, a.comm, b.comm]⟩
  neg {X Y} a := ⟨P.neg a.f, fun g => by
    have t := (h g).2 (P.neg a.f) a.f
    rw [P.add_left_neg, (h g).1] at t
    have h₁ := congrArg (fun x => P.comp (Y.phi g) x) t
    have h₂ := congrArg (fun x => P.comp x (X.phi g)) (P.add_left_neg a.f)
    rw [P.comp_zero, P.comp_add] at h₁
    rw [P.zero_comp, P.add_comp] at h₂
    exact (neg_unique P _ _ h₁.symm).trans (by rw [a.comm]; exact (neg_unique P _ _ h₂).symm)⟩
  add_assoc := by intros; apply hom_ext; apply P.add_assoc
  zero_add := by intros; apply hom_ext; apply P.zero_add
  add_zero := by intros; apply hom_ext; apply P.add_zero
  add_left_neg := by intros; apply hom_ext; apply P.add_left_neg
  add_comm := by intros; apply hom_ext; apply P.add_comm
  comp_zero := by intros; apply hom_ext; apply P.comp_zero
  zero_comp := by intros; apply hom_ext; apply P.zero_comp
  comp_add := by intros; apply hom_ext; apply P.comp_add
  add_comp := by intros; apply hom_ext; apply P.add_comp

abbrev two : Grp where
  G := Bool
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

abbrev disc : Cat where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp b a := ⟨a.down.trans b.down⟩
  id_comp := by intros; apply Subsingleton.elim
  comp_id := by intros; apply Subsingleton.elim
  comp_assoc := by intros; apply Subsingleton.elim

abbrev sw (g : Bool) : Functor disc disc where
  obj x := Bool.xor g x
  map f := ⟨congrArg (Bool.xor g) f.down⟩
  map_id := by intros; apply Subsingleton.elim
  map_comp := by intros; apply Subsingleton.elim

abbrev swapA : CatAction two disc where
  F := sw
  u X := ⟨by cases X <;> rfl⟩
  uInv X := ⟨by cases X <;> rfl⟩
  u_inv_left := by intros; apply Subsingleton.elim
  u_inv_right := by intros; apply Subsingleton.elim
  u_nat := by intros; apply Subsingleton.elim
  i g h X := ⟨by cases g <;> cases h <;> cases X <;> rfl⟩
  iInv g h X := ⟨by cases g <;> cases h <;> cases X <;> rfl⟩
  i_inv_left := by intros; apply Subsingleton.elim
  i_inv_right := by intros; apply Subsingleton.elim
  i_nat := by intros; apply Subsingleton.elim
  i_unit_left := by intro g X; cases g <;> cases X <;> exact heq_of_eq (Subsingleton.elim _ _)
  i_unit_right := by intro g X; cases g <;> cases X <;> exact heq_of_eq (Subsingleton.elim _ _)
  i_cocycle := by intro k h g X; cases k <;> cases h <;> cases g <;> cases X <;> exact heq_of_eq (Subsingleton.elim _ _)

abbrev ints : PreAddCat where
  Obj := Unit
  Hom _ _ := Int
  id _ := 1
  comp := (· * ·)
  id_comp := by intros; simp
  comp_id := by intros; simp
  comp_assoc := by intros; apply mul_assoc
  zero _ _ := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := by intros; apply add_assoc
  zero_add := by intros; simp
  add_zero := by intros; simp
  add_left_neg := by intros; simp
  add_comm := by intros; apply add_comm
  comp_zero := by intros; simp
  zero_comp := by intros; simp
  comp_add := by intros; apply mul_add
  add_comp := by intros; apply add_mul

abbrev triv : CatAction two ints.toCat where
  F _ := { obj := id, map := id, map_id := by intros; rfl, map_comp := by intros; rfl }
  u _ := (1 : Int)
  uInv _ := (1 : Int)
  u_inv_left := by intros; rfl
  u_inv_right := by intros; rfl
  u_nat := by intro X Y f; change (1 : Int) * (f : Int) = (f : Int) * 1; simp
  i _ _ _ := (1 : Int)
  iInv _ _ _ := (1 : Int)
  i_inv_left := by intros; rfl
  i_inv_right := by intros; rfl
  i_nat := by intro g h X Y f; change (1 : Int) * (f : Int) = (f : Int) * 1; simp
  i_unit_left := by intros; rfl
  i_unit_right := by intros; rfl
  i_cocycle := by intros; rfl

def signed (b : Bool) : EquivObj triv where
  X := ()
  phi g := (if b && g then -1 else 1 : Int)
  phi_iso g := by refine ⟨(if b && g then -1 else 1 : Int), ?_, ?_⟩ <;> cases b <;> cases g <;> rfl
  phi_one := by cases b <;> rfl
  phi_mul := by intro g h; cases b <;> cases g <;> cases h <;> rfl

end OMA.P_mo_144844

open OMA.P_mo_144844

theorem OMA.solution : type_of% @OMA.S_mo_144844.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G C A; exact ⟨orbit A, inc A, jj A, jiso A, fun D => ⟨universal A D⟩⟩
  · intro G C A; exact ⟨equivCat A, forget A, rfl, fun X Y a b h => hom_ext A h⟩
  · intro G C A h
    exact ⟨equivAdd A h, forget A, rfl, ⟨fun X Y => rfl, fun a b => rfl⟩⟩
  · refine ⟨two, disc, swapA, false, true, ⟨fun h => Bool.noConfusion h.down⟩, ⟨fun E => ?_⟩, orbit swapA, inc swapA, fun D => ⟨universal swapA D⟩, jj swapA true false, jiso swapA true false⟩
    have h := (E.phi true).down
    change Bool.xor true E.X = E.X at h
    generalize E.X = x at h
    cases x <;> contradiction
  · refine ⟨two, ints, triv, fun g => ⟨fun X Y => rfl, fun a b => rfl⟩, signed false, signed true, rfl, ?_⟩
    intro h
    have e := congrArg (fun E : EquivObj triv => (E.phi true : Int)) h
    exact (by decide : (1 : Int) ≠ -1) e

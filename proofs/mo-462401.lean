import OMAStatements.S_mo_462401
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_462401

namespace OMA.X462401

/-! ## General category lemmas -/

lemma eqToHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id X := by
  subst h; exact C.id_comp _

lemma eqToHom_comp_symm {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id Y := by
  subst h; exact C.id_comp _

lemma endoPow_id (C : SmallCat) (X : C.Obj) (n : ℕ) : endoPow C X (C.id X) n = C.id X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show C.comp (C.id X) (endoPow C X (C.id X) n) = C.id X
    rw [ih, C.id_comp]

lemma endoPow_succ' (C : SmallCat) (X : C.Obj) (f : C.Hom X X) (n : ℕ) :
    endoPow C X f (n + 1) = C.comp (endoPow C X f n) f := by
  induction n with
  | zero =>
    show C.comp f (C.id X) = C.comp (C.id X) f
    rw [C.comp_id, C.id_comp]
  | succ n ih =>
    show C.comp f (endoPow C X f (n + 1)) = C.comp (C.comp f (endoPow C X f n)) f
    rw [ih, C.comp_assoc]

lemma endoPow_add (C : SmallCat) (X : C.Obj) (f : C.Hom X X) (a b : ℕ) :
    endoPow C X f (a + b) = C.comp (endoPow C X f a) (endoPow C X f b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (C.id_comp _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    show C.comp f (endoPow C X f (a + b)) = C.comp (C.comp f (endoPow C X f a)) _
    rw [ih, C.comp_assoc]

lemma endoPow_mod (C : SmallCat) (X : C.Obj) (f : C.Hom X X) (k : ℕ)
    (hk : endoPow C X f k = C.id X) (n : ℕ) : endoPow C X f n = endoPow C X f (n % k) := by
  have hq : ∀ q, endoPow C X f (k * q) = C.id X := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, endoPow_add, ih, hk, C.id_comp]
  conv_lhs => rw [← Nat.mod_add_div n k]
  rw [endoPow_add, hq, C.comp_id]

lemma endoPow_op (C : SmallCat) (X : C.Obj) (f : C.Hom X X) (n : ℕ) :
    endoPow (OpCat C) X f n = endoPow C X f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show C.comp (endoPow (OpCat C) X f n) f = endoPow C X f (n + 1)
    rw [ih, endoPow_succ']

lemma map_endoPow {C D : SmallCat} (F : CatFunctor C D) (X : C.Obj) (f : C.Hom X X) (n : ℕ) :
    F.map (endoPow C X f n) = endoPow D (F.obj X) (F.map f) n := by
  induction n with
  | zero => exact F.map_id X
  | succ n ih =>
    show F.map (C.comp f (endoPow C X f n)) = D.comp (F.map f) (endoPow D (F.obj X) (F.map f) n)
    rw [F.map_comp, ih]

/-! ## Paracyclic computations -/

def shiftBy (n : ℕ) (c : ℤ) : ParaMap n n where
  toFun x := x + c
  monotone _ _ h := by omega
  periodic x := by omega

lemma lam_eq {m n : ℕ} (f g : ParaMap m n) (c : ℤ)
    (h : ∀ x, g.toFun x = f.toFun x + c * (n + 1 : ℕ)) :
    (Quotient.mk (cyclicSetoid m n) f : Lambda.Hom m n) = Quotient.mk (cyclicSetoid m n) g :=
  Quotient.sound ⟨c, h⟩

lemma lamK_eq {k m n : ℕ} (f g : ParaMap m n) (c : ℤ)
    (h : ∀ x, g.toFun x = f.toFun x + c * (k * (n + 1) : ℕ)) :
    (Quotient.mk (cyclicKSetoid k m n) f : (LambdaK k).Hom m n) =
      Quotient.mk (cyclicKSetoid k m n) g :=
  Quotient.sound ⟨c, h⟩

lemma tau_pow (n j : ℕ) :
    endoPow Lambda n (tauGen n) j = Quotient.mk (cyclicSetoid n n) (shiftBy n j) := by
  induction j with
  | zero => exact lam_eq _ _ 0 (fun x => by simp [ParaMap.id, shiftBy])
  | succ j ih =>
    show Lambda.comp (tauGen n) (endoPow Lambda n (tauGen n) j) = _
    rw [ih]
    exact lam_eq _ _ 0 (fun x => by simp [ParaMap.comp, ParaMap.shift, shiftBy]; omega)

lemma tau_pow_k (k : ℕ) [NeZero k] :
    endoPow Lambda (k - 1 : ℕ) (tauGen (k - 1)) k = Lambda.id (k - 1 : ℕ) := by
  rw [tau_pow]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  exact lam_eq _ _ (-1) (fun x => by simp only [shiftBy, ParaMap.id]; push_cast; omega)

lemma theta_pow (k n j : ℕ) :
    endoPow (LambdaK k) n (thetaK k n) j =
      Quotient.mk (cyclicKSetoid k n n) (shiftBy n (j * (n + 1 : ℕ))) := by
  induction j with
  | zero => exact lamK_eq _ _ 0 (fun x => by simp [ParaMap.id, shiftBy])
  | succ j ih =>
    show (LambdaK k).comp (thetaK k n) (endoPow (LambdaK k) n (thetaK k n) j) = _
    rw [ih]
    exact lamK_eq _ _ 0 (fun x => by
      simp only [ParaMap.comp, ParaMap.theta, shiftBy]; push_cast; ring)

lemma theta_pow_k (k n : ℕ) : endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n := by
  rw [theta_pow]
  exact lamK_eq _ _ (-1) (fun x => by simp only [shiftBy, ParaMap.id]; push_cast; ring)

lemma theta_central (k : ℕ) {m n : ℕ} (f : (LambdaK k).Hom m n) :
    (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m) := by
  induction f using Quotient.inductionOn with
  | h f =>
    show Quotient.mk (cyclicKSetoid k m n) (ParaMap.comp (ParaMap.theta n) f) =
      Quotient.mk (cyclicKSetoid k m n) (ParaMap.comp f (ParaMap.theta m))
    exact lamK_eq _ _ 0 (fun x => by
      simp only [ParaMap.comp, ParaMap.theta]; rw [f.periodic]; simp)

lemma sd_theta (k : ℕ) [NeZero k] :
    (sdFunctor k).map (thetaK k 0) = tauGen ((sdFunctor k).obj (0 : ℕ)) := by
  exact Quotient.sound ⟨0, fun x => by simp [ParaMap.theta, ParaMap.shift]⟩

lemma tau_conj {a b : ℕ} (h : a = b) :
    Lambda.comp (eqToHom h.symm) (Lambda.comp (tauGen b) (eqToHom h)) = tauGen a := by
  subst h
  exact (Lambda.id_comp _).trans (Lambda.comp_id _)

lemma Xtau_conj {C : SmallCat} (X : CatFunctor (OpCat Lambda) C) {a b : ℕ} (h : a = b) :
    C.comp (eqToHom (congrArg X.obj h).symm)
      (C.comp (X.map (tauGen b)) (eqToHom (congrArg X.obj h))) = X.map (tauGen a) := by
  subst h
  exact (C.id_comp _).trans (C.comp_id _)

lemma heq_app {C : SmallCat} {X Y : CatFunctor (OpCat Lambda) C} (α : CatNatTrans X Y)
    {a b : ℕ} (h : a = b) : HEq (α.app a) (α.app b) := by
  subst h; rfl

/-! ## Part 1 -/

def liftF (k : ℕ) (C : SmallCat) (Y : CatFunctor (OpCat (LambdaK k)) C) :
    CatFunctor (OpCat (LambdaK k)) (ActionCat C k) where
  obj (n : ℕ) := ⟨Y.obj n, Y.map (thetaK k n), by
    exact (map_endoPow Y n (thetaK k n) k).symm.trans
      ((congrArg Y.map ((endoPow_op _ _ _ k).trans (theta_pow_k k n))).trans (Y.map_id n))⟩
  map {m n : ℕ} f := ⟨Y.map f, by
    show C.comp (Y.map (thetaK k n)) (Y.map f) = C.comp (Y.map f) (Y.map (thetaK k m))
    exact (Y.map_comp (thetaK k n) f).symm.trans
      ((congrArg Y.map (theta_central k f).symm).trans (Y.map_comp f (thetaK k m)))⟩
  map_id n := Subtype.ext (Y.map_id n)
  map_comp g f := Subtype.ext (Y.map_comp g f)

def phiObjF (k : ℕ) [NeZero k] (C : SmallCat) (X : CatFunctor (OpCat Lambda) C) :
    ActionObj C k :=
  (liftF k C (X.comp (sdFunctor k).op)).obj (0 : ℕ)

def phiMapF (k : ℕ) [NeZero k] (C : SmallCat) {X Y : CatFunctor (OpCat Lambda) C}
    (α : CatNatTrans X Y) : (ActionCat C k).Hom (phiObjF k C X) (phiObjF k C Y) :=
  ⟨α.app ((sdFunctor k).obj (0 : ℕ)), (α.nat ((sdFunctor k).map (thetaK k 0))).symm⟩

lemma h0lem (k : ℕ) [NeZero k] : (sdFunctor k).obj (0 : ℕ) = k - 1 := by
  show k * (0 + 1) - 1 = k - 1
  simp

theorem part1 : ∀ (k : ℕ) [NeZero k],
      (∀ n : ℕ, endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n) ∧
      (∀ {m n : ℕ} (f : (LambdaK k).Hom m n),
        (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m)) ∧
      (∃ h0 : (sdFunctor k).obj (0 : ℕ) = k - 1,
        (sdFunctor k).map (thetaK k 0) =
          Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0))) ∧
      (∀ (C : SmallCat),
        ∃ (lift : CatFunctor (OpCat (LambdaK k)) C →
            CatFunctor (OpCat (LambdaK k)) (ActionCat C k))
          (phiObj : CatFunctor (OpCat Lambda) C → ActionObj C k)
          (phiMap : ∀ {X Y : CatFunctor (OpCat Lambda) C},
            CatNatTrans X Y → (ActionCat C k).Hom (phiObj X) (phiObj Y)),
          (∀ Y, (actionForget C k).comp (lift Y) = Y) ∧
          (∀ Y (n : ℕ), ∃ hobj : ((lift Y).obj n).obj = Y.obj n,
            ((lift Y).obj n).act =
              C.comp (eqToHom hobj.symm) (C.comp (Y.map (thetaK k n)) (eqToHom hobj))) ∧
          (∀ X, phiObj X = (lift (X.comp (sdFunctor k).op)).obj (0 : ℕ)) ∧
          (∀ X, ∃ hobj : (phiObj X).obj = X.obj (k - 1),
            (phiObj X).act =
              C.comp (eqToHom hobj.symm)
                (C.comp (X.map (tauGen (k - 1))) (eqToHom hobj))) ∧
          (∀ {X Y} (α : CatNatTrans X Y),
            HEq (phiMap α).1 (α.app (k - 1)))) := by
  intro k _
  refine ⟨fun n => theta_pow_k k n, fun f => theta_central k f,
    ⟨h0lem k, by rw [sd_theta]; exact (tau_conj (h0lem k)).symm⟩, fun C => ?_⟩
  refine ⟨liftF k C, phiObjF k C, fun α => phiMapF k C α, fun Y => rfl, fun Y n => ⟨rfl, ?_⟩,
    fun X => rfl, fun X => ⟨congrArg X.obj (h0lem k), ?_⟩, fun α => by
      show HEq (α.app ((sdFunctor k).obj (0 : ℕ))) _
      exact heq_app α (h0lem k)⟩
  · exact ((C.id_comp _).trans (C.comp_id _)).symm
  · show X.map ((sdFunctor k).map (thetaK k 0)) = _
    exact (congrArg X.map (sd_theta k)).trans (Xtau_conj X (h0lem k)).symm

/-! ## Part 2 -/

lemma para00 (p : ParaMap 0 0) (x : ℤ) : p.toFun x = p.toFun 0 + x := by
  have hp : ∀ y, p.toFun (y + 1) = p.toFun y + 1 := by
    intro y; have := p.periodic y; simpa using this
  induction x using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hp, ih]; ring
  | pred i ih =>
    have := hp (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at this
    omega

lemma hom00 (f g : Lambda.Hom (0 : ℕ) (0 : ℕ)) : f = g := by
  induction f using Quotient.inductionOn with
  | h f =>
  induction g using Quotient.inductionOn with
  | h g =>
  exact lam_eq f g (g.toFun 0 - f.toFun 0) (fun x => by
    rw [para00 f x, para00 g x]; ring)

def constD (n : ℕ) : DeltaMap n 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
def constU (n : ℕ) : DeltaMap 0 n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def hMap (n : ℕ) : Lambda.Hom n (0 : ℕ) := deltaToLambda.map (constD n)
def gMap (n : ℕ) : Lambda.Hom (0 : ℕ) n := deltaToLambda.map (constU n)

section part2
variable {C : SmallCat} (X : CatFunctor (OpCat Lambda) C)

lemma right_inv' {n : ℕ} (g : Lambda.Hom (0 : ℕ) n) :
    C.comp (X.map g) (X.map (hMap n)) = C.id (X.obj (0 : ℕ)) := by
  exact (X.map_comp g (hMap n)).symm.trans
    ((congrArg X.map (hom00 (Lambda.comp (hMap n) g) (Lambda.id (0 : ℕ)))).trans
      (X.map_id (0 : ℕ)))

lemma map_eq_inv {n : ℕ} (inv : C.Hom (X.obj n) (X.obj (0 : ℕ)))
    (h2 : C.comp (X.map (hMap n)) inv = C.id (X.obj n)) (g : Lambda.Hom (0 : ℕ) n) :
    X.map g = inv := by
  calc X.map g = C.comp (X.map g) (C.comp (X.map (hMap n)) inv) := by rw [h2, C.comp_id]
    _ = inv := by rw [← C.comp_assoc, right_inv', C.id_comp]

variable {X}

lemma left_inv' (hX : IsAllIso X) {n : ℕ} (g : Lambda.Hom (0 : ℕ) n) :
    C.comp (X.map (hMap n)) (X.map g) = C.id (X.obj n) := by
  obtain ⟨inv, _, h2⟩ := hX (hMap n)
  rw [map_eq_inv X inv h2 g]; exact h2

lemma key (hX : IsAllIso X) {n : ℕ} (g g' : Lambda.Hom (0 : ℕ) n) : X.map g = X.map g' := by
  obtain ⟨inv, _, h2⟩ := hX (hMap n)
  rw [map_eq_inv X inv h2 g, map_eq_inv X inv h2 g']

lemma tau_id (hX : IsAllIso X) (n : ℕ) : X.map (tauGen n) = C.id (X.obj n) := by
  have e : C.comp (X.map (gMap n)) (X.map (tauGen n)) = X.map (gMap n) := by
    exact (X.map_comp _ _).symm.trans (key hX _ _)
  calc X.map (tauGen n) = C.comp (C.comp (X.map (hMap n)) (X.map (gMap n))) (X.map (tauGen n)) := by
        rw [left_inv' hX, C.id_comp]
    _ = C.id (X.obj n) := by rw [C.comp_assoc, e, left_inv' hX]

end part2

def etaF (k : ℕ) (C : SmallCat) (X : CatFunctor (OpCat Lambda) C) (hX : IsAllIso X) :
    PSigma fun (hpow : endoPow C (X.obj (k - 1)) (X.map (tauGen (k - 1))) k = C.id (X.obj (k - 1))) =>
      CatIso (ActionCat C k)
        ⟨X.obj (k - 1), X.map (tauGen (k - 1)), hpow⟩
        (trivActionObj C k (X.obj (0 : ℕ))) :=
  ⟨(congrArg (fun t => endoPow C (X.obj (k - 1 : ℕ)) t k) (tau_id hX (k - 1))).trans
      (endoPow_id C _ k),
    { hom := ⟨X.map (gMap (k - 1)), by
        exact (C.id_comp _).trans ((C.comp_id _).symm.trans
          (congrArg (C.comp (X.map (gMap (k - 1)))) (tau_id hX (k - 1)).symm))⟩
      inv := ⟨X.map (hMap (k - 1)), by
        exact (congrArg (fun t => C.comp t (X.map (hMap (k - 1)))) (tau_id hX (k - 1))).trans
          ((C.id_comp _).trans (C.comp_id _).symm)⟩
      hom_inv := Subtype.ext (left_inv' hX _)
      inv_hom := Subtype.ext (right_inv' X _) }⟩

theorem part2 : ∀ (k : ℕ) [NeZero k] (C : SmallCat),
      (∀ (X : CatFunctor (OpCat Lambda) C), IsAllIso X →
        (∃ ι : ∀ n : ℕ, C.Hom (X.obj n) (X.obj (0 : ℕ)), IsColimitDelta X (X.obj (0 : ℕ)) ι) ∧
        (∀ n : ℕ, X.map (tauGen n) = C.id (X.obj n))) ∧
      (∃ (η : ∀ (X : CatFunctor (OpCat Lambda) C) (_ : IsAllIso X),
          PSigma fun (hpow : endoPow C (X.obj (k - 1)) (X.map (tauGen (k - 1))) k = C.id (X.obj (k - 1))) =>
            CatIso (ActionCat C k)
              ⟨X.obj (k - 1), X.map (tauGen (k - 1)), hpow⟩
              (trivActionObj C k (X.obj (0 : ℕ)))),
        ∀ {X Y : CatFunctor (OpCat Lambda) C} (hX : IsAllIso X) (hY : IsAllIso Y)
          (α : CatNatTrans X Y),
          C.comp (α.app (0 : ℕ)) (η X hX).2.hom.1 = C.comp (η Y hY).2.hom.1 (α.app (k - 1))) := by
  intro k _ C
  refine ⟨fun X hX => ⟨⟨fun n => X.map (gMap n), ?_, ?_⟩, tau_id hX⟩,
    ⟨etaF k C, fun hX hY α => α.nat (gMap (k - 1))⟩⟩
  · intro m n f
    exact (X.map_comp _ _).symm.trans (key hX _ _)
  · intro Z c hc
    refine ⟨c (0 : ℕ), fun n => hc (constU n), fun u hu => ?_⟩
    have h0 := hu (0 : ℕ)
    have : X.map (gMap (0 : ℕ)) = C.id (X.obj (0 : ℕ)) := by
      exact (key hX (gMap (0 : ℕ)) (Lambda.id (0 : ℕ))).trans (X.map_id (0 : ℕ))
    exact ((C.comp_id u).symm.trans (congrArg (C.comp u) this.symm)).trans h0

/-! ## Part 3 -/

def jF (k : ℕ) [NeZero k] : CatFunctor (KLambda k) Lambda where
  obj _ := k - 1
  map f := endoPow Lambda (k - 1) (tauGen (k - 1)) f.shift.val
  map_id n := by
    show endoPow Lambda (k - 1) (tauGen (k - 1)) (0 : ZMod k).val = Lambda.id (k - 1)
    rw [ZMod.val_zero]; rfl
  map_comp g f := by
    show endoPow Lambda (k - 1) (tauGen (k - 1)) (f.shift + g.shift).val =
      Lambda.comp (endoPow Lambda (k - 1) (tauGen (k - 1)) g.shift.val)
        (endoPow Lambda (k - 1) (tauGen (k - 1)) f.shift.val)
    exact (congrArg (endoPow Lambda (k - 1 : ℕ) (tauGen (k - 1))) (ZMod.val_add _ _)).trans
      ((endoPow_mod _ _ _ k (tau_pow_k k) _).symm.trans
        ((congrArg (endoPow Lambda (k - 1 : ℕ) (tauGen (k - 1))) (Nat.add_comm _ _)).trans
          (endoPow_add _ _ _ _ _)))

theorem part3 : ∀ (k : ℕ) [NeZero k],
      ∃ (j : CatFunctor (KLambda k) Lambda) (h0 : j.obj (fun (_ : ZMod k) => (0 : ℕ)) = k - 1),
        j.map (kLambdaGen k) =
          Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0)) := by
  intro k _
  refine ⟨jF k, rfl, ?_⟩
  show endoPow Lambda (k - 1) (tauGen (k - 1)) (1 : ZMod k).val =
    Lambda.comp (Lambda.id _) (Lambda.comp (tauGen (k - 1)) (Lambda.id _))
  exact (congrArg (endoPow Lambda (k - 1 : ℕ) (tauGen (k - 1))) (ZMod.val_one_eq_one_mod k)).trans
    ((endoPow_mod _ _ _ k (tau_pow_k k) 1).symm.trans (Lambda.id_comp _).symm)

/-! ## Part 4 -/

section mon
variable (M : StrictSymMonCat) (A : MonoidObj M)
  (inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj))

lemma one_tensor_eq (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj)) :
    M.tensorHom A.one (M.cat.id A.obj) = M.cat.comp inv (eqToHom (M.unit_tensorObj A.obj)) := by
  rw [← A.one_mul, ← M.cat.comp_assoc, h1, M.cat.id_comp]

lemma tensor_one_eq (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj)) :
    M.tensorHom (M.cat.id A.obj) A.one = M.cat.comp inv (eqToHom (M.tensorObj_unit A.obj)) := by
  rw [← A.mul_one, ← M.cat.comp_assoc, h1, M.cat.id_comp]

lemma braid_eq_id (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj)) :
    M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) := by
  have hn := M.braid_natural A.one (M.cat.id A.obj)
  rw [one_tensor_eq M A inv h1, tensor_one_eq M A inv h1, M.cat.comp_assoc inv,
    M.braid_unit_left, ← M.cat.comp_assoc] at hn
  have hc : M.cat.comp (M.braid A.obj A.obj) inv = inv := by
    have := congrArg (fun z => M.cat.comp z (eqToHom (M.unit_tensorObj A.obj).symm)) hn
    simp only [M.cat.comp_assoc, eqToHom_comp_symm, M.cat.comp_id] at this
    exact this
  calc M.braid A.obj A.obj = M.cat.comp (M.braid A.obj A.obj) (M.cat.comp inv A.mul) := by
        rw [h1, M.cat.comp_id]
    _ = M.cat.comp inv A.mul := by rw [← M.cat.comp_assoc, hc]
    _ = _ := h1

lemma bubble_id (X : M.cat.Obj) (hb : M.braid X X = M.cat.id (M.tensorObj X X)) :
    ∀ n, bubbleRight M X n = M.cat.id (tensorPow M X (n + 1)) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bubbleRight, ih, hb, M.tensorHom_id, M.tensorHom_id, M.cat.id_comp]
    exact (M.cat.id_comp _).trans (eqToHom_symm_comp _)

def invMul : ∀ n : ℕ, M.cat.Hom A.obj (tensorPow M A.obj (n + 1))
  | 0 => eqToHom (M.unit_tensorObj A.obj).symm
  | n + 1 => M.cat.comp (M.tensorHom (invMul n) (M.cat.id A.obj)) inv

variable (h1 : M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj))
  (h2 : M.cat.comp A.mul inv = M.cat.id A.obj)
include h1 h2

lemma invMul_iter : ∀ n, M.cat.comp (invMul M A inv n) (iterMul M A n) =
    M.cat.id (tensorPow M A.obj (n + 1)) := by
  intro n
  induction n with
  | zero => exact eqToHom_symm_comp _
  | succ n ih =>
    show M.cat.comp (M.cat.comp (M.tensorHom (invMul M A inv n) (M.cat.id A.obj)) inv)
      (M.cat.comp A.mul (M.tensorHom (iterMul M A n) (M.cat.id A.obj))) = _
    rw [M.cat.comp_assoc, ← M.cat.comp_assoc inv, h1, M.cat.id_comp, ← M.tensorHom_comp, ih,
      M.cat.id_comp, M.tensorHom_id]
    rfl

lemma iter_invMul : ∀ n, M.cat.comp (iterMul M A n) (invMul M A inv n) = M.cat.id A.obj := by
  intro n
  induction n with
  | zero => exact eqToHom_comp_symm _
  | succ n ih =>
    show M.cat.comp (M.cat.comp A.mul (M.tensorHom (iterMul M A n) (M.cat.id A.obj)))
      (M.cat.comp (M.tensorHom (invMul M A inv n) (M.cat.id A.obj)) inv) = _
    rw [M.cat.comp_assoc, ← M.cat.comp_assoc (M.tensorHom (iterMul M A n) (M.cat.id A.obj)),
      ← M.tensorHom_comp, ih, M.cat.id_comp, M.tensorHom_id, M.cat.id_comp, h2]

def bcyc : CatFunctor (OpCat Lambda) M.cat where
  obj (n : ℕ) := tensorPow M A.obj (n + 1)
  map {m n : ℕ} _ := M.cat.comp (invMul M A inv n) (iterMul M A m)
  map_id n := invMul_iter M A inv h1 h2 n
  map_comp {a b c : ℕ} g f := by
    show _ = M.cat.comp (M.cat.comp (invMul M A inv c) (iterMul M A b))
      (M.cat.comp (invMul M A inv b) (iterMul M A a))
    rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A b), iter_invMul M A inv h1 h2,
      M.cat.id_comp]

end mon

theorem part4 : ∀ (M : StrictSymMonCat) (A : MonoidObj M)
      (_ : ∃ inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj),
        M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj) ∧
        M.cat.comp A.mul inv = M.cat.id A.obj)
      (k : ℕ) [NeZero k],
      M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) ∧
      bubbleRight M A.obj (k - 1) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
      (∃ inv : M.cat.Hom A.obj (tensorPow M A.obj (k - 1 + 1)),
        M.cat.comp inv (iterMul M A (k - 1)) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
        M.cat.comp (iterMul M A (k - 1)) inv = M.cat.id A.obj) ∧
      ∃ (Bcyc : CatFunctor (OpCat Lambda) M.cat)
        (hpow : endoPow M.cat (tensorPow M A.obj (k - 1 + 1)) (bubbleRight M A.obj (k - 1)) k =
          M.cat.id (tensorPow M A.obj (k - 1 + 1)))
        (iso : CatIso (ActionCat M.cat k)
          ⟨tensorPow M A.obj (k - 1 + 1), bubbleRight M A.obj (k - 1), hpow⟩
          (trivActionObj M.cat k A.obj)),
        (∀ n : ℕ, Bcyc.obj n = tensorPow M A.obj (n + 1)) ∧
        (∀ n : ℕ, ∃ hn : Bcyc.obj n = tensorPow M A.obj (n + 1),
          Bcyc.map (tauGen n) =
            M.cat.comp (eqToHom hn.symm) (M.cat.comp (bubbleRight M A.obj n) (eqToHom hn))) ∧
        IsAllIso Bcyc ∧
        iso.hom.1 = iterMul M A (k - 1) := by
  intro M A hinv k _
  obtain ⟨inv, h1, h2⟩ := hinv
  have hb := braid_eq_id M A inv h1
  have hbub := bubble_id M A.obj hb
  refine ⟨hb, hbub _, ⟨invMul M A inv (k - 1), invMul_iter M A inv h1 h2 _,
    iter_invMul M A inv h1 h2 _⟩, bcyc M A inv h1 h2,
    (congrArg (fun t => endoPow M.cat _ t k) (hbub (k - 1))).trans (endoPow_id _ _ k),
    { hom := ⟨iterMul M A (k - 1), by
        exact (M.cat.id_comp _).trans ((M.cat.comp_id _).symm.trans
          (congrArg (M.cat.comp (iterMul M A (k - 1))) (hbub (k - 1)).symm))⟩
      inv := ⟨invMul M A inv (k - 1), by
        exact (congrArg (fun t => M.cat.comp t (invMul M A inv (k - 1))) (hbub (k - 1))).trans
          ((M.cat.id_comp _).trans (M.cat.comp_id _).symm)⟩
      hom_inv := Subtype.ext (invMul_iter M A inv h1 h2 _)
      inv_hom := Subtype.ext (iter_invMul M A inv h1 h2 _) },
    fun n => rfl, fun n => ⟨rfl, ?_⟩, ?_, rfl⟩
  · show M.cat.comp (invMul M A inv n) (iterMul M A n) =
      M.cat.comp (M.cat.id _) (M.cat.comp (bubbleRight M A.obj n) (M.cat.id _))
    exact (invMul_iter M A inv h1 h2 n).trans (((M.cat.id_comp _).trans
      ((congrArg (fun t => M.cat.comp t (M.cat.id _)) (hbub n)).trans (M.cat.id_comp _))).symm)
  · intro m n f
    refine ⟨M.cat.comp (invMul M A inv m) (iterMul M A n), ?_, ?_⟩
    · show M.cat.comp (M.cat.comp (invMul M A inv m) (iterMul M A n))
        (M.cat.comp (invMul M A inv n) (iterMul M A m)) = _
      rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A n), iter_invMul M A inv h1 h2,
        M.cat.id_comp, invMul_iter M A inv h1 h2]
      rfl
    · show M.cat.comp (M.cat.comp (invMul M A inv n) (iterMul M A m))
        (M.cat.comp (invMul M A inv m) (iterMul M A n)) = _
      rw [M.cat.comp_assoc, ← M.cat.comp_assoc (iterMul M A m), iter_invMul M A inv h1 h2,
        M.cat.id_comp, invMul_iter M A inv h1 h2]
      rfl

end OMA.X462401

theorem OMA.solution : type_of% @OMA.S_mo_462401.main :=
  ⟨OMA.X462401.part1, OMA.X462401.part2, OMA.X462401.part3, OMA.X462401.part4⟩

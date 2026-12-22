import OMAStatements.S_mo_224066

open OMA.S_mo_224066

namespace OMA.P_mo_224066

section AModuleLemmas

variable {A : Type} [CommRing A] (M : AModule A)

lemma amod_add_left_cancel {x y z : M.carrier} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rwa [← M.add_assoc, M.add_left_neg, M.zero_add, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1

lemma amod_add_right_neg (x : M.carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

lemma amod_add_left_comm (x y z : M.carrier) : M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

lemma amod_add_right_comm (x y z : M.carrier) : M.add (M.add x y) z = M.add (M.add x z) y := by
  rw [M.add_assoc, M.add_comm y z, ← M.add_assoc]

lemma amod_neg_eq_of_add_eq_zero {x y : M.carrier} (h : M.add x y = M.zero) : M.neg x = y := by
  apply amod_add_left_cancel M (x := x)
  rw [amod_add_right_neg, h]

lemma amod_neg_zero : M.neg M.zero = M.zero := by
  apply amod_neg_eq_of_add_eq_zero
  rw [M.zero_add]

lemma amod_neg_neg (x : M.carrier) : M.neg (M.neg x) = x := by
  apply amod_neg_eq_of_add_eq_zero
  rw [M.add_left_neg]

lemma amod_neg_add (x y : M.carrier) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply amod_neg_eq_of_add_eq_zero
  rw [M.add_assoc, amod_add_left_comm M y (M.neg x) (M.neg y), amod_add_right_neg, M.add_zero]
  rw [M.add_comm x (M.neg x), M.add_left_neg]

lemma amod_smul_zero (a : A) : M.smul a M.zero = M.zero := by
  apply amod_add_left_cancel M (x := M.smul a M.zero)
  rw [← M.smul_add, M.zero_add, M.add_zero]

lemma amod_zero_smul (x : M.carrier) : M.smul 0 x = M.zero := by
  apply amod_add_left_cancel M (x := M.smul 0 x)
  rw [← M.add_smul, _root_.zero_add, M.add_zero]

lemma amod_neg_smul (a : A) (x : M.carrier) : M.smul (-a) x = M.neg (M.smul a x) := by
  symm
  apply amod_neg_eq_of_add_eq_zero
  rw [← M.add_smul, add_neg_cancel, amod_zero_smul]

lemma amod_smul_neg (a : A) (x : M.carrier) : M.smul a (M.neg x) = M.neg (M.smul a x) := by
  symm
  apply amod_neg_eq_of_add_eq_zero
  rw [← M.smul_add, amod_add_right_neg, amod_smul_zero]

lemma amod_add_four_swap (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, amod_add_left_comm M b c d, ← M.add_assoc]

lemma amod_add_neg_sub_cancel (x y z : M.carrier) :
    M.add (M.add x (M.neg z)) (M.neg (M.add y (M.neg z))) = M.add x (M.neg y) := by
  rw [amod_neg_add, amod_neg_neg, amod_add_four_swap, M.add_left_neg, M.add_zero]

lemma amod_sub_sub_cancel (x y : M.carrier) :
    M.add x (M.neg (M.add x (M.neg y))) = y := by
  rw [amod_neg_add, amod_neg_neg, ← M.add_assoc, amod_add_right_neg, M.zero_add]

lemma amod_smul_sub_add_cancel (a : A) (x y z : M.carrier) :
    M.add (M.smul a x) (M.neg (M.add (M.smul a y) (M.neg z))) =
      M.add z (M.smul a (M.add x (M.neg y))) := by
  rw [amod_neg_add, amod_neg_neg, M.add_comm (M.neg (M.smul a y)) z, ← M.add_assoc]
  rw [M.add_comm (M.smul a x) z, M.add_assoc, M.smul_add, amod_smul_neg]

lemma amod_cancel_mid_4 (x y w : M.carrier) :
    M.add (M.add x y) (M.add (M.neg y) w) = M.add x w := by
  rw [M.add_assoc, ← M.add_assoc y, amod_add_right_neg, M.zero_add]

lemma amod_bracket_cancel_4 (a b c d e f : M.carrier) :
    M.add (M.add (M.add a b) (M.add c d)) (M.neg (M.add (M.add e c) (M.add b f))) =
      M.add (M.add a (M.neg e)) (M.add d (M.neg f)) := by
  rw [amod_neg_add, amod_neg_add, amod_neg_add]
  rw [amod_add_four_swap M a b c d, amod_add_four_swap M (M.neg e) (M.neg c) (M.neg b) (M.neg f)]
  rw [M.add_comm (M.add (M.neg e) (M.neg b)), amod_add_four_swap M (M.add a c) (M.add b d)]
  rw [amod_cancel_mid_4 M a c (M.neg f)]
  rw [M.add_comm b d, M.add_comm (M.neg e) (M.neg b), amod_cancel_mid_4 M d b (M.neg e)]
  rw [amod_add_four_swap M a (M.neg f) d (M.neg e), M.add_comm (M.neg f) (M.neg e), ← amod_add_four_swap]

lemma amod_right_bracket_cancel_4 (a b c d e f : M.carrier) :
    M.add (M.add (M.add a (M.neg b)) (M.neg (M.add c (M.neg d))))
      (M.neg (M.add (M.add e (M.neg c)) (M.neg (M.add b (M.neg f))))) =
      M.add (M.add a (M.neg e)) (M.neg (M.add f (M.neg d))) := by
  rw [amod_neg_add, amod_neg_add, amod_neg_add, amod_neg_add, amod_neg_add]
  rw [amod_neg_neg, amod_neg_neg, amod_neg_neg, amod_neg_neg]
  rw [amod_add_four_swap M a (M.neg b) (M.neg c) d, amod_add_four_swap M (M.neg e) c b (M.neg f)]
  rw [M.add_comm (M.add (M.neg e) b), amod_add_four_swap M (M.add a (M.neg c)) (M.add (M.neg b) d)]
  rw [M.add_assoc a (M.neg c), ← M.add_assoc (M.neg c) c, M.add_left_neg, M.zero_add]
  rw [M.add_comm (M.neg b) d, M.add_comm (M.neg e) b]
  rw [M.add_assoc d (M.neg b), ← M.add_assoc (M.neg b), M.add_left_neg, M.zero_add]
  rw [amod_neg_add, amod_neg_neg, M.add_comm (M.neg f) d]
  rw [amod_add_four_swap M a (M.neg f) d (M.neg e), M.add_comm (M.neg f) (M.neg e), ← amod_add_four_swap]

lemma alinear_map_zero {N : AModule A} (f : ALinearMap M N) : f.toFun M.zero = N.zero := by
  apply amod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

lemma alinear_map_neg {N : AModule A} (f : ALinearMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  symm
  apply amod_neg_eq_of_add_eq_zero
  rw [← f.map_add, amod_add_right_neg, alinear_map_zero]

lemma alinear_map_ext {N : AModule A} {f g : ALinearMap M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma alinear_map_modSum {N : AModule A} (f : ALinearMap M N) (xs : List M.carrier) :
    f.toFun (modSum M xs) = modSum N (xs.map f.toFun) := by
  induction xs with
  | nil => exact alinear_map_zero M f
  | cons x xs ih => simp [modSum, f.map_add, ih]

lemma modSum_map_smul (xs : List A) (m : M.carrier) :
    modSum M (xs.map fun a => M.smul a m) = M.smul xs.sum m := by
  induction xs with
  | nil => simp [modSum, amod_zero_smul]
  | cons a xs ih => simp [modSum, ih, M.add_smul]

lemma leftDMod_act_zero {lr : LieRinehart A} (L : LeftDMod lr) (ξ : lr.carrier) :
    L.act ξ L.zero = L.zero := by
  apply amod_add_left_cancel L.toAModule (x := L.act ξ L.zero)
  rw [← L.act_add_right, L.zero_add, L.add_zero]

lemma leftDMod_act_neg {lr : LieRinehart A} (L : LeftDMod lr) (ξ : lr.carrier) (m : L.carrier) :
    L.act ξ (L.neg m) = L.neg (L.act ξ m) := by
  symm
  apply amod_neg_eq_of_add_eq_zero
  rw [← L.act_add_right, amod_add_right_neg, leftDMod_act_zero]

lemma rightDMod_ract_zero {lr : LieRinehart A} (R : RightDMod lr) (ξ : lr.carrier) :
    R.ract R.zero ξ = R.zero := by
  apply amod_add_left_cancel R.toAModule (x := R.ract R.zero ξ)
  rw [← R.ract_add_left, R.zero_add, R.add_zero]

lemma rightDMod_ract_neg {lr : LieRinehart A} (R : RightDMod lr) (r : R.carrier) (ξ : lr.carrier) :
    R.ract (R.neg r) ξ = R.neg (R.ract r ξ) := by
  symm
  apply amod_neg_eq_of_add_eq_zero
  rw [← R.ract_add_left, amod_add_right_neg, rightDMod_ract_zero]

end AModuleLemmas

section DModIsoHelpers

variable {A : Type} [CommRing A] {lr : LieRinehart A}

def leftDModHomOfInv {M N : LeftDMod lr} (f : LeftDModHom M N)
    (g : ALinearMap N.toAModule M.toAModule)
    (hgf : ∀ m, g.toFun (f.toFun m) = m) (hfg : ∀ n, f.toFun (g.toFun n) = n) :
    LeftDModHom N M where
  toALinearMap := g
  map_act ξ n := by
    rw [← hgf (M.act ξ (g.toFun n)), f.map_act, hfg]

def leftDModIsoTrans {M N P : LeftDMod lr} (e₁ : LeftDModIso M N) (e₂ : LeftDModIso N P) :
    LeftDModIso M P where
  toHom := leftComp e₂.toHom e₁.toHom
  invHom := leftComp e₁.invHom e₂.invHom
  inv_to m := by simp [leftComp, e₂.inv_to, e₁.inv_to]
  to_inv p := by simp [leftComp, e₁.to_inv, e₂.to_inv]

def leftDModIsoSymm {M N : LeftDMod lr} (e : LeftDModIso M N) : LeftDModIso N M where
  toHom := e.invHom
  invHom := e.toHom
  inv_to := e.to_inv
  to_inv := e.inv_to

def rightDModHomOfInv {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂)
    (g : ALinearMap R₂.toAModule R₁.toAModule)
    (hgf : ∀ r, g.toFun (f.toFun r) = r) (hfg : ∀ r, f.toFun (g.toFun r) = r) :
    RightDModHom R₂ R₁ where
  toALinearMap := g
  map_ract r ξ := by
    rw [← hgf (R₁.ract (g.toFun r) ξ), f.map_ract, hfg]

def rightDModIsoTrans {R₁ R₂ R₃ : RightDMod lr}
    (e₁ : RightDModIso R₁ R₂) (e₂ : RightDModIso R₂ R₃) : RightDModIso R₁ R₃ where
  toHom := rightComp e₂.toHom e₁.toHom
  invHom := rightComp e₁.invHom e₂.invHom
  inv_to r := by simp [rightComp, e₂.inv_to, e₁.inv_to]
  to_inv r := by simp [rightComp, e₁.to_inv, e₂.to_inv]

def rightDModIsoSymm {R₁ R₂ : RightDMod lr} (e : RightDModIso R₁ R₂) : RightDModIso R₂ R₁ where
  toHom := e.invHom
  invHom := e.toHom
  inv_to := e.to_inv
  to_inv := e.inv_to

end DModIsoHelpers

section TensorModule

variable {A : Type} [CommRing A]

def tzero {M N : AModule A} : ATensor M N := Quot.mk _ .zero

def freeSmul {M N : AModule A} (a : A) : FreeTensor M N → FreeTensor M N
  | .zero => .zero
  | .pure m n => .pure (M.smul a m) n
  | .add x y => .add (freeSmul a x) (freeSmul a y)
  | .neg x => .neg (freeSmul a x)

lemma freeSmul_rel {M N : AModule A} (a : A) {x y : FreeTensor M N}
    (h : TensorRel M N x y) :
    Quot.mk (TensorRel M N) (freeSmul a x) = Quot.mk (TensorRel M N) (freeSmul a y) := by
  induction h with
  | add_assoc x y z => exact Quot.sound (.add_assoc _ _ _)
  | zero_add x => exact Quot.sound (.zero_add _)
  | add_zero x => exact Quot.sound (.add_zero _)
  | add_left_neg x => exact Quot.sound (.add_left_neg _)
  | add_comm x y => exact Quot.sound (.add_comm _ _)
  | add_congr_left y _ ih =>
    change tadd (Quot.mk _ (freeSmul a _)) (Quot.mk _ (freeSmul a y)) =
      tadd (Quot.mk _ (freeSmul a _)) (Quot.mk _ (freeSmul a y))
    rw [ih]
  | add_congr_right x _ ih =>
    change tadd (Quot.mk _ (freeSmul a x)) (Quot.mk _ (freeSmul a _)) =
      tadd (Quot.mk _ (freeSmul a x)) (Quot.mk _ (freeSmul a _))
    rw [ih]
  | neg_congr _ ih =>
    change tneg (Quot.mk _ (freeSmul a _)) = tneg (Quot.mk _ (freeSmul a _))
    rw [ih]
  | pure_add_left m₁ m₂ n =>
    simp only [freeSmul, M.smul_add]
    exact Quot.sound (.pure_add_left _ _ _)
  | pure_add_right m n₁ n₂ =>
    simp only [freeSmul]
    exact Quot.sound (.pure_add_right _ _ _)
  | pure_smul b m n =>
    simp only [freeSmul]
    rw [← M.mul_smul, mul_comm a b, M.mul_smul]
    exact Quot.sound (.pure_smul _ _ _)

def tsmul {M N : AModule A} (a : A) : ATensor M N → ATensor M N :=
  Quot.lift (fun x => Quot.mk _ (freeSmul a x)) (fun _ _ h => freeSmul_rel a h)

lemma tadd_assoc_pre {M N : AModule A} (x y z : ATensor M N) :
    tadd (tadd x y) z = tadd x (tadd y z) := by
  induction x using Quot.ind
  induction y using Quot.ind
  induction z using Quot.ind
  exact Quot.sound (.add_assoc _ _ _)

lemma tadd_comm_pre {M N : AModule A} (x y : ATensor M N) :
    tadd x y = tadd y x := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound (.add_comm _ _)

lemma tzero_add_pre {M N : AModule A} (x : ATensor M N) :
    tadd tzero x = x := by
  induction x using Quot.ind
  exact Quot.sound (.zero_add _)

lemma tadd_left_neg_pre {M N : AModule A} (x : ATensor M N) :
    tadd (tneg x) x = tzero := by
  induction x using Quot.ind
  exact Quot.sound (.add_left_neg _)

lemma tadd_right_neg_pre {M N : AModule A} (x : ATensor M N) :
    tadd x (tneg x) = tzero :=
  (tadd_comm_pre x (tneg x)).trans (tadd_left_neg_pre x)

lemma tadd_left_comm_pre {M N : AModule A} (x y z : ATensor M N) :
    tadd x (tadd y z) = tadd y (tadd x z) := by
  rw [← tadd_assoc_pre, tadd_comm_pre x y, tadd_assoc_pre]

lemma tadd_four_swap_pre {M N : AModule A} (a b c d : ATensor M N) :
    tadd (tadd a b) (tadd c d) = tadd (tadd a c) (tadd b d) := by
  rw [tadd_assoc_pre, tadd_left_comm_pre b c d, ← tadd_assoc_pre]

lemma tneg_add_pre {M N : AModule A} (x y : ATensor M N) :
    tneg (tadd x y) = tadd (tneg x) (tneg y) := by
  have h : tadd (tadd (tneg x) (tneg y)) (tadd x y) = tzero := by
    rw [tadd_four_swap_pre, tadd_left_neg_pre, tadd_left_neg_pre, tzero_add_pre]
  have h1 := congrArg (fun z => tadd z (tneg (tadd x y))) h
  rw [tadd_assoc_pre, tadd_right_neg_pre, tadd_comm_pre _ tzero, tzero_add_pre,
    tzero_add_pre] at h1
  exact h1.symm

def tensorAModule (M N : AModule A) : AModule A where
  carrier := ATensor M N
  zero := tzero
  add := tadd
  neg := tneg
  smul := tsmul
  add_assoc x y z := by
    induction x using Quot.ind
    induction y using Quot.ind
    induction z using Quot.ind
    exact Quot.sound (.add_assoc _ _ _)
  zero_add x := by
    induction x using Quot.ind
    exact Quot.sound (.zero_add _)
  add_zero x := by
    induction x using Quot.ind
    exact Quot.sound (.add_zero _)
  add_left_neg x := by
    induction x using Quot.ind
    exact Quot.sound (.add_left_neg _)
  add_comm x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound (.add_comm _ _)
  smul_add a x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  add_smul a b x := by
    induction x using Quot.ind with
    | _ x =>
      induction x with
      | zero => exact (Quot.sound (.zero_add _)).symm
      | pure m n =>
        change pureT (M.smul (a + b) m) n = tadd (pureT (M.smul a m) n) (pureT (M.smul b m) n)
        rw [M.add_smul]
        exact Quot.sound (.pure_add_left _ _ _)
      | add x y ihx ihy =>
        exact (congr (congrArg tadd ihx) ihy).trans
          (tadd_four_swap_pre (tsmul a (Quot.mk _ x)) (tsmul b (Quot.mk _ x))
            (tsmul a (Quot.mk _ y)) (tsmul b (Quot.mk _ y)))
      | neg x ih =>
        exact (congrArg tneg ih).trans
          (tneg_add_pre (tsmul a (Quot.mk _ x)) (tsmul b (Quot.mk _ x)))
  mul_smul a b x := by
    induction x using Quot.ind with
    | _ x =>
      induction x with
      | zero => rfl
      | pure m n =>
        change pureT (M.smul (a * b) m) n = pureT (M.smul a (M.smul b m)) n
        rw [M.mul_smul]
      | add x y ihx ihy =>
        change tadd (tsmul (a * b) (Quot.mk _ x)) (tsmul (a * b) (Quot.mk _ y)) =
          tadd (tsmul a (tsmul b (Quot.mk _ x))) (tsmul a (tsmul b (Quot.mk _ y)))
        rw [ihx, ihy]
      | neg x ih =>
        change tneg (tsmul (a * b) (Quot.mk _ x)) = tneg (tsmul a (tsmul b (Quot.mk _ x)))
        rw [ih]
  one_smul x := by
    induction x using Quot.ind with
    | _ x =>
      induction x with
      | zero => rfl
      | pure m n =>
        change pureT (M.smul 1 m) n = pureT m n
        rw [M.one_smul]
      | add x y ihx ihy =>
        change tadd (tsmul 1 (Quot.mk _ x)) (tsmul 1 (Quot.mk _ y)) =
          tadd (Quot.mk _ x) (Quot.mk _ y)
        rw [ihx, ihy]
      | neg x ih =>
        change tneg (tsmul 1 (Quot.mk _ x)) = tneg (Quot.mk _ x)
        rw [ih]

lemma tpure_add_left {M N : AModule A} (m₁ m₂ : M.carrier) (n : N.carrier) :
    pureT (M.add m₁ m₂) n = tadd (pureT m₁ n) (pureT m₂ n) :=
  Quot.sound (.pure_add_left m₁ m₂ n)

lemma tpure_add_right {M N : AModule A} (m : M.carrier) (n₁ n₂ : N.carrier) :
    pureT m (N.add n₁ n₂) = tadd (pureT m n₁) (pureT m n₂) :=
  Quot.sound (.pure_add_right m n₁ n₂)

lemma tpure_smul {M N : AModule A} (a : A) (m : M.carrier) (n : N.carrier) :
    pureT (M.smul a m) n = pureT m (N.smul a n) :=
  Quot.sound (.pure_smul a m n)

lemma tsmul_pure_left {M N : AModule A} (a : A) (m : M.carrier) (n : N.carrier) :
    (tensorAModule M N).smul a (pureT m n) = pureT (M.smul a m) n :=
  rfl

lemma tsmul_pure_right {M N : AModule A} (a : A) (m : M.carrier) (n : N.carrier) :
    (tensorAModule M N).smul a (pureT m n) = pureT m (N.smul a n) :=
  tpure_smul a m n

lemma tsmul_zero {M N : AModule A} (a : A) : tsmul a (tzero : ATensor M N) = tzero :=
  amod_smul_zero (tensorAModule M N) a

lemma tsmul_add {M N : AModule A} (a : A) (x y : ATensor M N) :
    tsmul a (tadd x y) = tadd (tsmul a x) (tsmul a y) :=
  (tensorAModule M N).smul_add a x y

lemma tsmul_neg {M N : AModule A} (a : A) (x : ATensor M N) :
    tsmul a (tneg x) = tneg (tsmul a x) :=
  amod_smul_neg (tensorAModule M N) a x

lemma tadd_zero_cancel {M N : AModule A} (x : ATensor M N) : tadd x tzero = x :=
  (tensorAModule M N).add_zero x

lemma tneg_zero {M N : AModule A} : tneg (tzero : ATensor M N) = tzero :=
  amod_neg_zero (tensorAModule M N)

lemma tneg_add {M N : AModule A} (x y : ATensor M N) :
    tneg (tadd x y) = tadd (tneg x) (tneg y) :=
  amod_neg_add (tensorAModule M N) x y

lemma tadd_assoc {M N : AModule A} (x y z : ATensor M N) :
    tadd (tadd x y) z = tadd x (tadd y z) :=
  (tensorAModule M N).add_assoc x y z

lemma tadd_four_swap {M N : AModule A} (a b c d : ATensor M N) :
    tadd (tadd a b) (tadd c d) = tadd (tadd a c) (tadd b d) :=
  amod_add_four_swap (tensorAModule M N) a b c d

lemma tadd_right_comm {M N : AModule A} (x y z : ATensor M N) :
    tadd (tadd x y) z = tadd (tadd x z) y :=
  amod_add_right_comm (tensorAModule M N) x y z

lemma tadd_comm {M N : AModule A} (x y : ATensor M N) :
    tadd x y = tadd y x :=
  (tensorAModule M N).add_comm x y

lemma tadd_left_comm {M N : AModule A} (x y z : ATensor M N) :
    tadd x (tadd y z) = tadd y (tadd x z) :=
  amod_add_left_comm (tensorAModule M N) x y z

lemma tbracket_cancel_4 {M N : AModule A} (a b c d e f : ATensor M N) :
    tadd (tadd (tadd a b) (tadd c d)) (tneg (tadd (tadd e c) (tadd b f))) =
      tadd (tadd a (tneg e)) (tadd d (tneg f)) :=
  amod_bracket_cancel_4 (tensorAModule M N) a b c d e f

lemma tmap_add_t {M N P Q : AModule A} (f : ALinearMap (tensorAModule M N) (tensorAModule P Q))
    (x y : ATensor M N) :
    f.toFun (tadd x y) = tadd (f.toFun x) (f.toFun y) := f.map_add x y

lemma tpure_zero_left {M N : AModule A} (n : N.carrier) : pureT M.zero n = (tzero : ATensor M N) := by
  apply amod_add_left_cancel (tensorAModule M N) (x := pureT M.zero n)
  change tadd (pureT M.zero n) (pureT M.zero n) = tadd (pureT M.zero n) tzero
  rw [← tpure_add_left, M.zero_add]
  exact (Quot.sound (.add_zero _)).symm

lemma tpure_zero_right {M N : AModule A} (m : M.carrier) : pureT m N.zero = (tzero : ATensor M N) := by
  apply amod_add_left_cancel (tensorAModule M N) (x := pureT m N.zero)
  change tadd (pureT m N.zero) (pureT m N.zero) = tadd (pureT m N.zero) tzero
  rw [← tpure_add_right, N.zero_add]
  exact (Quot.sound (.add_zero _)).symm

lemma tpure_neg_left {M N : AModule A} (m : M.carrier) (n : N.carrier) :
    pureT (M.neg m) n = tneg (pureT m n) := by
  symm
  change (tensorAModule M N).neg (pureT m n) = pureT (M.neg m) n
  apply amod_neg_eq_of_add_eq_zero (tensorAModule M N)
  change tadd (pureT m n) (pureT (M.neg m) n) = tzero
  rw [← tpure_add_left, amod_add_right_neg, tpure_zero_left]

lemma tpure_neg_right {M N : AModule A} (m : M.carrier) (n : N.carrier) :
    pureT m (N.neg n) = tneg (pureT m n) := by
  symm
  change (tensorAModule M N).neg (pureT m n) = pureT m (N.neg n)
  apply amod_neg_eq_of_add_eq_zero (tensorAModule M N)
  change tadd (pureT m n) (pureT m (N.neg n)) = tzero
  rw [← tpure_add_right, amod_add_right_neg, tpure_zero_right]

def freeLift {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier) :
    FreeTensor M N → P.carrier
  | .zero => P.zero
  | .pure m n => f m n
  | .add x y => P.add (freeLift f x) (freeLift f y)
  | .neg x => P.neg (freeLift f x)

lemma freeLift_rel {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n))
    {x y : FreeTensor M N} (h : TensorRel M N x y) :
    freeLift f x = freeLift f y := by
  induction h with
  | add_assoc x y z => exact P.add_assoc _ _ _
  | zero_add x => exact P.zero_add _
  | add_zero x => exact P.add_zero _
  | add_left_neg x => exact P.add_left_neg _
  | add_comm x y => exact P.add_comm _ _
  | add_congr_left y _ ih => simp [freeLift, ih]
  | add_congr_right x _ ih => simp [freeLift, ih]
  | neg_congr _ ih => simp [freeLift, ih]
  | pure_add_left m₁ m₂ n => exact haddL m₁ m₂ n
  | pure_add_right m n₁ n₂ => exact haddR m n₁ n₂
  | pure_smul a m n => exact hsmul a m n

def tensorLiftFun {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n)) :
    ATensor M N → P.carrier :=
  Quot.lift (freeLift f) (fun _ _ h => freeLift_rel f haddL haddR hsmul h)

lemma tensorLiftFun_zero {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n)) :
    tensorLiftFun f haddL haddR hsmul tzero = P.zero :=
  rfl

lemma tensorLiftFun_add {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n))
    (x y : ATensor M N) :
    tensorLiftFun f haddL haddR hsmul (tadd x y) =
      P.add (tensorLiftFun f haddL haddR hsmul x) (tensorLiftFun f haddL haddR hsmul y) := by
  induction x using Quot.ind
  induction y using Quot.ind
  rfl

lemma tensorLiftFun_neg {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n))
    (x : ATensor M N) :
    tensorLiftFun f haddL haddR hsmul (tneg x) =
      P.neg (tensorLiftFun f haddL haddR hsmul x) := by
  induction x using Quot.ind
  rfl

def tensorLiftMap {M N P : AModule A} (f : M.carrier → N.carrier → P.carrier)
    (haddL : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (hsmul : ∀ a m n, f (M.smul a m) n = f m (N.smul a n))
    (hsmulOut : ∀ a m n, f (M.smul a m) n = P.smul a (f m n)) :
    ALinearMap (tensorAModule M N) P where
  toFun := tensorLiftFun f haddL haddR hsmul
  map_add := tensorLiftFun_add f haddL haddR hsmul
  map_smul a x := by
    induction x using Quot.ind with
    | _ x =>
      induction x with
      | zero => exact (amod_smul_zero P a).symm
      | pure m n => exact hsmulOut a m n
      | add x y ihx ihy =>
        exact (congr (congrArg P.add ihx) ihy).trans (P.smul_add a _ _).symm
      | neg x ih =>
        exact (congrArg P.neg ih).trans (amod_smul_neg P a _).symm

lemma tensor_add_ext {M N : AModule A} {β : Type} (zero : β) (add : β → β → β) (neg : β → β)
    (h₁ h₂ : ATensor M N → β)
    (hz₁ : h₁ tzero = zero) (hz₂ : h₂ tzero = zero)
    (ha₁ : ∀ x y, h₁ (tadd x y) = add (h₁ x) (h₁ y))
    (ha₂ : ∀ x y, h₂ (tadd x y) = add (h₂ x) (h₂ y))
    (hn₁ : ∀ x, h₁ (tneg x) = neg (h₁ x))
    (hn₂ : ∀ x, h₂ (tneg x) = neg (h₂ x))
    (hp : ∀ m n, h₁ (pureT m n) = h₂ (pureT m n)) :
    ∀ x, h₁ x = h₂ x := by
  intro x
  induction x using Quot.ind with
  | _ x =>
    induction x with
    | zero => exact hz₁.trans hz₂.symm
    | pure m n => exact hp m n
    | add x y ihx ihy =>
      let qx : ATensor M N := Quot.mk _ x
      let qy : ATensor M N := Quot.mk _ y
      exact (ha₁ qx qy).trans ((congr (congrArg add ihx) ihy).trans (ha₂ qx qy).symm)
    | neg x ih =>
      let qx : ATensor M N := Quot.mk _ x
      exact (hn₁ qx).trans ((congrArg neg ih).trans (hn₂ qx).symm)

lemma tensorLinearMap_ext {M N P : AModule A} (f g : ALinearMap (tensorAModule M N) P)
    (hp : ∀ m n, f.toFun (pureT m n) = g.toFun (pureT m n)) :
    ∀ x, f.toFun x = g.toFun x :=
  tensor_add_ext P.zero P.add P.neg f.toFun g.toFun
    (alinear_map_zero (tensorAModule M N) f) (alinear_map_zero (tensorAModule M N) g)
    f.map_add g.map_add (alinear_map_neg (tensorAModule M N) f)
    (alinear_map_neg (tensorAModule M N) g) hp

end TensorModule

section LeftTensor

variable {A : Type} [CommRing A] {lr : LieRinehart A}

def leftTensorAct (M N : LeftDMod lr) (ξ : lr.carrier) :
    ATensor M.toAModule N.toAModule → ATensor M.toAModule N.toAModule :=
  tensorLiftFun (M := M.toAModule) (N := N.toAModule) (P := tensorAModule M.toAModule N.toAModule)
    (fun m n => tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n)))
    (fun m₁ m₂ n => by
      rw [M.act_add_right, tpure_add_left, tpure_add_left]
      exact tadd_four_swap (M := M.toAModule) (N := N.toAModule)
        (pureT (M.act ξ m₁) n) (pureT (M.act ξ m₂) n) (pureT m₁ (N.act ξ n)) (pureT m₂ (N.act ξ n)))
    (fun m n₁ n₂ => by
      rw [N.act_add_right, tpure_add_right, tpure_add_right]
      exact tadd_four_swap (M := M.toAModule) (N := N.toAModule)
        (pureT (M.act ξ m) n₁) (pureT (M.act ξ m) n₂) (pureT m (N.act ξ n₁)) (pureT m (N.act ξ n₂)))
    (fun a m n => by
      rw [M.act_smul_right, N.act_smul_right, tpure_add_left, tpure_add_right]
      rw [tpure_smul (lr.anchor ξ a) m n, tpure_smul a (M.act ξ m) n, tpure_smul a m (N.act ξ n)]
      exact (congrArg (fun z => tadd z _) (tadd_comm _ _)).trans (tadd_assoc _ _ _))

lemma leftTensorAct_zero (M N : LeftDMod lr) (ξ : lr.carrier) :
    leftTensorAct M N ξ tzero = tzero := rfl

lemma leftTensorAct_add (M N : LeftDMod lr) (ξ : lr.carrier) (x y : ATensor M.toAModule N.toAModule) :
    leftTensorAct M N ξ (tadd x y) = tadd (leftTensorAct M N ξ x) (leftTensorAct M N ξ y) :=
  tensorLiftFun_add _ _ _ _ x y

lemma leftTensorAct_neg (M N : LeftDMod lr) (ξ : lr.carrier) (x : ATensor M.toAModule N.toAModule) :
    leftTensorAct M N ξ (tneg x) = tneg (leftTensorAct M N ξ x) :=
  tensorLiftFun_neg _ _ _ _ x

def leftTensorObj (M N : LeftDMod lr) : LeftDMod lr where
  toAModule := tensorAModule M.toAModule N.toAModule
  act ξ x := leftTensorAct M N ξ x
  act_add_left ξ ζ x := by
    refine tensor_add_ext (M := M.toAModule) (N := N.toAModule)
      (@tzero A _ M.toAModule N.toAModule)
      (@tadd A _ M.toAModule N.toAModule)
      (@tneg A _ M.toAModule N.toAModule)
      (fun y => leftTensorAct M N (lr.add ξ ζ) y)
      (fun y => tadd (leftTensorAct M N ξ y) (leftTensorAct M N ζ y))
      rfl (tadd_zero_cancel tzero)
      (fun x y => leftTensorAct_add M N (lr.add ξ ζ) x y)
      (fun x y => by
        rw [leftTensorAct_add, leftTensorAct_add]
        exact tadd_four_swap _ _ _ _)
      (fun x => leftTensorAct_neg M N (lr.add ξ ζ) x)
      (fun x => by
        rw [leftTensorAct_neg, leftTensorAct_neg]
        exact (tneg_add _ _).symm)
      (fun m n => by
        change tadd (pureT (M.act (lr.add ξ ζ) m) n) (pureT m (N.act (lr.add ξ ζ) n)) =
          tadd (tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n)))
               (tadd (pureT (M.act ζ m) n) (pureT m (N.act ζ n)))
        rw [M.act_add_left, N.act_add_left, tpure_add_left, tpure_add_right]
        exact tadd_four_swap _ _ _ _) x
  act_add_right ξ := leftTensorAct_add M N ξ
  act_smul_left a ξ x := by
    refine tensor_add_ext (M := M.toAModule) (N := N.toAModule)
      (@tzero A _ M.toAModule N.toAModule)
      (@tadd A _ M.toAModule N.toAModule)
      (@tneg A _ M.toAModule N.toAModule)
      (fun y => leftTensorAct M N (lr.smul a ξ) y)
      (fun y => tsmul a (leftTensorAct M N ξ y))
      rfl ?_
      (fun x y => leftTensorAct_add M N (lr.smul a ξ) x y)
      (fun x y => by rw [leftTensorAct_add, tsmul_add])
      (fun x => leftTensorAct_neg M N (lr.smul a ξ) x)
      (fun x => by rw [leftTensorAct_neg, tsmul_neg])
      (fun m n => by
        change tadd (pureT (M.act (lr.smul a ξ) m) n) (pureT m (N.act (lr.smul a ξ) n)) =
          tsmul a (tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n)))
        rw [M.act_smul_left, N.act_smul_left]
        have hts : tadd (pureT (M.smul a (M.act ξ m)) n) (pureT (M.smul a m) (N.act ξ n)) =
            tsmul a (tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n))) :=
          (tsmul_add a (pureT (M.act ξ m) n) (pureT m (N.act ξ n))).symm
        exact (congrArg (tadd (pureT (M.smul a (M.act ξ m)) n)) (tpure_smul a m (N.act ξ n)).symm).trans hts) x
    · change tsmul a (leftTensorAct M N ξ tzero) = tzero
      rw [leftTensorAct_zero, tsmul_zero]
  act_smul_right ξ a x := by
    refine tensor_add_ext (M := M.toAModule) (N := N.toAModule)
      (@tzero A _ M.toAModule N.toAModule)
      (@tadd A _ M.toAModule N.toAModule)
      (@tneg A _ M.toAModule N.toAModule)
      (fun y => leftTensorAct M N ξ (tsmul a y))
      (fun y => tadd (tsmul (lr.anchor ξ a) y) (tsmul a (leftTensorAct M N ξ y)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
    · rw [tsmul_zero, leftTensorAct_zero]
    · rw [tsmul_zero, leftTensorAct_zero, tsmul_zero, tadd_zero_cancel]
    · intro x y
      rw [tsmul_add, leftTensorAct_add]
    · intro x y
      rw [tsmul_add, leftTensorAct_add, tsmul_add]
      exact tadd_four_swap _ _ _ _
    · intro x
      rw [tsmul_neg, leftTensorAct_neg]
    · intro x
      rw [tsmul_neg, leftTensorAct_neg, tsmul_neg, tneg_add]
    · intro m n
      change tadd (pureT (M.act ξ (M.smul a m)) n) (pureT (M.smul a m) (N.act ξ n)) =
        tadd (tsmul (lr.anchor ξ a) (pureT m n)) (tsmul a (tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n))))
      rw [M.act_smul_right, tpure_add_left]
      have h1 : tsmul (lr.anchor ξ a) (pureT m n) = pureT (M.smul (lr.anchor ξ a) m) n := rfl
      have h2 : tsmul a (tadd (pureT (M.act ξ m) n) (pureT m (N.act ξ n))) =
          tadd (pureT (M.smul a (M.act ξ m)) n) (pureT (M.smul a m) (N.act ξ n)) :=
        tsmul_add a _ _
      rw [h1, h2]
      exact tadd_assoc _ _ _
  act_bracket ξ ζ x := by
    refine tensor_add_ext (M := M.toAModule) (N := N.toAModule)
      (@tzero A _ M.toAModule N.toAModule)
      (@tadd A _ M.toAModule N.toAModule)
      (@tneg A _ M.toAModule N.toAModule)
      (fun y => leftTensorAct M N (lr.bracket ξ ζ) y)
      (fun y => tadd (leftTensorAct M N ξ (leftTensorAct M N ζ y))
        (tneg (leftTensorAct M N ζ (leftTensorAct M N ξ y))))
      rfl ?_
      (fun x y => leftTensorAct_add M N (lr.bracket ξ ζ) x y)
      (fun x y => by
        rw [leftTensorAct_add, leftTensorAct_add, leftTensorAct_add, leftTensorAct_add, tneg_add]
        exact tadd_four_swap _ _ _ _)
      (fun x => leftTensorAct_neg M N (lr.bracket ξ ζ) x)
      (fun x => by
        rw [leftTensorAct_neg, leftTensorAct_neg, leftTensorAct_neg, leftTensorAct_neg]
        exact (tneg_add _ _).symm)
      (fun m n => by
        change tadd (pureT (M.act (lr.bracket ξ ζ) m) n) (pureT m (N.act (lr.bracket ξ ζ) n)) =
          tadd
            (tadd (tadd (pureT (M.act ξ (M.act ζ m)) n) (pureT (M.act ζ m) (N.act ξ n)))
                   (tadd (pureT (M.act ξ m) (N.act ζ n)) (pureT m (N.act ξ (N.act ζ n)))))
            (tneg (tadd (tadd (pureT (M.act ζ (M.act ξ m)) n) (pureT (M.act ξ m) (N.act ζ n)))
                   (tadd (pureT (M.act ζ m) (N.act ξ n)) (pureT m (N.act ζ (N.act ξ n))))))
        rw [M.act_bracket, N.act_bracket, tpure_add_left, tpure_neg_left, tpure_add_right, tpure_neg_right]
        exact (tbracket_cancel_4 _ _ _ _ _ _).symm) x
    · change tadd tzero (tneg tzero) = tzero
      rw [tneg_zero, tadd_zero_cancel]

lemma leftTensor_hom_ext {M N : LeftDMod lr} {P : AModule A}
    (f g : ALinearMap (leftTensorObj M N).toAModule P)
    (hp : ∀ m n, f.toFun (pureT m n) = g.toFun (pureT m n)) :
    ∀ x, f.toFun x = g.toFun x :=
  tensorLinearMap_ext f g hp

lemma leftTensor_map_act {M₁ M₂ N : LeftDMod lr}
    (f : ALinearMap (leftTensorObj M₁ M₂).toAModule N.toAModule)
    (hp : ∀ ξ m n, f.toFun ((leftTensorObj M₁ M₂).act ξ (pureT m n)) = N.act ξ (f.toFun (pureT m n))) :
    ∀ ξ x, f.toFun ((leftTensorObj M₁ M₂).act ξ x) = N.act ξ (f.toFun x) := by
  intro ξ x
  let L := leftTensorObj M₁ M₂
  refine tensor_add_ext (M := M₁.toAModule) (N := M₂.toAModule) N.zero N.add N.neg
    (fun y => f.toFun (L.act ξ y)) (fun y => N.act ξ (f.toFun y)) ?_ ?_ ?_ ?_ ?_ ?_ (hp ξ) x
  · change f.toFun (L.act ξ L.zero) = N.zero
    rw [leftDMod_act_zero, alinear_map_zero]
  · change N.act ξ (f.toFun L.zero) = N.zero
    rw [alinear_map_zero, leftDMod_act_zero]
  · intro x' y'
    let x₁ : L.carrier := x'
    let y₁ : L.carrier := y'
    exact (congrArg f.toFun (L.act_add_right ξ x₁ y₁)).trans (f.map_add _ _)
  · intro x' y'
    let x₁ : L.carrier := x'
    let y₁ : L.carrier := y'
    exact (congrArg (N.act ξ) (f.map_add x₁ y₁)).trans (N.act_add_right ξ _ _)
  · intro x'
    let x₁ : L.carrier := x'
    exact (congrArg f.toFun (leftDMod_act_neg L ξ x₁)).trans (alinear_map_neg L.toAModule f _)
  · intro x'
    let x₁ : L.carrier := x'
    exact (congrArg (N.act ξ) (alinear_map_neg L.toAModule f x₁)).trans (leftDMod_act_neg N ξ _)

def leftTensorLinearMap {M₁ M₂ N₁ N₂ : LeftDMod lr}
    (f : LeftDModHom M₁ M₂) (g : LeftDModHom N₁ N₂) :
    ALinearMap (leftTensorObj M₁ N₁).toAModule (leftTensorObj M₂ N₂).toAModule :=
  tensorLiftMap (M := M₁.toAModule) (N := N₁.toAModule) (P := (leftTensorObj M₂ N₂).toAModule)
    (fun m n => pureT (f.toFun m) (g.toFun n))
    (fun m₁ m₂ n => by rw [f.map_add, tpure_add_left]; rfl)
    (fun m n₁ n₂ => by rw [g.map_add, tpure_add_right]; rfl)
    (fun a m n => by rw [f.map_smul, g.map_smul, tpure_smul])
    (fun a m n => by rw [f.map_smul]; rfl)

def leftTensorMap {M₁ M₂ N₁ N₂ : LeftDMod lr}
    (f : LeftDModHom M₁ M₂) (g : LeftDModHom N₁ N₂) :
    LeftDModHom (leftTensorObj M₁ N₁) (leftTensorObj M₂ N₂) where
  toALinearMap := leftTensorLinearMap f g
  map_act := leftTensor_map_act (M₁ := M₁) (M₂ := N₁) (N := leftTensorObj M₂ N₂)
    (leftTensorLinearMap f g) (fun ξ m n => by
      let T₁ := (leftTensorObj M₁ N₁).toAModule
      let pure₁ : M₁.carrier → N₁.carrier → T₁.carrier := pureT
      have h0 : (leftTensorObj M₁ N₁).act ξ (pureT m n) =
          T₁.add (pure₁ (M₁.act ξ m) n) (pure₁ m (N₁.act ξ n)) := rfl
      have h1 : (leftTensorLinearMap f g).toFun (T₁.add (pure₁ (M₁.act ξ m) n) (pure₁ m (N₁.act ξ n))) =
          (leftTensorObj M₂ N₂).add ((leftTensorLinearMap f g).toFun (pure₁ (M₁.act ξ m) n))
            ((leftTensorLinearMap f g).toFun (pure₁ m (N₁.act ξ n))) :=
        (leftTensorLinearMap f g).map_add _ _
      have h2 : (leftTensorObj M₂ N₂).add ((leftTensorLinearMap f g).toFun (pure₁ (M₁.act ξ m) n))
            ((leftTensorLinearMap f g).toFun (pure₁ m (N₁.act ξ n))) =
          tadd (pureT (M₂.act ξ (f.toFun m)) (g.toFun n)) (pureT (f.toFun m) (N₂.act ξ (g.toFun n))) := by
        change tadd (pureT (f.toFun (M₁.act ξ m)) (g.toFun n)) (pureT (f.toFun m) (g.toFun (N₁.act ξ n))) = _
        rw [f.map_act, g.map_act]
      exact (congrArg (leftTensorLinearMap f g).toFun h0).trans (h1.trans h2))

def leftAssocInner (M N P : AModule A) (p : P.carrier) :
    ALinearMap (tensorAModule M N) (tensorAModule M (tensorAModule N P)) :=
  tensorLiftMap (M := M) (N := N) (P := tensorAModule M (tensorAModule N P))
    (fun m n => pureT m (pureT n p))
    (fun m₁ m₂ n => tpure_add_left (M := M) (N := tensorAModule N P) m₁ m₂ (pureT n p))
    (fun m n₁ n₂ =>
      (congrArg (pureT m) (tpure_add_left n₁ n₂ p)).trans
        (tpure_add_right (M := M) (N := tensorAModule N P) m (pureT n₁ p) (pureT n₂ p)))
    (fun a m n => tpure_smul (M := M) (N := tensorAModule N P) a m (pureT n p))
    (fun a m n => rfl)

def leftAssocToALinear (M N P : AModule A) :
    ALinearMap (tensorAModule (tensorAModule M N) P) (tensorAModule M (tensorAModule N P)) :=
  tensorLiftMap
    (fun xy p => (leftAssocInner M N P p).toFun xy)
    (fun xy₁ xy₂ p => (leftAssocInner M N P p).map_add xy₁ xy₂)
    (fun xy p₁ p₂ => by
      refine tensorLinearMap_ext (leftAssocInner M N P (P.add p₁ p₂))
        { toFun := fun xy => tadd ((leftAssocInner M N P p₁).toFun xy) ((leftAssocInner M N P p₂).toFun xy)
          map_add := fun x y => by
            rw [(leftAssocInner M N P p₁).map_add, (leftAssocInner M N P p₂).map_add]
            apply amod_add_four_swap (tensorAModule M (tensorAModule N P))
          map_smul := fun a x => by
            change (tensorAModule M (tensorAModule N P)).add
                ((leftAssocInner M N P p₁).toFun ((tensorAModule M N).smul a x))
                ((leftAssocInner M N P p₂).toFun ((tensorAModule M N).smul a x)) =
              (tensorAModule M (tensorAModule N P)).smul a
                ((tensorAModule M (tensorAModule N P)).add
                  ((leftAssocInner M N P p₁).toFun x) ((leftAssocInner M N P p₂).toFun x))
            rw [(leftAssocInner M N P p₁).map_smul, (leftAssocInner M N P p₂).map_smul,
              (tensorAModule M (tensorAModule N P)).smul_add] }
        (fun m n =>
          (congrArg (pureT m) (tpure_add_right n p₁ p₂)).trans
            (tpure_add_right (M := M) (N := tensorAModule N P) m (pureT n p₁) (pureT n p₂))) xy)
    (fun a xy p => by
      refine tensorLinearMap_ext
        { toFun := fun xy => (leftAssocInner M N P p).toFun ((tensorAModule M N).smul a xy)
          map_add := fun x y => by
            rw [(tensorAModule M N).smul_add, (leftAssocInner M N P p).map_add]
          map_smul := fun b x => by
            rw [← (tensorAModule M N).mul_smul, mul_comm a b, (tensorAModule M N).mul_smul,
              (leftAssocInner M N P p).map_smul] }
        (leftAssocInner M N P (P.smul a p))
        (fun m n =>
          (tpure_smul (M := M) (N := tensorAModule N P) a m (pureT n p)).trans
            (congrArg (pureT m) ((tsmul_pure_left a n p).trans (tpure_smul a n p)))) xy)
    (fun a xy p => (leftAssocInner M N P p).map_smul a xy)

def leftAssocInvInner (M N P : AModule A) (m : M.carrier) :
    ALinearMap (tensorAModule N P) (tensorAModule (tensorAModule M N) P) :=
  tensorLiftMap (M := N) (N := P) (P := tensorAModule (tensorAModule M N) P)
    (fun n p => pureT (pureT m n) p)
    (fun n₁ n₂ p =>
      (congrArg (fun u => pureT u p) (tpure_add_right m n₁ n₂)).trans
        (tpure_add_left (M := tensorAModule M N) (N := P) (pureT m n₁) (pureT m n₂) p))
    (fun n p₁ p₂ => tpure_add_right (M := tensorAModule M N) (N := P) (pureT m n) p₁ p₂)
    (fun a n p =>
      (congrArg (fun u => pureT u p) (tpure_smul a m n).symm).trans
        (tpure_smul (M := tensorAModule M N) (N := P) a (pureT m n) p))
    (fun a n p => by
      change pureT (pureT m (N.smul a n)) p = (tensorAModule (tensorAModule M N) P).smul a (pureT (pureT m n) p)
      rw [← tpure_smul a m n]
      rfl)

def leftAssocInvALinear (M N P : AModule A) :
    ALinearMap (tensorAModule M (tensorAModule N P)) (tensorAModule (tensorAModule M N) P) :=
  tensorLiftMap
    (fun m yz => (leftAssocInvInner M N P m).toFun yz)
    (fun m₁ m₂ yz => by
      refine tensorLinearMap_ext (leftAssocInvInner M N P (M.add m₁ m₂))
        { toFun := fun yz => tadd ((leftAssocInvInner M N P m₁).toFun yz) ((leftAssocInvInner M N P m₂).toFun yz)
          map_add := fun x y => by
            rw [(leftAssocInvInner M N P m₁).map_add, (leftAssocInvInner M N P m₂).map_add]
            apply amod_add_four_swap (tensorAModule (tensorAModule M N) P)
          map_smul := fun a x => by
            change (tensorAModule (tensorAModule M N) P).add
                ((leftAssocInvInner M N P m₁).toFun ((tensorAModule N P).smul a x))
                ((leftAssocInvInner M N P m₂).toFun ((tensorAModule N P).smul a x)) =
              (tensorAModule (tensorAModule M N) P).smul a
                ((tensorAModule (tensorAModule M N) P).add
                  ((leftAssocInvInner M N P m₁).toFun x) ((leftAssocInvInner M N P m₂).toFun x))
            rw [(leftAssocInvInner M N P m₁).map_smul, (leftAssocInvInner M N P m₂).map_smul,
              (tensorAModule (tensorAModule M N) P).smul_add] }
        (fun n p =>
          (congrArg (fun u => pureT u p) (tpure_add_left m₁ m₂ n)).trans
            (tpure_add_left (M := tensorAModule M N) (N := P) (pureT m₁ n) (pureT m₂ n) p)) yz)
    (fun m yz₁ yz₂ => (leftAssocInvInner M N P m).map_add yz₁ yz₂)
    (fun a m yz => by
      refine tensorLinearMap_ext (leftAssocInvInner M N P (M.smul a m))
        { toFun := fun yz => (leftAssocInvInner M N P m).toFun ((tensorAModule N P).smul a yz)
          map_add := fun x y => by
            rw [(tensorAModule N P).smul_add, (leftAssocInvInner M N P m).map_add]
          map_smul := fun b x => by
            rw [← (tensorAModule N P).mul_smul, mul_comm a b, (tensorAModule N P).mul_smul,
              (leftAssocInvInner M N P m).map_smul] }
        (fun n p => congrArg (fun u => pureT u p) (tpure_smul a m n)) yz)
    (fun a m yz => by
      refine tensorLinearMap_ext (leftAssocInvInner M N P (M.smul a m))
        { toFun := fun yz => (tensorAModule (tensorAModule M N) P).smul a ((leftAssocInvInner M N P m).toFun yz)
          map_add := fun x y => by
            rw [(leftAssocInvInner M N P m).map_add, (tensorAModule (tensorAModule M N) P).smul_add]
          map_smul := fun b x => by
            rw [(leftAssocInvInner M N P m).map_smul, ← (tensorAModule (tensorAModule M N) P).mul_smul,
              mul_comm a b, (tensorAModule (tensorAModule M N) P).mul_smul] }
        (fun n p => by dsimp only; rfl) yz)

def leftTensorAssoc (M N P : LeftDMod lr) :
    LeftDModIso (leftTensorObj (leftTensorObj M N) P) (leftTensorObj M (leftTensorObj N P)) :=
  let toMap := leftAssocToALinear M.toAModule N.toAModule P.toAModule
  let invMap := leftAssocInvALinear M.toAModule N.toAModule P.toAModule
  have inv_to : ∀ x, invMap.toFun (toMap.toFun x) = x := by
    refine tensorLinearMap_ext (M := tensorAModule M.toAModule N.toAModule) (N := P.toAModule)
      (P := tensorAModule (tensorAModule M.toAModule N.toAModule) P.toAModule)
      { toFun := fun x => invMap.toFun (toMap.toFun x)
        map_add := fun x y => by rw [toMap.map_add, invMap.map_add]
        map_smul := fun a x => by rw [toMap.map_smul, invMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun xy p => by
        refine tensorLinearMap_ext (M := M.toAModule) (N := N.toAModule)
          (P := tensorAModule (tensorAModule M.toAModule N.toAModule) P.toAModule)
          { toFun := fun y => invMap.toFun (toMap.toFun (pureT y p))
            map_add := fun y₁ y₂ => by
              let py₁ : (tensorAModule (tensorAModule M.toAModule N.toAModule) P.toAModule).carrier := pureT y₁ p
              let py₂ : (tensorAModule (tensorAModule M.toAModule N.toAModule) P.toAModule).carrier := pureT y₂ p
              exact (congrArg (fun u => invMap.toFun (toMap.toFun u))
                (tpure_add_left (M := tensorAModule M.toAModule N.toAModule) (N := P.toAModule) y₁ y₂ p)).trans
                ((congrArg invMap.toFun (toMap.map_add py₁ py₂)).trans
                  (invMap.map_add (toMap.toFun py₁) (toMap.toFun py₂)))
            map_smul := fun a y => by
              let pyp : (tensorAModule (tensorAModule M.toAModule N.toAModule) P.toAModule).carrier := pureT y p
              exact (congrArg invMap.toFun (toMap.map_smul a pyp)).trans
                (invMap.map_smul a (toMap.toFun pyp)) }
          { toFun := fun y => pureT y p
            map_add := fun y₁ y₂ => tpure_add_left y₁ y₂ p
            map_smul := fun a y => rfl }
          (fun m n => by dsimp only; rfl) xy)
  have to_inv : ∀ x, toMap.toFun (invMap.toFun x) = x := by
    refine tensorLinearMap_ext (M := M.toAModule) (N := tensorAModule N.toAModule P.toAModule)
      (P := tensorAModule M.toAModule (tensorAModule N.toAModule P.toAModule))
      { toFun := fun x => toMap.toFun (invMap.toFun x)
        map_add := fun x y => by rw [invMap.map_add, toMap.map_add]
        map_smul := fun a x => by rw [invMap.map_smul, toMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun m yz => by
        refine tensorLinearMap_ext (M := N.toAModule) (N := P.toAModule)
          (P := tensorAModule M.toAModule (tensorAModule N.toAModule P.toAModule))
          { toFun := fun z => toMap.toFun (invMap.toFun (pureT m z))
            map_add := fun z₁ z₂ => by
              let pz₁ : (tensorAModule M.toAModule (tensorAModule N.toAModule P.toAModule)).carrier := pureT m z₁
              let pz₂ : (tensorAModule M.toAModule (tensorAModule N.toAModule P.toAModule)).carrier := pureT m z₂
              exact (congrArg (fun u => toMap.toFun (invMap.toFun u))
                (tpure_add_right (M := M.toAModule) (N := tensorAModule N.toAModule P.toAModule) m z₁ z₂)).trans
                ((congrArg toMap.toFun (invMap.map_add pz₁ pz₂)).trans
                  (toMap.map_add (invMap.toFun pz₁) (invMap.toFun pz₂)))
            map_smul := fun a z => by
              let pz : (tensorAModule M.toAModule (tensorAModule N.toAModule P.toAModule)).carrier := pureT m z
              exact (congrArg (fun u => toMap.toFun (invMap.toFun u))
                (tpure_smul (M := M.toAModule) (N := tensorAModule N.toAModule P.toAModule) a m z).symm).trans
                ((congrArg toMap.toFun (invMap.map_smul a pz)).trans (toMap.map_smul a (invMap.toFun pz))) }
          { toFun := fun z => pureT m z
            map_add := fun z₁ z₂ => tpure_add_right m z₁ z₂
            map_smul := fun a z => (tpure_smul a m z).symm }
          (fun n p => by dsimp only; rfl) yz)
  let toHom : LeftDModHom (leftTensorObj (leftTensorObj M N) P) (leftTensorObj M (leftTensorObj N P)) :=
    { toALinearMap := toMap
      map_act := leftTensor_map_act (M₁ := leftTensorObj M N) (M₂ := P)
          (N := leftTensorObj M (leftTensorObj N P)) toMap (fun ξ xy p => by
        let L := leftTensorObj (leftTensorObj M N) P
        let R := leftTensorObj M (leftTensorObj N P)
        let xy' : ATensor M.toAModule N.toAModule := xy
        refine tensor_add_ext (M := M.toAModule) (N := N.toAModule) R.zero R.add R.neg
          (fun y => toMap.toFun (L.act ξ (pureT y p)))
          (fun y => R.act ξ (toMap.toFun (pureT y p))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ xy'
        · exact (congrArg (fun z => toMap.toFun (L.act ξ z))
              (tpure_zero_left (M := (leftTensorObj M N).toAModule) (N := P.toAModule) p)).trans
            ((congrArg toMap.toFun (leftDMod_act_zero L ξ)).trans (alinear_map_zero _ toMap))
        · exact (congrArg (fun z => R.act ξ (toMap.toFun z))
              (tpure_zero_left (M := (leftTensorObj M N).toAModule) (N := P.toAModule) p)).trans
            ((congrArg (R.act ξ) (alinear_map_zero _ toMap)).trans (leftDMod_act_zero R ξ))
        · intro y₁ y₂
          have h1 : toMap.toFun (L.act ξ (pureT (tadd y₁ y₂) p)) =
              toMap.toFun (L.act ξ (tadd (pureT y₁ p) (pureT y₂ p))) :=
            congrArg (fun z => toMap.toFun (L.act ξ z))
              (tpure_add_left (M := (tensorAModule M.toAModule N.toAModule)) (N := P.toAModule) y₁ y₂ p)
          have h2 : toMap.toFun (L.act ξ (L.add (pureT y₁ p) (pureT y₂ p))) =
              toMap.toFun (L.add (L.act ξ (pureT y₁ p)) (L.act ξ (pureT y₂ p))) :=
            congrArg toMap.toFun (L.act_add_right ξ (pureT y₁ p) (pureT y₂ p))
          have h3 : toMap.toFun (L.add (L.act ξ (pureT y₁ p)) (L.act ξ (pureT y₂ p))) =
              R.add (toMap.toFun (L.act ξ (pureT y₁ p))) (toMap.toFun (L.act ξ (pureT y₂ p))) :=
            toMap.map_add (L.act ξ (pureT y₁ p)) (L.act ξ (pureT y₂ p))
          exact h1.trans (h2.trans h3)
        · intro y₁ y₂
          have h1 : R.act ξ (toMap.toFun (pureT (tadd y₁ y₂) p)) =
              R.act ξ (toMap.toFun (tadd (pureT y₁ p) (pureT y₂ p))) :=
            congrArg (fun z => R.act ξ (toMap.toFun z))
              (tpure_add_left (M := (tensorAModule M.toAModule N.toAModule)) (N := P.toAModule) y₁ y₂ p)
          have h2 : R.act ξ (toMap.toFun (L.add (pureT y₁ p) (pureT y₂ p))) =
              R.act ξ (R.add (toMap.toFun (pureT y₁ p)) (toMap.toFun (pureT y₂ p))) :=
            congrArg (R.act ξ) (toMap.map_add (pureT y₁ p) (pureT y₂ p))
          have h3 : R.act ξ (R.add (toMap.toFun (pureT y₁ p)) (toMap.toFun (pureT y₂ p))) =
              R.add (R.act ξ (toMap.toFun (pureT y₁ p))) (R.act ξ (toMap.toFun (pureT y₂ p))) :=
            R.act_add_right ξ (toMap.toFun (pureT y₁ p)) (toMap.toFun (pureT y₂ p))
          exact h1.trans (h2.trans h3)
        · intro y
          have h1 : toMap.toFun (L.act ξ (pureT (tneg y) p)) =
              toMap.toFun (L.act ξ (tneg (pureT y p))) :=
            congrArg (fun z => toMap.toFun (L.act ξ z))
              (tpure_neg_left (M := (tensorAModule M.toAModule N.toAModule)) (N := P.toAModule) y p)
          have h2 : toMap.toFun (L.act ξ (L.neg (pureT y p))) =
              toMap.toFun (L.neg (L.act ξ (pureT y p))) :=
            congrArg toMap.toFun (leftDMod_act_neg L ξ (pureT y p))
          have h3 : toMap.toFun (L.neg (L.act ξ (pureT y p))) =
              R.neg (toMap.toFun (L.act ξ (pureT y p))) :=
            alinear_map_neg L.toAModule toMap (L.act ξ (pureT y p))
          exact h1.trans (h2.trans h3)
        · intro y
          have h1 : R.act ξ (toMap.toFun (pureT (tneg y) p)) =
              R.act ξ (toMap.toFun (tneg (pureT y p))) :=
            congrArg (fun z => R.act ξ (toMap.toFun z))
              (tpure_neg_left (M := (tensorAModule M.toAModule N.toAModule)) (N := P.toAModule) y p)
          have h2 : R.act ξ (toMap.toFun (L.neg (pureT y p))) =
              R.act ξ (R.neg (toMap.toFun (pureT y p))) :=
            congrArg (R.act ξ) (alinear_map_neg L.toAModule toMap (pureT y p))
          have h3 : R.act ξ (R.neg (toMap.toFun (pureT y p))) =
              R.neg (R.act ξ (toMap.toFun (pureT y p))) :=
            leftDMod_act_neg R ξ (toMap.toFun (pureT y p))
          exact h1.trans (h2.trans h3)
        · intro m n
          have hlhs : toMap.toFun (L.act ξ (pureT (pureT m n) p)) =
              tadd (tadd (pureT (M.act ξ m) (pureT n p)) (pureT m (pureT (N.act ξ n) p)))
                (pureT m (pureT n (P.act ξ p))) := by
            let u₁ : (tensorAModule M.toAModule N.toAModule).carrier := pureT (M.act ξ m) n
            let u₂ : (tensorAModule M.toAModule N.toAModule).carrier := pureT m (N.act ξ n)
            have h1 : toMap.toFun (L.act ξ (pureT (pureT m n) p)) =
                tadd (toMap.toFun (pureT ((tensorAModule M.toAModule N.toAModule).add u₁ u₂) p))
                  (toMap.toFun (pureT (pureT m n) (P.act ξ p))) :=
              tmap_add_t toMap (pureT ((tensorAModule M.toAModule N.toAModule).add u₁ u₂) p)
                (pureT (pureT m n) (P.act ξ p))
            have h2 : toMap.toFun (pureT ((tensorAModule M.toAModule N.toAModule).add u₁ u₂) p) =
                tadd (toMap.toFun (pureT u₁ p)) (toMap.toFun (pureT u₂ p)) :=
              (congrArg toMap.toFun
                (tpure_add_left (M := tensorAModule M.toAModule N.toAModule) (N := P.toAModule) u₁ u₂ p)).trans
                (tmap_add_t toMap (pureT u₁ p) (pureT u₂ p))
            have h3 : tadd (tadd (toMap.toFun (pureT u₁ p)) (toMap.toFun (pureT u₂ p)))
                  (toMap.toFun (pureT (pureT m n) (P.act ξ p))) =
                tadd (tadd (pureT (M.act ξ m) (pureT n p)) (pureT m (pureT (N.act ξ n) p)))
                  (pureT m (pureT n (P.act ξ p))) := rfl
            exact (h1.trans (congrArg (fun x => tadd x (toMap.toFun (pureT (pureT m n) (P.act ξ p)))) h2)).trans h3
          have hrhs : R.act ξ (toMap.toFun (pureT (pureT m n) p)) =
              tadd (pureT (M.act ξ m) (pureT n p))
                (tadd (pureT m (pureT (N.act ξ n) p)) (pureT m (pureT n (P.act ξ p)))) := by
            let v₁ : (tensorAModule N.toAModule P.toAModule).carrier := pureT (N.act ξ n) p
            let v₂ : (tensorAModule N.toAModule P.toAModule).carrier := pureT n (P.act ξ p)
            have h0 : R.act ξ (toMap.toFun (pureT (pureT m n) p)) =
                tadd (pureT (M.act ξ m) (pureT n p))
                  (pureT m ((tensorAModule N.toAModule P.toAModule).add v₁ v₂)) := rfl
            exact h0.trans (congrArg (tadd (pureT (M.act ξ m) (pureT n p)))
              (tpure_add_right (M := M.toAModule) (N := tensorAModule N.toAModule P.toAModule) m v₁ v₂))
          exact hlhs.trans ((tadd_assoc _ _ _).trans hrhs.symm)) }
  { toHom := toHom
    invHom := leftDModHomOfInv toHom invMap inv_to to_inv
    inv_to := inv_to
    to_inv := to_inv }

def leftTensorLeftUnitor (M : LeftDMod lr) :
    LeftDModIso (leftTensorObj (leftUnit lr) M) M :=
  let toMap : ALinearMap (leftTensorObj (leftUnit lr) M).toAModule M.toAModule :=
    tensorLiftMap (M := (leftUnit lr).toAModule) (N := M.toAModule) (fun (a : A) m => M.smul a m)
      (fun a₁ a₂ m => M.add_smul a₁ a₂ m)
      (fun a m₁ m₂ => M.smul_add a m₁ m₂)
      (fun b a m => by
        let a' : A := a
        change M.smul (b * a') m = M.smul a' (M.smul b m)
        rw [← M.mul_smul, mul_comm b a', M.mul_smul])
      (fun b a m => by
        let a' : A := a
        change M.smul (b * a') m = M.smul b (M.smul a' m)
        rw [M.mul_smul])
  let toHom : LeftDModHom (leftTensorObj (leftUnit lr) M) M :=
    { toALinearMap := toMap
      map_act := leftTensor_map_act toMap (fun ξ a m => by
        let a' : A := a
        let T := (leftTensorObj (leftUnit lr) M).toAModule
        let pureTL : (leftUnit lr).carrier → M.carrier → T.carrier := pureT
        change toMap.toFun (T.add (pureTL ((leftUnit lr).act ξ a) m) (pureTL a (M.act ξ m))) =
          M.act ξ (M.smul a' m)
        rw [toMap.map_add]
        change M.add (M.smul (lr.anchor ξ a') m) (M.smul a' (M.act ξ m)) = M.act ξ (M.smul a' m)
        rw [← M.act_smul_right]) }
  let oneA : (leftUnit lr).carrier := (1 : A)
  let invMap : ALinearMap M.toAModule (leftTensorObj (leftUnit lr) M).toAModule :=
    { toFun := fun m => pureT oneA m
      map_add := fun m₁ m₂ => tpure_add_right oneA m₁ m₂
      map_smul := fun a m =>
        (tpure_smul (M := (leftUnit lr).toAModule) (N := M.toAModule) a oneA m).symm }
  have inv_to : ∀ x, invMap.toFun (toMap.toFun x) = x := by
    refine leftTensor_hom_ext (M := leftUnit lr) (N := M)
      (P := (leftTensorObj (leftUnit lr) M).toAModule)
      { toFun := fun x => invMap.toFun (toMap.toFun x)
        map_add := fun x y => by rw [toMap.map_add, invMap.map_add]
        map_smul := fun a x => by rw [toMap.map_smul, invMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun a m => by
        let a' : A := a
        have h1 : (pureT oneA (M.smul a' m) : ATensor (leftUnit lr).toAModule M.toAModule) =
            pureT ((leftUnit lr).smul a' oneA) m :=
          (tpure_smul (M := (leftUnit lr).toAModule) (N := M.toAModule) a' oneA m).symm
        have h2 : (leftUnit lr).smul a' oneA = a := mul_one a'
        change pureT oneA (M.smul a' m) = pureT a m
        rw [h1, h2])
  have to_inv : ∀ m, toMap.toFun (invMap.toFun m) = m := fun m => M.one_smul m
  { toHom := toHom
    invHom := leftDModHomOfInv toHom invMap inv_to to_inv
    inv_to := inv_to
    to_inv := to_inv }

def leftTensorRightUnitor (M : LeftDMod lr) :
    LeftDModIso (leftTensorObj M (leftUnit lr)) M :=
  let toMap : ALinearMap (leftTensorObj M (leftUnit lr)).toAModule M.toAModule :=
    tensorLiftMap (M := M.toAModule) (N := (leftUnit lr).toAModule) (fun m (a : A) => M.smul a m)
      (fun m₁ m₂ a => M.smul_add a m₁ m₂)
      (fun m a₁ a₂ => M.add_smul a₁ a₂ m)
      (fun b m a => by
        let a' : A := a
        change M.smul a' (M.smul b m) = M.smul (b * a') m
        rw [← M.mul_smul, mul_comm a' b])
      (fun b m a => by
        let a' : A := a
        change M.smul a' (M.smul b m) = M.smul b (M.smul a' m)
        rw [← M.mul_smul, mul_comm a' b, M.mul_smul])
  let toHom : LeftDModHom (leftTensorObj M (leftUnit lr)) M :=
    { toALinearMap := toMap
      map_act := leftTensor_map_act toMap (fun ξ m a => by
        let a' : A := a
        let T := (leftTensorObj M (leftUnit lr)).toAModule
        let pureTR : M.carrier → (leftUnit lr).carrier → T.carrier := pureT
        change toMap.toFun (T.add (pureTR (M.act ξ m) a) (pureTR m ((leftUnit lr).act ξ a))) =
          M.act ξ (M.smul a' m)
        rw [toMap.map_add]
        change M.add (M.smul a' (M.act ξ m)) (M.smul (lr.anchor ξ a') m) = M.act ξ (M.smul a' m)
        rw [M.add_comm, ← M.act_smul_right]) }
  let oneA : (leftUnit lr).carrier := (1 : A)
  let invMap : ALinearMap M.toAModule (leftTensorObj M (leftUnit lr)).toAModule :=
    { toFun := fun m => pureT m oneA
      map_add := fun m₁ m₂ => tpure_add_left m₁ m₂ oneA
      map_smul := fun a m => rfl }
  have inv_to : ∀ x, invMap.toFun (toMap.toFun x) = x := by
    refine leftTensor_hom_ext (M := M) (N := leftUnit lr)
      (P := (leftTensorObj M (leftUnit lr)).toAModule)
      { toFun := fun x => invMap.toFun (toMap.toFun x)
        map_add := fun x y => by rw [toMap.map_add, invMap.map_add]
        map_smul := fun a x => by rw [toMap.map_smul, invMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun m a => by
        let a' : A := a
        have h1 : (pureT (M.smul a' m) oneA : ATensor M.toAModule (leftUnit lr).toAModule) =
            pureT m ((leftUnit lr).smul a' oneA) :=
          tpure_smul (M := M.toAModule) (N := (leftUnit lr).toAModule) a' m oneA
        have h2 : (leftUnit lr).smul a' oneA = a := mul_one a'
        change pureT (M.smul a' m) oneA = pureT m a
        rw [h1, h2])
  have to_inv : ∀ m, toMap.toFun (invMap.toFun m) = m := fun m => M.one_smul m
  { toHom := toHom
    invHom := leftDModHomOfInv toHom invMap inv_to to_inv
    inv_to := inv_to
    to_inv := to_inv }

def leftTensorBraidingHom (M N : LeftDMod lr) :
    LeftDModHom (leftTensorObj M N) (leftTensorObj N M) where
  toALinearMap := tensorLiftMap
    (fun m n => pureT n m)
    (fun m₁ m₂ n => tpure_add_right n m₁ m₂)
    (fun m n₁ n₂ => tpure_add_left n₁ n₂ m)
    (fun a m n => (tpure_smul a n m).symm)
    (fun a m n => (tpure_smul a n m).symm)
  map_act := leftTensor_map_act _ (fun ξ m n => by
    change tadd (pureT n (M.act ξ m)) (pureT (N.act ξ n) m) =
      tadd (pureT (N.act ξ n) m) (pureT n (M.act ξ m))
    exact tadd_comm _ _)

def leftTensorBraiding (M N : LeftDMod lr) :
    LeftDModIso (leftTensorObj M N) (leftTensorObj N M) where
  toHom := leftTensorBraidingHom M N
  invHom := leftTensorBraidingHom N M
  inv_to x := by
    refine tensorLinearMap_ext (M := M.toAModule) (N := N.toAModule)
      (P := (leftTensorObj M N).toAModule)
      (leftComp (leftTensorBraidingHom N M) (leftTensorBraidingHom M N)).toALinearMap
      (leftId (leftTensorObj M N)).toALinearMap
      (fun m n => rfl) x
  to_inv x := by
    refine tensorLinearMap_ext (M := N.toAModule) (N := M.toAModule)
      (P := (leftTensorObj N M).toAModule)
      (leftComp (leftTensorBraidingHom M N) (leftTensorBraidingHom N M)).toALinearMap
      (leftId (leftTensorObj N M)).toALinearMap
      (fun n m => rfl) x

def mkLeftTensorStructure (lr : LieRinehart A) : LeftTensorStructure lr where
  tensorObj := leftTensorObj
  tensorCarrier _ _ := rfl
  tensorAct_pure _ _ _ _ _ := rfl
  tensorMap := leftTensorMap
  tensorMap_id M N x := by
    refine tensorLinearMap_ext (M := M.toAModule) (N := N.toAModule)
      (P := (leftTensorObj M N).toAModule)
      (leftTensorMap (leftId M) (leftId N)).toALinearMap
      (leftId (leftTensorObj M N)).toALinearMap
      (fun m n => rfl) x
  tensorMap_comp f₂ f₁ g₂ g₁ x := by
    refine tensorLinearMap_ext (M := _ ) (N := _) (P := _)
      (leftTensorMap (leftComp f₂ f₁) (leftComp g₂ g₁)).toALinearMap
      (leftComp (leftTensorMap f₂ g₂) (leftTensorMap f₁ g₁)).toALinearMap
      (fun m n => rfl) x
  assoc := leftTensorAssoc
  leftUnitor := leftTensorLeftUnitor
  rightUnitor := leftTensorRightUnitor
  braiding := leftTensorBraiding
  braiding_symm M N x := (leftTensorBraiding M N).inv_to x

end LeftTensor

section SideChanging

variable {A : Type} [CommRing A] {lr : LieRinehart A}

def homAModule (M N : AModule A) : AModule A where
  carrier := ALinearMap M N
  zero :=
    { toFun := fun _ => N.zero
      map_add := fun _ _ => (N.zero_add N.zero).symm
      map_smul := fun a _ => (amod_smul_zero N a).symm }
  add f g :=
    { toFun := fun x => N.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add]
        apply amod_add_four_swap N
      map_smul := fun a x => by
        rw [f.map_smul, g.map_smul, N.smul_add] }
  neg f :=
    { toFun := fun x => N.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add, amod_neg_add N]
      map_smul := fun a x => by
        rw [f.map_smul, amod_smul_neg N] }
  smul a f :=
    { toFun := fun x => N.smul a (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add, N.smul_add]
      map_smul := fun b x => by
        rw [f.map_smul, ← N.mul_smul, mul_comm a b, N.mul_smul] }
  add_assoc f g h := alinear_map_ext M (fun x => N.add_assoc _ _ _)
  zero_add f := alinear_map_ext M (fun x => N.zero_add _)
  add_zero f := alinear_map_ext M (fun x => N.add_zero _)
  add_left_neg f := alinear_map_ext M (fun x => N.add_left_neg _)
  add_comm f g := alinear_map_ext M (fun x => N.add_comm _ _)
  smul_add a f g := alinear_map_ext M (fun x => N.smul_add _ _ _)
  add_smul a b f := alinear_map_ext M (fun x => N.add_smul _ _ _)
  mul_smul a b f := alinear_map_ext M (fun x => N.mul_smul _ _ _)
  one_smul f := alinear_map_ext M (fun x => N.one_smul _)

def leftToRightRact (cb : CanonicalBundle lr) (M : LeftDMod lr) (ξ : lr.carrier) :
    ATensor cb.omega.toAModule M.toAModule → ATensor cb.omega.toAModule M.toAModule :=
  tensorLiftFun (M := cb.omega.toAModule) (N := M.toAModule)
    (P := tensorAModule cb.omega.toAModule M.toAModule)
    (fun η m => tadd (pureT (cb.omega.ract η ξ) m) (tneg (pureT η (M.act ξ m))))
    (fun η₁ η₂ m => by
      rw [cb.omega.ract_add_left, tpure_add_left, tpure_add_left, tneg_add]
      exact tadd_four_swap _ _ _ _)
    (fun η m₁ m₂ => by
      rw [M.act_add_right, tpure_add_right, tpure_add_right, tneg_add]
      exact tadd_four_swap _ _ _ _)
    (fun a η m => by
      rw [cb.omega.ract_smul_left, M.act_smul_right, tpure_add_left, tpure_neg_left, tpure_add_right]
      rw [tpure_smul a (cb.omega.ract η ξ) m, tpure_smul (lr.anchor ξ a) η m,
        tpure_smul a η (M.act ξ m), tneg_add]
      exact tadd_assoc _ _ _)

lemma leftToRightRact_zero (cb : CanonicalBundle lr) (M : LeftDMod lr) (ξ : lr.carrier) :
    leftToRightRact cb M ξ tzero = tzero := rfl

lemma leftToRightRact_add (cb : CanonicalBundle lr) (M : LeftDMod lr) (ξ : lr.carrier)
    (x y : ATensor cb.omega.toAModule M.toAModule) :
    leftToRightRact cb M ξ (tadd x y) = tadd (leftToRightRact cb M ξ x) (leftToRightRact cb M ξ y) :=
  tensorLiftFun_add _ _ _ _ x y

lemma leftToRightRact_neg (cb : CanonicalBundle lr) (M : LeftDMod lr) (ξ : lr.carrier)
    (x : ATensor cb.omega.toAModule M.toAModule) :
    leftToRightRact cb M ξ (tneg x) = tneg (leftToRightRact cb M ξ x) :=
  tensorLiftFun_neg _ _ _ _ x

def leftToRightObj (cb : CanonicalBundle lr) (M : LeftDMod lr) : RightDMod lr where
  toAModule := tensorAModule cb.omega.toAModule M.toAModule
  ract x ξ := leftToRightRact cb M ξ x
  ract_add_left x₁ x₂ ξ := leftToRightRact_add cb M ξ x₁ x₂
  ract_add_right x ξ ζ := by
    refine tensor_add_ext (M := cb.omega.toAModule) (N := M.toAModule)
      (@tzero A _ cb.omega.toAModule M.toAModule)
      (@tadd A _ cb.omega.toAModule M.toAModule)
      (@tneg A _ cb.omega.toAModule M.toAModule)
      (fun y => leftToRightRact cb M (lr.add ξ ζ) y)
      (fun y => tadd (leftToRightRact cb M ξ y) (leftToRightRact cb M ζ y))
      rfl (tadd_zero_cancel tzero)
      (fun x y => leftToRightRact_add cb M (lr.add ξ ζ) x y)
      (fun x y => by
        rw [leftToRightRact_add, leftToRightRact_add]
        exact tadd_four_swap _ _ _ _)
      (fun x => leftToRightRact_neg cb M (lr.add ξ ζ) x)
      (fun x => by
        rw [leftToRightRact_neg, leftToRightRact_neg]
        exact (tneg_add _ _).symm)
      (fun η m => by
        change tadd (pureT (cb.omega.ract η (lr.add ξ ζ)) m) (tneg (pureT η (M.act (lr.add ξ ζ) m))) =
          tadd (tadd (pureT (cb.omega.ract η ξ) m) (tneg (pureT η (M.act ξ m))))
               (tadd (pureT (cb.omega.ract η ζ) m) (tneg (pureT η (M.act ζ m))))
        rw [cb.omega.ract_add_right, M.act_add_left, tpure_add_left, tpure_add_right, tneg_add]
        exact tadd_four_swap _ _ _ _) x
  ract_smul_right x a ξ := by
    refine tensor_add_ext (M := cb.omega.toAModule) (N := M.toAModule)
      (@tzero A _ cb.omega.toAModule M.toAModule)
      (@tadd A _ cb.omega.toAModule M.toAModule)
      (@tneg A _ cb.omega.toAModule M.toAModule)
      (fun y => leftToRightRact cb M (lr.smul a ξ) y)
      (fun y => leftToRightRact cb M ξ (tsmul a y))
      rfl ?_
      (fun x y => leftToRightRact_add cb M (lr.smul a ξ) x y)
      (fun x y => by rw [tsmul_add, leftToRightRact_add])
      (fun x => leftToRightRact_neg cb M (lr.smul a ξ) x)
      (fun x => by rw [tsmul_neg, leftToRightRact_neg])
      (fun η m => by
        change tadd (pureT (cb.omega.ract η (lr.smul a ξ)) m) (tneg (pureT η (M.act (lr.smul a ξ) m))) =
          tadd (pureT (cb.omega.ract (cb.omega.smul a η) ξ) m) (tneg (pureT (cb.omega.smul a η) (M.act ξ m)))
        rw [cb.omega.ract_smul_right, M.act_smul_left, tpure_smul]) x
    · change tzero = leftToRightRact cb M ξ (tsmul a tzero)
      rw [tsmul_zero, leftToRightRact_zero]
  ract_smul_left a x ξ := by
    refine tensor_add_ext (M := cb.omega.toAModule) (N := M.toAModule)
      (@tzero A _ cb.omega.toAModule M.toAModule)
      (@tadd A _ cb.omega.toAModule M.toAModule)
      (@tneg A _ cb.omega.toAModule M.toAModule)
      (fun y => leftToRightRact cb M ξ (tsmul a y))
      (fun y => tadd (tsmul a (leftToRightRact cb M ξ y)) (tneg (tsmul (lr.anchor ξ a) y)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
    · rw [tsmul_zero, leftToRightRact_zero]
    · rw [leftToRightRact_zero, tsmul_zero, tsmul_zero, tneg_zero, tadd_zero_cancel]
    · intro x y
      rw [tsmul_add, leftToRightRact_add]
    · intro x y
      rw [leftToRightRact_add, tsmul_add, tsmul_add, tneg_add]
      exact tadd_four_swap _ _ _ _
    · intro x
      rw [tsmul_neg, leftToRightRact_neg]
    · intro x
      rw [leftToRightRact_neg, tsmul_neg, tsmul_neg, tneg_add]
    · intro η m
      change tadd (pureT (cb.omega.ract (cb.omega.smul a η) ξ) m) (tneg (pureT (cb.omega.smul a η) (M.act ξ m))) =
        tadd (tsmul a (tadd (pureT (cb.omega.ract η ξ) m) (tneg (pureT η (M.act ξ m)))))
          (tneg (tsmul (lr.anchor ξ a) (pureT η m)))
      rw [cb.omega.ract_smul_left, tpure_add_left, tpure_neg_left]
      have hs1 : tsmul a (tadd (pureT (cb.omega.ract η ξ) m) (tneg (pureT η (M.act ξ m)))) =
          tadd (tsmul a (pureT (cb.omega.ract η ξ) m)) (tneg (tsmul a (pureT η (M.act ξ m)))) :=
        (tsmul_add a _ _).trans (congrArg (tadd _) (tsmul_neg a _))
      have hp1 : tsmul a (pureT (cb.omega.ract η ξ) m) = pureT (cb.omega.smul a (cb.omega.ract η ξ)) m := rfl
      have hp2 : tsmul a (pureT η (M.act ξ m)) = pureT (cb.omega.smul a η) (M.act ξ m) := rfl
      have hp3 : tsmul (lr.anchor ξ a) (pureT η m) = pureT (cb.omega.smul (lr.anchor ξ a) η) m := rfl
      rw [hs1, hp1, hp2, hp3]
      exact tadd_right_comm _ _ _
  ract_bracket x ξ ζ := by
    refine tensor_add_ext (M := cb.omega.toAModule) (N := M.toAModule)
      (@tzero A _ cb.omega.toAModule M.toAModule)
      (@tadd A _ cb.omega.toAModule M.toAModule)
      (@tneg A _ cb.omega.toAModule M.toAModule)
      (fun y => leftToRightRact cb M (lr.bracket ξ ζ) y)
      (fun y => tadd (leftToRightRact cb M ζ (leftToRightRact cb M ξ y))
        (tneg (leftToRightRact cb M ξ (leftToRightRact cb M ζ y))))
      rfl ?_
      (fun x y => leftToRightRact_add cb M (lr.bracket ξ ζ) x y)
      (fun x y => by
        rw [leftToRightRact_add, leftToRightRact_add, leftToRightRact_add, leftToRightRact_add, tneg_add]
        exact tadd_four_swap _ _ _ _)
      (fun x => leftToRightRact_neg cb M (lr.bracket ξ ζ) x)
      (fun x => by
        rw [leftToRightRact_neg, leftToRightRact_neg, leftToRightRact_neg, leftToRightRact_neg]
        exact (tneg_add _ _).symm)
      (fun η m => by
        change tadd (pureT (cb.omega.ract η (lr.bracket ξ ζ)) m) (tneg (pureT η (M.act (lr.bracket ξ ζ) m))) =
          tadd
            (tadd (tadd (pureT (cb.omega.ract (cb.omega.ract η ξ) ζ) m) (tneg (pureT (cb.omega.ract η ξ) (M.act ζ m))))
              (tneg (tadd (pureT (cb.omega.ract η ζ) (M.act ξ m)) (tneg (pureT η (M.act ζ (M.act ξ m)))))))
            (tneg (tadd (tadd (pureT (cb.omega.ract (cb.omega.ract η ζ) ξ) m) (tneg (pureT (cb.omega.ract η ζ) (M.act ξ m))))
              (tneg (tadd (pureT (cb.omega.ract η ξ) (M.act ζ m)) (tneg (pureT η (M.act ξ (M.act ζ m))))))))
        rw [cb.omega.ract_bracket, M.act_bracket, tpure_add_left, tpure_neg_left, tpure_add_right, tpure_neg_right]
        exact (amod_right_bracket_cancel_4 (tensorAModule cb.omega.toAModule M.toAModule)
          (pureT (cb.omega.ract (cb.omega.ract η ξ) ζ) m)
          (pureT (cb.omega.ract η ξ) (M.act ζ m))
          (pureT (cb.omega.ract η ζ) (M.act ξ m))
          (pureT η (M.act ζ (M.act ξ m)))
          (pureT (cb.omega.ract (cb.omega.ract η ζ) ξ) m)
          (pureT η (M.act ξ (M.act ζ m)))).symm) x
    · change tadd tzero (tneg tzero) = tzero
      rw [tneg_zero, tadd_zero_cancel]

lemma leftToRight_hom_ext {cb : CanonicalBundle lr} {M : LeftDMod lr} {P : AModule A}
    (f g : ALinearMap (leftToRightObj cb M).toAModule P)
    (hp : ∀ η m, f.toFun (pureT η m) = g.toFun (pureT η m)) :
    ∀ x, f.toFun x = g.toFun x :=
  tensorLinearMap_ext f g hp

lemma leftToRight_map_ract {cb : CanonicalBundle lr} {M : LeftDMod lr} {R : RightDMod lr}
    (f : ALinearMap (leftToRightObj cb M).toAModule R.toAModule)
    (hp : ∀ η m ξ, f.toFun ((leftToRightObj cb M).ract (pureT η m) ξ) = R.ract (f.toFun (pureT η m)) ξ) :
    ∀ x ξ, f.toFun ((leftToRightObj cb M).ract x ξ) = R.ract (f.toFun x) ξ := by
  intro x ξ
  let L := leftToRightObj cb M
  refine tensor_add_ext (M := cb.omega.toAModule) (N := M.toAModule) R.zero R.add R.neg
    (fun y => f.toFun (L.ract y ξ))
    (fun y => R.ract (f.toFun y) ξ) ?_ ?_ ?_ ?_ ?_ ?_ (fun η m => hp η m ξ) x
  · change f.toFun (L.ract L.zero ξ) = R.zero
    rw [rightDMod_ract_zero, alinear_map_zero]
  · change R.ract (f.toFun L.zero) ξ = R.zero
    rw [alinear_map_zero, rightDMod_ract_zero]
  · intro x' y'
    let x₁ : L.carrier := x'
    let y₁ : L.carrier := y'
    exact (congrArg f.toFun (L.ract_add_left x₁ y₁ ξ)).trans (f.map_add _ _)
  · intro x' y'
    let x₁ : L.carrier := x'
    let y₁ : L.carrier := y'
    exact (congrArg (fun r => R.ract r ξ) (f.map_add x₁ y₁)).trans (R.ract_add_left _ _ ξ)
  · intro x'
    let x₁ : L.carrier := x'
    exact (congrArg f.toFun (rightDMod_ract_neg L x₁ ξ)).trans (alinear_map_neg L.toAModule f _)
  · intro x'
    let x₁ : L.carrier := x'
    exact (congrArg (fun r => R.ract r ξ) (alinear_map_neg L.toAModule f x₁)).trans (rightDMod_ract_neg R _ ξ)

def leftToRightMapObj (cb : CanonicalBundle lr) {M N : LeftDMod lr} (f : LeftDModHom M N) :
    RightDModHom (leftToRightObj cb M) (leftToRightObj cb N) where
  toALinearMap := tensorLiftMap
    (fun η m => pureT η (f.toFun m))
    (fun η₁ η₂ m => tpure_add_left η₁ η₂ (f.toFun m))
    (fun η m₁ m₂ => by rw [f.map_add, tpure_add_right]; rfl)
    (fun a η m => by rw [f.map_smul, tpure_smul])
    (fun a η m => rfl)
  map_ract := leftToRight_map_ract _ (fun η m ξ => by
    change tadd (pureT (cb.omega.ract η ξ) (f.toFun m)) (tneg (pureT η (f.toFun (M.act ξ m)))) =
      tadd (pureT (cb.omega.ract η ξ) (f.toFun m)) (tneg (pureT η (N.act ξ (f.toFun m))))
    rw [f.map_act])

def rightToLeftObj (cb : CanonicalBundle lr) (R : RightDMod lr) : LeftDMod lr where
  toAModule := homAModule cb.omega.toAModule R.toAModule
  act ξ φ :=
    { toFun := fun η => R.add (φ.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ.toFun η) ξ))
      map_add := fun η₁ η₂ => by
        rw [cb.omega.ract_add_left, φ.map_add, φ.map_add, R.ract_add_left, amod_neg_add R.toAModule]
        apply amod_add_four_swap R.toAModule
      map_smul := fun a η => by
        rw [cb.omega.ract_smul_left, φ.map_add, alinear_map_neg cb.omega.toAModule φ,
          φ.map_smul, φ.map_smul, φ.map_smul, R.ract_smul_left]
        rw [amod_add_neg_sub_cancel R.toAModule, R.smul_add, amod_smul_neg R.toAModule] }
  act_add_left ξ ζ φ := alinear_map_ext cb.omega.toAModule (fun η => by
    change R.add (φ.toFun (cb.omega.ract η (lr.add ξ ζ))) (R.neg (R.ract (φ.toFun η) (lr.add ξ ζ))) =
      R.add (R.add (φ.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ.toFun η) ξ)))
            (R.add (φ.toFun (cb.omega.ract η ζ)) (R.neg (R.ract (φ.toFun η) ζ)))
    rw [cb.omega.ract_add_right, φ.map_add, R.ract_add_right, amod_neg_add R.toAModule]
    apply amod_add_four_swap R.toAModule)
  act_add_right ξ φ₁ φ₂ := alinear_map_ext cb.omega.toAModule (fun η => by
    change R.add (R.add (φ₁.toFun (cb.omega.ract η ξ)) (φ₂.toFun (cb.omega.ract η ξ)))
        (R.neg (R.ract (R.add (φ₁.toFun η) (φ₂.toFun η)) ξ)) =
      R.add (R.add (φ₁.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ₁.toFun η) ξ)))
            (R.add (φ₂.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ₂.toFun η) ξ)))
    rw [R.ract_add_left, amod_neg_add R.toAModule]
    apply amod_add_four_swap R.toAModule)
  act_smul_left a ξ φ := alinear_map_ext cb.omega.toAModule (fun η => by
    change R.add (φ.toFun (cb.omega.ract η (lr.smul a ξ))) (R.neg (R.ract (φ.toFun η) (lr.smul a ξ))) =
      R.smul a (R.add (φ.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ.toFun η) ξ)))
    rw [cb.omega.ract_smul_right, R.ract_smul_right, cb.omega.ract_smul_left]
    rw [φ.map_add, alinear_map_neg cb.omega.toAModule φ, φ.map_smul, φ.map_smul, R.ract_smul_left]
    rw [amod_add_neg_sub_cancel R.toAModule, R.smul_add, amod_smul_neg R.toAModule])
  act_smul_right ξ a φ := alinear_map_ext cb.omega.toAModule (fun η => by
    change R.add (R.smul a (φ.toFun (cb.omega.ract η ξ))) (R.neg (R.ract (R.smul a (φ.toFun η)) ξ)) =
      R.add (R.smul (lr.anchor ξ a) (φ.toFun η))
        (R.smul a (R.add (φ.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ.toFun η) ξ))))
    rw [R.ract_smul_left]
    exact amod_smul_sub_add_cancel R.toAModule a _ _ _)
  act_bracket ξ ζ φ := alinear_map_ext cb.omega.toAModule (fun η => by
    dsimp only [homAModule] at φ ⊢
    rw [R.ract_add_left, rightDMod_ract_neg, R.ract_add_left, rightDMod_ract_neg]
    rw [amod_right_bracket_cancel_4 R.toAModule]
    rw [cb.omega.ract_bracket, φ.map_add, alinear_map_neg cb.omega.toAModule φ, R.ract_bracket])

def rightToLeftMapObj (cb : CanonicalBundle lr) {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂) :
    LeftDModHom (rightToLeftObj cb R₁) (rightToLeftObj cb R₂) where
  toFun φ :=
    { toFun := fun η => f.toFun (φ.toFun η)
      map_add := fun η₁ η₂ => by rw [φ.map_add, f.map_add]
      map_smul := fun a η => by rw [φ.map_smul, f.map_smul] }
  map_add φ₁ φ₂ := alinear_map_ext cb.omega.toAModule (fun η => f.map_add _ _)
  map_smul a φ := alinear_map_ext cb.omega.toAModule (fun η => f.map_smul _ _)
  map_act ξ φ := alinear_map_ext cb.omega.toAModule (fun η => by
    change f.toFun (R₁.add (φ.toFun (cb.omega.ract η ξ)) (R₁.neg (R₁.ract (φ.toFun η) ξ))) =
      R₂.add (f.toFun (φ.toFun (cb.omega.ract η ξ))) (R₂.neg (R₂.ract (f.toFun (φ.toFun η)) ξ))
    rw [f.map_add, alinear_map_neg R₁.toAModule f.toALinearMap, f.map_ract])

def evTensor (cb : CanonicalBundle lr) (M : AModule A) (α : cb.omegaInv.carrier) :
    ALinearMap (tensorAModule cb.omega.toAModule M) M :=
  tensorLiftMap
    (fun η m => M.smul (cb.ev α η) m)
    (fun η₁ η₂ m => by rw [cb.ev_add_right, M.add_smul])
    (fun η m₁ m₂ => M.smul_add (cb.ev α η) m₁ m₂)
    (fun a η m => by
      rw [cb.ev_smul_right, ← M.mul_smul, mul_comm a (cb.ev α η), M.mul_smul])
    (fun a η m => by rw [cb.ev_smul_right, M.mul_smul])

lemma pure_evTensor (cb : CanonicalBundle lr) (M : AModule A)
    (η : cb.omega.carrier) (α : cb.omegaInv.carrier) (x : ATensor cb.omega.toAModule M) :
    pureT η ((evTensor cb M α).toFun x) =
      (tensorAModule cb.omega.toAModule M).smul (cb.ev α η) x := by
  refine tensor_add_ext (M := cb.omega.toAModule) (N := M)
    (@tzero A _ cb.omega.toAModule M) (@tadd A _ cb.omega.toAModule M) (@tneg A _ cb.omega.toAModule M)
    (fun y => pureT η ((evTensor cb M α).toFun y))
    (fun y => (tensorAModule cb.omega.toAModule M).smul (cb.ev α η) y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · exact (congrArg (pureT η) (alinear_map_zero _ (evTensor cb M α))).trans (tpure_zero_right η)
  · exact amod_smul_zero (tensorAModule cb.omega.toAModule M) (cb.ev α η)
  · intro x y
    exact (congrArg (pureT η) ((evTensor cb M α).map_add x y)).trans (tpure_add_right η _ _)
  · intro x y
    exact (tensorAModule cb.omega.toAModule M).smul_add (cb.ev α η) x y
  · intro x
    exact (congrArg (pureT η) (alinear_map_neg _ (evTensor cb M α) x)).trans (tpure_neg_right η _)
  · intro x
    exact amod_smul_neg (tensorAModule cb.omega.toAModule M) (cb.ev α η) x
  · intro η' m
    change pureT η (M.smul (cb.ev α η') m) = (tensorAModule cb.omega.toAModule M).smul (cb.ev α η) (pureT η' m)
    rw [← tpure_smul, cb.rank_one α η η', tsmul_pure_left]

def sideUnitIso (cb : CanonicalBundle lr) (M : LeftDMod lr) :
    LeftDModIso (rightToLeftObj cb (leftToRightObj cb M)) M :=
  let invHom : LeftDModHom M (rightToLeftObj cb (leftToRightObj cb M)) :=
    { toFun := fun m =>
        { toFun := fun η => pureT η m
          map_add := fun η₁ η₂ => tpure_add_left η₁ η₂ m
          map_smul := fun a η => rfl }
      map_add := fun m₁ m₂ => alinear_map_ext cb.omega.toAModule (fun η => tpure_add_right η m₁ m₂)
      map_smul := fun a m => alinear_map_ext cb.omega.toAModule (fun η => (tpure_smul a η m).symm)
      map_act := fun ξ m => alinear_map_ext cb.omega.toAModule (fun η => by
        let T := tensorAModule cb.omega.toAModule M.toAModule
        change pureT η (M.act ξ m) =
          T.add (pureT (cb.omega.ract η ξ) m)
            (T.neg (T.add (pureT (cb.omega.ract η ξ) m) (T.neg (pureT η (M.act ξ m)))))
        exact (amod_sub_sub_cancel T _ _).symm) }
  let toMap : ALinearMap (rightToLeftObj cb (leftToRightObj cb M)).toAModule M.toAModule :=
    { toFun := fun φ =>
        modSum M.toAModule (cb.dualBasis.map fun p => (evTensor cb M.toAModule p.2).toFun (φ.toFun p.1))
      map_add := fun φ₁ φ₂ => by
        change modSum M.toAModule (cb.dualBasis.map fun p =>
          (evTensor cb M.toAModule p.2).toFun ((leftToRightObj cb M).add (φ₁.toFun p.1) (φ₂.toFun p.1))) = _
        have hmap : (cb.dualBasis.map fun p =>
            (evTensor cb M.toAModule p.2).toFun ((leftToRightObj cb M).add (φ₁.toFun p.1) (φ₂.toFun p.1))) =
            (cb.dualBasis.map fun p => M.add ((evTensor cb M.toAModule p.2).toFun (φ₁.toFun p.1))
              ((evTensor cb M.toAModule p.2).toFun (φ₂.toFun p.1))) := by
          congr 1
          funext p
          exact (evTensor cb M.toAModule p.2).map_add _ _
        rw [hmap]
        clear hmap
        induction cb.dualBasis with
        | nil => simp [modSum, M.zero_add]
        | cons p ps ih =>
          simp only [List.map_cons, modSum, ih]
          apply amod_add_four_swap M.toAModule
      map_smul := fun a φ => by
        change modSum M.toAModule (cb.dualBasis.map fun p =>
          (evTensor cb M.toAModule p.2).toFun ((leftToRightObj cb M).smul a (φ.toFun p.1))) =
          M.smul a _
        have hmap : (cb.dualBasis.map fun p =>
            (evTensor cb M.toAModule p.2).toFun ((leftToRightObj cb M).smul a (φ.toFun p.1))) =
            (cb.dualBasis.map fun p => M.smul a ((evTensor cb M.toAModule p.2).toFun (φ.toFun p.1))) := by
          congr 1
          funext p
          exact (evTensor cb M.toAModule p.2).map_smul a _
        rw [hmap]
        clear hmap
        induction cb.dualBasis with
        | nil => simp [modSum, amod_smul_zero]
        | cons p ps ih => simp only [List.map_cons, modSum, ih, M.smul_add] }
  have to_inv : ∀ m, toMap.toFun (invHom.toFun m) = m := fun m => by
    change modSum M.toAModule (cb.dualBasis.map fun p => M.smul (cb.ev p.2 p.1) m) = m
    have hmap : (cb.dualBasis.map fun p => M.smul (cb.ev p.2 p.1) m) =
        ((cb.dualBasis.map fun p => cb.ev p.2 p.1).map fun a => M.smul a m) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, modSum_map_smul, cb.ev_sum_one, M.one_smul]
  have inv_to : ∀ φ, invHom.toFun (toMap.toFun φ) = φ := fun φ => by
    let φ' : ALinearMap cb.omega.toAModule (leftToRightObj cb M).toAModule := φ
    apply alinear_map_ext cb.omega.toAModule
    intro η
    let pureLeft : ALinearMap M.toAModule (leftToRightObj cb M).toAModule :=
      { toFun := fun m => pureT η m
        map_add := fun m₁ m₂ => tpure_add_right η m₁ m₂
        map_smul := fun a m => (tpure_smul a η m).symm }
    have h1 : (invHom.toFun (toMap.toFun φ)).toFun η =
        pureLeft.toFun (modSum M.toAModule (cb.dualBasis.map fun p =>
          (evTensor cb M.toAModule p.2).toFun (φ'.toFun p.1))) := rfl
    have h2 : pureLeft.toFun (modSum M.toAModule (cb.dualBasis.map fun p =>
          (evTensor cb M.toAModule p.2).toFun (φ'.toFun p.1))) =
        modSum (leftToRightObj cb M).toAModule
          ((cb.dualBasis.map fun p => (evTensor cb M.toAModule p.2).toFun (φ'.toFun p.1)).map pureLeft.toFun) :=
      alinear_map_modSum M.toAModule pureLeft _
    have hmap : ((cb.dualBasis.map fun p => (evTensor cb M.toAModule p.2).toFun (φ'.toFun p.1)).map pureLeft.toFun) =
        ((cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1).map φ'.toFun) := by
      simp only [List.map_map, Function.comp_def]
      congr 1
      funext p
      exact (pure_evTensor cb M.toAModule η p.2 (φ'.toFun p.1)).trans (φ'.map_smul (cb.ev p.2 η) p.1).symm
    have h3 : modSum (leftToRightObj cb M).toAModule
          ((cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1).map φ'.toFun) =
        φ'.toFun (modSum cb.omega.toAModule (cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1)) :=
      (alinear_map_modSum cb.omega.toAModule φ' _).symm
    have h4 : φ'.toFun (modSum cb.omega.toAModule (cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1)) =
        φ'.toFun η :=
      congrArg φ'.toFun (cb.reconstruct_omega η)
    exact h1.trans (h2.trans ((congrArg (modSum (leftToRightObj cb M).toAModule) hmap).trans (h3.trans h4)))
  { toHom := leftDModHomOfInv invHom toMap to_inv inv_to
    invHom := invHom
    inv_to := inv_to
    to_inv := to_inv }

def rankMap (cb : CanonicalBundle lr) (R : RightDMod lr) (α : cb.omegaInv.carrier) (r : R.carrier) :
    (rightToLeftObj cb R).carrier :=
  ({ toFun := fun η => R.smul (cb.ev α η) r
     map_add := fun η₁ η₂ => by rw [cb.ev_add_right, R.add_smul]
     map_smul := fun a η => by rw [cb.ev_smul_right, R.mul_smul] } : ALinearMap cb.omega.toAModule R.toAModule)

def sideCounitIso (cb : CanonicalBundle lr) (R : RightDMod lr) :
    RightDModIso (leftToRightObj cb (rightToLeftObj cb R)) R :=
  let toMap : ALinearMap (leftToRightObj cb (rightToLeftObj cb R)).toAModule R.toAModule :=
    tensorLiftMap (M := cb.omega.toAModule) (N := (rightToLeftObj cb R).toAModule)
      (fun η φ => φ.toFun η)
      (fun η₁ η₂ φ => φ.map_add η₁ η₂)
      (fun η φ₁ φ₂ => rfl)
      (fun a η φ => φ.map_smul a η)
      (fun a η φ => φ.map_smul a η)
  let toHom : RightDModHom (leftToRightObj cb (rightToLeftObj cb R)) R :=
    { toALinearMap := toMap
      map_ract := leftToRight_map_ract toMap (fun η φ ξ => by
        let T := (leftToRightObj cb (rightToLeftObj cb R)).toAModule
        let pureLR : cb.omega.carrier → (rightToLeftObj cb R).carrier → T.carrier := pureT
        change toMap.toFun (T.add (pureLR (cb.omega.ract η ξ) φ)
            (T.neg (pureLR η ((rightToLeftObj cb R).act ξ φ)))) = R.ract (φ.toFun η) ξ
        rw [toMap.map_add, alinear_map_neg T toMap]
        change R.add (φ.toFun (cb.omega.ract η ξ))
            (R.neg (R.add (φ.toFun (cb.omega.ract η ξ)) (R.neg (R.ract (φ.toFun η) ξ)))) =
          R.ract (φ.toFun η) ξ
        exact amod_sub_sub_cancel R.toAModule _ _) }
  let invMap : ALinearMap R.toAModule (leftToRightObj cb (rightToLeftObj cb R)).toAModule :=
    let T := (leftToRightObj cb (rightToLeftObj cb R)).toAModule
    let pureLR : cb.omega.carrier → (rightToLeftObj cb R).carrier → T.carrier := pureT
    { toFun := fun r =>
        modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r))
      map_add := fun r₁ r₂ => by
        have hmap : (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 (R.add r₁ r₂))) =
            (cb.dualBasis.map fun p => T.add (pureLR p.1 (rankMap cb R p.2 r₁))
              (pureLR p.1 (rankMap cb R p.2 r₂))) := by
          congr 1
          funext p
          change pureT p.1 (rankMap cb R p.2 (R.add r₁ r₂)) =
            tadd (pureT p.1 (rankMap cb R p.2 r₁)) (pureT p.1 (rankMap cb R p.2 r₂))
          rw [← tpure_add_right (M := cb.omega.toAModule) (N := (rightToLeftObj cb R).toAModule)]
          congr 1
          apply alinear_map_ext cb.omega.toAModule
          intro η
          exact R.smul_add (cb.ev p.2 η) r₁ r₂
        have h1 : modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 (R.add r₁ r₂))) =
            modSum T (cb.dualBasis.map fun p => T.add (pureLR p.1 (rankMap cb R p.2 r₁))
              (pureLR p.1 (rankMap cb R p.2 r₂))) := congrArg (modSum T) hmap
        refine h1.trans ?_
        clear hmap h1
        change modSum T (cb.dualBasis.map fun p => T.add (pureLR p.1 (rankMap cb R p.2 r₁))
              (pureLR p.1 (rankMap cb R p.2 r₂))) =
          T.add (modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r₁)))
            (modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r₂)))
        induction cb.dualBasis with
        | nil => simp [modSum, T.zero_add]
        | cons p ps ih =>
          simp only [List.map_cons, modSum, ih]
          apply amod_add_four_swap T
      map_smul := fun a r => by
        have hmap : (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 (R.smul a r))) =
            (cb.dualBasis.map fun p => T.smul a (pureLR p.1 (rankMap cb R p.2 r))) := by
          congr 1
          funext p
          change pureT p.1 (rankMap cb R p.2 (R.smul a r)) =
            (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule).smul a (pureT p.1 (rankMap cb R p.2 r))
          rw [tsmul_pure_right (M := cb.omega.toAModule) (N := (rightToLeftObj cb R).toAModule)]
          congr 1
          apply alinear_map_ext cb.omega.toAModule
          intro η
          change R.smul (cb.ev p.2 η) (R.smul a r) = R.smul a (R.smul (cb.ev p.2 η) r)
          rw [← R.mul_smul, mul_comm (cb.ev p.2 η) a, R.mul_smul]
        have h1 : modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 (R.smul a r))) =
            modSum T (cb.dualBasis.map fun p => T.smul a (pureLR p.1 (rankMap cb R p.2 r))) :=
          congrArg (modSum T) hmap
        refine h1.trans ?_
        clear hmap h1
        change modSum T (cb.dualBasis.map fun p => T.smul a (pureLR p.1 (rankMap cb R p.2 r))) =
          T.smul a (modSum T (cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r)))
        induction cb.dualBasis with
        | nil => simp [modSum, amod_smul_zero]
        | cons p ps ih => simp only [List.map_cons, modSum, ih, T.smul_add] }
  have to_inv : ∀ r, toMap.toFun (invMap.toFun r) = r := fun r => by
    let T := (leftToRightObj cb (rightToLeftObj cb R)).toAModule
    let pureLR : cb.omega.carrier → (rightToLeftObj cb R).carrier → T.carrier := pureT
    have h1 : toMap.toFun (invMap.toFun r) =
        modSum R.toAModule ((cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r)).map toMap.toFun) :=
      alinear_map_modSum T toMap _
    have h2 : ((cb.dualBasis.map fun p => pureLR p.1 (rankMap cb R p.2 r)).map toMap.toFun) =
        ((cb.dualBasis.map fun p => cb.ev p.2 p.1).map fun a => R.smul a r) := by
      simp only [List.map_map, Function.comp_def]
      rfl
    rw [h1, h2, modSum_map_smul, cb.ev_sum_one, R.one_smul]
  have inv_to : ∀ x, invMap.toFun (toMap.toFun x) = x := by
    refine leftToRight_hom_ext (cb := cb) (M := rightToLeftObj cb R)
      (P := (leftToRightObj cb (rightToLeftObj cb R)).toAModule)
      { toFun := fun x => invMap.toFun (toMap.toFun x)
        map_add := fun x y => by rw [toMap.map_add, invMap.map_add]
        map_smul := fun a x => by rw [toMap.map_smul, invMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun η (φ : (rightToLeftObj cb R).carrier) => by
        let φ' : ALinearMap cb.omega.toAModule R.toAModule := φ
        let pureRight : ALinearMap cb.omega.toAModule (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule) :=
          { toFun := fun η₀ => pureT η₀ φ
            map_add := fun η₁ η₂ => tpure_add_left η₁ η₂ φ
            map_smul := fun a η₀ => rfl }
        have hmap : (cb.dualBasis.map fun p =>
              pureT p.1 (rankMap cb R p.2 (φ'.toFun η))) =
            ((cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1).map pureRight.toFun) := by
          simp only [List.map_map, Function.comp_def]
          congr 1
          funext p
          change pureT p.1 (rankMap cb R p.2 (φ'.toFun η)) = pureT (cb.omega.smul (cb.ev p.2 η) p.1) φ
          rw [tpure_smul (M := cb.omega.toAModule) (N := (rightToLeftObj cb R).toAModule)]
          congr 1
          apply alinear_map_ext cb.omega.toAModule
          intro η'
          change R.smul (cb.ev p.2 η') (φ'.toFun η) = R.smul (cb.ev p.2 η) (φ'.toFun η')
          rw [← φ'.map_smul, cb.rank_one p.2 η η', φ'.map_smul]
        have h1 : invMap.toFun (toMap.toFun (pureT η φ)) =
            modSum (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule)
              (cb.dualBasis.map fun p => pureT p.1 (rankMap cb R p.2 (φ'.toFun η))) := rfl
        have h2 : modSum (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule)
              (cb.dualBasis.map fun p => pureT p.1 (rankMap cb R p.2 (φ'.toFun η))) =
            modSum (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule)
              ((cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1).map pureRight.toFun) :=
          congrArg (modSum (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule)) hmap
        have h3 : modSum (tensorAModule cb.omega.toAModule (rightToLeftObj cb R).toAModule)
              ((cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1).map pureRight.toFun) =
            pureRight.toFun (modSum cb.omega.toAModule (cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1)) :=
          (alinear_map_modSum cb.omega.toAModule pureRight _).symm
        have h4 : pureRight.toFun (modSum cb.omega.toAModule (cb.dualBasis.map fun p => cb.omega.smul (cb.ev p.2 η) p.1)) =
            pureT η φ :=
          congrArg pureRight.toFun (cb.reconstruct_omega η)
        exact h1.trans (h2.trans (h3.trans h4)))
  { toHom := toHom
    invHom := rightDModHomOfInv toHom invMap inv_to to_inv
    inv_to := inv_to
    to_inv := to_inv }

def mkSideChangingEquiv (cb : CanonicalBundle lr) : SideChangingEquiv cb where
  leftToRight := leftToRightObj cb
  leftToRightMap := leftToRightMapObj cb
  leftToRightCarrier _ := rfl
  leftToRightRact_pure _ _ _ _ := rfl
  rightToLeft := rightToLeftObj cb
  rightToLeftMap := rightToLeftMapObj cb
  rightToLeftCarrier _ := rfl
  rightToLeftAct_apply _ _ _ _ := rfl
  unitIso := sideUnitIso cb
  counitIso := sideCounitIso cb

end SideChanging

section RightTensor

variable {A : Type} [CommRing A] {lr : LieRinehart A}

lemma leftDModHom_ext {A : Type} [CommRing A] {lr : LieRinehart A} {M N : LeftDMod lr}
    {f g : LeftDModHom M N} (h : ∀ m, f.toFun m = g.toFun m) : f = g := by
  cases f
  cases g
  congr 1
  exact alinear_map_ext M.toAModule h

def leftToRightUnitIso (cb : CanonicalBundle lr) :
    RightDModIso (leftToRightObj cb (leftUnit lr)) cb.omega :=
  let toMap : ALinearMap (leftToRightObj cb (leftUnit lr)).toAModule cb.omega.toAModule :=
    tensorLiftMap (M := cb.omega.toAModule) (N := (leftUnit lr).toAModule)
      (fun η (a : A) => cb.omega.smul a η)
      (fun η₁ η₂ a => cb.omega.smul_add a η₁ η₂)
      (fun η a₁ a₂ => cb.omega.add_smul a₁ a₂ η)
      (fun b η a => by
        let a' : A := a
        change cb.omega.smul a' (cb.omega.smul b η) = cb.omega.smul (b * a') η
        rw [← cb.omega.mul_smul, mul_comm a' b])
      (fun b η a => by
        let a' : A := a
        change cb.omega.smul a' (cb.omega.smul b η) = cb.omega.smul b (cb.omega.smul a' η)
        rw [← cb.omega.mul_smul, mul_comm a' b, cb.omega.mul_smul])
  let toHom : RightDModHom (leftToRightObj cb (leftUnit lr)) cb.omega :=
    { toALinearMap := toMap
      map_ract := leftToRight_map_ract toMap (fun η a ξ => by
        let a' : A := a
        let T := (leftToRightObj cb (leftUnit lr)).toAModule
        let pureLU : cb.omega.carrier → (leftUnit lr).carrier → T.carrier := pureT
        change toMap.toFun (T.add (pureLU (cb.omega.ract η ξ) a)
            (T.neg (pureLU η ((leftUnit lr).act ξ a)))) =
          cb.omega.ract (cb.omega.smul a' η) ξ
        rw [toMap.map_add, alinear_map_neg T toMap]
        change cb.omega.add (cb.omega.smul a' (cb.omega.ract η ξ))
            (cb.omega.neg (cb.omega.smul (lr.anchor ξ a') η)) =
          cb.omega.ract (cb.omega.smul a' η) ξ
        rw [cb.omega.ract_smul_left]) }
  let oneA : (leftUnit lr).carrier := (1 : A)
  let invMap : ALinearMap cb.omega.toAModule (leftToRightObj cb (leftUnit lr)).toAModule :=
    { toFun := fun η => pureT η oneA
      map_add := fun η₁ η₂ => tpure_add_left η₁ η₂ oneA
      map_smul := fun a η => rfl }
  have inv_to : ∀ x, invMap.toFun (toMap.toFun x) = x := by
    refine leftToRight_hom_ext (cb := cb) (M := leftUnit lr)
      (P := (leftToRightObj cb (leftUnit lr)).toAModule)
      { toFun := fun x => invMap.toFun (toMap.toFun x)
        map_add := fun x y => by rw [toMap.map_add, invMap.map_add]
        map_smul := fun a x => by rw [toMap.map_smul, invMap.map_smul] }
      { toFun := id
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
      (fun η a => by
        let a' : A := a
        have h1 : (pureT (cb.omega.smul a' η) oneA : ATensor cb.omega.toAModule (leftUnit lr).toAModule) =
            pureT η ((leftUnit lr).smul a' oneA) :=
          tpure_smul (M := cb.omega.toAModule) (N := (leftUnit lr).toAModule) a' η oneA
        have h2 : (leftUnit lr).smul a' oneA = a := mul_one a'
        change pureT (cb.omega.smul a' η) oneA = pureT η a
        rw [h1, h2])
  have to_inv : ∀ η, toMap.toFun (invMap.toFun η) = η := fun η => cb.omega.one_smul η
  { toHom := toHom
    invHom := rightDModHomOfInv toHom invMap inv_to to_inv
    inv_to := inv_to
    to_inv := to_inv }

def mkRightTensorStructure (cb : CanonicalBundle lr) :
    let lt := mkLeftTensorStructure lr
    let sc := mkSideChangingEquiv cb
    RightTensorStructure cb lt sc :=
  let unitR2L : LeftDModIso (rightToLeftObj cb cb.omega) (leftUnit lr) :=
    leftDModIsoTrans
      { toHom := rightToLeftMapObj cb (leftToRightUnitIso cb).invHom
        invHom := rightToLeftMapObj cb (leftToRightUnitIso cb).toHom
        inv_to := fun φ => by
          let φ' : ALinearMap cb.omega.toAModule cb.omega.toAModule := φ
          exact alinear_map_ext cb.omega.toAModule (f := _) (g := φ')
            (fun η => (leftToRightUnitIso cb).to_inv (φ'.toFun η))
        to_inv := fun φ => by
          let φ' : ALinearMap cb.omega.toAModule (leftToRightObj cb (leftUnit lr)).toAModule := φ
          exact alinear_map_ext cb.omega.toAModule (f := _) (g := φ')
            (fun η => (leftToRightUnitIso cb).inv_to (φ'.toFun η)) }
      (sideUnitIso cb (leftUnit lr))
  let tensorObj (R S : RightDMod lr) : RightDMod lr :=
    leftToRightObj cb (leftTensorObj (rightToLeftObj cb R) (rightToLeftObj cb S))
  let tensorMap {R₁ R₂ S₁ S₂ : RightDMod lr}
      (f : RightDModHom R₁ R₂) (g : RightDModHom S₁ S₂) :
      RightDModHom (tensorObj R₁ S₁) (tensorObj R₂ S₂) :=
    leftToRightMapObj cb (leftTensorMap (rightToLeftMapObj cb f) (rightToLeftMapObj cb g))
  let liftIso {M N : LeftDMod lr} (e : LeftDModIso M N) :
      RightDModIso (leftToRightObj cb M) (leftToRightObj cb N) :=
    { toHom := leftToRightMapObj cb e.toHom
      invHom := leftToRightMapObj cb e.invHom
      inv_to := fun x => by
        refine leftToRight_hom_ext (cb := cb) (M := M) (P := (leftToRightObj cb M).toAModule)
          (rightComp (leftToRightMapObj cb e.invHom) (leftToRightMapObj cb e.toHom)).toALinearMap
          (rightId (leftToRightObj cb M)).toALinearMap
          (fun η m => by
            change pureT η (e.invHom.toFun (e.toHom.toFun m)) = pureT η m
            rw [e.inv_to]) x
      to_inv := fun x => by
        refine leftToRight_hom_ext (cb := cb) (M := N) (P := (leftToRightObj cb N).toAModule)
          (rightComp (leftToRightMapObj cb e.toHom) (leftToRightMapObj cb e.invHom)).toALinearMap
          (rightId (leftToRightObj cb N)).toALinearMap
          (fun η n => by
            change pureT η (e.toHom.toFun (e.invHom.toFun n)) = pureT η n
            rw [e.to_inv]) x }
  let leftTensorIso {M₁ M₂ N₁ N₂ : LeftDMod lr}
      (e₁ : LeftDModIso M₁ M₂) (e₂ : LeftDModIso N₁ N₂) :
      LeftDModIso (leftTensorObj M₁ N₁) (leftTensorObj M₂ N₂) :=
    { toHom := leftTensorMap e₁.toHom e₂.toHom
      invHom := leftTensorMap e₁.invHom e₂.invHom
      inv_to := fun x => by
        refine leftTensor_hom_ext (M := M₁) (N := N₁) (P := (leftTensorObj M₁ N₁).toAModule)
          (leftComp (leftTensorMap e₁.invHom e₂.invHom) (leftTensorMap e₁.toHom e₂.toHom)).toALinearMap
          (leftId (leftTensorObj M₁ N₁)).toALinearMap
          (fun m n => by
            change pureT (e₁.invHom.toFun (e₁.toHom.toFun m)) (e₂.invHom.toFun (e₂.toHom.toFun n)) =
              pureT m n
            rw [e₁.inv_to, e₂.inv_to]) x
      to_inv := fun x => by
        refine leftTensor_hom_ext (M := M₂) (N := N₂) (P := (leftTensorObj M₂ N₂).toAModule)
          (leftComp (leftTensorMap e₁.toHom e₂.toHom) (leftTensorMap e₁.invHom e₂.invHom)).toALinearMap
          (leftId (leftTensorObj M₂ N₂)).toALinearMap
          (fun m n => by
            change pureT (e₁.toHom.toFun (e₁.invHom.toFun m)) (e₂.toHom.toFun (e₂.invHom.toFun n)) =
              pureT m n
            rw [e₁.to_inv, e₂.to_inv]) x }
  let leftIdIso (M : LeftDMod lr) : LeftDModIso M M :=
    { toHom := leftId M
      invHom := leftId M
      inv_to := fun _ => rfl
      to_inv := fun _ => rfl }
  { tensorObj := tensorObj
    tensorMap := tensorMap
    tensorMap_id := fun R S x => by
      refine leftToRight_hom_ext (cb := cb)
        (M := leftTensorObj (rightToLeftObj cb R) (rightToLeftObj cb S))
        (P := (tensorObj R S).toAModule)
        (tensorMap (rightId R) (rightId S)).toALinearMap
        (rightId (tensorObj R S)).toALinearMap
        (fun η y => by
          change pureT η ((leftTensorMap (rightToLeftMapObj cb (rightId R)) (rightToLeftMapObj cb (rightId S))).toFun y) =
            pureT η y
          have hR : rightToLeftMapObj cb (rightId R) = leftId (rightToLeftObj cb R) :=
            leftDModHom_ext (fun φ => alinear_map_ext cb.omega.toAModule (fun _ => rfl))
          have hS : rightToLeftMapObj cb (rightId S) = leftId (rightToLeftObj cb S) :=
            leftDModHom_ext (fun φ => alinear_map_ext cb.omega.toAModule (fun _ => rfl))
          rw [hR, hS]
          have hid : ∀ z, (leftTensorMap (leftId (rightToLeftObj cb R)) (leftId (rightToLeftObj cb S))).toFun z = z :=
            (mkLeftTensorStructure lr).tensorMap_id (rightToLeftObj cb R) (rightToLeftObj cb S)
          rw [hid]) x
    tensorMap_comp := fun {R₁ R₂ R₃ S₁ S₂ S₃} f₂ f₁ g₂ g₁ x => by
      refine leftToRight_hom_ext (cb := cb)
        (M := leftTensorObj (rightToLeftObj cb R₁) (rightToLeftObj cb S₁))
        (P := (tensorObj R₃ S₃).toAModule)
        (tensorMap (rightComp f₂ f₁) (rightComp g₂ g₁)).toALinearMap
        (rightComp (tensorMap f₂ g₂) (tensorMap f₁ g₁)).toALinearMap
        (fun η y => by
          change pureT η ((leftTensorMap (rightToLeftMapObj cb (rightComp f₂ f₁))
              (rightToLeftMapObj cb (rightComp g₂ g₁))).toFun y) =
            pureT η ((leftTensorMap (rightToLeftMapObj cb f₂) (rightToLeftMapObj cb g₂)).toFun
              ((leftTensorMap (rightToLeftMapObj cb f₁) (rightToLeftMapObj cb g₁)).toFun y))
          have hf : rightToLeftMapObj cb (rightComp f₂ f₁) =
              leftComp (rightToLeftMapObj cb f₂) (rightToLeftMapObj cb f₁) :=
            leftDModHom_ext (fun φ => alinear_map_ext cb.omega.toAModule (fun _ => rfl))
          have hg : rightToLeftMapObj cb (rightComp g₂ g₁) =
              leftComp (rightToLeftMapObj cb g₂) (rightToLeftMapObj cb g₁) :=
            leftDModHom_ext (fun φ => alinear_map_ext cb.omega.toAModule (fun _ => rfl))
          rw [hf, hg]
          have hcomp : ∀ z, (leftTensorMap (leftComp (rightToLeftMapObj cb f₂) (rightToLeftMapObj cb f₁))
              (leftComp (rightToLeftMapObj cb g₂) (rightToLeftMapObj cb g₁))).toFun z =
              (leftComp (leftTensorMap (rightToLeftMapObj cb f₂) (rightToLeftMapObj cb g₂))
                (leftTensorMap (rightToLeftMapObj cb f₁) (rightToLeftMapObj cb g₁))).toFun z :=
            (mkLeftTensorStructure lr).tensorMap_comp _ _ _ _
          rw [hcomp]
          rfl) x
    assoc := fun R S T =>
      liftIso (leftDModIsoTrans
        (leftDModIsoTrans
          (leftTensorIso (sideUnitIso cb _) (leftIdIso _))
          (leftTensorAssoc _ _ _))
        (leftTensorIso (leftIdIso _) (leftDModIsoSymm (sideUnitIso cb _))))
    leftUnitor := fun R =>
      rightDModIsoTrans
        (liftIso (leftDModIsoTrans (leftTensorIso unitR2L (leftIdIso _)) (leftTensorLeftUnitor _)))
        (sideCounitIso cb R)
    rightUnitor := fun R =>
      rightDModIsoTrans
        (liftIso (leftDModIsoTrans (leftTensorIso (leftIdIso _) unitR2L) (leftTensorRightUnitor _)))
        (sideCounitIso cb R)
    braiding := fun R S => liftIso (leftTensorBraiding (rightToLeftObj cb R) (rightToLeftObj cb S))
    braiding_symm := fun R S x => (liftIso (leftTensorBraiding (rightToLeftObj cb R) (rightToLeftObj cb S))).inv_to x
    monoidalEquivMul := fun M N =>
      liftIso (leftTensorIso (leftDModIsoSymm (sideUnitIso cb M)) (leftDModIsoSymm (sideUnitIso cb N)))
    monoidalEquivUnit := leftToRightUnitIso cb }

end RightTensor

section AffineLineWitness

noncomputable def affineLineOmega : RightDMod affineLineLR where
  carrier := Polynomial ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  add_left_neg := neg_add_cancel
  add_comm := _root_.add_comm
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul
  ract η f := (let f' : Polynomial ℤ := f; (- Polynomial.derivative (f' * η)))
  ract_add_left η₁ η₂ f := by
    let f' : Polynomial ℤ := f
    change - Polynomial.derivative (f' * (η₁ + η₂)) =
      - Polynomial.derivative (f' * η₁) + - Polynomial.derivative (f' * η₂)
    rw [mul_add, Polynomial.derivative_add]
    ring
  ract_add_right η f g := by
    let f' : Polynomial ℤ := f
    let g' : Polynomial ℤ := g
    change - Polynomial.derivative ((f' + g') * η) =
      - Polynomial.derivative (f' * η) + - Polynomial.derivative (g' * η)
    rw [add_mul, Polynomial.derivative_add]
    ring
  ract_smul_right η a f := by
    let f' : Polynomial ℤ := f
    change - Polynomial.derivative ((a * f') * η) = - Polynomial.derivative (f' * (a * η))
    rw [mul_comm a f', mul_assoc]
  ract_smul_left a η f := by
    let f' : Polynomial ℤ := f
    change - Polynomial.derivative (f' * (a * η)) =
      a * (- Polynomial.derivative (f' * η)) + -(f' * Polynomial.derivative a * η)
    have h : f' * (a * η) = a * (f' * η) := by ring
    rw [h, Polynomial.derivative_mul]
    ring
  ract_bracket η f g := by
    let f' : Polynomial ℤ := f
    let g' : Polynomial ℤ := g
    change - Polynomial.derivative ((f' * Polynomial.derivative g' - g' * Polynomial.derivative f') * η) =
      - Polynomial.derivative (g' * (- Polynomial.derivative (f' * η))) +
        -(- Polynomial.derivative (f' * (- Polynomial.derivative (g' * η))))
    have h1 : g' * (- Polynomial.derivative (f' * η)) = - (g' * Polynomial.derivative (f' * η)) := by ring
    have h2 : f' * (- Polynomial.derivative (g' * η)) = - (f' * Polynomial.derivative (g' * η)) := by ring
    rw [h1, h2, Polynomial.derivative_neg, Polynomial.derivative_neg]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_add]
    ring

noncomputable def affineLineCB : CanonicalBundle affineLineLR where
  omega := affineLineOmega
  omegaInv := (leftUnit affineLineLR).toAModule
  ev α η := (let α' : Polynomial ℤ := α; let η' : Polynomial ℤ := η; α' * η')
  ev_add_left α₁ α₂ η := by
    let α₁' : Polynomial ℤ := α₁
    let α₂' : Polynomial ℤ := α₂
    let η' : Polynomial ℤ := η
    change (α₁' + α₂') * η' = α₁' * η' + α₂' * η'
    exact add_mul α₁' α₂' η'
  ev_smul_left a α η := by
    let α' : Polynomial ℤ := α
    let η' : Polynomial ℤ := η
    change (a * α') * η' = a * (α' * η')
    exact mul_assoc a α' η'
  ev_add_right α η₁ η₂ := by
    let α' : Polynomial ℤ := α
    let η₁' : Polynomial ℤ := η₁
    let η₂' : Polynomial ℤ := η₂
    change α' * (η₁' + η₂') = α' * η₁' + α' * η₂'
    exact mul_add α' η₁' η₂'
  ev_smul_right a α η := by
    let α' : Polynomial ℤ := α
    let η' : Polynomial ℤ := η
    change α' * (a * η') = a * (α' * η')
    ring
  dualBasis := [((1 : Polynomial ℤ), (1 : Polynomial ℤ))]
  reconstruct_omega η := by
    let η' : Polynomial ℤ := η
    change (1 * η') * 1 + 0 = η'
    ring
  ev_sum_one := by
    change (1 : Polynomial ℤ) * 1 + 0 = 1
    ring
  rank_one α η η' := by
    let α₀ : Polynomial ℤ := α
    let η₀ : Polynomial ℤ := η
    let η₀' : Polynomial ℤ := η'
    change (α₀ * η₀') * η₀ = (α₀ * η₀) * η₀'
    ring

end AffineLineWitness

end OMA.P_mo_224066

theorem OMA.solution : type_of% @OMA.S_mo_224066.main := by
  refine ⟨fun lr => ⟨OMA.P_mo_224066.mkLeftTensorStructure lr⟩,
    fun lr cb => ⟨OMA.P_mo_224066.mkLeftTensorStructure lr,
      OMA.P_mo_224066.mkSideChangingEquiv cb,
      ⟨OMA.P_mo_224066.mkRightTensorStructure cb⟩⟩,
    ⟨OMA.P_mo_224066.affineLineCB⟩⟩


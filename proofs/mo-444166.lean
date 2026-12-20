import OMAStatements.S_mo_444166
import Mathlib

-- Problem: mo-444166
-- Upstream: https://mathoverflow.net/questions/444166
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_444166

namespace OMA.Aux_mo_444166

variable {R : CRingData} {M N P Q : ModData R}

lemma cancelR (A : ModData R) {x y z : A.Carrier} (h : A.add x z = A.add y z) : x = y := by
  have e := congrArg (fun w => A.add w (A.neg z)) h
  simpa only [A.add_assoc, A.add_neg, A.add_zero] using e

lemma comm (A : ModData R) (x y : A.Carrier) : A.add x y = A.add y x := by
  have e := A.smul_add (R.add R.one R.one) x y
  simp only [A.add_smul, A.one_smul] at e
  have c := congrArg (fun w => A.add w (A.neg y)) e
  simp only [A.add_assoc, A.add_neg, A.add_zero] at c
  have n : A.add (A.neg x) x = A.zero := by
    apply cancelR A (z := A.neg x)
    rw [A.add_assoc, A.add_neg, A.add_zero, A.zero_add]
  have d := congrArg (A.add (A.neg x)) c
  rw [← A.add_assoc, ← A.add_assoc (A.neg x) x, n, A.zero_add, A.zero_add] at d
  exact d.symm

lemma swap (A : ModData R) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, comm A b c, A.add_assoc c, A.add_assoc a]

def compH (g : ModHom N P) (f : ModHom M N) : ModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

def leftH (b : BilinMap M N P) (y : N.Carrier) : ModHom M P :=
  ⟨fun x => b.toFun x y, b.map_zero_left y, fun x z => b.map_add_left x z y,
    fun r x => b.map_smul_left r x y⟩

def rightH (b : BilinMap M N P) (x : M.Carrier) : ModHom N P :=
  ⟨b.toFun x, b.map_zero_right x, b.map_add_right x, fun r => b.map_smul_right r x⟩

lemma mapSum (f : ModHom M N) {m : Nat} (v : Fin m → M.Carrier) :
    f.toFun (finSum M v) = finSum N (fun i => f.toFun (v i)) := by
  induction m with
  | zero => exact f.map_zero
  | succ m ih => rw [finSum, finSum, f.map_add, ih]

def sumH {m : Nat} (f : Fin m → ModHom M N) : ModHom M N where
  toFun x := finSum N (fun i => (f i).toFun x)
  map_zero := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [finSum, ModHom.map_zero, N.add_zero]
      exact ih (fun i => f i.castSucc)
  map_add x y := by
    induction m with
    | zero => exact (N.add_zero _).symm
    | succ m ih =>
      rw [finSum, finSum, finSum, ModHom.map_add]
      rw [← swap]
      exact congrArg (fun z => N.add z _) (ih (fun i => f i.castSucc))
  map_smul r x := by
    induction m with
    | zero => exact (N.smul_zero _).symm
    | succ m ih =>
      rw [finSum, finSum, N.smul_add, ModHom.map_smul]
      exact congrArg (fun z => N.add z _) (ih (fun i => f i.castSucc))

lemma splitH (T : TensorProd M N) (b : BilinMap M N P) (g : ModHom P T.toMod)
    (h : ∀ x y, g.toFun (b.toFun x y) = T.tmul.toFun x y) :
    ∀ t, g.toFun ((kunnethMap T b).toFun t) = t := by
  apply T.lift_unique T.toMod (compH g (kunnethMap T b))
    ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro x y
  change g.toFun ((T.lift P b).toFun _) = T.tmul.toFun x y
  rw [T.lift_tmul, h]

def pairB : BilinMap intMod intPairMod intPairMod where
  toFun n y := intPairMod.smul n y
  map_zero_left := by
    intro y
    exact Prod.ext (Int.zero_mul _) (Int.zero_mul _)
  map_add_left := intPairMod.add_smul
  map_smul_left := intPairMod.mul_smul
  map_zero_right := intPairMod.smul_zero
  map_add_right := intPairMod.smul_add
  map_smul_right r n y := by
    erw [← intPairMod.mul_smul, ← intPairMod.mul_smul, intRing.mul_comm]

def pairT : TensorProd intMod intPairMod where
  toMod := intPairMod
  tmul := pairB
  lift _ b := rightH b intRing.one
  lift_tmul P b n y := by
    change b.toFun intRing.one (intPairMod.smul n y) = _
    erw [b.map_smul_right, ← b.map_smul_left]
    change b.toFun (intRing.mul n intRing.one) y = _
    erw [intRing.mul_comm, intRing.one_mul]
  lift_unique P f g h t := by
    have e := h intRing.one t
    change f.toFun (intPairMod.smul intRing.one t) = g.toFun (intPairMod.smul intRing.one t) at e
    rwa [intPairMod.one_smul] at e

end OMA.Aux_mo_444166

open OMA.Aux_mo_444166

theorem OMA.solution : type_of% @OMA.S_mo_444166.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R X Y Z T D
    let g := sumH (fun i => compH (rightH T.tmul (D.diagLeft i)) (D.pushSlice i))
    refine ⟨g, splitH T D.extProd g ?_, ?_⟩
    · intro x y
      change finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i)
        ((D.pushSlice i).toFun (D.extProd.toFun x y))) = _
      simp only [D.proj_formula, T.tmul.map_smul_right]
      have e := mapSum (leftH T.tmul y) (fun i => X.smul (D.eulerSlice i x) (D.diagLeft i))
      rw [D.diag_repro_X] at e
      simpa only [leftH, T.tmul.map_smul_left] using e.symm
    · intro z
      change (T.lift Z D.extProd).toFun (finSum T.toMod (fun i =>
        T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun z))) = z
      rw [mapSum]
      simp only [T.lift_tmul, D.diag_repro_XY]
  · intro R X Y Z T D
    let g := sumH (fun i => compH (leftH T.tmul (D.basisY i)) (D.pushFirst i))
    have h : ∀ t, g.toFun ((kunnethMap T D.extProd).toFun t) = t := by
      apply splitH
      intro x y
      change finSum T.toMod (fun i => T.tmul.toFun
        ((D.pushFirst i).toFun (D.extProd.toFun x y)) (D.basisY i)) = _
      simp only [D.proj_formula, T.tmul.map_smul_left]
      have e := mapSum (rightH T.tmul x) (fun i => Y.smul (D.eulerY i y) (D.basisY i))
      rw [D.dual_basis_Y] at e
      simpa only [rightH, T.tmul.map_smul_right] using e.symm
    exact ⟨g, h, fun a b e => (h a).symm.trans ((congrArg g.toFun e).trans (h b))⟩
  · refine ⟨pairT, ?_, (show Int × Int × Int from (0, 0, 1)), ?_⟩
    · intro a b h
      have e := congrArg (fun t : Int × Int × Int => (t.1, t.2.1)) h
      change intPairMod.smul intRing.one a = intPairMod.smul intRing.one b at e
      exact (intPairMod.one_smul a).symm.trans (e.trans (intPairMod.one_smul b))
    · intro a h
      exact Int.zero_ne_one (congrArg (fun t : Int × Int × Int => t.2.2) h)
  · intro R X Y Z T b g h
    let k := kunnethMap T b
    constructor
    · intro sur z hz
      obtain ⟨t, rfl⟩ := sur z
      rw [h] at hz
      rw [hz, ModHom.map_zero]
    · intro ker z
      refine ⟨g.toFun z, ?_⟩
      have e : Z.add (k.toFun (g.toFun z)) (Z.neg z) = Z.zero := by
        apply ker
        rw [g.map_add, show g.toFun (k.toFun (g.toFun z)) = g.toFun z from h _,
          ← g.map_add, Z.add_neg, g.map_zero]
      exact cancelR Z (e.trans (Z.add_neg z).symm)

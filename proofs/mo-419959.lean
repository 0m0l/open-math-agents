import OMAStatements.S_mo_419959
import Mathlib

-- Problem: mo-419959
-- Upstream: https://mathoverflow.net/questions/419959
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_419959

namespace OMA.Aux_mo_419959

variable {G C : Type} (M : MCGWithTwists G C)

lemma twice (x : G) : M.inv (M.inv x) = x := by
  calc
    _ = M.mul (M.mul x (M.inv x)) (M.inv (M.inv x)) := by
      rw [M.mul_inv_cancel, M.one_mul]
    _ = x := by rw [M.mul_assoc, M.mul_inv_cancel, M.mul_one]

lemma inverseOf (x y : G) (h : M.mul x y = M.one) : M.inv x = y := by
  have e := M.mul_inv_cancel (M.inv x)
  rw [twice] at e
  calc
    _ = M.mul (M.inv x) (M.mul x y) := by rw [h, M.mul_one]
    _ = y := by rw [← M.mul_assoc, e, M.one_mul]

lemma reverseProd (x y : G) :
    M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  apply inverseOf
  rw [M.mul_assoc, ← M.mul_assoc y, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

lemma forward {x : G} (h : InPosMonoid M x) : InNegMonoid M (M.revConj x) := by
  induction h with
  | one => rw [M.revConj_one]; exact .one
  | twist_mul c _ ih =>
    rw [M.revConj_mul, M.revConj_twist]
    exact .negTwist_mul _ ih

lemma backward {x : G} (h : InNegMonoid M x) : InPosMonoid M (M.revConj x) := by
  induction h with
  | one => rw [M.revConj_one]; exact .one
  | negTwist_mul c _ ih =>
    have e := M.revConj_twist (M.revCurve c)
    rw [M.revCurve_invol] at e
    rw [M.revConj_mul, ← e, M.revConj_invol]
    exact .twist_mul _ ih

lemma invPos {x : G} (h : InPosMonoid M x) : InNegMonoid M (M.inv x) := by
  have append (c : C) {y : G} (hy : InNegMonoid M y) :
      InNegMonoid M (M.mul y (M.inv (M.twist c))) := by
    induction hy with
    | one =>
      rw [M.one_mul]
      simpa only [M.mul_one] using (InNegMonoid.negTwist_mul c (.one (M := M)))
    | negTwist_mul d _ ih => rw [M.mul_assoc]; exact .negTwist_mul d ih
  induction h with
  | one => rw [inverseOf M _ _ (M.one_mul M.one)]; exact .one
  | twist_mul c _ ih => rw [reverseProd]; exact append c ih

lemma invNeg {x : G} (h : InNegMonoid M x) : InPosMonoid M (M.inv x) := by
  have e : M.inv (M.revConj x) = M.revConj (M.inv x) := by
    apply inverseOf
    rw [← M.revConj_mul, M.mul_inv_cancel, M.revConj_one]
  have t := backward M (invPos M (backward M h))
  rwa [e, M.revConj_invol] at t

lemma entries {X Y : Mat2Z} (a : X.a11 = Y.a11) (b : X.a12 = Y.a12)
    (c : X.a21 = Y.a21) (d : X.a22 = Y.a22) : X = Y := by
  cases X; cases Y; congr

def prod (X Y : SL2Z) : SL2Z :=
  ⟨mat2Mul X.1 Y.1, by
    have e : mat2Det (mat2Mul X.1 Y.1) = mat2Det X.1 * mat2Det Y.1 := by
      unfold mat2Det mat2Mul
      dsimp
      ring
    rw [e, X.2, Y.2, one_mul]⟩

def adj (X : SL2Z) : SL2Z :=
  ⟨⟨X.1.a22, -X.1.a12, -X.1.a21, X.1.a11⟩, by
    refine Eq.trans ?_ X.2
    simp only [mat2Det]
    ring⟩

def reflect (X : SL2Z) : SL2Z :=
  ⟨⟨X.1.a11, -X.1.a12, -X.1.a21, X.1.a22⟩, by
    simpa [mat2Det] using X.2⟩

def model : MCGWithTwists SL2Z Bool where
  mul := prod
  one := ⟨⟨1,0,0,1⟩, rfl⟩
  inv := adj
  mul_assoc := by
    intros
    apply Subtype.ext
    apply entries <;> simp only [prod, mat2Mul] <;> ring
  one_mul := by intro x; apply Subtype.ext; apply entries <;> simp [prod, mat2Mul]
  mul_one := by intro x; apply Subtype.ext; apply entries <;> simp [prod, mat2Mul]
  mul_inv_cancel := by
    intro x
    have h := x.2
    unfold mat2Det at h
    apply Subtype.ext
    apply entries <;> simp only [prod, mat2Mul, adj]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  twist := fun b => if b then sl2TwistA else sl2TwistB
  revCurve := id
  revConj := reflect
  revConj_one := rfl
  revConj_mul := by
    intros
    apply Subtype.ext
    apply entries <;> simp only [reflect, prod, mat2Mul] <;> ring
  revConj_invol := by intro x; apply Subtype.ext; apply entries <;> simp [reflect]
  revConj_twist := by intro b; cases b <;> rfl
  revCurve_invol := by intro; rfl

lemma volume (P : Mat3Z) (u v w : Vec3Z) :
    det3 (apply3 P u) (apply3 P v) (apply3 P w) = mat3Det P * det3 u v w := by
  simp only [mat3Det, det3, apply3]
  ring

end OMA.Aux_mo_419959

open OMA.Aux_mo_419959

theorem OMA.solution : type_of% @OMA.S_mo_419959.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G C M
    refine ⟨⟨fun x => ⟨_, forward M x.2⟩, fun y => ⟨_, backward M y.2⟩,
      fun x => Subtype.ext (M.revConj_invol x.1),
      fun y => Subtype.ext (M.revConj_invol y.1), M.revConj_one,
      fun x y _ => M.revConj_mul x.1 y.1⟩, ?_⟩
    intro g
    refine ⟨invPos M, fun h => ?_⟩
    simpa only [twice] using invNeg M h
  · refine ⟨model, rfl, rfl, rfl, rfl, ?_⟩
    intro X
    change (reflect X).1 = _
    apply entries <;> simp [reflect, mat2Mul, mat2Refl]
  · intro c P hc hp u v w
    refine ⟨?_, neg_neg_of_pos hc⟩
    rw [contactFormEval, contactFormEval, volume, hp]
    ring

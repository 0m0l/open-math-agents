import OMAStatements.S_mo_351169
import Mathlib

-- Problem: mo-351169
-- Upstream: https://mathoverflow.net/questions/351169
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_351169
open OMA.S_mo_351169

lemma extQ {x y : Quat} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x; cases y; congr

lemma extU {x y : UnitQuat} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma assoc (x y z : Quat) : (x.mul y).mul z = x.mul (y.mul z) := by
  apply extQ <;> simp only [Quat.mul] <;> ring

lemma left (x : Quat) : Quat.one.mul x = x := by
  apply extQ <;> simp [Quat.mul, Quat.one]

lemma right (x : Quat) : x.mul Quat.one = x := by
  apply extQ <;> simp [Quat.mul, Quat.one]

lemma invL (x : UnitQuat) : x.val.conj.mul x.val = Quat.one := by
  apply extQ
  · have h := x.norm_eq_one
    unfold Quat.normSq at h
    simp only [Quat.mul, Quat.conj, Quat.one]
    linarith
  all_goals simp only [Quat.mul, Quat.conj, Quat.one]; ring

local instance : Group UnitQuat where
  mul := UnitQuat.mul
  one := UnitQuat.one
  inv := UnitQuat.inv
  mul_assoc x y z := extU (assoc x.val y.val z.val)
  one_mul x := extU (left x.val)
  mul_one x := extU (right x.val)
  inv_mul_cancel x := extU (invL x)

lemma powers (x : UnitQuat) (n : ℕ) : x.powNat n = x ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [UnitQuat.powNat, ih, pow_succ]; rfl

lemma zp (x : UnitQuat) (n : ℤ) : x.zpow n = x ^ n := by
  cases n with
  | ofNat n => rw [UnitQuat.zpow, powers]; simp
  | negSucc n => rw [UnitQuat.zpow, powers, zpow_negSucc]; rfl

lemma action (x y : UnitQuat) (v : Quat) :
    Mat4.applyQuat (spinToMat x y) v = (x.val.mul v).mul y.val.conj := by
  apply extQ <;> norm_num [Mat4.applyQuat, spinToMat, Quat.coord, Quat.basis, Quat.mul] <;> ring

lemma comp (A B : Mat4) (v : Quat) :
    Mat4.applyQuat (Mat4.mul A B) v = Mat4.applyQuat A (Mat4.applyQuat B v) := by
  apply extQ <;> simp only [Mat4.applyQuat, Mat4.mul] <;> ring

lemma matExt {A B : Mat4} (h : ∀ v, Mat4.applyQuat A v = Mat4.applyQuat B v) : A = B := by
  funext i j
  have e := congrArg (fun v => Quat.coord v i) (h (Quat.basis j))
  fin_cases i <;> fin_cases j <;> norm_num [Mat4.applyQuat, Quat.basis, Quat.coord] at e ⊢ <;> exact e

lemma hom (x y u v : UnitQuat) :
    spinToMat (x*u) (y*v) = Mat4.mul (spinToMat x y) (spinToMat u v) := by
  apply matExt
  intro w
  rw [comp, action, action, action]
  change ((x.val.mul u.val).mul w).mul (((y*v)⁻¹).val) = _
  rw [mul_inv_rev]
  change Quat.mul _ (v.val.conj.mul y.val.conj) = _
  simp only [assoc]

lemma ident : spinToMat 1 1 = Mat4.id := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma trans (x y : UnitQuat) :
    Mat4.transpose (spinToMat x y) = spinToMat x⁻¹ y⁻¹ := by
  change _ = spinToMat (UnitQuat.inv x) (UnitQuat.inv y)
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Mat4.transpose, spinToMat, UnitQuat.inv, Quat.coord, Quat.basis,
      Quat.mul, Quat.conj] <;> ring

def matrix (A : Mat4) : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of A

lemma detEq (A : Mat4) : Mat4.det A = (matrix A).det := by
  rw [Matrix.det_succ_row_zero]
  simp +decide [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, matrix, Mat4.det, det3]
  ring

lemma detMul (A B : Mat4) :
    Mat4.det (Mat4.mul A B) = Mat4.det A * Mat4.det B := by
  have e : matrix (Mat4.mul A B) = matrix A * matrix B := by
    ext i j
    simp [matrix, Mat4.mul, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]
  rw [detEq, e, Matrix.det_mul, detEq, detEq]

lemma detL (x : UnitQuat) : Mat4.det (spinToMat x 1) = 1 := by
  change Mat4.det (spinToMat x UnitQuat.one) = 1
  calc
    _ = x.val.normSq ^ 2 := by
      norm_num [Mat4.det, det3, spinToMat, UnitQuat.one, Quat.one, Quat.mul,
        Quat.basis, Quat.coord, Quat.conj, Quat.normSq]
      ring
    _ = _ := by rw [x.norm_eq_one, one_pow]

lemma detR (x : UnitQuat) : Mat4.det (spinToMat 1 x) = 1 := by
  change Mat4.det (spinToMat UnitQuat.one x) = 1
  calc
    _ = x.val.normSq ^ 2 := by
      norm_num [Mat4.det, det3, spinToMat, UnitQuat.one, Quat.one, Quat.mul,
        Quat.basis, Quat.coord, Quat.conj, Quat.normSq]
      ring
    _ = _ := by rw [x.norm_eq_one, one_pow]

lemma so (x y : UnitQuat) : IsSO4 (spinToMat x y) := by
  constructor
  · rw [trans, ← hom, inv_mul_cancel, inv_mul_cancel, ident]
  · have e := hom x 1 1 y
    rw [mul_one, one_mul] at e
    rw [e, detMul, detL, detR, one_mul]

lemma idAct (w : Quat) : Mat4.applyQuat Mat4.id w = w := by
  apply extQ <;> simp +decide [Mat4.applyQuat, Mat4.id]

lemma ker (x y : UnitQuat) : spinToMat x y = Mat4.id ↔
    (x = UnitQuat.one ∧ y = UnitQuat.one) ∨
    (x = UnitQuat.negOne ∧ y = UnitQuat.negOne) := by
  constructor
  · intro h
    have comm (w : Quat) : x.val.mul w = w.mul y.val := by
      have e := action x y w
      rw [h, idAct] at e
      conv => rhs; lhs; rw [e]
      rw [assoc, invL, right]
    have e := comm Quat.one
    rw [left, right] at e
    have eq := extU e
    subst y
    have i := comm ⟨0,1,0,0⟩
    have j := comm ⟨0,0,1,0⟩
    have b := congrArg Quat.d j
    have c := congrArg Quat.d i
    have d := congrArg Quat.c i
    norm_num [Quat.mul] at b c d
    have hb : x.val.b = 0 := by linarith
    have hc : x.val.c = 0 := by linarith
    have hd : x.val.d = 0 := by linarith
    have a := x.norm_eq_one
    simp [Quat.normSq, hb, hc, hd] at a
    rcases mul_eq_zero.mp (show (x.val.a - 1) * (x.val.a + 1) = 0 by nlinarith) with ha|ha
    · have u : x = UnitQuat.one := extU (extQ (sub_eq_zero.mp ha) hb hc hd)
      exact Or.inl ⟨u,u⟩
    · have u : x = UnitQuat.negOne := extU (extQ (eq_neg_of_add_eq_zero_left ha) hb hc hd)
      exact Or.inr ⟨u,u⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ident
    · apply matExt
      intro w
      rw [action, idAct]
      apply extQ <;> simp [UnitQuat.negOne, Quat.mul, Quat.conj]

lemma clutch (m n : ℤ) (q : UnitQuat) :
    Mat4.applyQuat (clutchingMat m n q) Quat.one = (q.zpow (m-n)).val := by
  unfold clutchingMat
  rw [action, right, zp, zp, zp, zpow_sub]
  rfl

lemma negAct (w : Quat) : Mat4.applyQuat negIdMat w = Quat.smul (-1) w := by
  apply extQ <;> simp +decide [Mat4.applyQuat, negIdMat, Quat.smul]

lemma cancelNeg (A B : Mat4) :
    Mat4.mul (Mat4.mul negIdMat A) (Mat4.mul negIdMat B) = Mat4.mul A B := by
  apply matExt
  intro w
  simp only [comp, negAct]
  apply extQ <;> simp [Quat.smul, Mat4.applyQuat] <;> ring

lemma inversePair (q : UnitQuat) :
    Mat4.mul (Mat4.mul negIdMat (clutchingMat (-1) 1 q))
      (Mat4.mul negIdMat (clutchingMat 1 (-1) q)) = Mat4.id := by
  rw [cancelNeg]
  simp only [clutchingMat, zp, zpow_neg, zpow_one, ← hom, inv_mul_cancel,
    mul_inv_cancel, ident]

lemma stereo (x : Quat) (h : x.normSq ≠ 0) : x.mul (stereoInv x) = Quat.one := by
  apply extQ
  · simp only [stereoInv, Quat.smul, Quat.conj, Quat.mul, Quat.one]
    field_simp
    unfold Quat.normSq
    ring
  all_goals simp only [stereoInv, Quat.smul, Quat.conj, Quat.mul, Quat.one]; ring

lemma distribute (a b c d : Quat) (t : ℚ) :
    a.mul ((b.add (Quat.smul t c)).mul d) =
      ((a.mul b).mul d).add (Quat.smul t ((a.mul c).mul d)) := by
  rw [← assoc]
  have e : a.mul (b.add (Quat.smul t c)) =
      (a.mul b).add (Quat.smul t (a.mul c)) := by
    apply extQ <;> simp only [Quat.mul, Quat.add, Quat.smul] <;> ring
  rw [e]
  generalize a.mul b = u
  generalize a.mul c = v
  apply extQ <;> simp only [Quat.mul, Quat.add, Quat.smul] <;> ring

lemma expand (d a u : Quat) (t : ℚ)
    (e : a = d.add (Quat.smul t (u.mul d))) :
    d.sub a = (Quat.smul t (Quat.smul (-1) (u.mul a))).add
      (Quat.smul (t*t) ((u.mul u).mul d)) := by
  subst a
  rw [assoc]
  let w := u.mul d
  have f : u.mul (d.add (Quat.smul t w)) =
      (u.mul d).add (Quat.smul t (u.mul w)) := by
    apply extQ <;> simp only [Quat.mul, Quat.add, Quat.smul] <;> ring
  rw [f]
  unfold w
  apply extQ <;> simp only [Quat.add, Quat.sub, Quat.smul, Quat.mul] <;> ring

lemma diff (q : UnitQuat) (v : Quat) (t : ℚ)
    (h : (Quat.add q.val (Quat.smul t v)).normSq ≠ 0) :
    Quat.sub (stereoInv (Quat.add q.val (Quat.smul t v))) q.val.conj =
      Quat.add
        (Quat.smul t (Mat4.applyQuat (Mat4.mul negIdMat (clutchingMat (-1) 1 q)) v))
        (Quat.smul (t * t)
          (Quat.mul (Quat.mul (Quat.mul (Quat.mul q.val.conj v) q.val.conj) v)
            (stereoInv (Quat.add q.val (Quat.smul t v))))) := by
  have e := distribute q.val.conj q.val v (stereoInv (q.val.add (Quat.smul t v))) t
  rw [stereo _ h, right, invL, left] at e
  rw [comp, negAct]
  simp only [clutchingMat, zp, zpow_neg, zpow_one, action]
  rw [assoc (q.val.conj.mul v) q.val.conj v]
  exact expand _ _ (q.val.conj.mul v) t e

lemma tangent (M : SmoothHomotopyFourSphere) : M.tangentClutching = ts4Clutching := by
  have e := M.euler_eq_chi
  rw [M.homology_eq_S4] at e
  change M.tangentClutching.1 - M.tangentClutching.2 = 2 at e
  have p := M.pontryagin_eq_three_sigma
  rw [M.signature_eq_zero_of_b2_zero (by rw [M.homology_eq_S4]; rfl)] at p
  unfold pontryagin1 at p
  apply Prod.ext <;> simp only [ts4Clutching] <;> omega

end OMA.Aux_mo_351169

open OMA.S_mo_351169 OMA.Aux_mo_351169

theorem OMA.solution : type_of% @OMA.S_mo_351169.main := by
  refine ⟨⟨so, ident, hom, ker⟩, ⟨clutch, diff, inversePair⟩, ⟨?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp only [eulerClass, pontryagin1, pi3Add]
    constructor <;> omega
  · rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [Prod.mk.injEq, eulerClass, pontryagin1]
    omega
  · intro e p
    constructor
    · rintro ⟨⟨a,b⟩,rfl,rfl⟩
      exact ⟨a+b,rfl,a,by unfold eulerClass; omega⟩
    · rintro ⟨k,rfl,r,h⟩
      exact ⟨(r,k-r), by unfold eulerClass; omega, by unfold pontryagin1; omega⟩
  · rw [clutch]
    intro h
    have e := congrArg Quat.a h
    revert e
    decide +kernel
  · intro M
    rw [tangent]
    exact ⟨rfl,rfl,rfl⟩
  · intro M N
    rw [tangent, tangent]
  · decide

import OMAStatements.S_mo_464660
import Mathlib

open OMA.S_mo_464660

namespace OMA.P_mo_464660

private theorem regInfMono (k : Int) (p : PolyT) (hk : k ≤ 0) :
    IsRegInf (laurMono k p) := by
  intro j hj
  exact if_neg (by omega)

private theorem regZeroMono (k : Int) (p : PolyT) (hk : 0 ≤ k) :
    IsReg0 (laurMono k p) := by
  intro j hj
  exact if_neg (by omega)

private theorem torsion : InCechImage (vec3MulT omegaVec) := by
  let v : Vec3 := (laurZero, laurZero, laurMono 0 (polyConst (-1)))
  refine ⟨v, v, ⟨fun _ _ => rfl, fun _ _ => rfl, regZeroMono _ _ (by decide)⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, regInfMono _ _ (by decide)⟩, ?_⟩
  apply Prod.ext
  · funext k d
    rcases d with _ | (_ | d)
    all_goals
      simp [v, cechDiff, vec3Sub, vec3MulT, omegaVec, applyM, laurSub, laurAdd,
        laurShiftZ, laurMulT, laurMono, laurZero, polyAdd, polySub, polyMulT,
        polyZero, polyConst, polyT] <;> split_ifs <;> (try simp [polyConst, polyT, polyZero]) <;> omega
  · apply Prod.ext
    · funext k d
      rcases d with _ | (_ | d)
      all_goals
        simp [v, cechDiff, vec3Sub, vec3MulT, omegaVec, applyM, laurSub, laurAdd,
          laurShiftZ, laurScale, laurMulT, laurMono, laurZero, polyAdd, polySub,
          polyScale, polyMulT, polyZero, polyConst] <;> split_ifs <;> (try simp [polyConst, polyT, polyZero]) <;> omega
    · funext k d
      simp [v, cechDiff, vec3Sub, applyM, laurSub, polySub, vec3MulT, omegaVec,
        laurZero, laurMulT, polyZero, polyMulT]
      cases d <;> rfl

private theorem nonzero (n : Int) (hn : n ≠ 0) : ¬ InCechImage (vec3Scale n omegaVec) := by
  rintro ⟨p, q, hp, hq, heq⟩
  have h := congrArg (fun v : Vec3 => v.2.1 (-2) 0) heq
  change p.2.1 (-2) 0 - (q.2.1 (-2 - (-4)) 0 + 2 * 0) = n * 2 at h
  rw [hp.2.1 (-2) (by decide), hq.2.1 (-2 - (-4)) (by decide)] at h
  simp [polyZero] at h
  omega

private theorem sumLast (n : Nat) (f : Nat → Nat) : f n ≤ sumNat n f := by
  cases n with
  | zero => rfl
  | succ n => simp only [sumNat]; omega

private theorem zeroH (m : Nat) : h1HirzPluricanon 0 m = 0 := by
  unfold h1HirzPluricanon
  have hz (j : Nat) : h1P1 (Int.ofNat ((m - 1) * (2 + 0)) - Int.ofNat (j * 0)) = 0 := by
    unfold h1P1
    split <;> simp_all <;> omega
  generalize 2 * m - 2 = n
  induction n with
  | zero => exact hz 0
  | succ n ih => rw [sumNat, ih, hz (n + 1), Nat.add_zero]

private theorem jump (m : Nat) (hm : 2 ≤ m) :
    2 * m - 3 ≤ h1HirzPluricanon 4 m := by
  unfold h1HirzPluricanon
  refine le_trans ?_ (sumLast _ _)
  simp only [h1P1, Int.natCast_mul, Int.ofNat_eq_coe]
  have h1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  have h2 : ((2 * m - 2 : Nat) : Int) = 2 * (m : Int) - 2 := by omega
  rw [h1, h2]
  split <;> omega

private theorem dimDiff (d : Int) : (h0P1 d : Int) - (h1P1 d : Int) = d + 1 := by
  unfold h0P1 h1P1
  split_ifs <;> omega

private theorem sumDiff (a b : Int) (n : Nat) :
    2 * ((sumNat n (fun j => h0P1 (a - (j : Int) * b)) : Int) -
         (sumNat n (fun j => h1P1 (a - (j : Int) * b)) : Int)) =
      ((n : Int) + 1) * (2 * (a + 1) - n * b) := by
  induction n with
  | zero =>
    simp only [sumNat, Nat.cast_zero, zero_add, zero_mul, sub_zero, one_mul]
    rw [dimDiff]
  | succ n ih =>
    simp only [sumNat, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    have hd := dimDiff (a - ((n : Int) + 1) * b)
    linear_combination ih + 2 * hd

private theorem hrr (e m : Nat) (hm : 1 ≤ m) :
    Int.ofNat (h2HirzPluricanon e m) - Int.ofNat (h1HirzPluricanon e m) =
    Int.ofNat ((2 * m - 1) * (2 * m - 1)) := by
  have hh := sumDiff (((m - 1 : Nat) : Int) * (2 + e)) e (2 * m - 2)
  have h1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  have h2 : ((2 * m - 2 : Nat) : Int) = 2 * (m : Int) - 2 := by omega
  have h3 : ((2 * m - 1 : Nat) : Int) = 2 * (m : Int) - 1 := by omega
  simp only [h1, h2] at hh
  have hc :
      2 * ((h2HirzPluricanon e m : Int) - (h1HirzPluricanon e m : Int)) =
        2 * ((2 * (m : Int) - 1) * (2 * (m : Int) - 1)) := by
    simpa only [h2HirzPluricanon, h1HirzPluricanon, Int.ofNat_eq_coe, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, h1] using
      hh.trans (show (2 * (m : Int) - 2 + 1) *
        (2 * (((m : Int) - 1) * (2 + e) + 1) - (2 * (m : Int) - 2) * e) = _ by ring)
  simp only [Int.ofNat_eq_coe, Nat.cast_mul, h3]
  omega

end OMA.P_mo_464660

open OMA.P_mo_464660

theorem OMA.solution : type_of% @OMA.S_mo_464660.main := by
  refine ⟨⟨⟨regInfMono _ _ (by decide), fun _ _ => rfl, regInfMono _ _ (by decide),
    regInfMono _ _ (by decide)⟩, ⟨fun _ _ => rfl, regZeroMono _ _ (by decide),
    regZeroMono _ _ (by decide), regZeroMono _ _ (by decide)⟩, ?_, ?_⟩,
    ⟨torsion, nonzero⟩, ⟨fun m _ => zeroH m, ?_, by decide, hrr, ?_⟩⟩
  · intro k
    by_cases hk : k = 0 <;> simp [glueE, polyEvalZero, laurMono, hk, polyT, polyZero]
  · intro z zi t hz
    have hz2 : zi * zi * (z * z) = 1 := by
      calc
        _ = (z * zi)^2 := by ring
        _ = 1 := by rw [hz]; decide
    refine ⟨by simpa [mat2IntDet, glueEval] using hz2,
      by simp [mat2IntDet, birkhoffCEval], by simp [mat2IntDet, birkhoffAEval], ?_⟩
    simp [mat2IntMul, glueEval, birkhoffCEval, birkhoffAEval]
    constructor
    · ring
    · calc
        z * z * (zi * zi) = zi * zi * (z * z) := by ring
        _ = 1 := hz2
  · intro m hm
    have hj := jump m hm
    exact ⟨hj, by omega⟩
  · intro i m _ hm
    have hj := jump m hm
    have hz := zeroH m
    have h4 := hrr 4 m (by omega)
    have h0 := hrr 0 m (by omega)
    have heq : (h2HirzPluricanon 4 m : Int) - (h1HirzPluricanon 4 m : Int) =
        (h2HirzPluricanon 0 m : Int) - (h1HirzPluricanon 0 m : Int) := h4.trans h0.symm
    rw [hz] at heq
    have hle : h2HirzPluricanon 0 m ≤ h2HirzPluricanon 4 m := by omega
    unfold kunnethJumpDim
    rw [hz, zero_add]
    split_ifs
    · have hh := Nat.mul_le_mul_left (i - 2) hle
      omega
    · omega

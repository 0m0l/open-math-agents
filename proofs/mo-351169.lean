import OMAStatements.S_mo_351169
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

open OMA.S_mo_351169
open scoped Quaternion

namespace OMA.P_mo_351169

def Q (x : Quat) : ℍ[ℚ] := ⟨x.a, x.b, x.c, x.d⟩

theorem q_inj : Function.Injective Q := by
  intro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ heq
  cases heq
  rfl

theorem q_mul (x y : Quat) : Q (x.mul y) = Q x * Q y := by
  apply Quaternion.ext <;>
    (first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]) <;> rfl

theorem q_add (x y : Quat) : Q (x.add y) = Q x + Q y := rfl

theorem q_sub (x y : Quat) : Q (x.sub y) = Q x - Q y := by
  apply Quaternion.ext <;>
    (first | rw [Quaternion.re_sub] | rw [Quaternion.imI_sub] |
      rw [Quaternion.imJ_sub] | rw [Quaternion.imK_sub]) <;> rfl

theorem q_smul (r : Rat) (x : Quat) : Q (x.smul r) = r • Q x := by
  apply Quaternion.ext <;>
    (first | rw [Quaternion.re_smul] | rw [Quaternion.imI_smul] |
      rw [Quaternion.imJ_smul] | rw [Quaternion.imK_smul]) <;> rfl

theorem q_star (x : Quat) : star (Q x) = Q x.conj := by
  apply Quaternion.ext <;>
    (first | rw [Quaternion.re_star] | rw [Quaternion.imI_star] |
      rw [Quaternion.imJ_star] | rw [Quaternion.imK_star]) <;> rfl

theorem unit_inj : Function.Injective UnitQuat.val := by
  intro ⟨x,hx⟩ ⟨y,hy⟩ h
  cases h
  rfl

theorem q_norm (x : Quat) : Quaternion.normSq (Q x) = x.normSq := by
  rw [Quaternion.normSq_def']
  simp only [Q, Quat.normSq, pow_two]

theorem unit_ne (q : UnitQuat) : Q q.val ≠ 0 :=
  Quaternion.normSq_ne_zero.mp (by rw [q_norm, q.norm_eq_one]; norm_num)

theorem inv_eq (q : UnitQuat) : (Q q.val)⁻¹ = Q q.val.conj := by
  rw [Quaternion.inv_def, q_norm, q.norm_eq_one, inv_one, one_smul, q_star]

theorem q_pow (q : UnitQuat) (n : Nat) : Q (q.powNat n).val = Q q.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [UnitQuat.powNat, UnitQuat.mul, q_mul, ih, pow_succ]

theorem q_zpow (q : UnitQuat) (n : Int) : Q (q.zpow n).val = Q q.val ^ n := by
  cases n with
  | ofNat n => exact q_pow q n
  | negSucc n =>
    rw [zpow_negSucc, ← q_pow, inv_eq]
    rfl

theorem apply_spin (p q : UnitQuat) (x : Quat) :
    Q (Mat4.applyQuat (spinToMat p q) x) = Q p.val * Q x * Q q.val.conj := by
  rw [← q_mul, ← q_mul]
  apply Quaternion.ext <;>
    simp only [Q, Mat4.applyQuat, spinToMat, Quat.coord, Quat.basis, Quat.mul, Quat.conj] <;> ring

theorem apply_id (x : Quat) : Mat4.applyQuat Mat4.id x = x := by
  cases x
  simp [Mat4.applyQuat, Mat4.id]

theorem spin_id : spinToMat UnitQuat.one UnitQuat.one = Mat4.id := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinToMat, Mat4.id, UnitQuat.one, UnitQuat.negOne, Quat.one,
      Quat.coord, Quat.basis, Quat.mul, Quat.conj]

theorem spin_mul (q1 q2 p1 p2 : UnitQuat) :
    spinToMat (q1.mul p1) (q2.mul p2) =
      Mat4.mul (spinToMat q1 q2) (spinToMat p1 p2) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinToMat, Mat4.mul, UnitQuat.mul, Quat.coord, Quat.basis, Quat.mul, Quat.conj] <;> ring

set_option maxHeartbeats 4000000 in
theorem spin_so (p q : UnitQuat) : IsSO4 (spinToMat p q) := by
  have hp := p.norm_eq_one
  have hq := q.norm_eq_one
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Mat4.mul, Mat4.transpose, Mat4.id, spinToMat, Quat.coord, Quat.basis,
        Quat.mul, Quat.conj] <;> try ring1
    all_goals
      calc
        _ = p.val.normSq * q.val.normSq := by simp only [Quat.normSq]; ring
        _ = 1 := by rw [hp, hq, mul_one]
  · calc
      _ = (p.val.normSq * q.val.normSq) ^ 2 := by
        simp only [Mat4.det, det3, spinToMat, Quat.coord, Quat.basis, Quat.mul, Quat.conj,
          Quat.normSq]
        ring
      _ = 1 := by rw [hp, hq]; norm_num

theorem spin_kernel (p q : UnitQuat) : spinToMat p q = Mat4.id ↔
    (p = UnitQuat.one ∧ q = UnitQuat.one) ∨ (p = UnitQuat.negOne ∧ q = UnitQuat.negOne) := by
  constructor
  · intro h
    have comm (x : Quat) : Q p.val * Q x = Q x * Q q.val := by
      have hx := apply_spin p q x
      rw [h, apply_id, ← inv_eq] at hx
      calc
        Q p.val * Q x = (Q p.val * Q x * (Q q.val)⁻¹) * Q q.val := by
          rw [mul_assoc, inv_mul_cancel₀ (unit_ne q), mul_one]
        _ = Q x * Q q.val := congrArg (· * Q q.val) hx.symm
    have hOne : Q Quat.one = 1 := rfl
    have hpq : p = q := by
      apply unit_inj
      apply q_inj
      simpa only [hOne, mul_one, one_mul] using (comm Quat.one)
    subst p
    have hi := comm (Quat.basis 1)
    have hj := comm (Quat.basis 2)
    have hc := congrArg (fun x : ℍ[ℚ] => x.imK) hi
    have hd := congrArg (fun x : ℍ[ℚ] => x.imJ) hi
    have hb := congrArg (fun x : ℍ[ℚ] => x.imK) hj
    simp only [← q_mul] at hb hc hd
    norm_num [Q, Quat.basis, Quat.mul] at hb hc hd
    have hb' : q.val.b = 0 := by linarith
    have hc' : q.val.c = 0 := by linarith
    have hd' : q.val.d = 0 := by linarith
    have ha := q.norm_eq_one
    simp [Quat.normSq, hb', hc', hd'] at ha
    have hs : (q.val.a - 1) * (q.val.a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hs with hs | hs
    · left
      have he : q = UnitQuat.one := by
        apply unit_inj
        apply q_inj
        exact Quaternion.ext _ _ (sub_eq_zero.mp hs) hb' hc' hd'
      exact ⟨he, he⟩
    · right
      have hn : q.val.a = -1 := by linarith only [hs]
      have he : q = UnitQuat.negOne := by
        apply unit_inj
        apply q_inj
        exact Quaternion.ext _ _ hn hb' hc' hd'
      exact ⟨he, he⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact spin_id
    · funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [spinToMat, Mat4.id, UnitQuat.negOne, Quat.coord, Quat.basis, Quat.mul, Quat.conj]

theorem stereo_q (x : Quat) : Q (stereoInv x) = (Q x)⁻¹ := by
  rw [Quaternion.inv_def, q_norm]
  simp only [stereoInv, one_div, q_smul, q_star]

theorem neg_mul (A : Mat4) (i j : Fin 4) : Mat4.mul negIdMat A i j = - A i j := by
  fin_cases i <;> simp [Mat4.mul, negIdMat]

theorem neg_apply (A : Mat4) (v : Quat) :
    Q (Mat4.applyQuat (Mat4.mul negIdMat A) v) = - Q (Mat4.applyQuat A v) := by
  apply Quaternion.ext <;>
    (first | rw [Quaternion.re_neg] | rw [Quaternion.imI_neg] |
      rw [Quaternion.imJ_neg] | rw [Quaternion.imK_neg]) <;>
    simp only [Q, Mat4.applyQuat, neg_mul] <;> ring

theorem pow_one (q : UnitQuat) : q.zpow 1 = q := by
  apply unit_inj
  apply q_inj
  rw [q_zpow, zpow_one]

theorem pow_neg_one (q : UnitQuat) : q.zpow (-1) = q.inv := by
  apply unit_inj
  apply q_inj
  rw [q_zpow, zpow_neg_one, inv_eq]
  rfl

theorem inv_mul_unit (q : UnitQuat) : q.inv.mul q = UnitQuat.one := by
  apply unit_inj
  apply q_inj
  simp only [UnitQuat.mul, UnitQuat.inv, q_mul]
  change _ = (1 : ℍ[ℚ])
  rw [← inv_eq, inv_mul_cancel₀ (unit_ne q)]

theorem mul_inv_unit (q : UnitQuat) : q.mul q.inv = UnitQuat.one := by
  apply unit_inj
  apply q_inj
  simp only [UnitQuat.mul, UnitQuat.inv, q_mul]
  change _ = (1 : ℍ[ℚ])
  rw [← inv_eq, mul_inv_cancel₀ (unit_ne q)]

theorem resolvent {a b : ℍ[ℚ]} (ha : a ≠ 0) (hab : a + b ≠ 0) :
    (a + b)⁻¹ - a⁻¹ = -(a⁻¹ * b * a⁻¹) + a⁻¹ * b * a⁻¹ * b * (a + b)⁻¹ := by
  have h : (a + b)⁻¹ = a⁻¹ - a⁻¹ * b * (a + b)⁻¹ := by
    apply mul_left_cancel₀ ha
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hs := mul_inv_cancel₀ hab
    rw [add_mul] at hs
    rw [eq_sub_iff_add_eq]
    exact hs
  calc
    _ = (a⁻¹ - a⁻¹ * b * (a + b)⁻¹) - a⁻¹ := congrArg (· - a⁻¹) h
    _ = -(a⁻¹ * b * (a + b)⁻¹) := by noncomm_ring
    _ = -(a⁻¹ * b * (a⁻¹ - a⁻¹ * b * (a + b)⁻¹)) := congrArg (fun x => -(a⁻¹ * b * x)) h
    _ = _ := by noncomm_ring

theorem stereo_identity (q : UnitQuat) (v : Quat) (t : Rat)
    (h : (q.val.add (v.smul t)).normSq ≠ 0) :
    (stereoInv (q.val.add (v.smul t))).sub q.val.conj =
      ((Mat4.applyQuat (Mat4.mul negIdMat (clutchingMat (-1) 1 q)) v).smul t).add
        (((q.val.conj.mul v).mul q.val.conj |>.mul v |>.mul
          (stereoInv (q.val.add (v.smul t)))).smul (t * t)) := by
  apply q_inj
  have hx : Q (q.val.add (v.smul t)) = Q q.val + t • Q v := by rw [q_add, q_smul]
  have hn : Q q.val + t • Q v ≠ 0 := by
    rw [← hx, ← Quaternion.normSq_ne_zero, q_norm]
    exact h
  have ha := resolvent (unit_ne q) hn
  have hconj : Q q.inv.val = Q q.val.conj := rfl
  have hstar : Q q.val.conj = (Q q.val)⁻¹ := (inv_eq q).symm
  simp only [q_sub, q_add, q_smul, q_mul]
  rw [neg_apply, clutchingMat, pow_one, pow_neg_one, apply_spin, hconj, stereo_q, hx, hstar]
  simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_neg] using ha

theorem tangent (M : SmoothHomotopyFourSphere) : M.tangentClutching = ts4Clutching := by
  have hb := M.homology_eq_S4
  have hsig := M.signature_eq_zero_of_b2_zero (by rw [hb]; rfl)
  have he := M.euler_eq_chi
  rw [hb] at he
  change eulerClass M.tangentClutching = 2 at he
  have hp := M.pontryagin_eq_three_sigma
  rw [hsig, mul_zero] at hp
  apply Prod.ext <;> simp only [ts4Clutching]
  all_goals dsimp [eulerClass, pontryagin1] at he hp; omega

end OMA.P_mo_351169

open OMA.P_mo_351169

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_351169.main := by
  refine ⟨⟨spin_so, spin_id, spin_mul, spin_kernel⟩, ⟨?_, stereo_identity, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n q
    apply q_inj
    rw [clutchingMat, apply_spin, ← inv_eq, q_zpow, q_zpow, q_zpow, zpow_sub₀ (unit_ne q)]
    simp [show Q Quat.one = 1 from rfl, div_eq_mul_inv]
  · intro q
    calc
      _ = Mat4.mul (spinToMat (q.inv) q) (spinToMat q q.inv) := by
        simp only [clutchingMat, pow_one, pow_neg_one]
        funext i j
        change
          Mat4.mul negIdMat (spinToMat q.inv q) i 0 * Mat4.mul negIdMat (spinToMat q q.inv) 0 j +
          Mat4.mul negIdMat (spinToMat q.inv q) i 1 * Mat4.mul negIdMat (spinToMat q q.inv) 1 j +
          Mat4.mul negIdMat (spinToMat q.inv q) i 2 * Mat4.mul negIdMat (spinToMat q q.inv) 2 j +
          Mat4.mul negIdMat (spinToMat q.inv q) i 3 * Mat4.mul negIdMat (spinToMat q q.inv) 3 j = _
        simp only [neg_mul, neg_mul_neg]
        rfl
      _ = _ := by rw [← spin_mul, inv_mul_unit, mul_inv_unit, spin_id]
  · intro c d
    constructor <;> simp only [eulerClass, pontryagin1, pi3Add] <;> omega
  · intro c d
    constructor
    · intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      apply Prod.ext <;> dsimp [eulerClass, pontryagin1] at h₁ h₂ <;> omega
    · rintro rfl
      rfl
  · intro e p
    constructor
    · rintro ⟨⟨m,n⟩,hm,hn⟩
      exact ⟨m+n, hn.symm, m, by dsimp [eulerClass] at hm; omega⟩
    · rintro ⟨k,rfl,r,hr⟩
      exact ⟨(r,k-r), by dsimp [eulerClass]; omega, by dsimp [pontryagin1]; omega⟩
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro h
    have ha := congrArg Quat.a h
    exact (by decide +kernel : ((clutchingMat ts4Clutching.1 ts4Clutching.2 qStd).applyQuat
      Quat.one).a ≠ Quat.one.a) ha
  · intro M
    rw [tangent M]
    exact ⟨rfl, rfl, rfl⟩
  · intro M N
    rw [tangent M, tangent N]
  · decide

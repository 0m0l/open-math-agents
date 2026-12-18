import OMAStatements.S_mo_202177
import Mathlib

-- Problem: mo-202177
-- Upstream: https://mathoverflow.net/questions/202177
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_202177
open OMA.S_mo_202177

instance (C : CommRingData) : Zero C.R := ⟨C.zero⟩
instance (C : CommRingData) : One C.R := ⟨C.one⟩
instance (C : CommRingData) : Add C.R := ⟨C.add⟩
instance (C : CommRingData) : Neg C.R := ⟨C.neg⟩
instance (C : CommRingData) : Mul C.R := ⟨C.mul⟩

lemma mz (C : CommRingData) (x : C.R) : C.mul x C.zero = C.zero := by
  have e := C.left_distrib x C.zero C.zero
  rw [C.zero_add] at e
  exact calc
    _ = C.add C.zero (C.mul x C.zero) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul x C.zero)) (C.mul x C.zero)) (C.mul x C.zero) := by rw [C.add_left_neg]
    _ = C.zero := by rw [C.add_assoc, ← e, C.add_left_neg]

instance (C : CommRingData) : CommRing C.R where
  add := C.add
  mul := C.mul
  neg := C.neg
  zero := C.zero
  one := C.one
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero x := (C.add_comm _ _).trans (C.zero_add x)
  neg_add_cancel := C.add_left_neg
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  one_mul := C.one_mul
  mul_one x := (C.mul_comm _ _).trans (C.one_mul x)
  left_distrib := C.left_distrib
  right_distrib x y z := by change C.mul (C.add x y) z = C.add (C.mul x z) (C.mul y z); rw [C.mul_comm, C.left_distrib, C.mul_comm z x, C.mul_comm z y]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_zero := mz C
  zero_mul x := (C.mul_comm _ _).trans (mz C x)

variable (C : CommRingData)

lemma sumFirst {r : ℕ} (hr : 0 < r) (v : Fin r → C.R) (f : C.R)
    (hv : ∀ i : Fin r, i.val ≠ 0 → f ∣ v i) :
    f ∣ finSumR C v - v ⟨0, hr⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      change f ∣ (0 + v 0) - v 0
      simp
    | succ r =>
      have e := ih (by omega) (fun i => v i.castSucc) (fun i hi => hv _ hi)
      rw [finSumR]
      change f ∣ (finSumR C (fun i => v i.castSucc) + v (Fin.last _)) - _
      rw [add_sub_right_comm]
      exact dvd_add e (hv _ (by simp))

lemma cm (x y : C.R) : C.mul x y = x * y := rfl
lemma ca (x y : C.R) : C.add x y = x + y := rfl
lemma co : C.one = 1 := rfl

lemma assocDvd (h b u : C.R) (e : h * u = 1) (x : C.R) :
    h * b ∣ x ↔ b ∣ x := by
  constructor
  · exact fun d => dvd_trans (dvd_mul_left _ _) d
  · intro d
    apply dvd_trans _ d
    exact ⟨u, by rw [mul_right_comm, e, one_mul]⟩

lemma np (x : C.R) (n : ℕ) : rNPow C x n = x ^ n := by
  induction n with
  | zero => rw [rNPow, pow_zero]; rfl
  | succ n ih => rw [rNPow, ih, pow_succ]; rfl

lemma zp (u : C.Rˣ) (z : ℤ) :
    rZPow C u ↑(u⁻¹) z = ↑(u ^ z) := by
  cases z with
  | ofNat n => simp [rZPow, np]
  | negSucc n => simp [rZPow, np, zpow_negSucc]

end OMA.Aux_mo_202177

open OMA.S_mo_202177 OMA.Aux_mo_202177

theorem OMA.solution : type_of% @OMA.S_mo_202177.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C f reg
    constructor
    · intro φ lin van x
      apply reg
      rw [← lin, van, mz]
    intro r hr
    refine ⟨?_, fun u => ⟨fun _ => u, rfl⟩, ?_, ?_⟩
    · intro x y e
      funext i
      have hi := congrFun e i
      simp only [elemModDual] at hi
      split at hi
      · exact reg _ _ hi
      · exact hi
    · intro ψ
      constructor
      · rintro ⟨φ, rfl⟩
        exact ⟨φ ⟨0, hr⟩, rfl⟩
      · rintro ⟨q, eq⟩
        refine ⟨fun i => if i.val = 0 then q else ψ i, ?_⟩
        funext i
        by_cases hi : i.val = 0
        · have ei : i = ⟨0, hr⟩ := Fin.ext hi
          subst i
          exact eq.symm
        · simp [elemModDual, hi]
    · intro φ w
      apply congrArg (finSumR C)
      funext i
      simp only [elemModIncl, elemModDual, cm]
      split <;> ring
  · intro C F b h u a v reg hu av he
    simp only [cm, co] at hu av he ⊢
    subst F
    refine ⟨?_, ?_, assocDvd C h b u hu, ?_⟩
    · intro x y e
      apply reg
      change b * x = b * (u * a * y)
      calc
        _ = u * (h * b * x) := by linear_combination -b*x*hu
        _ = _ := by rw [e]; ring
    · intro x y e
      have ee := e 1
      rw [mul_one, mul_one] at ee
      rw [← ee]
      linear_combination -x*a*v*hu - x*av
    · intro x y d
      change h * b ∣ h * v * x - h * v * y
      rw [assocDvd C h b u hu, ← mul_sub]
      exact dvd_mul_of_dvd_right (show b ∣ x - y from d) _
  · intro C F b h u a v q r hr g top hu av he g0 gj M
    simp only [cm, ca, co] at hu av he g0 gj
    subst F
    constructor
    · intro i j
      by_cases hi : i.val = 0
      · have ei : i = ⟨0, hr⟩ := Fin.ext hi
        subst i
        by_cases hj : j.val = 0
        · have ej : j = ⟨0, hr⟩ := Fin.ext hj
          subst j
          simp [M, kernelTransMatrix, cm, ca, g0]
          linear_combination a*b*hu
        · simp [M, kernelTransMatrix, cm, co, hj, gj j hj]
      · simp [M, kernelTransMatrix, cm, co, hi, mul_ite]
    · intro x y e
      let z : Fin r := ⟨0, hr⟩
      have d := sumFirst C hr (fun i => M i z * x i) b (by
        intro i hi
        simp [M, kernelTransMatrix, z, hi, cm]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      change b ∣ matTransposeMulVec C M x z - (u * a + b * q) * x z at d
      rw [e] at d
      obtain ⟨k, hk⟩ := d
      have D : b ∣ x z - h * v * y z := by
        refine ⟨-(h * v * (q * x z + k)), ?_⟩
        linear_combination -h*v*hk - a*v*x z*hu - x z*av
      exact ⟨D, (assocDvd C h b u hu _).mpr D⟩
  · intro C t s e
    let u : C.Rˣ := ⟨t, s, e, (C.mul_comm _ _).trans e⟩
    have eq : ∀ z, rZPow C t s z = ↑(u ^ z) := zp C u
    constructor
    · intro d m
      rw [cm, eq, eq, eq, sub_eq_add_neg, zpow_add, Units.val_mul]
    · rw [cm, eq, eq, neg_zero, zpow_zero, zpow_one, Units.val_one, mul_one]

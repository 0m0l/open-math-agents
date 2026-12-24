import OMAStatements.S_mo_510186
import Mathlib

namespace OMA_Helpers

open DirichletCharacter ZMod

lemma neg_one_sq {q : ℕ} (χ : DirichletCharacter ℂ q) : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul]; simp

lemma neg_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q) : χ (-a) = χ (-1) * χ a := by
  rw [← map_mul]; simp

lemma inv_neg_one {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹ (-1) = χ (-1) := by
  have h : χ⁻¹ (-1) * χ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel]
    exact MulChar.one_apply (isUnit_one.neg)
  have h2 := neg_one_sq χ
  calc χ⁻¹ (-1) = χ⁻¹ (-1) * (χ (-1) * χ (-1)) := by rw [h2, mul_one]
    _ = χ (-1) := by rw [← mul_assoc, h, one_mul]

lemma prim_inv {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]; exact h

lemma gmul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ.IsPrimitive) :
    gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar = χ (-1) * (q : ℂ) := by
  have h1 : dft (χ : ZMod q → ℂ) =
      (χ (-1) * gaussSum χ stdAddChar) • (χ⁻¹ : DirichletCharacter ℂ q) := by
    funext k
    rw [IsPrimitive.fourierTransform_eq_inv_mul_gaussSum h, neg_eq, inv_neg_one]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h2 := congrFun (dft_dft (χ : ZMod q → ℂ)) (-1)
  rw [h1, _root_.map_smul] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [IsPrimitive.fourierTransform_eq_inv_mul_gaussSum (prim_inv h)] at h2
  simp only [neg_neg, map_one, inv_inv, one_mul, mul_one] at h2
  linear_combination χ (-1) * h2 - gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar * neg_one_sq χ

lemma gnorm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar ^ 2 / (q : ℂ)‖ = 1 := by
  have hq : (q : ℂ) ≠ 0 := NeZero.ne _
  have h1 : star (gaussSum χ stdAddChar) = χ (-1) * gaussSum χ⁻¹ stdAddChar := by
    rw [star_gaussSum_eq, AddChar.inv_mulShift, gaussSum_mulShift_of_isPrimitive _ (prim_inv h),
      inv_inv]
  have h2 : gaussSum χ stdAddChar * star (gaussSum χ stdAddChar) = q := by
    rw [h1]
    linear_combination χ (-1) * gmul h + (q : ℂ) * neg_one_sq χ
  have h3 := congrArg norm h2
  rw [norm_mul, norm_star, ← sq] at h3
  rw [norm_div, norm_pow, h3, div_self (norm_ne_zero_iff.mpr hq)]

lemma gsq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ.IsPrimitive) (h2 : χ ^ 2 = 1) :
    gaussSum χ stdAddChar ^ 2 / (q : ℂ) = χ (-1) := by
  have hq : (q : ℂ) ≠ 0 := NeZero.ne _
  have h3 : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (by rw [← sq, h2])
  have h4 := gmul h
  rw [h3] at h4
  rw [div_eq_iff hq, sq, h4]

lemma ginv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (h : χ.IsPrimitive) :
    (gaussSum χ⁻¹ stdAddChar ^ 2 / (q : ℂ)) * (gaussSum χ stdAddChar ^ 2 / (q : ℂ)) = 1 := by
  have hq : (q : ℂ) ≠ 0 := NeZero.ne _
  have h4 := gmul h
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hq hq)]
  calc _ = (gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar) ^ 2 := by ring
    _ = _ := by rw [h4]; linear_combination (q : ℂ) ^ 2 * neg_one_sq χ

lemma inv_mul_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℕ} (h : N.Coprime q) :
    χ⁻¹ (N : ZMod q) * χ (N : ZMod q) = 1 := by
  rw [← MulChar.mul_apply, inv_mul_cancel]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime N q).mpr h)

lemma chi3_neg : OMA.S_mo_510186.chi3 (-1) = -1 := by
  have : quadraticChar (ZMod 3) (-1) = -1 := by decide
  simp [OMA.S_mo_510186.chi3, MulChar.ringHomComp_apply, this]

lemma chi3_sq : OMA.S_mo_510186.chi3 ^ 2 = 1 :=
  ((quadraticChar_isQuadratic (ZMod 3)).comp _).sq_eq_one

lemma chi3_prim : OMA.S_mo_510186.chi3.IsPrimitive := by
  rw [isPrimitive_def]
  rcases (Nat.dvd_prime Nat.prime_three).mp (conductor_dvd_level OMA.S_mo_510186.chi3) with h | h
  · rw [← eq_one_iff_conductor_eq_one] at h
    have h1 := chi3_neg
    rw [h, MulChar.one_apply isUnit_one.neg] at h1
    norm_num at h1
  · exact h

end OMA_Helpers

open OMA_Helpers OMA.S_mo_510186 in
theorem OMA.solution : type_of% @OMA.S_mo_510186.main := by
  refine ⟨fun q _ χ h => ⟨gmul h, ?_, gnorm h⟩, fun q _ χ h h2 => gsq h h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq : (q : ℂ) ≠ 0 := NeZero.ne _
    have h4 := gmul h
    have h5 := neg_one_sq χ
    have h6 : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h4
      have : χ (-1) ≠ 0 := left_ne_zero_of_mul_eq_one h5
      exact mul_ne_zero this hq h4.symm
    rw [← mul_div_assoc, div_eq_div_iff hq h6]
    linear_combination gaussSum χ ZMod.stdAddChar * h4
  · intro N q _ χ e h hc he
    have hu := (ZMod.isUnit_iff_coprime N q).mpr hc
    rw [twistedEps, norm_mul, norm_mul, gnorm h, he, ← hu.unit_spec, χ.unit_norm_eq_one]
    norm_num
  · intro N q _ χ e h h2
    rw [twistedEps, gsq h h2, neg_eq χ (N : ZMod q)]; ring
  · intro N q _ χ e h hc
    have h1 := ginv h
    have h2 := inv_mul_unit χ hc
    unfold twistedEps
    generalize gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ) = A at *
    generalize gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) = B at *
    linear_combination (A * B * e) * h2 + e * h1
  · intro N e
    have h := gsq (DirichletCharacter.isPrimitive_one_level_one (R := ℂ)) (one_pow 2)
    have h1 (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton a)
    rw [twistedEps, h, h1, h1]; ring
  · intro N q _ _ ψ χ e h hc
    constructor
    · rw [twistedEpsNeb, twistedEps,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime q N).mpr hc.symm), mul_one]
    · have h1 := ginv h
      have h2 := inv_mul_unit χ hc
      have h3 := inv_mul_unit ψ hc.symm
      unfold twistedEpsNeb
      generalize gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ) = A at *
      generalize gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) = B at *
      linear_combination (ψ⁻¹ (q : ZMod N) * ψ (q : ZMod N) * A * B * e) * h2 +
        (A * B * e) * h3 + e * h1
  · intro N e
    have h := gsq chi3_prim chi3_sq
    refine ⟨chi3_prim, ?_, ?_⟩
    · rw [chi3_neg, div_eq_iff (NeZero.ne _)] at h
      rw [h]; norm_num
    · rw [twistedEps, h, chi3_neg]; ring

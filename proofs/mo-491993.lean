-- Credit: @zhibuzhibu
import OMAStatements.S_mo_491993

namespace OMA.Work
noncomputable section
open InnerProductSpace
open scoped InnerProductSpace

abbrev H := EuclideanSpace ℂ (Fin 2)
abbrev A := H →L[ℂ] H

def e (i : Fin 2) : H := EuclideanSpace.single i 1

theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := by
  simp [e]

theorem e_inner (i j : Fin 2) : inner ℂ (e i) (e j) = if i = j then 1 else 0 := by
  simp [e, EuclideanSpace.inner_single_left]

def R (x y : H) : A := rankOne ℂ x y

theorem R_apply (x y z : H) : R x y z = inner ℂ y z • x := by
  exact rankOne_apply x y z

theorem norm_R (x y : H) : ‖R x y‖ = ‖x‖ * ‖y‖ := by
  exact norm_rankOne x y

theorem star_R (x y : H) : star (R x y) = R y x := by
  exact adjoint_rankOne x y

theorem star_A_add (a b : A) : star (a + b) = star a + star b := by
  exact map_add ContinuousLinearMap.adjoint a b

theorem star_A_zero : star (0 : A) = 0 := by
  exact map_zero ContinuousLinearMap.adjoint

def J : A := R (e 0) (e 1) + R (e 1) (e 0)

theorem star_J : star J = J := by
  change star (R (e 0) (e 1) + R (e 1) (e 0)) = _
  rw [star_A_add, star_R, star_R]
  exact add_comm _ _

theorem J_apply (x : H) (i : Fin 2) : J x i = x (1 - i) := by
  fin_cases i <;> simp [J, R_apply, e, EuclideanSpace.inner_single_left]

theorem J_sq : J * J = 1 := by
  ext x i
  change J (J x) i = x i
  fin_cases i <;> simp only [J_apply] <;> rfl

theorem J_e (i : Fin 2) : J (e i) = e (1 - i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [J_apply, e]

def s (a : A) : A := J * star a * J

theorem J_cancel (a : A) : J * (J * a) = a := by
  rw [← mul_assoc, J_sq, one_mul]

theorem involution : OMA.S_mo_491993.IsBanachInvolution s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul ContinuousLinearMap.adjoint.continuous).mul continuous_const
  · intro a
    simp [s, star_mul, star_J, mul_assoc, J_cancel, J_sq]
  · intro a b
    simp only [s, star_A_add, mul_add, add_mul]
  · intro z a
    simp [s, star_smul]
  · intro a b
    simp [s, star_mul, mul_assoc, J_cancel]

theorem norm_J : ‖J‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := J)
  rw [star_J, J_sq, norm_one] at h
  nlinarith [norm_nonneg J]

theorem norm_J_apply (x : H) : ‖J x‖ = ‖x‖ := by
  have h₁ := J.le_opNorm x
  have h₂ := J.le_opNorm (J x)
  have hx : J (J x) = x := by
    change (J * J) x = x
    rw [J_sq]
    rfl
  rw [hx, norm_J, one_mul] at h₂
  rw [norm_J, one_mul] at h₁
  exact le_antisymm h₁ h₂

theorem norm_attains (a : A) : ∃ x : H, ‖x‖ = 1 ∧ ‖a x‖ = ‖a‖ := by
  have hn : (Metric.sphere (0 : H) 1).Nonempty := by
    refine ⟨e 0, ?_⟩
    simpa using norm_e 0
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : H) 1).exists_isMaxOn hn
    a.continuous.norm.continuousOn
  have hx' : ‖x‖ = 1 := by simpa using hx
  refine ⟨x, hx', le_antisymm ?_ ?_⟩
  · simpa [hx'] using a.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro y hy
    exact hmax (by simpa using hy)

theorem J_apply_J (x : H) : J (J x) = x := by
  change (J * J) x = x
  rw [J_sq]
  rfl

theorem mul_R (a : A) (x y : H) : a * R x y = R (a x) y := by
  ext z : 1
  change a (R x y z) = R (a x) y z
  simp only [R_apply, map_smul]

theorem R_mul (x y : H) (a : A) : R x y * a = R x (star a y) := by
  have h := congrArg star (mul_R (star a) y x)
  simpa only [star_mul, star_R, star_star] using h

theorem R_mul_R (x y z w : H) : R x y * R z w = inner ℂ y z • R x w := by
  exact rankOne_comp_rankOne x y z w

theorem s_R (x y : H) : s (R x y) = R (J y) (J x) := by
  rw [s, star_R, mul_R, R_mul, star_J]

theorem s_fixed (r : ℝ) :
    s ((r : ℂ) • R (e 0) (e 1)) = (r : ℂ) • R (e 0) (e 1) := by
  rw [involution.2.2.2.1]
  rw [show star (r : ℂ) = (r : ℂ) by simp]
  simp only [s_R, J_e]
  rfl

theorem sandwiches : OMA.S_mo_491993.HasSandwiches s := by
  intro a
  by_cases ha : a = 0
  · subst a
    refine ⟨1, 1, norm_one, norm_one, ?_, ?_⟩
    · simp [s, star_A_zero]
    · simp
  · rcases norm_attains a with ⟨x, hx, hxv⟩
    have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hrC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
    let y : H := (‖a‖ : ℂ)⁻¹ • a x
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, hxv, ne_of_gt hr]
    have hxy : a x = (‖a‖ : ℂ) • y := by
      simp [y, smul_smul, hrC]
    have hi : inner ℂ y (a x) = (‖a‖ : ℂ) := by
      rw [hxy, inner_smul_right, inner_self_eq_norm_sq_to_K, hy]
      simp
    let b : A := R (J y) (e 1)
    let c : A := R x (e 1)
    have hb : ‖b‖ = 1 := by
      simp [b, norm_R, norm_J_apply, norm_e, hy]
    have hc : ‖c‖ = 1 := by
      simp [c, norm_R, hx, norm_e]
    have hf : s b * a * c = (‖a‖ : ℂ) • R (e 0) (e 1) := by
      change s (R (J y) (e 1)) * a * R x (e 1) = _
      rw [mul_assoc, mul_R, s_R, J_e, J_apply_J, R_mul_R, hi]
      rfl
    have hs : s (s b * a * c) = s c * s a * b := by
      simp only [involution.2.2.2.2, involution.2.1 b, mul_assoc]
    have hfixed : s (s b * a * c) = s b * a * c := by
      rw [hf, s_fixed]
    refine ⟨b, c, hb, hc, hfixed.symm.trans hs, ?_⟩
    rw [hf]
    simp [norm_smul, norm_R, norm_e]

theorem bad : ‖s (R (e 0) (e 0)) * R (e 0) (e 0)‖ ≠
    ‖R (e 0) (e 0)‖ * ‖R (e 0) (e 0)‖ := by
  have hp : s (R (e 0) (e 0)) * R (e 0) (e 0) = 0 := by
    simp only [s_R, J_e, R_mul_R, e_inner]
    norm_num
    exact zero_smul ℂ (R (e 1) (e 0))
  rw [hp]
  simp [norm_R, norm_e]

end
end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491993.main) := by
  intro h
  exact OMA.Work.bad (h OMA.Work.A OMA.Work.s OMA.Work.involution
    OMA.Work.sandwiches (OMA.Work.R (OMA.Work.e 0) (OMA.Work.e 0)))

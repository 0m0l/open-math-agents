import OMAStatements.S_mo_111564
import Mathlib

namespace OMA_H_S
open OMA.S_mo_111564

lemma den (p : ℕ) (hp : p.Prime) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - (p : ℂ)⁻¹ * y‖ ≠ 0 := by
  intro h
  rw [norm_eq_zero, sub_eq_zero] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_inv, Complex.norm_natCast, hx, hy, mul_one] at h2
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p:ℝ) = 1 := by
    have := inv_eq_one.mp h2.symm
    exact this
  linarith

lemma zero (p : ℕ) (hp : p.Prime) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    factor p x y = 0 ↔ x = y := by
  unfold factor
  rw [div_eq_zero_iff]
  simp [den p hp x y hx hy, sub_eq_zero]

lemma inv (p : ℕ) (u x y : ℂ) (hu : ‖u‖ = 1) : factor p (u*x) (u*y) = factor p x y := by
  unfold factor
  have a : u*x - u*y = u*(x-y) := by ring
  have b : u*x - (p:ℂ)⁻¹ * (u*y) = u*(x - (p:ℂ)⁻¹ * y) := by ring
  rw [a, b, norm_mul, norm_mul, hu, one_mul, one_mul]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_111564.main := by
  intro p hp x y z hx hy hz
  have h0 : OMA.S_mo_111564.density p x y z = 0 ↔ x = y ∨ x = z ∨ y = z := by
    unfold OMA.S_mo_111564.density
    rw [mul_eq_zero, mul_eq_zero, OMA_H_S.zero p hp x y hx hy, OMA_H_S.zero p hp x z hx hz,
      OMA_H_S.zero p hp y z hy hz, or_assoc]
  refine ⟨?_, h0, ?_⟩
  · intro u hu
    unfold OMA.S_mo_111564.density
    rw [OMA_H_S.inv p u x y hu, OMA_H_S.inv p u x z hu, OMA_H_S.inv p u y z hu]
  · have nn : 0 ≤ OMA.S_mo_111564.density p x y z := by
      unfold OMA.S_mo_111564.density OMA.S_mo_111564.factor
      positivity
    rw [nn.lt_iff_ne, ne_comm, Ne, h0, not_or, not_or]

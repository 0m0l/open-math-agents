import OMAStatements.S_mo_184628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184628.main := by
  intro n a b ha hb t
  have ha2 : 0 < (a t) ^ 2 := sq_pos_of_ne_zero (ha t)
  have hb2 : 0 < (b t) ^ 2 := sq_pos_of_ne_zero (hb t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [OMA.S_mo_184628.warpedMetric, real_inner_comm]
    ring
  · intro u hu
    have h1 := hu (u.1, 0)
    have h2 := hu (0, u.2)
    simp only [OMA.S_mo_184628.warpedMetric, inner_zero_right, mul_zero, add_zero,
      zero_add] at h1 h2
    have hu1 : u.1 = 0 := by
      have hsq : (a t) ^ 2 * (u.1 * u.1) = 0 := by linarith
      have hprod : u.1 * u.1 = 0 := (mul_eq_zero.mp hsq).resolve_left (ne_of_gt ha2)
      exact mul_self_eq_zero.mp hprod
    have hu2 : u.2 = 0 := by
      have hinn : inner ℝ u.2 u.2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hb2)
      exact inner_self_eq_zero.mp hinn
    exact Prod.ext hu1 hu2
  · intro s hs
    simp only [OMA.S_mo_184628.warpedMetric, inner_zero_right, mul_zero, add_zero]
    have hs2 : 0 < s * s := mul_self_pos.mpr hs
    nlinarith
  · intro x hx
    simp only [OMA.S_mo_184628.warpedMetric, mul_zero, zero_add]
    have hx2 : 0 < inner ℝ x x := real_inner_self_pos.mpr hx
    exact mul_pos hb2 hx2
  · intro u v
    simp only [OMA.S_mo_184628.warpedMetric, one_pow, one_mul, neg_mul]

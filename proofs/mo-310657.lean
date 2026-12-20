import OMAStatements.S_mo_310657
import Mathlib.Tactic

open OMA.S_mo_310657

namespace OMA.P_mo_310657

theorem quad_eq (a b c d e f : Int) :
    quad71 (a, b, c, d, e, f) =
      a * a + b * b + c * c + d * d + e * e + 2 * (f * f) +
      3 * ((a + b + c + d + e + f) * (a + b + c + d + e + f)) := by
  simp [quad71, matVec6, M71, weight71]
  ring

end OMA.P_mo_310657

open OMA.P_mo_310657 in
theorem OMA.solution : type_of% @OMA.S_mo_310657.main := by
  refine ⟨⟨by decide, by rfl, by norm_num⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨by rfl, ?_⟩, ?_⟩
  · intro i j
    cases i <;> cases j <;> rfl
  · rintro ⟨a, b, c, d, e, f⟩
    have h := quad_eq a b c d e f
    refine ⟨h, ?_, ?_⟩
    · rw [h]
      have := mul_self_nonneg a
      have := mul_self_nonneg b
      have := mul_self_nonneg c
      have := mul_self_nonneg d
      have := mul_self_nonneg e
      have := mul_self_nonneg f
      have := mul_self_nonneg (a + b + c + d + e + f)
      linarith
    · constructor
      · intro h0
        rw [h] at h0
        have h1 := mul_self_nonneg a
        have h2 := mul_self_nonneg b
        have h3 := mul_self_nonneg c
        have h4 := mul_self_nonneg d
        have h5 := mul_self_nonneg e
        have h6 := mul_self_nonneg f
        have h7 := mul_self_nonneg (a + b + c + d + e + f)
        have ha : a * a = 0 := by linarith
        have hb : b * b = 0 := by linarith
        have hc : c * c = 0 := by linarith
        have hd : d * d = 0 := by linarith
        have he : e * e = 0 := by linarith
        have hf : f * f = 0 := by linarith
        rw [mul_self_eq_zero] at ha hb hc hd he hf
        subst ha hb hc hd he hf
        rfl
      · intro h0
        rw [h0]
        rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · intro i j
    cases i <;> cases j <;> rfl
  · rintro ⟨a, b, c, d, e, f⟩
    constructor
    · rintro ⟨⟨x1, x2, x3, x4, x5, x6⟩, hx⟩
      refine ⟨x1 + x2 + x3 + x4 + x5 + x6, ?_⟩
      rw [← hx]
      simp [phi71, matVec6, M71, weight71]
      ring
    · rintro ⟨k, hk⟩
      simp only [phi71] at hk
      refine ⟨(a - 3 * k, b - 3 * k, c - 3 * k, d - 3 * k, e - 3 * k,
        16 * k - (a + b + c + d + e)), ?_⟩
      simp [matVec6, M71, weight71]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro i v
    cases i <;> rfl

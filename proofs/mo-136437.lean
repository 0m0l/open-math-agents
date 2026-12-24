import OMAStatements.S_mo_136437
import Mathlib

namespace OMA_H_S

open OMA.S_mo_136437 Filter

lemma d0 (a b c : ℝ) (x : Fin 2 → ℝ) : pDeriv2 0 (quadPot a b c) x = a * x 0 + b * x 1 := by
  unfold pDeriv2 quadPot
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
  apply HasDerivAt.deriv
  have h := (((((hasDerivAt_id (x 0)).pow 2).const_mul a).add (((hasDerivAt_id (x 0)).const_mul (2*b)).mul_const (x 1))).add_const (c * x 1 ^2)).const_mul (1/2 : ℝ)
  refine h.congr_deriv ?_
  simp; ring

lemma d1 (a b c : ℝ) (x : Fin 2 → ℝ) : pDeriv2 1 (quadPot a b c) x = b * x 0 + c * x 1 := by
  unfold pDeriv2 quadPot
  simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
  apply HasDerivAt.deriv
  have h := (((hasDerivAt_const (x 1) (a * x 0 ^2)).add ((hasDerivAt_id (x 1)).const_mul (2*b*x 0))).add (((hasDerivAt_id (x 1)).pow 2).const_mul c)).const_mul (1/2 : ℝ)
  refine h.congr_deriv ?_
  simp; ring

lemma l0 (a b : ℝ) (x : Fin 2 → ℝ) : pDeriv2 0 (fun y => a * y 0 + b * y 1) x = a := by
  unfold pDeriv2
  simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
  apply HasDerivAt.deriv
  simpa using ((hasDerivAt_id (x 0)).const_mul a).add_const (b * x 1)

lemma l1 (a b : ℝ) (x : Fin 2 → ℝ) : pDeriv2 1 (fun y => a * y 0 + b * y 1) x = b := by
  unfold pDeriv2
  simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
  apply HasDerivAt.deriv
  simpa using ((hasDerivAt_id (x 1)).const_mul b).const_add (a * x 0)

lemma h00 (a b c : ℝ) (x : Fin 2 → ℝ) : pDeriv2 0 (pDeriv2 0 (quadPot a b c)) x = a := by
  rw [funext (d0 a b c)]; exact l0 a b x
lemma h01 (a b c : ℝ) (x : Fin 2 → ℝ) : pDeriv2 0 (pDeriv2 1 (quadPot a b c)) x = b := by
  rw [funext (d1 a b c)]; exact l0 b c x
lemma h11 (a b c : ℝ) (x : Fin 2 → ℝ) : pDeriv2 1 (pDeriv2 1 (quadPot a b c)) x = c := by
  rw [funext (d1 a b c)]; exact l1 b c x

lemma dual_eq (a b c : ℝ) : quadDual a b c = quadPot (c/(a*c-b^2)) (-b/(a*c-b^2)) (a/(a*c-b^2)) := by
  funext p; unfold quadDual quadPot; simp only [div_eq_mul_inv, one_mul, mul_inv]; ring

lemma pos (a b c u v : ℝ) (ha : 0 < a) (hD : 0 < a*c-b^2) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < a*u^2+2*b*u*v+c*v^2 := by
  have key : a*(a*u^2+2*b*u*v+c*v^2) = (a*u+b*v)^2 + (a*c-b^2)*v^2 := by ring
  apply pos_of_mul_pos_right (a := a) _ ha.le
  rw [key]
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := by simpa using h
    have : a*u ≠ 0 := mul_ne_zero ha.ne' hu
    have := pow_two_pos_of_ne_zero this
    simpa using this
  · have := mul_pos hD (pow_two_pos_of_ne_zero hv)
    have := sq_nonneg (a*u+b*v)
    linarith

end OMA_H_S

open OMA_H_S OMA.S_mo_136437 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_136437.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c x y ha hD
    refine ⟨h00 a b c x, h01 a b c x, h11 a b c x, ?_, ?_, ?_⟩
    · rw [h00, h01, h11]
    · have hc : 0 < c := by
        have : 0 < a * c := by nlinarith [sq_nonneg b]
        exact pos_of_mul_pos_right this ha.le
      linarith
    · intro hxy
      have h : x 0 - y 0 ≠ 0 ∨ x 1 - y 1 ≠ 0 := by
        by_contra hh
        push Not at hh
        apply hxy
        funext i
        fin_cases i
        · exact sub_eq_zero.1 hh.1
        · exact sub_eq_zero.1 hh.2
      have := pos a b c _ _ ha hD h
      simp only [quadPot, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      nlinarith [this]
  · intro a b c x p ha hD
    have hD' := hD.ne'
    set u := x 0 - (c * p 0 - b * p 1)/(a*c-b^2) with hu
    set v := x 1 - (a * p 1 - b * p 0)/(a*c-b^2) with hv
    have key : quadPot a b c x + quadDual a b c p - (x 0 * p 0 + x 1 * p 1) = (a*u^2+2*b*u*v+c*v^2)/2 := by
      rw [hu, hv]; unfold quadPot quadDual; simp only; field_simp; ring
    have hiff : (u = 0 ∧ v = 0) ↔ (p 0 = a * x 0 + b * x 1 ∧ p 1 = b * x 0 + c * x 1) := by
      rw [hu, hv, sub_eq_zero, sub_eq_zero, eq_div_iff hD', eq_div_iff hD']
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · apply mul_right_cancel₀ hD'
          linear_combination (-a) * h1 - b * h2
        · apply mul_right_cancel₀ hD'
          linear_combination (-b) * h1 - c * h2
      · rintro ⟨h1, h2⟩
        rw [h1, h2]; constructor <;> ring
    have nonneg : 0 ≤ a*u^2+2*b*u*v+c*v^2 := by
      by_cases h : u ≠ 0 ∨ v ≠ 0
      · exact (pos a b c u v ha hD h).le
      · push Not at h; rw [h.1, h.2]; simp
    refine ⟨by linarith, ?_, ?_⟩
    · rw [← hiff]
      constructor
      · intro he
        by_contra hh
        have h : u ≠ 0 ∨ v ≠ 0 := not_and_or.1 hh
        have := pos a b c u v ha hD h
        linarith
      · rintro ⟨h1, h2⟩
        rw [h1, h2] at key
        linarith
    · rw [dual_eq, h00, h01, h11]
      field_simp
  · intro ε x hε
    refine ⟨?_, ?_, ?_⟩
    · rw [h00, h01, h11]; field_simp; ring
    · simp only [h00]
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · simp only [h11]
      exact tendsto_inv_nhdsGT_zero

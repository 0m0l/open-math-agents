import OMAStatements.S_mo_56814
import Mathlib.Tactic

open OMA.S_mo_56814
open Complex

private theorem ph0 (s t : ℂ) : phi s t 0 = s^2-t^2 := rfl
private theorem ph1 (s t : ℂ) : phi s t 1 = I*(s^2+t^2) := rfl
private theorem ph2 (s t : ℂ) : phi s t 2 = 2*s*t := rfl

private theorem phsub (s t : ℂ) : phi s t 0 - I * phi s t 1 = 2*s^2 := by
  rw [ph0, ph1]
  linear_combination -(s^2+t^2)*Complex.I_sq

private theorem phadd (s t : ℂ) : phi s t 0 + I * phi s t 1 = -2*t^2 := by
  rw [ph0, ph1]
  linear_combination (s^2+t^2)*Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_56814.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    have hx : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  · intro s t hn
    constructor
    · intro h
      have h0 := congrFun h (0 : Fin 3)
      have h1 := congrFun h (1 : Fin 3)
      simp only [Pi.zero_apply] at h0 h1
      have hs : s^2 = 0 := by
        have hh := phsub s t
        rw [h0, h1] at hh
        linear_combination -hh / 2
      have ht : t^2 = 0 := by
        have hh := phadd s t
        rw [h0, h1] at hh
        linear_combination hh / 2
      exact hn.elim (fun h => h (sq_eq_zero_iff.mp hs)) (fun h => h (sq_eq_zero_iff.mp ht))
    · rw [ph0, ph1, ph2]
      linear_combination (s^2+t^2)^2*Complex.I_sq
  · intro v hn hv
    let a := v 0 - I*v 1
    have ha' : a = v 0 - I*v 1 := rfl
    have hz : v 2 ^ 2 = -(a*(v 0 + I*v 1)) := by
      dsimp [a]
      linear_combination hv - (v 1)^2*Complex.I_sq
    by_cases ha : a = 0
    · have hz0 : v 2 = 0 := sq_eq_zero_iff.mp (by simpa [ha] using hz)
      have hy : v 1 = -I*v 0 := by
        have h : v 0 - I*v 1 = 0 := ha
        linear_combination I*h + v 1*Complex.I_sq
      have hx0 : v 0 ≠ 0 := by
        intro h
        have hy0 : v 1 = 0 := by simpa [h] using hy
        apply hn
        funext i
        fin_cases i
        · exact h
        · exact hy0
        · exact hz0
      refine ⟨0, 1, Or.inr one_ne_zero, -v 0, neg_ne_zero.mpr hx0, ?_⟩
      funext i
      fin_cases i
      · change v 0 = -v 0 * phi 0 1 0
        rw [ph0]
        ring
      · change v 1 = -v 0 * phi 0 1 1
        rw [ph1, hy]
        ring
      · change v 2 = -v 0 * phi 0 1 2
        rw [ph2, hz0]
        ring
    · have hc : 2*a ≠ 0 := mul_ne_zero (by norm_num) ha
      refine ⟨a, v 2, Or.inl ha, (2*a)⁻¹, inv_ne_zero hc, ?_⟩
      have hp : phi a (v 2) = (2*a) • v := by
        funext i
        fin_cases i
        · change phi a (v 2) 0 = (2*a)*v 0
          rw [ph0]
          linear_combination -hz + a*ha'
        · change phi a (v 2) 1 = (2*a)*v 1
          rw [ph1]
          linear_combination I*hz + I*a*ha' - 2*a*v 1*Complex.I_sq
        · rfl
      rw [hp, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro s t s' t' hn hn'
    constructor
    · rintro ⟨c, hc, h⟩
      have h0 : phi s' t' 0 = c * phi s t 0 := congrFun h 0
      have h1 : phi s' t' 1 = c * phi s t 1 := congrFun h 1
      have h2 : phi s' t' 2 = c * phi s t 2 := congrFun h 2
      have hs : s'^2 = c*s^2 := by
        have hh := phsub s' t'
        rw [h0, h1] at hh
        linear_combination (c*phsub s t - hh)/2
      have ht : t'^2 = c*t^2 := by
        have hh := phadd s' t'
        rw [h0, h1] at hh
        linear_combination (hh - c*phadd s t)/2
      have hp : s'*t' = c*s*t := by
        rw [ph2, ph2] at h2
        linear_combination h2/2
      by_cases hs0 : s = 0
      · have hsp : s' = 0 := sq_eq_zero_iff.mp (by simpa [hs0] using hs)
        have ht0 : t ≠ 0 := hn.resolve_left (not_not_intro hs0)
        have htp : t' ≠ 0 := hn'.resolve_left (not_not_intro hsp)
        refine ⟨t'/t, div_ne_zero htp ht0, ?_, ?_⟩
        · rw [hs0, hsp, mul_zero]
        · exact (div_mul_cancel₀ t' ht0).symm
      · have hsp : s' ≠ 0 := by
          intro h
          rw [h, zero_pow (by decide)] at hs
          exact (mul_ne_zero hc (pow_ne_zero _ hs0)) hs.symm
        refine ⟨s'/s, div_ne_zero hsp hs0, (div_mul_cancel₀ s' hs0).symm, ?_⟩
        have hh : s'*(t'*s) = s'*(s'*t) := by
          linear_combination s*hp - t*hs
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff hs0).mpr (mul_left_cancel₀ hsp hh)
    · rintro ⟨d, hd, rfl, rfl⟩
      refine ⟨d^2, pow_ne_zero _ hd, ?_⟩
      funext i
      fin_cases i
      · change phi (d*s) (d*t) 0 = d^2*phi s t 0
        rw [ph0, ph0]
        ring
      · change phi (d*s) (d*t) 1 = d^2*phi s t 1
        rw [ph1, ph1]
        ring
      · change phi (d*s) (d*t) 2 = d^2*phi s t 2
        rw [ph2, ph2]
        ring

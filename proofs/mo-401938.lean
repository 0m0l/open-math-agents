import OMAStatements.S_mo_401938
import Mathlib
open OMA.S_mo_401938 Set

theorem OMA.solution : type_of% @OMA.S_mo_401938.main := by
  refine ⟨by unfold height; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    unfold radSq
    rw [hz]
    nlinarith [sq_nonneg ‖height z‖]
  · norm_num [slice, radSq, height]
  · norm_num [slice, radSq, height, Complex.norm_ofNat]
  · intro h
    obtain ⟨p,hp⟩ := h
    have hi := isPreconnected_univ.intermediate_value (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)) (Complex.continuous_re.comp p.continuous).continuousOn
    obtain ⟨t, _, ht⟩ := hi (show (2:ℝ) ∈ Icc ((Complex.re ∘ p) 0) ((Complex.re ∘ p) 1) by norm_num [Function.comp_def])
    change (p t).re = 2 at ht
    have ha := Complex.re_le_norm (p t)
    have hb := Complex.abs_re_le_norm (p t - 4)
    rw [Complex.sub_re, ht] at hb
    norm_num at hb
    have hc : 2 ≤ ‖p t‖ := ht ▸ ha
    have hd : 8 ≤ ‖height (p t)‖ := by
      simp only [height, norm_mul, Complex.norm_ofNat]
      nlinarith [mul_le_mul hc hb (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
    have he := (hp t).2
    unfold radSq at he
    nlinarith [sq_nonneg ‖p t‖]
  · let p : Path (0:ℂ) 4 := { toFun := fun t => ((t.val * 4 : ℝ) : ℂ), continuous_toFun := by fun_prop, source' := by simp, target' := by simp }
    refine ⟨p, fun t => ?_⟩
    let x := t.val * 4
    have hx : 0 ≤ x := by dsimp [x]; linarith [t.property.1]
    have hy : x ≤ 4 := by dsimp [x]; linarith [t.property.2]
    change ‖(x:ℂ)‖ ≤ 100 ∧ radSq (x:ℂ) < 40^2
    have hn : ‖(x:ℂ)‖ = x := by simp [Real.norm_eq_abs, abs_of_nonneg hx]
    have hm : ‖(x:ℂ)-4‖ = 4-x := by
      rw [show (x:ℂ)-4 = ((x-4:ℝ):ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : x-4 ≤ 0)]
      ring
    rw [hn, radSq, height, norm_mul, norm_mul, hn, hm, Complex.norm_ofNat]
    constructor
    · linarith
    · nlinarith [sq_nonneg (x-2), sq_nonneg (2*x*(4-x)), mul_nonneg hx (by linarith : 0 ≤ 4-x), sq_nonneg (x*(4-x)-4), mul_self_le_mul_self (by positivity : 0 ≤ 2*x*(4-x)) (show 2*x*(4-x) ≤ 8 by nlinarith [sq_nonneg (x-2)])]

import OMAStatements.S_mo_221930
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open Real Set OMA.S_mo_221930
open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_221930.main := by
  refine ⟨by simp [B], by simp [Bt], ?_, ?_, ?_⟩
  · intro t
    have d := (hasDerivAt_id' t).div_const 2
    constructor
    · rw [show Bt t = cos (t/2)*(1/2) by unfold Bt; ring]
      exact d.sin
    · rw [show -B t/4 = -sin (t/2)*(1/2)/2 by unfold B; ring]
      exact d.cos.div_const 2
  · intro r hr
    have hs := Real.hasDerivAt_sqrt hr.ne'
    have h := Real.sq_sqrt hr.le
    have pos := Real.sqrt_pos.mpr hr
    refine ⟨hs, ?_, ?_⟩
    · have eq : Arr r = (0*(2*√r) - 1*(2*(1/(2*√r))))/(2*√r)^2 := by
        unfold Arr
        rw [mul_pow, h]
        field_simp
        <;> ring
      rw [eq]
      exact (hasDerivAt_const r (1:ℝ)).fun_div (hs.const_mul 2) (by dsimp; positivity)
    · intro t
      unfold Arr Ar A Bt B
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        rw [h]
        <;> ring
      · field_simp
        simp only [show (√r)^4 = r^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul,h], h]
        <;> linear_combination 4*r^2 * sin_sq_add_cos_sq (t/2)
      · rw [zpow_neg, zpow_ofNat]
        field_simp
        <;> rw [h] <;> ring
  · intro ε he h1
    have h : (0:ℝ) ∉ [[ε,1]] := by
      rw [uIcc_of_le h1]
      exact fun m => he.not_ge m.1
    rw [integral_zpow (Or.inr ⟨by decide,h⟩)]
    norm_num
    <;> ring

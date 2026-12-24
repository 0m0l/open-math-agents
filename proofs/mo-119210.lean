import OMAStatements.S_mo_119210
import Mathlib

-- Credit: @pankajarm

open Filter Topology

lemma x96_integral_eq (x : ℝ) (hx : 2 ≤ x) :
    (∫ u in Real.log 2..Real.log x, Complex.exp (0 * (u : ℂ)) / (u : ℂ)) =
      ((Real.log (Real.log x / Real.log 2) : ℝ) : ℂ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hfun : (fun u : ℝ => Complex.exp (0 * (u : ℂ)) / (u : ℂ)) = fun u : ℝ => ((u⁻¹ : ℝ) : ℂ) := by
    funext u; simp
  rw [hfun, intervalIntegral.integral_ofReal, integral_inv]
  · rw [Set.uIcc_of_le hlx]
    intro h
    have := h.1
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_119210.main := by
  intro n hn s z _ hns
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : (z - (n : ℂ) * s) / (n : ℂ) = 0 := by rw [hns]; simp
  have key : ∀ x : ℝ, 2 ≤ x → OMA.S_mo_119210.signedSummand n s z x =
      OMA.S_mo_119210.summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx
    unfold OMA.S_mo_119210.signedSummand OMA.S_mo_119210.logarithmicIntegralDifference
    rw [hw, x96_integral_eq x hx]
  refine ⟨key, ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Tendsto (fun x : ℝ => Real.log (Real.log x / Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((Real.tendsto_log_atTop).atTop_div_const h2)
  have hev : ∀ᶠ x : ℝ in atTop, (OMA.S_mo_119210.signedSummand n s z x).re =
      (if z = 1 then 1 else -1) * Real.log (Real.log x / Real.log 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [key x hx]
    unfold OMA.S_mo_119210.summandSign
    split_ifs <;> simp
  by_cases hz : z = 1
  · simp only [hz, if_true] at hev ⊢
    refine (tendsto_congr' hev).mpr ?_
    simpa using hL
  · simp only [hz, if_false] at hev ⊢
    refine (tendsto_congr' hev).mpr ?_
    have := tendsto_neg_atTop_atBot.comp hL
    refine this.congr ?_
    intro x; simp

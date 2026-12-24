import OMAStatements.S_arxiv_2410_16075
import Mathlib

lemma OMA.P2410.hderiv (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    deriv (fun t => Real.sqrt (ε ^ 4 + t ^ 4) / 2) s = s ^ 3 / Real.sqrt (ε ^ 4 + s ^ 4) := by
  have hpos : 0 < ε ^ 4 + s ^ 4 := by positivity
  have h := (((hasDerivAt_pow 4 s).const_add (ε ^ 4)).sqrt hpos.ne').div_const 2
  rw [h.deriv]
  have hs : 0 < Real.sqrt (ε ^ 4 + s ^ 4) := Real.sqrt_pos.2 hpos
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16075.main := by
  intro ε hε r hr
  have hpos : 0 < ε ^ 4 + r ^ 4 := by positivity
  have hs : 0 < Real.sqrt (ε ^ 4 + r ^ 4) := Real.sqrt_pos.2 hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.P2410.hderiv ε hε r]
    field_simp
  · have hfun : (fun s => s ^ 3 * (Real.sqrt (ε ^ 4 + s ^ 4) / s ^ 2) *
        deriv (fun t => Real.sqrt (ε ^ 4 + t ^ 4) / 2) s) = fun s => s ^ 4 := by
      funext s
      rw [OMA.P2410.hderiv ε hε s]
      have hp : 0 < ε ^ 4 + s ^ 4 := by positivity
      have hq : 0 < Real.sqrt (ε ^ 4 + s ^ 4) := Real.sqrt_pos.2 hp
      rcases eq_or_ne s 0 with h0 | h0
      · subst h0; simp
      · field_simp
    rw [hfun]
    simp
    field_simp
  · have hsq : Real.sqrt (ε ^ 4 + r ^ 4) ^ 2 = ε ^ 4 + r ^ 4 := Real.sq_sqrt hpos.le
    have hge : r ^ 2 ≤ Real.sqrt (ε ^ 4 + r ^ 4) := by
      rw [show r ^ 2 = Real.sqrt ((r ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      nlinarith [pow_pos hε 4]
    have hr2 : 0 < r ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith)]
    rw [div_sub_div_same, div_le_div_iff₀ (by norm_num) (by positivity)]
    -- (S - r^2) * (4 r^2) ≤ ε^4 * 2, with (S - r^2)(S + r^2) = ε^4
    have key : (Real.sqrt (ε ^ 4 + r ^ 4) - r ^ 2) * (Real.sqrt (ε ^ 4 + r ^ 4) + r ^ 2) = ε ^ 4 := by
      nlinarith [hsq]
    nlinarith [key, hge, mul_nonneg (sub_nonneg.2 hge) hr2.le]

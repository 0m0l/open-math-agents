import OMAStatements.S_arxiv_2001_04240

open OMA.S_arxiv_2001_04240

namespace OMA.P_arxiv_2001_04240

lemma int_cosh_sq (a : ℝ) :
    ∫ s in (0:ℝ)..a, Real.cosh s ^ 2 = (a + Real.sinh a * Real.cosh a) / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun s => (s + Real.sinh s * Real.cosh s) / 2) (Real.cosh t ^ 2) t := by
    intro t _
    have h := ((hasDerivAt_id' t).add ((Real.hasDerivAt_sinh t).mul
      (Real.hasDerivAt_cosh t))).div_const 2
    refine h.congr_deriv ?_
    linear_combination (-1/2 : ℝ) * Real.cosh_sq t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

end OMA.P_arxiv_2001_04240

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_04240.main := by
  intro τ r hτ hr
  obtain ⟨x, rfl⟩ : ∃ x, r = τ * x := ⟨r / τ, by field_simp⟩
  have hxe : τ * x / τ = x := by field_simp
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  rcases eq_or_lt_of_le hx1 with h1 | h1
  · subst h1
    unfold bridgeArea
    simp [Real.arcosh_zero, hτ.ne']
  · have hd : HasDerivAt (height τ) (τ * ((√((τ * x / τ) ^ 2 - 1))⁻¹ * (1 / τ))) (τ * x) := by
      have h1' : HasDerivAt (fun y : ℝ => y / τ) (1 / τ) (τ * x) := (hasDerivAt_id' _).div_const τ
      have hmem : τ * x / τ ∈ Set.Ioi (1:ℝ) := by rw [hxe]; exact h1
      have h2 := (Real.hasDerivAt_arcosh hmem).comp (τ * x) h1'
      exact h2.const_mul τ
    rw [hd.deriv]
    unfold bridgeArea height
    rw [hxe, OMA.P_arxiv_2001_04240.int_cosh_sq, Real.cosh_arcosh hx1, Real.sinh_arcosh hx1]
    have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hs2 : √(x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hsq : √(1 - τ ^ 2 / (τ * x) ^ 2) = √(x ^ 2 - 1) / x := by
      rw [← Real.sqrt_sq (le_of_lt (div_pos hs hx0))]
      congr 1
      rw [div_pow, hs2]
      field_simp
    rw [hsq]
    field_simp
    ring

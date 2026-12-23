import OMAStatements.S_mo_394192
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open Set Metric InnerProductSpace

private def q (z : ℂ) : ℝ := z.re * z.re + z.im * z.im
private def g (z : ℂ) : ℝ := (q z - 1) * (q z - 4)

private theorem sqRadius (z : ℂ) : q z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; rfl

private theorem aq : AnalyticOnNhd ℝ q univ := by
  intro z _
  exact ((Complex.reCLM.analyticAt z).mul (Complex.reCLM.analyticAt z)).add
    ((Complex.imCLM.analyticAt z).mul (Complex.imCLM.analyticAt z))

private theorem regular (z : ℂ) (hz : g z = 0) : fderiv ℝ g z ≠ 0 := by
  have dq := (Complex.reCLM.hasFDerivAt (x := z)).mul Complex.reCLM.hasFDerivAt |>.add
    (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have dg := (dq.sub_const 1).mul (dq.sub_const 4)
  intro zero
  have h := DFunLike.congr_fun dg.fderiv z
  change (fderiv ℝ g z) z =
    (q z - 1) * (z.re*z.re + z.re*z.re + (z.im*z.im + z.im*z.im)) +
    (q z - 4) * (z.re*z.re + z.re*z.re + (z.im*z.im + z.im*z.im)) at h
  rw [zero] at h
  have slope : z.re*z.re + z.re*z.re + (z.im*z.im + z.im*z.im) = 2*q z := by
    unfold q; ring
  rw [slope] at h
  rcases mul_eq_zero.mp hz with h1 | h4
  · rw [show q z = 1 by linarith] at h; norm_num at h
  · rw [show q z = 4 by linarith] at h; norm_num at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro claimed
  have ag : AnalyticOnNhd ℝ g univ := (aq.sub analyticOnNhd_const).mul (aq.sub analyticOnNhd_const)
  have closed : IsClosed (g ⁻¹' {0}) :=
    isClosed_singleton.preimage (continuousOn_univ.mp ag.continuousOn)
  have bounded : g ⁻¹' {0} ⊆ closedBall 0 2 := by
    intro z hz
    change (q z - 1) * (q z - 4) = 0 at hz
    rw [mem_closedBall, dist_zero_right]
    rw [sqRadius] at hz
    rcases mul_eq_zero.mp hz with e | e <;> nlinarith [norm_nonneg z]
  obtain ⟨u, hu, heq⟩ := claimed g ag regular ((isCompact_closedBall _ _).of_isClosed_subset closed bounded) q aq
  have average (r : ℝ) (hr : r = 1 ∨ r = 2) : u 0 = r ^ 2 := by
    calc
      u 0 = Real.circleAverage u 0 r := (hu.mono (subset_univ _)).circleAverage_eq.symm
      _ = r ^ 2 := by
        apply Real.circleAverage_const_on_circle
        intro z hz
        have hnorm : ‖z‖ = |r| := by simpa using hz
        have hq : q z = r^2 := by rw [sqRadius, hnorm, sq_abs]
        apply (heq (x := z) ?_).trans hq
        change (q z - 1) * (q z - 4) = 0
        rcases hr with rfl | rfl <;> rw [hq] <;> norm_num
  linarith [average 1 (Or.inl rfl), average 2 (Or.inr rfl)]

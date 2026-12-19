import OMAStatements.S_mo_394192
import Mathlib

namespace OMA.P394192

noncomputable def N (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

noncomputable def g (z : ℂ) : ℝ := (N z - 1) * (N z - 4)

theorem N_eq (z : ℂ) : N z = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, N]; ring

theorem N_an : AnalyticOnNhd ℝ N Set.univ := by
  intro z _
  have hre : AnalyticAt ℝ Complex.re z := Complex.reCLM.analyticAt z
  have him : AnalyticAt ℝ Complex.im z := Complex.imCLM.analyticAt z
  exact (hre.pow 2).add (him.pow 2)

theorem g_an : AnalyticOnNhd ℝ g Set.univ := by
  intro z _
  have h := N_an z (Set.mem_univ z)
  exact (h.sub analyticAt_const).mul (h.sub analyticAt_const)

theorem g_smul (t : ℝ) (z : ℂ) : g (t • z) = (t ^ 2 * N z - 1) * (t ^ 2 * N z - 4) := by
  simp only [g, N, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem g_reg (z : ℂ) (hz : g z = 0) : fderiv ℝ g z ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ g z := (g_an z (Set.mem_univ z)).differentiableAt
  have h1 : HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) z := by rw [← h0]; exact hd.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (id t) • z) ((1 : ℝ) • z) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const z
  have h2 := h1.comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
  have hp : HasDerivAt (fun t : ℝ => t ^ 2 * N z) (2 * N z) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (N z)
  have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 * N z - 1) * (t ^ 2 * N z - 4))
      ((2 * N z) * (N z - 4) + (N z - 1) * (2 * N z)) 1 :=
    ((hp.sub_const 1).mul (hp.sub_const 4)).congr_deriv (by ring)
  have h3' : HasDerivAt (g ∘ fun t : ℝ => (id t) • z)
      ((2 * N z) * (N z - 4) + (N z - 1) * (2 * N z)) 1 := by
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact g_smul t z
  have := h2.unique h3'
  simp only [ContinuousLinearMap.zero_apply] at this
  have hz' : (N z - 1) * (N z - 4) = 0 := hz
  rcases mul_eq_zero.mp hz' with h | h
  · have hN : N z = 1 := by linarith
    rw [hN] at this; norm_num at this
  · have hN : N z = 4 := by linarith
    rw [hN] at this; norm_num at this

theorem g_cpt : IsCompact (g ⁻¹' {0}) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_singleton.preimage (continuousOn_univ.mp g_an.continuousOn)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    have hz' : (N z - 1) * (N z - 4) = 0 := hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [N_eq] at hz'
    have hn := norm_nonneg z
    rcases mul_eq_zero.mp hz' with h | h <;> nlinarith

theorem avg (u : ℂ → ℝ) (hu : InnerProductSpace.HarmonicOnNhd u Set.univ)
    (heq : Set.EqOn u N (g ⁻¹' {0})) (R : ℝ) (hR : 0 < R) (hg : (R ^ 2 - 1) * (R ^ 2 - 4) = 0) :
    u 0 = R ^ 2 := by
  have h1 := (hu.mono (Set.subset_univ _)).circleAverage_eq (c := 0) (R := R)
  rw [← h1, Real.circleAverage_congr_sphere (f₂ := fun _ => R ^ 2), Real.circleAverage_const]
  intro z hz
  rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
  have hz0 : g z = 0 := by
    show (N z - 1) * (N z - 4) = 0
    rw [N_eq, hz]; exact hg
  rw [heq hz0, N_eq, hz]

end OMA.P394192

open OMA.P394192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro h
  obtain ⟨u, hu, heq⟩ := h g g_an g_reg g_cpt N N_an
  have h1 := avg u hu heq 1 one_pos (by norm_num)
  have h2 := avg u hu heq 2 two_pos (by norm_num)
  rw [h1] at h2
  norm_num at h2

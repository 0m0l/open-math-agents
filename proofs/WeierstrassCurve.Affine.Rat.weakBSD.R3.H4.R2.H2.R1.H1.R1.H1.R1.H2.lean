import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro Λ B ε hΛ hB
  have h1 : ∀ᶠ z : ℂ in 𝓝 1, (0 : ℝ) < z.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by simp)
  have h2 : ∀ᶠ z : ℂ in 𝓝 1, (0 : ℝ) < (2 - z).re :=
    continuousAt_const.eventually_lt (by fun_prop) (by norm_num)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [← hB _ hz2, hΛ, hB _ hz1]

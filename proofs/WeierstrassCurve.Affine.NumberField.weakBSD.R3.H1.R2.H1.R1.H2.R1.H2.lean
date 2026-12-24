import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1

/-! Meromorphic-order invariance, the second step of reduction #175837.
   Apply the identity principle to the difference, using punctured germs so
   that changing the value of a meromorphic function at a pole is harmless. -/

open Filter Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro F G hF hG hEq z hz
  let U := {w : ℂ | 1 / 2 < w.re}
  have hdiff : MeromorphicOn (G - F) U :=
    hG.sub (fun w hw => (hF w hw).meromorphicAt)
  have hnear : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), 3 / 2 < w.re :=
    Filter.Tendsto.eventually_const_lt (v := (2 : ℂ).re) (by norm_num)
      Complex.continuous_re.continuousAt
  have htwo : meromorphicOrderAt (G - F) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with w hw
    exact sub_eq_zero.mpr (hEq w hw).symm
  have hzord : meromorphicOrderAt (G - F) z = ⊤ := by
    by_contra h
    exact hdiff.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected hz (show (2 : ℂ) ∈ U by
        change (1 / 2 : ℝ) < (2 : ℂ).re
        norm_num) h htwo
  apply meromorphicOrderAt_congr
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hzord] with w hw
  exact sub_eq_zero.mp hw

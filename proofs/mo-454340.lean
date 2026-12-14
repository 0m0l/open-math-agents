import OMAStatements.S_mo_454340
import Mathlib.Tactic.LinearCombination

open UpperHalfPlane Filter Topology

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_454340.main := by
  rintro g ⟨M,hM⟩
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  let a : ℂ := G.val 0 0
  let b : ℂ := G.val 0 1
  let c : ℂ := G.val 1 0
  let d : ℂ := G.val 1 1
  let f (z : ℂ) := (a*z+b)/(c*z+d)
  have act (z : UpperHalfPlane) : (↑(g • z) : ℂ) = f z :=
    coe_specialLinearGroup_apply g z
  have bound (x : ℂ) (hx : x.im = 0) : x * (c*x+d) = a*x+b := by
    let z (t : ℝ) : ℂ := x + t * Complex.I
    have hz : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h : Continuous z := by unfold z; fun_prop
      simpa [ContinuousWithinAt,z] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (z t).im := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [z,hx] using (show 0 < t from ht)
    have hf : Tendsto (fun t => f (z t)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      apply hz.congr_dist
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (g := fun t => t * (Real.exp M - 1))
      · filter_upwards [pos] with t ht
        let w : UpperHalfPlane := ⟨z t, ht⟩
        change dist (w : ℂ) (f w) ≤ _
        rw [← act, dist_comm]
        apply (dist_coe_le (g • w) w).trans
        have hwt : w.im = t := by simp [w,z,hx]
        rw [← hwt]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Real.exp_le_exp.mpr (hM w)) _) w.im_pos.le
      · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using ht.mul_const (Real.exp M - 1)
    have h1 := hf.mul ((hz.const_mul c).add_const d)
    have h2 := (hz.const_mul a).add_const b
    apply tendsto_nhds_unique h1
    apply h2.congr'
    filter_upwards [pos] with t ht
    exact (div_mul_cancel₀ _ (denom_ne_zero G ⟨z t,ht⟩)).symm
  have h0 := bound 0 (by simp)
  have h1 := bound 1 (by simp)
  have hn := bound (-1) (by simp)
  intro w
  apply UpperHalfPlane.coe_injective
  rw [act]
  apply (div_eq_iff (show c * (w : ℂ) + d ≠ 0 from denom_ne_zero G w)).mpr
  linear_combination ((w : ℂ)^2 - 1)*h0 - (((w : ℂ)^2+w)/2)*h1 - (((w : ℂ)^2-w)/2)*hn

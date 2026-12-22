import OMAStatements.S_mo_510131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  intro f
  refine ⟨by simp [f], ?_, ?_, ?_⟩
  · exact (contDiff_fst.mul (contDiff_snd.add contDiff_const)).contDiffOn
  · intro t x ht0 ht1
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 t ht0.ne'), ?_⟩
    have hd : HasDerivAt (fun y : ℝ => f (t, y)) t x := by
      have := ((hasDerivAt_id x).add_const 1).const_mul t
      simpa [f] using this
    apply ContinuousLinearMap.ext_ring
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
    simp
  · rintro ⟨ε, hε, u, hu, hu0, hzero⟩
    have hc : ContinuousWithinAt u (Set.Ico 0 ε) 0 := hu 0 ⟨le_rfl, hε⟩
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 hc 1 one_pos
    set s := min ε δ / 2 with hs
    have hs0 : 0 < s := by positivity
    have hsε : s < ε := by linarith [min_le_left ε δ]
    have hsδ : s < δ := by linarith [min_le_right ε δ]
    have hmem : s ∈ Set.Ico 0 ε := ⟨hs0.le, hsε⟩
    have h1 := hzero s hmem
    simp only [f] at h1
    have hus : u s = -1 := by
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · linarith
    have h2 := hδu hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ)
    rw [hus, hu0, Real.dist_eq] at h2
    norm_num at h2

import OMAStatements.S_mo_299328
import Mathlib

-- Problem: mo-299328
-- Upstream: https://mathoverflow.net/questions/299328
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_299328 Set

theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  have step : ‖horizontalStep‖ = 1 := by
    rw [horizontalStep, WithLp.norm_toLp_fst, norm_one]
  have bound (g : ℝ → Plane) : ENNReal.ofReal ‖winding g‖ ≤ curveLength g := by
    rw [winding, ← dist_eq_norm, ← edist_dist]
    exact eVariationOn.edist_le g (by simp) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    obtain ⟨y, _, rfl⟩ := AddCircle.eq_coe_Ico c
    let g : ℝ → Plane := fun t => WithLp.toLp 2 (t, y)
    have diff (a b : ℝ) : g a - g b = WithLp.toLp 2 (a - b, (0 : ℝ)) := by
      change WithLp.toLp 2 (a - b, y - y) = _
      rw [sub_self]
    have iso : Isometry g := by
      apply Isometry.of_dist_eq
      intro a b
      rw [dist_eq_norm, diff, WithLp.norm_toLp_fst, dist_eq_norm]
    have hw : winding g = horizontalStep := by
      rw [winding, diff, sub_zero, horizontalStep]
    refine ⟨g, ⟨iso.continuous.continuousOn, ?_⟩, hw, le_antisymm ?_ ?_, ?_⟩
    · exact Prod.ext (AddCircle.coe_period (1 : ℝ)) rfl
    · have h := iso.lipschitz.lipschitzOnWith.comp_eVariationOn_le
        (mapsTo_id (Icc (0 : ℝ) 1))
      simpa [curveLength, eVariationOn_id_Icc] using h
    · simpa [hw, step] using bound g
    · ext p
      constructor
      · rintro ⟨t, _, rfl⟩
        rfl
      · intro hp
        obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ico p.1
        exact ⟨x, Ico_subset_Icc_self hx, Prod.ext he (Eq.symm hp)⟩
  · intro n γ w _ hw
    have h := norm_sum_le Finset.univ (fun i => (w i : ℝ) • winding (γ i))
    rw [hw, step] at h
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h'
    refine h'.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right (bound (γ i)) _
  · intro h
    have hz : ((0, 0) : FlatTorus) ∈ horizontalSlice 0 := rfl
    rw [h] at hz
    have he : ((1 / 2 : ℝ) : OMA.S_mo_299328.UnitCircle) = 0 := Eq.symm hz
    have hh : (1 / 2 : ℝ) ∈ Ico 0 1 := by norm_num
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico hh).mp he
    norm_num at this

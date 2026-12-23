import OMAStatements.S_mo_506763

/-!
The square root of the distance to the complement plus the sum of the
absolute values gives a single admissible denominator for all the data.
For any admissible denominator, the absolute quotient is bounded by the
denominator throughout the closure, which gives the boundary limit.
-/

open OMA.S_mo_506763
open Set Filter Topology
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_506763.main := by
  intro X _ Ω hΩ hcompl J η hcontinuous hzero
  constructor
  · refine ⟨fun x => Real.sqrt (Metric.infDist x Ωᶜ + ∑ j, |η j x|), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((Metric.continuous_infDist_pt Ωᶜ).continuousOn.add
        (continuousOn_finsetSum Finset.univ fun j _ => (hcontinuous j).abs)).sqrt
    · intro x hx
      apply Real.sqrt_pos.2
      have hdist : 0 < Metric.infDist x Ωᶜ :=
        (hΩ.isClosed_compl.notMem_iff_infDist_pos hcompl).1 (by simpa using hx)
      exact add_pos_of_pos_of_nonneg hdist (Finset.sum_nonneg fun j _ => abs_nonneg (η j x))
    · intro x hx
      have hxout : x ∈ Ωᶜ := by
        rw [frontier, hΩ.interior_eq] at hx
        exact hx.2
      simp only [Metric.infDist_zero_of_mem hxout, hzero _ _ hx, abs_zero, Finset.sum_const_zero,
        zero_add, Real.sqrt_zero]
    · intro j x _
      have hsum : 0 ≤ ∑ k, |η k x| := Finset.sum_nonneg fun k _ => abs_nonneg (η k x)
      have hbound : |η j x| ≤ ∑ k, |η k x| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (η k x)) (Finset.mem_univ j)
      rw [Real.sq_sqrt (add_nonneg Metric.infDist_nonneg hsum)]
      linarith [Metric.infDist_nonneg (x := x) (s := Ωᶜ)]
  · intro φ hφ j
    obtain ⟨hcont, hpos, hvanish, hbound⟩ := hφ
    let f : X → ℝ := fun x => η j x / φ x
    have hfc : ContinuousOn f (closure Ω) := by
      intro x hx
      by_cases hxin : x ∈ Ω
      · exact (hcontinuous j x hx).div (hcont x hx) (hpos x hxin).ne'
      · have hxfront : x ∈ frontier Ω := by
          rw [frontier, hΩ.interior_eq]
          exact ⟨hx, hxin⟩
        have hφlim : Tendsto φ (𝓝[closure Ω] x) (𝓝 0) := by
          simpa only [ContinuousWithinAt, hvanish x hxfront] using hcont x hx
        have hflim : Tendsto f (𝓝[closure Ω] x) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hφlim
          filter_upwards [self_mem_nhdsWithin (s := closure Ω) (a := x)] with y hy
          by_cases hyin : y ∈ Ω
          · have hp := hpos y hyin
            change ‖η j y / φ y‖ ≤ φ y
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
            simpa only [pow_two] using hbound j y hyin
          · have hyfront : y ∈ frontier Ω := by
              rw [frontier, hΩ.interior_eq]
              exact ⟨hy, hyin⟩
            simp [f, hvanish y hyfront]
        simpa [ContinuousWithinAt, f, hvanish x hxfront] using hflim
    refine ⟨f, hfc, fun _ _ => rfl, ?_⟩
    intro x hx
    refine ⟨by simp [f, hvanish x hx], ?_⟩
    exact (hfc x (frontier_subset_closure hx)).mono_left (nhdsWithin_mono x subset_closure)

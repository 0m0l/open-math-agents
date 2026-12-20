import OMAStatements.S_mo_435151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hu
    refine ⟨j, fun l => u l / |u j|, ?_, fun i hi => ?_⟩
    · rcases lt_or_gt_of_ne hj with h | h
      · right; rw [abs_of_neg h]; field_simp
      · left; rw [abs_of_pos h]; field_simp
    · have hpos : 0 < |u j| := abs_pos.mpr hj
      have : ∑ l, u l / |u j| * x i l = (∑ l, u l * x i l) / |u j| := by
        rw [Finset.sum_div]; congr 1; ext l; ring
      rw [this]
      exact div_nonneg (hS i hi) hpos.le
  · rintro ⟨j, v, hv, hS⟩
    have hvj : v j ≠ 0 := by rcases hv with h | h <;> rw [h] <;> norm_num
    have hpos : 0 < ∑ l, v l ^ 2 := by
      apply lt_of_lt_of_le (by positivity : 0 < v j ^ 2)
      exact Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
    set c := Real.sqrt (∑ l, v l ^ 2) with hc
    have hcpos : 0 < c := Real.sqrt_pos.mpr hpos
    refine ⟨fun l => v l / c, ?_, fun i hi => ?_⟩
    · have : ∑ l, (v l / c) ^ 2 = (∑ l, v l ^ 2) / c ^ 2 := by
        rw [Finset.sum_div]; congr 1; ext l; ring
      rw [this, hc, Real.sq_sqrt hpos.le, div_self hpos.ne']
    · have : ∑ l, v l / c * x i l = (∑ l, v l * x i l) / c := by
        rw [Finset.sum_div]; congr 1; ext l; ring
      rw [this]
      exact div_nonneg (hS i hi) hcpos.le

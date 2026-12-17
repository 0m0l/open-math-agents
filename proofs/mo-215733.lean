import OMAStatements.S_mo_215733
import Mathlib

/-!
The forward direction is immediate. Conversely, det A = 1 makes A invertible, so k = A⁻¹ x,
hence |k i| ≤ ∑ j |A⁻¹ i j| |x j| ≤ ∑ j |A⁻¹ i j|, and since k i is an integer it is bounded
by the floor of that sum: k lies in the enumerated box.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hA r I output x
  simp only [output, I, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, -, hk⟩, hx⟩
    exact ⟨hx, k, hk⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, fun i => ?_, hk⟩, hx⟩
    have hunit : IsUnit A.det := by rw [hA]; exact isUnit_one
    have hk' : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have e : (k i : ℝ) = ∑ j, A⁻¹ i j * x j := congrFun hk' i
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have hfl : |k i| ≤ r i := by
      show |k i| ≤ ⌊∑ j, |A⁻¹ i j|⌋
      rw [Int.le_floor, Int.cast_abs]
      exact hb
    exact abs_le.1 hfl

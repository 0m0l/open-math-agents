import OMAStatements.S_mo_309863
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_309863.main := by
  intro T L E D f k μ M R w hE hD hi ho
  have hw (j : ℕ) : 0 ≤ w j := by positivity
  have hs : ∑ j ∈ Finset.range (k + 1), w j * E = E := by
    simp only [w, ← Finset.sum_mul, ← Finset.sum_div]
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; field_simp
  have hn (j : ℕ) (z : ℂ) : ‖(w j : ℂ) * z‖ = w j * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
  have hex : (R : ℂ) = ∑ j ∈ Finset.range (k + 1), (w j : ℂ) * M j := by
    simp only [M, ← integral_const_mul]
    rw [← integral_complex_ofReal, ← integral_finsetSum _ fun j hj => (hi j hj).const_mul _]
    congr 1; ext t
    rw [Complex.ofReal_pow, show ((f t).re : ℂ) = (f t + starRingEnd ℂ (f t)) / 2 by rw [Complex.add_conj]; push_cast; ring, div_pow, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w]; push_cast; ring
  refine ⟨hex, fun ⟨a, ha⟩ => ?_, fun m hm hd => ?_⟩
  · have := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (hn j (M j)).trans_le (mul_le_mul_of_nonneg_left (ho j hj (by have := Finset.mem_range.1 hj; omega)) (hw j)))
    rw [← hex, hs] at this
    simpa using this
  have hm' : m ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  set A : ℝ := T * (m.factorial : ℝ) * L ^ m
  have h : (R : ℂ) - (w m : ℂ) * (A : ℂ) = ∑ j ∈ Finset.range (k + 1), (w j : ℂ) * (M j - if j = m then (A : ℂ) else 0) := by
    simp [mul_sub, Finset.sum_sub_distrib, hex, hm']
  have := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (hn j _).trans_le (show w j * ‖M j - if j = m then (A : ℂ) else 0‖ ≤ w j * E + if j = m then w m * D else 0 by
    by_cases he : j = m
    · subst he; simp only [if_true]; nlinarith [mul_le_mul_of_nonneg_left hd (hw j), mul_nonneg (hw j) hE]
    · simp only [he, if_false, sub_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (ho j hj (by have := Finset.mem_range.1 hj; omega)) (hw j)))
  rw [← h, Finset.sum_add_distrib, hs, Finset.sum_ite_eq' _ _ (fun _ => w m * D), if_pos hm'] at this
  simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub] using this

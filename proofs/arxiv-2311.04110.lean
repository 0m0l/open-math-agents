import OMAStatements.S_arxiv_2311_04110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04110.main := by
  intro ζ hζ θ
  have hz : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hs : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num : 1 < 7)
    simpa [Finset.sum_range_succ] using this
  calc θ ^ 3 + θ ^ 2 - 2 * θ - 1
      = (ζ⁻¹) ^ 3 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) := by
        simp only [θ]
        field_simp
        ring
    _ = 0 := by rw [hs, mul_zero]

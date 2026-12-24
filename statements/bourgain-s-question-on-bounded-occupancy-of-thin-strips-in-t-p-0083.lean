import Mathlib

/-!
# Bourgain’s question on bounded occupancy of thin strips in the unit square

Source: https://www.ams.org/notices/202106/rnoti-p942.pdf
Credit: @SkylerIreland

Does there exist an absolute integer `C ≥ 1` such that for every integer `n ≥ 1` one can choose a
set `S ⊂ [0, 1]²` of exactly `n` distinct points with the following property: for all real
`a, b, c` with `a² + b² = 1`, the set of points `(x, y) ∈ S` with `|a x + b y - c| ≤ 1/n` has
cardinality at most `C`? (Every affine line has at most `C` chosen points within Euclidean
distance `1/n`, boundary included.) Bourgain's 2013 question, reported by P. Varjú in the
Notices of the AMS, June 2021, p. 957. A negative answer must defeat every fixed `C`.
-/

namespace OMA.S_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083

theorem main : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ S : Finset (ℝ × ℝ), S.card = n ∧
      (∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a b c : ℝ, a ^ 2 + b ^ 2 = 1 →
        Set.ncard {p : ℝ × ℝ | p ∈ S ∧ |a * p.1 + b * p.2 - c| ≤ 1 / (n : ℝ)} ≤ C := by
  sorry

end OMA.S_bourgain_s_question_on_bounded_occupancy_of_thin_strips_in_t_p_0083

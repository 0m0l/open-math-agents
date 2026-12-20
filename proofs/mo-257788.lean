import OMAStatements.S_mo_257788
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_257788

theorem OMA.solution : type_of% @OMA.S_mo_257788.main := by
  refine ⟨gaussianReal 0 (1/4) (Ioi 2), ?_, ?_⟩
  · apply pos_iff_ne_zero.mpr
    intro h
    have hz := gaussianReal_absolutelyContinuous' 0 (v := 1/4) (by norm_num) h
    exact Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure ℝ)) _ isOpen_Ioi nonempty_Ioi hz
  · intro k hk Ω _ μ _ C _ _ B hB hLaw
    rw [← hLaw, Measure.map_apply hB measurableSet_Ioi]
    apply measure_mono
    intro ω hω
    change 2 < B (1/2) ω at hω
    change 1 < |empirical (C ω) (1/2) - B (1/2) ω|
    have e : ⌊(1/2 : ℝ) * ((2*k : ℕ) : ℝ)⌋₊ = k := by
      push_cast; rw [show (1/2 : ℝ) * (2 * k) = k by ring]; simp
    have h := Finset.card_le_card (Finset.inter_subset_right : (C ω).val ∩ Finset.Icc 1 k ⊆ _)
    unfold empirical
    rw [e]
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    generalize ((C ω).val ∩ Finset.Icc 1 k).card = a at h ⊢
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    push_cast
    have hy := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m + 1 by positivity)
    have h1 : (1 : ℝ) ≤ √(2 * m + 1) := Real.one_le_sqrt.2 (by linarith [m.cast_nonneg (α := ℝ)])
    have h2 : (a : ℝ) ≤ m + 1 := by exact_mod_cast h
    have : √(2 * m + 1) * (a / (2 * m + 1) - 1 / 2) ≤ 1 := by
      rw [div_sub_div _ _ (by positivity) two_ne_zero, mul_div_assoc', div_le_one (by positivity)]
      nlinarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

import OMAReductions.R_mo_168131_R1_H4_R1_H4_R1

open Finset Polynomial
open scoped BigOperators

private theorem keep (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 0 1))
    (h0 : 0 ≤ f 0) (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    0 ≤ f 1 := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h.le,h0⟩)
  exact hn t ht he

theorem OMA.solution : OMA.R_mo_168131_R1_H4_R1_H4_R1.H2 := by
  intro m v hc hb hs hd ht
  have one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  let s := fun i : ℕ => if i < m then |v 1 i| else 0
  have nn (i : ℕ) : 0 ≤ s i := by unfold s; split <;> simp
  refine ⟨s,fun i _ => nn i,?_,?_,?_⟩
  · unfold s
    split
    · exact (hb 1 one _ (by assumption)).2
    exact zero_le_one
  · intro i k h
    by_cases hk : k < m
    · have hi := h.trans_lt hk
      simp only [s,if_pos hk,if_pos hi]
      rcases h.eq_or_lt with rfl|hlt
      · exact le_rfl
      by_cases hz : |v 0 i| = |v 0 k|
      · exact ((ht 1 one i k hlt hk).mpr hz).ge
      apply sub_nonneg.mp
      exact keep (fun t => |v t i| - |v t k|)
        ((hc i hi).abs.sub (hc k hk).abs) (sub_nonneg.mpr (hd i k hlt hk))
        (fun t h => sub_ne_zero.mpr (mt (ht t h i k hlt hk).mp hz))
    rw [show s k = 0 by simp [s,hk]]
    exact nn i
  intro i hi
  have pos := keep (fun t => (-1 : ℝ)^i * v t i)
    (continuousOn_const.mul (hc i hi)) (hs i hi)
    (fun t h => mul_ne_zero (pow_ne_zero _ (by norm_num)) (hb t h i hi).1)
  have he : |v 1 i| = (-1 : ℝ)^i * v 1 i := by
    simpa only [abs_mul,abs_neg_one_pow,one_mul] using abs_of_nonneg pos
  simp only [s,if_pos hi,he,← mul_assoc,← mul_pow]
  simp

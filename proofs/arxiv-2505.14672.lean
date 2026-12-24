import OMAStatements.S_arxiv_2505_14672
import Mathlib

open OMA.S_arxiv_2505_14672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_14672.main := by
  unfold MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s d k g
    unfold expdimG expdimM
    constructor <;> ring
  · intro r d k g l h0 h1
    have h2 : l < k := lt_of_lt_of_le h1 (min_le_left _ _)
    have h3 : l < r + 1 := lt_of_lt_of_le h1 (min_le_right _ _)
    have key : expdimG r l d k g - expdimG r (l - 1) d k g = (r - l) + (k - l) := by
      unfold expdimG
      ring
    exact ⟨key, by linarith⟩
  · intro r s d k g l h0 h1
    have h2 : l ≤ k := le_trans h1 (min_le_left _ _)
    have h3 : l ≤ s + 1 := le_trans h1 (min_le_right _ _)
    have key : expdimG r s d k g - stratumDim r s d k g l = (s + 1 - l) * (k - l) := by
      unfold stratumDim expdimG
      ring
    have hnn : 0 ≤ (s + 1 - l) * (k - l) :=
      mul_nonneg (by linarith) (by linarith)
    refine ⟨key, by linarith, ?_, ?_⟩
    · intro h
      have hz : (s + 1 - l) * (k - l) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h | h <;> omega
    · intro h
      have hz : (s + 1 - l) * (k - l) = 0 := by
        have : s + 1 - l = 0 ∨ k - l = 0 := by omega
        exact mul_eq_zero.mpr this
      linarith
  · intro d k g
    unfold expdimM
    refine ⟨by ring, by ring, ?_⟩
    constructor <;> intro h <;> linarith
  · intro n d k g h
    refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨a, b⟩
    simp only [twistT1, twistT2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | trivial | ring
  · intro d k₁ k₂
    simp only [pairX2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro d k kbar
    simp only [pairX1']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

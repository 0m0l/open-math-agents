import OMAStatements.S_arxiv_2505_14672
import Mathlib

open OMA.S_arxiv_2505_14672

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_14672.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s d k g
    unfold expdimG expdimM
    constructor <;> ring
  · intro r d k g ℓ _ hlt
    have hk : ℓ < k := lt_of_lt_of_le hlt (min_le_left _ _)
    have hr : ℓ < r + 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    have hdiff : expdimG r ℓ d k g - expdimG r (ℓ - 1) d k g = (r - ℓ) + (k - ℓ) := by
      unfold expdimG; ring
    exact ⟨hdiff, by omega⟩
  · intro r s d k g ℓ _ hle
    have hk : ℓ ≤ k := hle.trans (min_le_left _ _)
    have hs : ℓ ≤ s + 1 := hle.trans (min_le_right _ _)
    have hdiff : expdimG r s d k g - stratumDim r s d k g ℓ = (s + 1 - ℓ) * (k - ℓ) := by
      unfold stratumDim expdimG; ring
    have hnonneg : 0 ≤ (s + 1 - ℓ) * (k - ℓ) := mul_nonneg (by omega) (by omega)
    refine ⟨hdiff, by linarith, ?_⟩
    constructor
    · intro heq
      have hmul : (s + 1 - ℓ) * (k - ℓ) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · omega
      · omega
    · intro heq
      subst heq
      rcases le_total k (s + 1) with hks | hsk
      · rw [min_eq_left hks] at hdiff ⊢; linarith
      · rw [min_eq_right hsk] at hdiff ⊢; linarith
  · intro d k g
    unfold expdimM
    refine ⟨by ring, by ring, by omega⟩
  · intro n d k g hn
    exact ⟨by omega, by omega⟩
  · intro ⟨d, k⟩
    simp [twistT1, twistT2]
    omega
  · intro d k₁ k₂
    dsimp only
    unfold pairX2
    refine ⟨by ring, by ring, by ring, by ring, ?_, ?_, ?_⟩
    · intro hd h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst hd h1 h2 <;> norm_num
    · intro hd h1 h2; dsimp only; omega
    · intro hd hsum; dsimp only; omega
  · intro d k kbar
    dsimp only
    unfold pairX1'
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
    · intro hd hk hkb; dsimp only; omega
    · intro hd hmult; dsimp only; omega

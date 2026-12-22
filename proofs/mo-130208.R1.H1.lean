import OMAReductions.R_mo_130208_R1
import Mathlib

-- Step mo-130208.R1.H1: The all-zero and all-one prefix words are at Hamming distance N and their images at distance at most n; the first two prefix words are at distance 1 and their images at distance at least 1, so the scale c is at most 1 + eps, and (1 - eps) N <= c n <= (1 + eps) n.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_130208_R1.H1 := by
  show ∀ (N n : ℕ), 0 < N → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 → ∀ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ), OMA.S_mo_130208.PreservesChain N n ε f c → (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ)
  intro N n hN ε hε0 hε1 f c hP
  obtain ⟨hc, hall⟩ := hP
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  -- the all-zero word and the all-one word differ in every coordinate
  have hdN : hammingDist (OMA.S_mo_130208.prefixWord N 0)
      (OMA.S_mo_130208.prefixWord N (Fin.last N)) = N := by
    unfold hammingDist OMA.S_mo_130208.prefixWord
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro k _
    have h1 : ¬ (k.val < (0 : Fin (N + 1)).val) := by simp
    have h2 : k.val < (Fin.last N).val := by
      rw [Fin.val_last]
      exact k.isLt
    simp only [h1, h2, if_false, if_true]
    exact h01
  -- the first two prefix words differ in exactly one coordinate
  obtain ⟨j1, hj1⟩ : ∃ j : Fin (N + 1), j.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hd1 : hammingDist (OMA.S_mo_130208.prefixWord N 0)
      (OMA.S_mo_130208.prefixWord N j1) = 1 := by
    unfold hammingDist OMA.S_mo_130208.prefixWord
    rw [Finset.card_eq_one]
    refine ⟨⟨0, hN⟩, ?_⟩
    ext k
    constructor
    · intro hk
      have hk2 := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_singleton, Fin.ext_iff]
      show k.val = 0
      by_contra hne
      apply hk2
      have h1 : ¬ (k.val < (0 : Fin (N + 1)).val) := by simp
      have h2 : ¬ (k.val < j1.val) := by
        rw [hj1]
        omega
      simp only [h1, h2, if_false]
    · intro hk
      have hk0 : k.val = 0 := by
        have := Finset.mem_singleton.mp hk
        rw [this]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : ¬ (k.val < (0 : Fin (N + 1)).val) := by simp
      have h2 : k.val < j1.val := by
        rw [hj1, hk0]
        exact Nat.zero_lt_one
      simp only [h1, h2, if_false, if_true]
      exact h01
  have hle : ∀ x y : Fin n → ZMod 2, (hammingDist x y : ℝ) ≤ (n : ℝ) := by
    intro x y
    have h := hammingDist_le_card_fintype (x := x) (y := y)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hpos : ∀ m : ℕ, (0 : ℝ) < c * (m : ℝ) → (1 : ℝ) ≤ (m : ℝ) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hm
    · exact_mod_cast h
  have hA := (hall 0 (Fin.last N)).1
  have hB1 := (hall 0 j1).1
  have hB2 := (hall 0 j1).2
  rw [hdN] at hA
  rw [hd1] at hB1 hB2
  simp only [Nat.cast_one, mul_one] at hB1 hB2
  have hDn := hle (f (OMA.S_mo_130208.prefixWord N 0))
    (f (OMA.S_mo_130208.prefixWord N (Fin.last N)))
  have hd1pos := hpos _ (by linarith : (0 : ℝ) < c *
    (hammingDist (f (OMA.S_mo_130208.prefixWord N 0)) (f (OMA.S_mo_130208.prefixWord N j1)) : ℝ))
  have hc1 : c ≤ 1 + ε := by
    have := mul_le_mul_of_nonneg_left hd1pos hc.le
    linarith
  have e1 := mul_le_mul_of_nonneg_left hDn hc.le
  have e2 := mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) n)
  linarith

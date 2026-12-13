import OMAStatements.S_arxiv_2403_01531
import Mathlib


open OMA.S_arxiv_2403_01531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · intro k hk
    rw [Set.disjoint_left]
    rintro ⟨x, y, z, w⟩ ⟨hw, h1⟩ ⟨_, h2⟩
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero] at h1 h2
    have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    have a1 : x ^ 2 + y ^ 2 + w ≤ 1 := by
      nlinarith [sq_nonneg (x ^ 2 + y ^ 2 + w), sq_nonneg z, sq_nonneg x, sq_nonneg y]
    have a2 : (x + 2 * k) ^ 2 + y ^ 2 + w ≤ 1 := by
      nlinarith [sq_nonneg ((x + 2 * k) ^ 2 + y ^ 2 + w), sq_nonneg (z - 4 * k * y),
        sq_nonneg (x + 2 * k), sq_nonneg y]
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hx2 : (x + 2 * k) ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have := sq_abs (k : ℝ)
      nlinarith
    nlinarith [sq_nonneg (x - 2 * k), sq_nonneg x, sq_abs x]
  · ext ⟨x, y, z, w⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩
      simp only [Int.cast_zero, Int.cast_one, mul_zero, add_zero, sub_zero, mul_one] at h1 h2
      have a1 : x ^ 2 + y ^ 2 + w ≤ 1 := by
        nlinarith [sq_nonneg (x ^ 2 + y ^ 2 + w), sq_nonneg z, sq_nonneg x, sq_nonneg y]
      have a2 : (x + 2) ^ 2 + y ^ 2 + w ≤ 1 := by
        nlinarith [sq_nonneg ((x + 2) ^ 2 + y ^ 2 + w), sq_nonneg (z - 4 * y),
          sq_nonneg (x + 2), sq_nonneg y]
      have hx : x = -1 := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
      subst hx
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      subst hy
      have hw0 : w = 0 := by nlinarith
      subst hw0
      have hz : z = 0 := by nlinarith [sq_nonneg z]
      exact ⟨rfl, rfl, hz, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, ?_⟩⟩ <;> norm_num

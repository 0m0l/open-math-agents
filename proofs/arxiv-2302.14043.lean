import OMAStatements.S_arxiv_2302_14043

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ g ω γ x xh hSPEG
    refine ⟨?_, ?_⟩
    · intro k xs
      obtain ⟨hx, _⟩ := hSPEG k
      have h1 : x (k + 1) - xs = (x (k + 1) - xh k) + (xh k - xs) := by abel
      have h2 : x k - xs = (x k - xh k) + (xh k - xs) := by abel
      have h3 : x (k + 1) - xh k = (x k - xh k) - ω • g k (xh k) := by
        rw [hx]
        abel
      have h4 : ‖xh k - x k‖ ^ 2 = ‖x k - xh k‖ ^ 2 := by
        rw [norm_sub_rev]
      rw [h1, h2, h4, norm_add_sq_real, norm_add_sq_real, h3, inner_sub_left, inner_smul_left]
      simp only [conj_trivial]
      ring
    · intro k
      obtain ⟨_, hxh1⟩ := hSPEG k
      obtain ⟨hx2, hxh2⟩ := hSPEG (k + 1)
      rw [hxh2, hx2, hxh1]
      module
  · intro L μ δ ω hL hμL hδ hω0 hω
    have hωL : ω * L ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_right hω hL.le
      have heq : 1 / (4 * L) * L = 1 / 4 := by field_simp
      linarith
    have hωL0 : 0 ≤ ω * L := mul_nonneg hω0 hL.le
    have hωL2 : (ω * L) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hωμ : ω * μ ≤ ω * L := mul_le_mul_of_nonneg_left hμL hω0
    have hωδ : 0 ≤ ω ^ 2 * δ := by positivity
    refine ⟨?_, ?_⟩ <;> nlinarith

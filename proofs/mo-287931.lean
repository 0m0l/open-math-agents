import OMAStatements.S_mo_287931

open OMA.S_mo_287931

namespace OMA.P_mo_287931

lemma key {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (b : ℝ) :
    ∑ j ∈ S, Real.cos (a j - b) =
      ‖resultant a S‖ * Real.cos (Complex.arg (resultant a S) - b) := by
  have h1 : ∑ j ∈ S, Real.cos (a j - b) =
      Real.cos b * (resultant a S).re + Real.sin b * (resultant a S).im := by
    rw [show (resultant a S).re = ∑ j ∈ S, Real.cos (a j) from rfl,
      show (resultant a S).im = ∑ j ∈ S, Real.sin (a j) from rfl,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.cos_sub]
    ring
  rw [h1, ← Complex.norm_mul_cos_arg (resultant a S),
    ← Complex.norm_mul_sin_arg (resultant a S), Real.cos_sub]
  ring

lemma mem_inl {n : ℕ} (a : Fin n → ℝ) (w s : ℝ) (j : Fin n) :
    j ∈ inliers a w s ↔ ∃ k : ℤ,
      s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
  simp only [inliers, Finset.mem_filter, Finset.mem_univ, true_and]

lemma slide {n : ℕ} (a : Fin n → ℝ) (w s : ℝ) (hne : (inliers a w s).Nonempty) :
    ∃ j0 : Fin n, (inliers a w s).card ≤ (inliers a w (a j0)).card := by
  have hk : ∀ j ∈ inliers a w s, ∃ k : ℤ,
      s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w :=
    fun j hj => (mem_inl a w s j).1 hj
  choose! k hk1 hk2 using hk
  obtain ⟨j0, hj0, hmin⟩ := (inliers a w s).exists_min_image
    (fun j => a j + (k j : ℝ) * (2 * Real.pi)) hne
  refine ⟨j0, Finset.card_le_card (fun j hj => ?_)⟩
  rw [mem_inl]
  refine ⟨k j - k j0, ?_, ?_⟩
  · have := hmin j hj
    push_cast
    nlinarith
  · have := hk2 j hj
    have := hk1 j0 hj0
    push_cast
    nlinarith

end OMA.P_mo_287931

theorem OMA.solution : type_of% @OMA.S_mo_287931.main := by
  intro n hn a w hw _
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image
    (fun i => (inliers a w (a i)).card) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  refine ⟨i, ?_⟩
  dsimp only
  refine ⟨⟨i, ?_⟩, ?_, ?_⟩
  · rw [OMA.P_mo_287931.mem_inl]
    exact ⟨0, by simp, by simp; linarith⟩
  · intro s
    by_cases hne : (inliers a w s).Nonempty
    · obtain ⟨j0, hj0⟩ := OMA.P_mo_287931.slide a w s hne
      exact hj0.trans (hi j0 (Finset.mem_univ _))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  · intro b
    rw [OMA.P_mo_287931.key, OMA.P_mo_287931.key, sub_self, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)

import OMAStatements.S_mo_287931
import Mathlib
namespace OMA.S_mo_287931

theorem mem_inl {n : ℕ} (a : Fin n → ℝ) (w s : ℝ) (j : Fin n) :
    j ∈ inliers a w s ↔ ∃ k : ℤ, s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w := by
  unfold inliers
  simp

theorem shift {n : ℕ} (a : Fin n → ℝ) (w t : ℝ) (k0 : ℤ) :
    inliers a w (t + (k0 : ℝ) * (2 * Real.pi)) ⊆ inliers a w t := by
  intro j hj
  rw [mem_inl] at hj ⊢
  obtain ⟨k, h1, h2⟩ := hj
  refine ⟨k - k0, ?_, ?_⟩ <;> push_cast <;> linarith

theorem card_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (w s : ℝ) :
    ∃ j0 : Fin n, (inliers a w s).card ≤ (inliers a w (a j0)).card := by
  classical
  rcases (inliers a w s).eq_empty_or_nonempty with h | hne
  · exact ⟨⟨0, hn⟩, by rw [h]; exact Nat.zero_le _⟩
  · let K : Fin n → ℤ := fun j => if h : (∃ k : ℤ, s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧
        a j + (k : ℝ) * (2 * Real.pi) ≤ s + w) then h.choose else 0
    have hK : ∀ j ∈ inliers a w s, s ≤ a j + (K j : ℝ) * (2 * Real.pi) ∧
        a j + (K j : ℝ) * (2 * Real.pi) ≤ s + w := by
      intro j hj
      rw [mem_inl] at hj
      simp only [K, dif_pos hj]
      exact hj.choose_spec
    obtain ⟨j0, hj0, hmin⟩ := (inliers a w s).exists_min_image (fun j => a j + (K j : ℝ) * (2 * Real.pi)) hne
    refine ⟨j0, Finset.card_le_card ?_⟩
    intro j hj
    apply shift a w (a j0) (K j0)
    rw [mem_inl]
    refine ⟨K j, hmin j hj, ?_⟩
    have := (hK j hj).2
    have := (hK j0 hj0).1
    linarith

end OMA.S_mo_287931

open OMA.S_mo_287931 in
theorem OMA.solution : type_of% @OMA.S_mo_287931.main := by
  intro n hn a w hw _
  classical
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Fin n)).exists_max_image
    (fun i => (inliers a w (a i)).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_, ?_, ?_⟩
  · refine ⟨i, ?_⟩
    rw [mem_inl]
    exact ⟨0, by simp, by simp; linarith⟩
  · intro s
    obtain ⟨j0, hj0⟩ := card_le hn a w s
    exact hj0.trans (hi j0 (Finset.mem_univ _))
  · intro b
    set S := inliers a w (a i)
    set R := resultant a S
    have hre : R.re = ∑ j ∈ S, Real.cos (a j) := rfl
    have him : R.im = ∑ j ∈ S, Real.sin (a j) := rfl
    have expand : ∀ c : ℝ, ∑ j ∈ S, Real.cos (a j - c) = R.re * Real.cos c + R.im * Real.sin c := by
      intro c
      rw [hre, him, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Real.cos_sub _ _
    rw [expand, expand]
    have hn2 : ‖R‖ ^ 2 = R.re ^ 2 + R.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hle : R.re * Real.cos b + R.im * Real.sin b ≤ ‖R‖ := by
      have h1 : (R.re * Real.cos b + R.im * Real.sin b) ^ 2 ≤ ‖R‖ ^ 2 := by
        rw [hn2]
        nlinarith [sq_nonneg (R.re * Real.sin b - R.im * Real.cos b), Real.sin_sq_add_cos_sq b]
      exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2
    by_cases hR : R = 0
    · have h0 : R.re = 0 ∧ R.im = 0 := by rw [hR]; simp
      rw [h0.1, h0.2]; simp
    · rw [Complex.cos_arg hR, Complex.sin_arg]
      have hpos : 0 < ‖R‖ := norm_pos_iff.2 hR
      have : R.re * (R.re / ‖R‖) + R.im * (R.im / ‖R‖) = ‖R‖ := by
        field_simp
        linarith [hn2]
      linarith

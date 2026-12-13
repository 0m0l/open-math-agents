import OMAStatements.S_arxiv_2609_15157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum v
  have key : v = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - ∑ q ∈ P, (q : ℝ) * γ q ^ 2) ^ 2 := by
    have h1 : ∀ p ∈ P, γ p ^ 2 * ((p : ℝ) - ∑ q ∈ P, (q : ℝ) * γ q ^ 2) ^ 2
        = ((p : ℝ) ^ 2 * γ p ^ 2 - (2 * ∑ q ∈ P, (q : ℝ) * γ q ^ 2) * ((p : ℝ) * γ p ^ 2))
          + (∑ q ∈ P, (q : ℝ) * γ q ^ 2) ^ 2 * γ p ^ 2 := by
      intro p _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    simp only [v]
    ring
  have hnn : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - ∑ q ∈ P, (q : ℝ) * γ q ^ 2) ^ 2 :=
    fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨key ▸ Finset.sum_nonneg hnn, ?_, ?_⟩
  · intro h
    rw [key, Finset.sum_eq_zero_iff_of_nonneg hnn] at h
    have hne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hsum
    obtain ⟨p0, hp0⟩ := hne
    have heq : ∀ x ∈ P, (x : ℝ) = ∑ q ∈ P, (q : ℝ) * γ q ^ 2 := by
      intro x hx
      have hx0 := h x hx
      have hg : γ x ^ 2 ≠ 0 := (hP x hx).2.2.ne'
      have := (mul_eq_zero.mp hx0).resolve_left hg
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    refine ⟨p0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp0, fun x hx => ?_⟩⟩
    have := (heq x hx).trans (heq p0 hp0).symm
    exact_mod_cast this
  · rintro ⟨p, rfl⟩
    simp only [Finset.sum_singleton] at hsum
    simp only [v, Finset.sum_singleton, hsum]
    ring

import OMAStatements.S_arxiv_1909_01972
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφint hcov
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow0 : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finset_sum _ (fun y _ => hint x y)]
    have h0 : ∀ t, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hne, sub_self]
    simp_rw [h0]
    simp
  have hcol0 : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finset_sum _ (fun x _ => hint x y)]
    have h0 : ∀ t, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hne, sub_self]
    simp_rw [h0]
    simp
  refine ⟨hrow0, hcol0, ?_⟩
  have hexp : ∀ ω, (∑ x, φ x ω) ^ 2 = ∑ x, ∑ y, φ x ω * φ y ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  have hInt : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    simp_rw [hexp]
    exact integrable_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))
  have hsq : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    simp_rw [hexp]
    rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [integral_finset_sum _ (fun y _ => hφint x y)]
    simp_rw [hcov]
    exact hrow0 x
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hInt).mp hsq
  filter_upwards [hae] with ω hω
  have : (∑ x, φ x ω) = 0 := by
    simpa using hω
  rw [this, zero_div]

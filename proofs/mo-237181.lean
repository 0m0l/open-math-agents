import OMAStatements.S_mo_237181

open OMA.S_mo_237181
open MeasureTheory Set

namespace OMA.P_mo_237181

lemma volume_weightedBox {n : ℕ} (w : Fin n → ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (weightedBox w r) = ENNReal.ofReal ((2 : ℝ) ^ n * r ^ (∑ i, w i)) := by
  have hbox : weightedBox w r = Icc (fun i => -(r ^ w i)) (fun i => r ^ w i) := by
    ext y
    change (∀ i, |y i| ≤ r ^ w i) ↔
      (∀ i, -(r ^ w i) ≤ y i) ∧ (∀ i, y i ≤ r ^ w i)
    simp only [abs_le, forall_and]
  rw [hbox, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  · intro i _
    exact sub_nonneg.mpr (neg_le_self (pow_nonneg hr _))

end OMA.P_mo_237181

theorem OMA.solution : type_of% @OMA.S_mo_237181.main := by
  intro n w B a A ε ha hA hε hLower hUpper
  have lower := measure_mono (μ := volume) hLower
  have upper := measure_mono (μ := volume) hUpper
  rw [OMA.P_mo_237181.volume_weightedBox w _ (mul_nonneg ha hε), mul_pow, ← mul_assoc] at lower
  rw [OMA.P_mo_237181.volume_weightedBox w _ (mul_nonneg hA hε), mul_pow, ← mul_assoc] at upper
  exact ⟨lower, upper⟩

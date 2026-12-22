import OMAStatements.S_mo_239889

open OMA.S_mo_239889
open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_239889

lemma key (d : ℝ → ℝ → ℝ) (c : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hd : ∀ a b, dist a b < ε → d a b = c) :
    ¬ (∀ a b, d a b = 0 ↔ a = b) ∧
      ((∀ a, d a a = 0) → ∀ a b, 0 < dist a b → dist a b < ε → d a b = 0) := by
  have h00 : dist (0 : ℝ) 0 < ε := by simpa using hε
  constructor
  · intro H
    have h0 : d 0 0 = 0 := (H 0 0).2 rfl
    have hlt : dist (0 : ℝ) (ε / 2) < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h1 : d 0 (ε / 2) = 0 := by
      rw [hd 0 (ε / 2) hlt, ← hd 0 0 h00]; exact h0
    have := (H 0 (ε / 2)).1 h1
    linarith
  · intro H a b _ hab
    have haa : dist a a < ε := by simpa using hε
    rw [hd a b hab, ← hd a a haa]; exact H a

end OMA.P_mo_239889

theorem OMA.solution : type_of% @OMA.S_mo_239889.main := by
  intro P _ hP ε hε T hT g h f D Q d hd
  have hball : ∀ a b : ℝ, dist a b < ε → a ∈ Metric.ball b ε := fun a b hab => by
    rw [Metric.mem_ball]; exact hab
  rcases hd with rfl | hd
  · apply OMA.P_mo_239889.key _ (g ε * h 0) ε hε
    intro a b hab
    have hint : (∫⁻ w, commute ε a b w ∂P a) = 0 := by
      rw [lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_, lintegral_zero]
      filter_upwards [hP a] with w hw
      show commute ε a b w = 0
      apply le_antisymm _ zero_le
      unfold commute
      apply sInf_le
      refine ⟨0, 0, le_rfl, ?_, hw, by simp⟩
      rw [hw]; exact hball a b hab
    show g ε * h (∫⁻ w, commute ε a b w ∂P a) = g ε * h 0
    rw [hint]
  · rw [Set.mem_singleton_iff] at hd
    subst hd
    apply OMA.P_mo_239889.key _ (f 1) ε hε
    intro a b hab
    have hone : P a (hit ε b T) = 1 := by
      apply le_antisymm prob_le_one
      have hnull : P a (hit ε b T)ᶜ = 0 := by
        apply measure_mono_null _ (ae_iff.1 (hP a))
        intro w hw
        simp only [Set.mem_ofPred_eq]
        intro h0
        apply hw
        show ∃ s < T, w s ∈ Metric.ball b ε
        exact ⟨0, hT, by rw [h0]; exact hball a b hab⟩
      calc (1 : ℝ≥0∞) = P a Set.univ := measure_univ.symm
        _ ≤ P a (hit ε b T) + P a (hit ε b T)ᶜ := measure_univ_le_add_compl _
        _ = P a (hit ε b T) := by rw [hnull, add_zero]
    show f (P a (hit ε b T)) = f 1
    rw [hone]

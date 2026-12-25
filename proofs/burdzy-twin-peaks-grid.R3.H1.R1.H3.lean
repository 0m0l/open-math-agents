import OMAReductions.R_burdzy_twin_peaks_grid_R3_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

open Finset OMA.S_burdzy_twin_peaks_grid

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R3_H1_R1.H3 := by
  classical
  intro n e g hg h ε hε
  let U := {f : Labeling n // HasTwoPeaks f}
  let S := univ.filter (fun f : U => PeaksApart ε f.val)
  have hc : Nat.card {f : Labeling n // HasTwoPeaks f ∧ PeaksApart ε f} = S.card := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun f : Labeling n => HasTwoPeaks f) (PeaksApart ε))]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have bound : (S.card : ℝ) * ε ≤ 2 * ∑ f, g f := by
    calc
      _ = ∑ _f ∈ S, ε := by simp
      _ ≤ ∑ f ∈ S, (g f + g (e f)) := by
        apply sum_le_sum
        intro f hf
        obtain ⟨p,hp,q,hq,_,hlt⟩ := (mem_filter.mp hf).2
        exact hlt.le.trans (h f p hp q hq)
      _ ≤ ∑ f, (g f + g (e f)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun f _ _ => add_nonneg (hg f) (hg _))
      _ = _ := by rw [sum_add_distrib,Equiv.sum_comp e g,two_mul]
  unfold probFar
  rw [hc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hε).mpr bound

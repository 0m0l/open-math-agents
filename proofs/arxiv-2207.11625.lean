import OMAStatements.S_arxiv_2207_11625
import Mathlib

open scoped ENNReal
open MeasureTheory Metric

namespace OMA.P_arxiv_2207_11625

open OMA.S_arxiv_2207_11625

theorem pointwise_bound {X : Type*} [PseudoEMetricSpace X] (s t : ℝ) (hs : 0 ≤ s) (hst : s < t)
    (δ : ℝ≥0∞) (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : Set X) :
    (if ediam U < δ then ediam U ^ t else ∞) ≤
      δ ^ (t - s) * (if ediam U < δ then ediam U ^ s else ∞) := by
  have hts : 0 ≤ t - s := by linarith
  split_ifs with h
  · have hne : ediam U ≠ ⊤ := ne_top_of_lt h
    rcases eq_or_ne (ediam U) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]
      exact bot_le
    · have heq : ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
        rw [← ENNReal.rpow_add _ _ h0 hne]
        congr 1
        ring
      rw [heq]
      gcongr
  · rw [ENNReal.mul_top (ENNReal.rpow_pos hδ0 (ne_top_of_lt hδ1)).ne']

theorem boundedBy_mono' {α : Type*} {f g : Set α → ℝ≥0∞} (hfg : ∀ U, f U ≤ g U) :
    OuterMeasure.boundedBy f ≤ OuterMeasure.boundedBy g :=
  OuterMeasure.le_boundedBy.2 fun U => (OuterMeasure.boundedBy_le U).trans (hfg U)

theorem solution_main : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  refine ⟨?_, ?_⟩
  · intro δ hδ0 hδ1
    have hc : δ ^ (t - s) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (ne_top_of_lt hδ1)
    unfold cutoffCost
    calc OuterMeasure.boundedBy (fun U : Set (EuclideanSpace ℝ (Fin n)) =>
            if ediam U < δ then ediam U ^ t else ∞) A
        ≤ OuterMeasure.boundedBy (δ ^ (t - s) • fun U : Set (EuclideanSpace ℝ (Fin n)) =>
            if ediam U < δ then ediam U ^ s else ∞) A :=
          boundedBy_mono' (fun U => pointwise_bound s t hs hst δ hδ0 hδ1 U) A
      _ = (δ ^ (t - s) • OuterMeasure.boundedBy fun U : Set (EuclideanSpace ℝ (Fin n)) =>
            if ediam U < δ then ediam U ^ s else ∞) A := by
          rw [OuterMeasure.smul_boundedBy hc]
      _ = _ := by rw [smul_apply, smul_eq_mul]
  · intro h
    rcases Measure.hausdorffMeasure_zero_or_top hst A with h1 | h1
    · exact h1
    · exact absurd h1 h

end OMA.P_arxiv_2207_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main :=
  OMA.P_arxiv_2207_11625.solution_main

import OMAReductions.R_Erdos120_erdos_120_R1
import Mathlib

/-!
Reduce affine avoidance to a positive-measure set with countably many exceptional
dilations and a small-measure deletion for each fixed dilation. The first step
asks for a countability conclusion in the direction of *Exceptional parameters
in the Erdős similarity problem* (https://arxiv.org/abs/2611.15734), where
exceptional sets of modified Fourier dimension zero are obtained.
-/

open Filter Topology MeasureTheory Erdos120
open scoped ENNReal

namespace OMA.R_Erdos120_erdos_120_R1_H2_R2

/-- Choose a positive-measure set admitting affine copies at only countably many scales. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ volume E < ∞ ∧
      ({c : ℝ | c ≠ 0 ∧ ∃ t : ℝ,
        (fun x => c * x + t) '' Set.range a ⊆ E} : Set ℝ).Countable

/-- For a fixed nonzero scale, translations of an infinite set can be excluded
by deleting a set of arbitrarily small measure from a given measurable set. -/
def H2 : Prop :=
  ∀ A E : Set ℝ, A.Infinite → MeasurableSet E → volume E < ∞ →
    ∀ c : ℝ, c ≠ 0 → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ε ∧
      ∀ t : ℝ, ¬ (fun x => c * x + t) '' A ⊆ E \ U

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R1.H2 := by
  classical
  intro hSparse hFixed a ha hpos hlim hr
  obtain ⟨E, hE, hvol, hfin, hscales⟩ := hSparse a ha hpos hlim hr
  let D : Set ℝ := {c | c ≠ 0 ∧ ∃ t : ℝ, (fun x => c * x + t) '' Set.range a ⊆ E}
  let _ : Countable D := hscales
  have hA : (Set.range a).Infinite := Set.infinite_range_of_injective ha.injective
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hvol) D
  choose U hU hsmall havoid using
    fun c : D => hFixed (Set.range a) E hA hE hfin c.1 c.2.1 (ε c) (hε c)
  let V := ⋃ c : D, U c
  have hV : MeasurableSet V := MeasurableSet.iUnion hU
  have hVlt : volume V < volume E := ((measure_iUnion_le U).trans
    (ENNReal.tsum_le_tsum hsmall)).trans_lt hsum
  have hrem : 0 < volume (E \ V) := by
    by_contra! hzero
    have hsplit := measure_sdiff_add_inter (μ := volume) E hV
    rw [nonpos_iff_eq_zero.mp hzero, zero_add] at hsplit
    exact (hVlt.not_ge) (hsplit ▸ measure_mono Set.inter_subset_right)
  refine ⟨E \ V, hE.diff hV, hrem, ?_⟩
  intro c t hc hcopy
  have hcD : c ∈ D := ⟨hc, t, hcopy.trans Set.sdiff_subset⟩
  let d : D := ⟨c, hcD⟩
  apply havoid d t
  exact hcopy.trans fun y hy => ⟨hy.1, fun hmem => hy.2 (Set.mem_iUnion_of_mem d hmem)⟩

end OMA.R_Erdos120_erdos_120_R1_H2_R2

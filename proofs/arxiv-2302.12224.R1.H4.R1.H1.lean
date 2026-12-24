import OMAReductions.R_arxiv_2302_12224_R1_H4_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R1_H4_R1.H1 := by
  intro V k p hn hs hp
  let f (u : (ℕ × ℕ) × V) := k u.2 u.1.1 * k u.2 u.1.2
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (fun _ => mul_nonneg (hn _ _) (hn _ _))).mpr ?_
    exact ⟨fun ij => (hs ij.1 ij.2).summable,
      hp.congr (fun ij => (hs ij.1 ij.2).tsum_eq.symm)⟩
  have h := (summable_prod_of_nonneg (fun _ => mul_nonneg (hn _ _) (hn _ _))).mp
    hf.prod_symm
  have tr (z : V) : Summable (k z) := by
    by_cases h0 : ∀ i, k z i = 0
    · simpa only [funext h0] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
    push Not at h0
    obtain ⟨i,hi⟩ := h0
    exact (summable_mul_left_iff hi).mp
      (((summable_prod_of_nonneg (fun _ => mul_nonneg (hn _ _) (hn _ _))).mp (h.1 z)).1 i)
  refine ⟨tr,h.2.congr fun z => ?_⟩
  rw [sq]
  exact ((tr z).tsum_mul_tsum (tr z) (h.1 z)).symm

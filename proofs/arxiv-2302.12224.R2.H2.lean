import OMAReductions.R_arxiv_2302_12224_R2
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2.H2 := by
  intro Ω _ ν _ E B he ht
  have cut : ∀ᵐ w ∂ν, ∀ l, {t | w ∈ E l ∩ B t}.Finite := by
    refine ae_all_iff.mpr fun l => ae_finite_setOfPred_mem (s := fun t => E l ∩ B t) ?_
    simpa only [ofReal_measureReal (measure_ne_top ν _)] using (ht l).tsum_ofReal_ne_top
  filter_upwards [cut,he] with w hw h
  obtain ⟨l,hl⟩ := h
  exact (hw l).subset fun _ ht => ⟨hl,ht⟩

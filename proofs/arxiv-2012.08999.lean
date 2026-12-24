import OMAStatements.S_arxiv_2012_08999
import Mathlib

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro X J _ n center radius layer _ h i y hy
  simp only [Set.mem_iUnion] at hy ⊢
  obtain ⟨j, hij, hyj⟩ := hy
  rw [Metric.mem_ball] at hyj
  rcases lt_or_eq_of_le hij with hlt | heq
  · obtain ⟨k, hk, hr, z, hz1, hz2⟩ := h.2 i j hlt
    refine ⟨k, hk, ?_⟩
    rw [Metric.mem_ball] at hz1 hz2 ⊢
    have := dist_triangle4 y (center j) z (center k)
    rw [dist_comm (center j) z] at this
    linarith
  · refine ⟨j, heq.symm, ?_⟩
    rw [Metric.mem_ball]
    have := dist_nonneg (x := y) (y := center j)
    linarith

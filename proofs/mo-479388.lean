import OMAStatements.S_mo_479388
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  constructor
  · intro Ωs αs βs Ω α β dα dβ _ hβ hdα hdβ
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ((tendsto_const_nhds (x := c) |>.mul hdα).add hdβ).congr' ?_
      filter_upwards with s
      ring
    · refine ((tendsto_const_nhds (x := α) |>.mul hdβ).add (hdα.mul hβ)).congr' ?_
      filter_upwards with s
      ring
    · intro c
      simp only [sub_self, zero_div]
      exact tendsto_const_nhds
  · intro αs h
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    simpa only [Real.dist_eq, Nat.succ_eq_add_one] using h

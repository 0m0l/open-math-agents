import OMAStatements.S_mo_254454
import Mathlib

open Filter Topology
open OMA.S_mo_254454

private lemma ball_adj_mem {V : Type*} (G : SimpleGraph V) {v y : V} (h : G.Adj v y) :
    y ∈ G.ball v 2 := by
  rw [SimpleGraph.mem_ball]
  apply lt_of_le_of_lt (SimpleGraph.edist_le h.symm.toWalk)
  change (↑(1 : ℕ) : ℕ∞) < 2
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  constructor
  · intro X hX x x₀ P hlim hclosed he i
    exact (hclosed i).mem_of_tendsto hlim (eventually_atTop.2 ⟨i, he i⟩)
  constructor
  · intro V G v
    constructor
    · intro hv y z hy hz
      exact Subtype.ext (hv y.1 z.1 hy hz)
    · intro hv y z hy hz
      exact congrArg Subtype.val (hv ⟨y, ball_adj_mem G hy⟩ ⟨z, ball_adj_mem G hz⟩ hy hz)
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, by decide, ?_, ?_⟩
    · intro v hv
      simp only [Nat.cast_one, SimpleGraph.ball_one, Set.mem_singleton_iff] at hv
      subst v
      intro y z hy hz
      rw [SimpleGraph.pathGraph_adj] at hy hz
      apply Fin.ext
      norm_num at hy hz
      omega
    · refine ⟨1, ?_⟩
      intro h
      have h1 := h 0 2
      simp [SimpleGraph.pathGraph_adj] at h1

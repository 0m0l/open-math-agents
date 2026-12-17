import OMAStatements.S_mo_254454
import Mathlib

/-!
Part 1: a closed set containing a sequence eventually contains its limit.
Part 2: the neighbours of `v` all lie in the ball of radius two, so the induced graph
sees the same neighbourhood of `v`.
Part 3: the path graph on three vertices, rooted at an end vertex, with radius one:
the ball is the root alone (one neighbour), while the middle vertex has two neighbours.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hP hev i
    exact (hP i).mem_of_tendsto hx (Filter.eventually_atTop.2 ⟨i, hev i⟩)
  · intro V G v
    constructor
    · intro h y z hy hz
      exact Subtype.ext (h y.1 z.1 hy hz)
    · intro h y z hy hz
      have hy' : y ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, G.edist_eq_one_iff_adj.2 hy.symm]
        norm_num
      have hz' : z ∈ G.ball v 2 := by
        rw [SimpleGraph.mem_ball, G.edist_eq_one_iff_adj.2 hz.symm]
        norm_num
      exact congrArg Subtype.val (h ⟨y, hy'⟩ ⟨z, hz'⟩ hy hz)
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, by norm_num, ?_, 1, ?_⟩
    · intro v hv y z
      rw [SimpleGraph.mem_ball, Nat.cast_one] at hv
      have hv0 : v = 0 := SimpleGraph.edist_eq_zero_iff.1 (Order.lt_one_iff.1 hv)
      subst hv0
      rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
      fin_cases y <;> fin_cases z <;> decide
    · intro h
      have h02 := h 0 2 (by rw [SimpleGraph.pathGraph_adj]; decide)
        (by rw [SimpleGraph.pathGraph_adj]; decide)
      exact absurd h02 (by decide)

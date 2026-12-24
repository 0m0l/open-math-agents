import OMAStatements.S_mo_227779

open OMA.S_mo_227779
open Set

theorem OMA.solution : type_of% @OMA.S_mo_227779.main := by
  refine ⟨Ioo 0 1, isOpen_Ioo, ⟨1/2, by norm_num⟩, Ioo_subset_Icc_self, ?_⟩
  intro subdivision subcomplex hsub hss
  rintro ⟨r, hr, hrange, hU, hfix⟩
  have hc : IsClosed (realization subcomplex) := by
    unfold realization
    exact subcomplex.finite_toSet.isClosed_biUnion (fun p hp => isClosed_Icc)
  have heq : IsClosed {x : realization subcomplex | r x = (x : ℝ)} :=
    isClosed_eq hr continuous_subtype_val
  have himage :
      ((↑) : realization subcomplex → ℝ) '' {x | r x = (x : ℝ)} = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change r x = (x : ℝ) at hx
      rw [← hx]
      exact hrange ⟨x, rfl⟩
    · intro hy
      exact ⟨⟨y, hU hy⟩, hfix ⟨y, hU hy⟩ hy, rfl⟩
  have hclosed : IsClosed (Ioo (0 : ℝ) 1) := by
    rw [← himage]
    exact hc.isClosedMap_subtype_val _ heq
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  rw [hclosed.closure_eq] at hz
  exact (lt_irrefl 0) hz.1

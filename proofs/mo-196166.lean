import OMAStatements.S_mo_196166
import Mathlib

/-- closedness is local on the open cover `U i ×ˢ U j` of `X × X` -/
theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcov
  constructor
  · intro h i j
    exact h.preimage continuous_subtype_val
  · intro h
    let W : ι × ι → TopologicalSpace.Opens (X × X) :=
      fun p => ⟨U p.1 ×ˢ U p.2, (hU p.1).prod (hU p.2)⟩
    have hW : TopologicalSpace.IsOpenCover W := by
      refine TopologicalSpace.IsOpenCover.mk ?_
      rw [eq_top_iff]
      rintro ⟨x, y⟩ -
      have hx : x ∈ ⋃ i, U i := by rw [hcov]; exact Set.mem_univ x
      have hy : y ∈ ⋃ i, U i := by rw [hcov]; exact Set.mem_univ y
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), ⟨hi, hj⟩⟩
    exact hW.isClosed_iff_coe_preimage.mpr fun p => h p.1 p.2

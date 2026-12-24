import OMAStatements.S_mo_67469

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  have h : centralizer (closure S : Set G) = centralizer S := by
    ext x
    rw [mem_centralizer_iff, mem_centralizer_iff]
    constructor
    · exact fun hx y hy => hx y (subset_closure hy)
    · intro hx y hy
      have hle : closure S ≤ centralizer ({x} : Set G) := by
        rw [Subgroup.closure_le]
        intro z hz
        exact mem_centralizer_iff.mpr (by simpa using (hx z hz).symm)
      exact (mem_centralizer_iff.mp (hle hy) x rfl).symm
  refine ⟨h, h.trans ?_⟩
  ext x
  simp [Subgroup.mem_iInf, mem_centralizer_iff]

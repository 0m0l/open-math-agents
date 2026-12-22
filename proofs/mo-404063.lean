import OMAStatements.S_mo_404063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404063.main := by
  rintro ⟨e⟩
  have h : (QuotientAddGroup.mk (1:ℤ) : OMA.S_mo_404063.H1) = 0 := e.injective (Subsingleton.elim _ _)
  rw [QuotientAddGroup.eq_zero_iff] at h
  have hle : AddSubgroup.closure (Set.range OMA.S_mo_404063.boundary) ≤ AddSubgroup.zmultiples 2 := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
    have hs : X.val 1 0 = X.val 0 1 := X.2.apply 0 1
    refine ⟨-X.val 0 1, ?_⟩
    simp [OMA.S_mo_404063.boundary, OMA.S_mo_404063.face, Fin.sum_univ_two, hs]
    ring
  have := hle h
  rw [Int.mem_zmultiples_iff] at this
  omega

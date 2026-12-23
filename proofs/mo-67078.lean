import OMAStatements.S_mo_67078
import Mathlib
open OMA.S_mo_67078
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67078.main) := by
  intro h
  let L := Submodule.span ℤ (Set.range Complex.basisOneI)
  have m (i) : Complex.basisOneI i ∈ L := Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨p, hp, -⟩ := h L.toAddSubgroup (inferInstanceAs (DiscreteTopology L)) 1 (by rintro _ ⟨k, rfl⟩; simpa using zsmul_mem (m 0) k) fun t ht => by
    obtain ⟨k, hk⟩ := (Module.Basis.mem_span_iff_repr_mem ℤ Complex.basisOneI (t : ℂ)).1 (by simpa only [one_mul, Submodule.mem_toAddSubgroup] using ht) 0
    exact ⟨k, by simp at hk; simp [← hk]⟩
  obtain ⟨k, hk⟩ := hp Complex.I (by simp [S_mo_67078.translate, (QuotientAddGroup.eq_zero_iff (N := L.toAddSubgroup) _).2 (by simpa using m 1)])
  simpa using congrArg Complex.im hk

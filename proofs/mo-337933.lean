import OMAStatements.S_mo_337933
import Mathlib
open scoped Topology
open Filter
theorem OMA.solution : type_of% @OMA.S_mo_337933.main := by
  intro K _ L _ _ _ A _ _ H _ _ _ _ i _ E _ _ _ D hr e hn he
  let S : Set (L →L[K] L)ˣ := {u | ∃ x : L, u.val = NormedSpace.exp (A x)}
  change i.range = Subgroup.closure S
  have hm (v : E) : i (e v) ∈ S := by
    obtain ⟨x,hx⟩ := (show D v ∈ LinearMap.range A from hr ▸ LinearMap.mem_range_self D v)
    exact ⟨x, by rw [he, hx]⟩
  apply le_antisymm
  · let U := (Subgroup.closure S).comap i
    have hu : (U : Set H) ∈ 𝓝 1 := Filter.mem_of_superset hn (by rintro _ ⟨v,rfl⟩; exact Subgroup.subset_closure (hm v))
    have ho := U.isOpen_of_mem_nhds hu
    have ht : (U : Set H) = Set.univ := (show IsClopen (U : Set H) from ⟨U.isClosed_of_isOpen ho,ho⟩).eq_univ ⟨1,U.one_mem⟩
    rintro _ ⟨h,rfl⟩
    change h ∈ (U : Set H)
    rw [ht]
    exact Set.mem_univ _
  · aesop
    rintro u ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (show A x ∈ LinearMap.range D from hr.symm ▸ LinearMap.mem_range_self A x)
    exact ⟨e v, Units.ext (by rw [he,hv,hx])⟩

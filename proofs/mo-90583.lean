import OMAStatements.S_mo_90583
import Mathlib
open OMA.S_mo_90583

theorem OMA.solution : type_of% @OMA.S_mo_90583.main := by
  classical
  rintro ⟨S, h, _, hc⟩
  obtain ⟨n, a, b, eq⟩ := hc _ h
  let t := (Finset.univ : Finset (Fin n)).biUnion (fun k => (a k).val.support)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset t
  have hz (k : Fin n) : (a k).val i = 0 := by
    by_contra hn
    apply hi
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hn⟩
  have he := eq i (-i)
  simpa [delta, hz] using he

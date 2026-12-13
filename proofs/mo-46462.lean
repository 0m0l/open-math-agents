import OMAStatements.S_mo_46462

open Ideal

open OMA.S_mo_46462

theorem OMA.solution : type_of% @OMA.S_mo_46462.main := by
  intro R _ ι n L
  classical
  apply le_antisymm
  · apply le_iInf; intro c
    apply radical_mono
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (choiceIdeal L c).prod_mem (Finset.mem_univ (c i)) (subset_span ⟨i, rfl⟩)
  · rw [radical_eq_sInf]
    apply le_sInf
    rintro P ⟨hle, hp⟩
    letI := hp
    have ex (i : ι) : ∃ j, L i j ∈ P := by
      have hm : (∏ j, L i j) ∈ P := hle (subset_span ⟨i,rfl⟩)
      simpa using IsPrime.prod_mem_iff.mp hm
    choose c hc using ex
    apply (iInf_le _ c).trans
    exact hp.radical_le_iff.mpr (span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hc i))

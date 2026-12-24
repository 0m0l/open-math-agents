import OMAStatements.S_mo_186478

open OMA.S_mo_186478
open CategoryTheory CategoryTheory.Abelian TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_186478.main := by
  intro X S hS
  letI := hS.mono_f
  refine ⟨fun n => hS.extClass.postcomp _ (rfl : n + 1 = n + 1), ?_, ?_⟩
  · exact Ext.postcomp_mk₀_injective_of_mono _ S.f
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₂' _ hS n)
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n + 1) rfl)
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₁' _ hS n (n + 1) rfl)

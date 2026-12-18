import OMAStatements.S_mo_409634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  intro k _ n m d L _
  apply le_antisymm
  · refine le_iInf fun c => Ideal.radical_mono ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : L i (c i) ∈ Ideal.span (Set.range fun i => L i (c i)) :=
      Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (c i))) h1
  · rw [Ideal.radical_eq_sInf (Ideal.span _)]
    refine le_sInf ?_
    rintro P ⟨hT, hP⟩
    have hex : ∀ i, ∃ j, L i j ∈ P := by
      intro i
      have : (∏ j : Fin (d i), L i j) ∈ P := hT (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).1 this
      exact ⟨j, hj⟩
    choose c hc using hex
    refine (iInf_le _ c).trans ?_
    rw [hP.isRadical.radical_le_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hc i

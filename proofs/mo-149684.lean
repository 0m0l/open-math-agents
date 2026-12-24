import OMAStatements.S_mo_149684

namespace OMA.S_mo_149684.Proof

open Set
open scoped Matroid

private lemma isCircuit_and_spanning_iff {α : Type*} (M : Matroid α) (C : Set α) :
    (M.IsCircuit C ∧ M.Spanning C) ↔
      (C.Nonempty ∧ C ⊆ M.E ∧ ∀ e ∈ C, M.IsBase (C \ {e})) := by
  constructor
  · rintro ⟨hC, hS⟩
    exact ⟨hC.nonempty, hC.subset_ground,
      fun e he => (hC.sdiff_singleton_isBasis he).isBase_of_spanning hS⟩
  · rintro ⟨⟨e₀, he₀⟩, hCE, hB⟩
    have hdep : M.Dep C := by
      rw [Matroid.dep_iff]
      refine ⟨fun hind => ?_, hCE⟩
      have heq := (hB e₀ he₀).eq_of_subset_indep hind diff_subset
      have hmem : e₀ ∈ C \ {e₀} := heq.symm ▸ he₀
      exact hmem.2 rfl
    have hC : M.IsCircuit C :=
      Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
        ⟨hdep, fun e he => (hB e he).indep⟩
    have hS : M.Spanning C := (hB e₀ he₀).spanning.superset diff_subset hCE
    exact ⟨hC, hS⟩

private lemma compl_sdiff_singleton {α : Type*} {E C : Set α} {e : α}
    (hCE : C ⊆ E) (he : e ∈ C) :
    E \ (C \ {e}) = insert e (E \ C) := by
  ext x
  simp only [mem_diff, mem_singleton_iff, mem_insert_iff]
  constructor
  · rintro ⟨hxE, hnot⟩
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨hxE, fun hxC => hnot ⟨hxC, hxe⟩⟩
  · rintro (rfl | ⟨hxE, hxC⟩)
    · exact ⟨hCE he, fun h => h.2 rfl⟩
    · exact ⟨hxE, fun h => hxC h.1⟩

end OMA.S_mo_149684.Proof

open Set
open scoped Matroid

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, hC, hS, hCd, hSd⟩
    have h1 := (OMA.S_mo_149684.Proof.isCircuit_and_spanning_iff M C).mp ⟨hC, hS⟩
    have h2 := (OMA.S_mo_149684.Proof.isCircuit_and_spanning_iff M✶ C).mp ⟨hCd, hSd⟩
    refine ⟨C, h1.1, h1.2.1, fun e he => ⟨h1.2.2 e he, ?_⟩⟩
    have hdb := (Matroid.dual_isBase_iff'.mp (h2.2.2 e he)).1
    rwa [OMA.S_mo_149684.Proof.compl_sdiff_singleton h1.2.1 he] at hdb
  · rintro ⟨C, hne, hCE, hB⟩
    refine ⟨C, ?_⟩
    have h1 := (OMA.S_mo_149684.Proof.isCircuit_and_spanning_iff M C).mpr
      ⟨hne, hCE, fun e he => (hB e he).1⟩
    have h2 := (OMA.S_mo_149684.Proof.isCircuit_and_spanning_iff M✶ C).mpr
      ⟨hne, hCE, fun e he => by
        rw [Matroid.dual_isBase_iff']
        refine ⟨?_, diff_subset.trans hCE⟩
        rw [OMA.S_mo_149684.Proof.compl_sdiff_singleton hCE he]
        exact (hB e he).2⟩
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

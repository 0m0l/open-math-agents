import OMAStatements.S_mo_368287
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators
open Submodule Module

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  classical
  intro n N v u c hc
  dsimp only
  set V : Fin N → Fin n → ℝ := fun i j => (v i j : ℝ) with hV
  set U : Fin n → ℝ := fun j => (u j : ℝ) with hU
  refine ⟨fun S => ?_, ?_⟩
  · constructor
    · intro h
      have : span ℝ (V '' (S : Set (Fin N))) ⊔ (ℝ ∙ U) = span ℝ (V '' (S : Set (Fin N))) :=
        sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)
      rw [this]
    · intro h
      have := Submodule.eq_of_le_of_finrank_eq
        (le_sup_left : span ℝ (V '' (S : Set (Fin N))) ≤ _ ⊔ (ℝ ∙ U)) h.symm
      rw [this]
      exact mem_sup_right (mem_span_singleton_self U)
  · constructor
    · intro hUniv
      let F : Finset (Finset (Fin N)) := (Finset.univ : Finset (Finset (Fin N))).filter
          (fun S => U ∈ span ℝ (V '' (S : Set (Fin N))))
      have hne : F.Nonempty := by
        refine ⟨(Finset.univ : Finset (Fin N)), ?_⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_univ,
          Set.image_univ]
        simpa using hUniv
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image F (fun S => ∑ i ∈ S, c i) hne
      have hS : U ∈ span ℝ (V '' (S : Set (Fin N))) := (Finset.mem_filter.mp hSmem).2
      have hmin : ∀ T : Finset (Fin N), U ∈ span ℝ (V '' (T : Set (Fin N))) →
          ∑ i ∈ S, c i ≤ ∑ i ∈ T, c i :=
        fun T hT => hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
      refine ⟨S, ?_, hS, hmin⟩
      have hli : LinearIndepOn ℝ V (S : Set (Fin N)) := by
        rw [linearIndepOn_iff_notMem_span]
        intro i hi hspan
        have hsub : V '' (S : Set (Fin N)) ⊆
            span ℝ (V '' ((S.erase i : Finset (Fin N)) : Set (Fin N))) := by
          rintro _ ⟨j, hj, rfl⟩
          by_cases hji : j = i
          · subst hji
            have : (S : Set (Fin N)) \ {j} = ((S.erase j : Finset (Fin N)) : Set (Fin N)) := by
              ext x; simp [and_comm]
            rw [← this]; exact hspan
          · exact subset_span ⟨j, by simp [hji, Finset.mem_coe.mp hj], rfl⟩
        have hU' : U ∈ span ℝ (V '' ((S.erase i : Finset (Fin N)) : Set (Fin N))) :=
          span_le.mpr hsub hS
        have h1 := hmin _ hU'
        have h2 := Finset.sum_erase_add S c (Finset.mem_coe.mp hi)
        have h3 := hc i
        omega
      have := LinearIndependent.fintype_card_le_finrank (R := ℝ) (M := Fin n → ℝ) hli
      simpa using this
    · rintro ⟨S, -, hS, -⟩
      exact span_mono (Set.image_mono (Finset.subset_univ S)) hS

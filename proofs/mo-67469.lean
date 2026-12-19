import OMAStatements.S_mo_67469
import Mathlib

namespace OMA.MO67469

open OMA.S_mo_67469

open OMA.S_mo_67469

theorem cc {G : Type*} [Group G] (S : Set G) :
    Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S := by
  apply le_antisymm
  · exact Subgroup.centralizer_le Subgroup.subset_closure
  · intro g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    have hle : Subgroup.closure S ≤ Subgroup.centralizer ({g} : Set G) := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact (hg s hs).symm
    intro x hx
    have hx' := hle hx
    rw [Subgroup.mem_centralizer_iff] at hx'
    exact (hx' g rfl).symm

theorem main' : 
    ∀ (G : Type*) [Group G] (S : Set G),
      Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S ∧
      Subgroup.centralizer (Subgroup.closure S : Set G) =
        ⨅ s ∈ S, Subgroup.centralizer ({s} : Set G)
    := by
  intro G _ S
  refine ⟨cc S, ?_⟩
  rw [cc]
  ext g
  simp [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff]

end OMA.MO67469

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  exact OMA.MO67469.main'

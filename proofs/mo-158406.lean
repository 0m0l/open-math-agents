import OMAStatements.S_mo_158406
import Mathlib

namespace OMA.MO158406

open OMA.S_mo_158406

open OMA.S_mo_158406

theorem cofin_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ s : Set X, IsClosed s ↔ s = Set.univ ∨ s.Finite)
    (hY : ∀ s : Set Y, IsClosed s ↔ s = Set.univ ∨ s.Finite) (e : X ≃ Y) : Continuous e := by
  rw [continuous_iff_isClosed]
  intro s hs
  rw [hX]
  rcases (hY s).mp hs with h | h
  · left
    rw [h, Set.preimage_univ]
  · right
    exact h.preimage e.injective.injOn

theorem main' : 
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
      (∀ s : Set X, IsClosed s ↔ s = Set.univ ∨ s.Finite) →
      (∀ s : Set Y, IsClosed s ↔ s = Set.univ ∨ s.Finite) →
      ∀ e : X ≃ Y, ∃ h : X ≃ₜ Y, (h : X → Y) = e
    := by
  intro X Y _ _ hX hY e
  exact ⟨{ toEquiv := e
           continuous_toFun := cofin_cont hX hY e
           continuous_invFun := cofin_cont hY hX e.symm }, rfl⟩

end OMA.MO158406

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  exact OMA.MO158406.main'

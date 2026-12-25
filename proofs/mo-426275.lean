import OMAStatements.S_mo_426275
import Mathlib.Data.Set.Insert

open OMA.S_mo_426275

theorem OMA.solution : type_of% @OMA.S_mo_426275.main := by
  intro X
  have noWinI : ¬ ∃ A : Set X, ∀ σ : Set X → Set X, ¬ WinII A (σ A) := by
    rintro ⟨A, h⟩
    by_cases hA : A = ∅
    · exact h (fun _ => ∅) (Or.inl hA)
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hA
      exact h (fun _ => {x}) (Or.inr ⟨x, hx, rfl⟩)
  refine ⟨noWinI, ?_⟩
  rintro (h | ⟨σ, hσ⟩)
  · exact (noWinI h).elim
  · refine ⟨σ, ?_⟩
    intro A hA
    rcases hσ A with h | ⟨x, hx, hσx⟩
    · exact (Set.nonempty_iff_ne_empty.mp hA h).elim
    · refine ⟨x, ⟨hx, hσx⟩, ?_⟩
      intro y hy
      exact Set.singleton_injective (hy.2.symm.trans hσx)

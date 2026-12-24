import OMAStatements.S_mo_426275
import Mathlib.Data.Set.Basic

theorem OMA.solution : type_of% @OMA.S_mo_426275.main := by
  intro X
  have hnoI : ¬ ∃ A : Set X, ∀ σ : Set X → Set X, ¬ OMA.S_mo_426275.WinII A (σ A) := by
    rintro ⟨A, hA⟩
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
    · exact hA (fun _ => ∅) (Or.inl rfl)
    · exact hA (fun _ => {x}) (Or.inr ⟨x, hx, rfl⟩)
  refine ⟨hnoI, ?_⟩
  intro hdet
  rcases hdet with hI | ⟨σ, hσ⟩
  · exact (hnoI hI).elim
  · refine ⟨σ, fun A hAne => ?_⟩
    rcases hσ A with hAempty | ⟨x, hxA, hσx⟩
    · exact (hAne.ne_empty hAempty).elim
    · refine ⟨x, ⟨hxA, hσx⟩, ?_⟩
      rintro y ⟨_, hσy⟩
      have hsing : ({y} : Set X) = {x} := hσy.symm.trans hσx
      have hy : y ∈ ({x} : Set X) := by rw [← hsing]; rfl
      exact hy

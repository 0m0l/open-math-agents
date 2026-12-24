import OMAStatements.S_mo_404744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404744.main := by
  intro G _ tr frob
  obtain ⟨M, hM⟩ := (Set.finite_range (fun g => ‖tr g‖)).bddAbove
  have h : ∀ g, ‖tr g‖ ≤ M := fun g => hM ⟨g, rfl⟩
  refine ⟨M, fun p q => ⟨h _, ?_⟩⟩
  rw [abs_le]
  have h1 := h (frob p)
  have h2 := h (frob q)
  have h3 := norm_nonneg (tr (frob p))
  have h4 := norm_nonneg (tr (frob q))
  constructor <;> linarith

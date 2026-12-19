import OMAStatements.S_mo_337833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hspan _
  have h : Set.range (Z₂.mkQ ∘ f ∘ i) = (LinearMap.range (Z₂.mkQ ∘ₗ f ∘ₗ i) : Set _) := by
    ext; simp
  rw [h, Submodule.span_eq, LinearMap.range_eq_top] at hspan
  intro y
  obtain ⟨u, hu⟩ := hspan y
  exact ⟨i u, hu⟩

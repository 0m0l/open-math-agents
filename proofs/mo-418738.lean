import OMAStatements.S_mo_418738

open OMA.S_mo_418738

-- Both line-class sets are computed inside one simp call (empty by omega, a singleton by nlinarith then omega).
theorem OMA.solution : type_of% @OMA.S_mo_418738.main := fun ⟨f, h₁, h₂⟩ => by
  simp [show LineClasses quadric (2, 2) ∅ = ∅ by ext x; simp [LineClasses, quadric]; omega, show LineClasses blowup (3, -1) ∅ = {(0, 1)} by ext ⟨a, b⟩; simp [LineClasses, blowup]; exact ⟨fun ⟨h, h'⟩ => by have : a = 0 := (by nlinarith); omega, fun h => by simp [h]⟩, quadric, blowup] at h₁ h₂
  omega

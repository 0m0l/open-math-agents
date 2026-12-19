import OMAStatements.S_mo_490105

-- ω ∘ α is again a tracial state, so uniqueness gives ω ∘ α = ω; evaluate at a.
theorem OMA.solution : type_of% @OMA.S_mo_490105.main := fun A _ ω ⟨h1, h2, h3⟩ hu α a =>
  congr($(hu (ω ∘ₗ ↑α) ⟨by simp [h1], fun x => by simpa [map_star] using h2 (α x), fun x y => by simpa using h3 (α x) (α y)⟩) a)

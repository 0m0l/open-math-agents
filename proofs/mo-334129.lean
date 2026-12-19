import OMAStatements.S_mo_334129
import Mathlib

open OMA.S_mo_334129 in
theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have hsec : ∀ (γ : Γ) (G : Set (A × B)),
      (∀ a, application G a = application R (γ, a)) → G = {q | ((γ, q.1), q.2) ∈ R} := by
    intro γ G h
    ext ⟨a, b⟩
    have := congrArg (fun s : Set B => b ∈ s) (h a)
    simpa [application] using this
  have habs : ∀ γ G, (γ, G) ∈ abstraction R ↔ G = {q | ((γ, q.1), q.2) ∈ R} := by
    intro γ G; rfl
  have hfun : IsFunctionGraph (abstraction R) := by
    intro γ
    refine ⟨{q | ((γ, q.1), q.2) ∈ R}, (habs _ _).2 rfl, fun G hG => (habs _ _).1 hG⟩
  have happ : ∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
      ∀ a, application G a = application R (γ, a) := by
    intro γ G hG
    rw [habs] at hG
    subst hG
    exact ⟨fun a => hR (γ, a), fun a => rfl⟩
  refine ⟨hfun, happ, ⟨abstraction R, ⟨hfun, fun γ G hG => (happ γ G hG).2⟩, ?_⟩⟩
  rintro S ⟨hS, hSapp⟩
  ext ⟨γ, G⟩
  constructor
  · intro h
    exact (habs γ G).2 (hsec γ G (hSapp γ G h))
  · intro h
    rw [habs] at h
    obtain ⟨G', hG', -⟩ := hS γ
    have := hsec γ G' (hSapp γ G' hG')
    rw [h, ← this]
    exact hG'

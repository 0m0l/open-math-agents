import OMAStatements.S_mo_334129
import Mathlib

open OMA.S_mo_334129

private lemma sectionEq {Γ A B : Type*} {R : Set ((Γ × A) × B)} {γ : Γ}
    {G : Set (A × B)} (h : ∀ a, application G a = application R (γ, a)) :
    (γ, G) ∈ abstraction R := by
  change G = _
  ext ⟨a,b⟩
  exact Set.ext_iff.mp (h a) b

private lemma absGraph {Γ A B : Type*} (R : Set ((Γ × A) × B)) :
    IsFunctionGraph (abstraction R) := by
  intro γ
  change ∃! G : Set (A × B), G = {q | ((γ, q.1), q.2) ∈ R}
  exact ⟨_, rfl, fun _ h => h⟩

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have sec : ∀ γ G, (γ, G) ∈ abstraction R → IsFunctionGraph G ∧
      ∀ a, application G a = application R (γ, a) := by
    intro γ G h
    change G = {q | ((γ, q.1), q.2) ∈ R} at h
    subst G
    exact ⟨fun a => hR (γ, a), fun _ => rfl⟩
  refine ⟨absGraph R, sec, abstraction R, ⟨absGraph R, fun γ G h => (sec γ G h).2⟩, ?_⟩
  intro S hS
  ext ⟨γ,G⟩
  constructor
  · intro h
    exact sectionEq (hS.2 γ G h)
  · intro h
    obtain ⟨H, hH, _⟩ := hS.1 γ
    have e := sectionEq (hS.2 γ H hH)
    change H = _ at e
    change G = _ at h
    rwa [h.trans e.symm]

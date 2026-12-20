import OMAStatements.S_mo_361313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361313.main := by
  intro G X _ _ _ a hc hm
  intro E
  have hE : E = closure (Set.range a) := rfl
  clear_value E
  subst hE
  have hR : ∀ q : X → X, Continuous (fun p : X → X => p ∘ q) :=
    fun q => continuous_pi (fun x => continuous_apply (q x))
  have h1 : ∀ g, ∀ q ∈ closure (Set.range a), a g ∘ q ∈ closure (Set.range a) := by
    intro g q hq
    have hcont : Continuous (fun q : X → X => a g ∘ q) :=
      continuous_pi (fun x => (hc g).comp (continuous_apply x))
    have hmap : Set.MapsTo (fun q : X → X => a g ∘ q) (Set.range a) (Set.range a) := by
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h, hm g h⟩
    exact hmap.closure hcont hq
  have h3 : IsCompact (closure (Set.range a)) ↔
      ∀ x, IsCompact (closure (Set.range (fun g => a g x))) := by
    constructor
    · intro hK x
      have hI := hK.image (continuous_apply x)
      refine hI.of_isClosed_subset isClosed_closure ?_
      refine closure_minimal ?_ hI.isClosed
      rintro _ ⟨g, rfl⟩
      exact ⟨a g, subset_closure ⟨g, rfl⟩, rfl⟩
    · intro h
      have hK := isCompact_univ_pi h
      refine hK.of_isClosed_subset isClosed_closure ?_
      refine closure_minimal ?_ (isClosed_set_pi (fun x _ => isClosed_closure))
      rintro _ ⟨g, rfl⟩
      intro x _
      exact subset_closure ⟨g, rfl⟩
  refine ⟨?_, fun q _ => hR q, h3, ?_⟩
  · intro p hp q hq
    have hmap : Set.MapsTo (fun p : X → X => p ∘ q) (Set.range a) (closure (Set.range a)) := by
      rintro _ ⟨g, rfl⟩
      exact h1 g q hq
    have := hmap.closure (hR q) hp
    rwa [closure_closure] at this
  · rintro ⟨x, hx⟩
    constructor
    · intro hK
      have hI := hK.image (continuous_apply x)
      refine hI.of_isClosed_subset isClosed_univ ?_
      rw [← hx.closure_range]
      refine closure_minimal ?_ hI.isClosed
      rintro _ ⟨g, rfl⟩
      exact ⟨a g, subset_closure ⟨g, rfl⟩, rfl⟩
    · intro hU
      exact h3.2 (fun y => hU.of_isClosed_subset isClosed_closure (Set.subset_univ _))

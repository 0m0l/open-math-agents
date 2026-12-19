import OMAStatements.S_mo_361313
open OMA.S_mo_361313
open Set

theorem OMA.solution : type_of% @OMA.S_mo_361313.main := by
  intro G X _ _ _ a ha hm
  let E : Set (X → X) := closure (range a)
  have hE : IsClosed E := isClosed_closure
  have hr (q : X → X) : Continuous (fun p : X → X => p ∘ q) :=
    continuous_pi fun x => continuous_apply (q x)
  have hl (g : G) : Continuous (fun q : X → X => a g ∘ q) :=
    continuous_pi fun x => (ha g).comp (continuous_apply x)
  have hleft (g : G) (q : X → X) (hq : q ∈ E) : a g ∘ q ∈ E := by
    have hs : range a ⊆ (fun r : X → X => a g ∘ r) ⁻¹' E := by
      rintro _ ⟨h, rfl⟩
      change a g ∘ a h ∈ closure (range a)
      rw [← hm]
      exact subset_closure (mem_range_self _)
    exact closure_minimal hs (hE.preimage (hl g)) hq
  have hmul (p : X → X) (hp : p ∈ E) (q : X → X) (hq : q ∈ E) :
      p ∘ q ∈ E := by
    have hs : range a ⊆ (fun r : X → X => r ∘ q) ⁻¹' E := by
      rintro _ ⟨g, rfl⟩
      exact hleft g q hq
    exact closure_minimal hs (hE.preimage (hr q)) hp
  have hc : IsCompact E ↔ ∀ x, IsCompact (closure (range (fun g => a g x))) := by
    constructor
    · intro h x
      let ev : (X → X) → X := fun p => p x
      have hi : IsCompact (ev '' E) := h.image (continuous_apply x)
      have hs : range (fun g => a g x) ⊆ ev '' E := by
        rintro _ ⟨g, rfl⟩
        exact ⟨a g, subset_closure (mem_range_self g), rfl⟩
      exact hi.of_isClosed_subset isClosed_closure (closure_minimal hs hi.isClosed)
    · intro h
      let K : X → Set X := fun x => closure (range (fun g => a g x))
      have hK : IsCompact {p : X → X | ∀ x, p x ∈ K x} := isCompact_pi_infinite h
      apply hK.of_isClosed_subset hE
      intro p hp
      intro x
      have hs : range a ⊆ (fun r : X → X => r x) ⁻¹' K x := by
        rintro _ ⟨g, rfl⟩
        exact subset_closure (mem_range_self g)
      exact closure_minimal hs (isClosed_closure.preimage (continuous_apply x)) hp
  refine ⟨hmul, fun q _ => hr q, hc, ?_⟩
  rintro ⟨x, hx⟩
  constructor
  · intro h
    have he : closure (range (fun g => a g x)) = univ :=
      eq_univ_iff_forall.mpr hx
    rw [← he]
    exact hc.mp h x
  · intro h
    exact hc.mpr fun y => h.of_isClosed_subset isClosed_closure (subset_univ _)

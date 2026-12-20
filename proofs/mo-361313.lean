import OMAStatements.S_mo_361313

/-! Coordinate evaluation detects orbit closures, and Tychonoff's theorem
gives compactness once every orbit closure is compact. -/

open Set

theorem OMA.solution : type_of% @OMA.S_mo_361313.main := by
  intro G X _ _ _ a ha hmul
  let E : Set (X → X) := closure (range a)
  have hright (q : X → X) : Continuous (fun p : X → X => p ∘ q) :=
    continuous_pi fun x => continuous_apply (q x)
  have hcompact : IsCompact E ↔ ∀ x, IsCompact (closure (range fun g => a g x)) := by
    constructor
    · intro hE x
      have hi := hE.image (continuous_apply x : Continuous (fun p : X → X => p x))
      apply hi.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hi.isClosed
      rintro _ ⟨g, rfl⟩
      exact ⟨a g, subset_closure ⟨g, rfl⟩, rfl⟩
    · intro h
      apply (isCompact_pi_infinite h).of_isClosed_subset isClosed_closure
      intro p hp x
      have hm : MapsTo (fun q : X → X => q x) (range a) (range fun g => a g x) := by
        rintro _ ⟨g, rfl⟩
        exact ⟨g, rfl⟩
      exact hm.closure (continuous_apply x) hp
  refine ⟨?_, fun q _ => hright q, hcompact, ?_⟩
  · intro p hp q hq
    have hr : MapsTo (fun u : X → X => u ∘ q) (range a) E := by
      rintro _ ⟨g, rfl⟩
      have hl : MapsTo (fun u : X → X => a g ∘ u) (range a) (range a) := by
        rintro _ ⟨k, rfl⟩
        exact ⟨g * k, hmul g k⟩
      exact hl.closure (continuous_pi fun x => (ha g).comp (continuous_apply x)) hq
    exact hr.closure_left (hright q) isClosed_closure hp
  · rintro ⟨x, hx⟩
    constructor
    · intro hE
      simpa only [hx.closure_range] using hcompact.mp hE x
    · intro hX
      exact hcompact.mpr fun _ => hX.of_isClosed_subset isClosed_closure (subset_univ _)

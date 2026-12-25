import OMAStatements.S_mo_337684

/-!
Source: https://mathoverflow.net/questions/337684
Credit: @Kay0k1

Finite disjoint union of rational points, degree zero: extension by zero identifies functions on the tube components with the kernel of restriction to the complement. No positive-dimensional dagger comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337684.main := by
  intro I K _ _ s _
  let e : (s → K) → I → K := fun f i => if h : i ∈ s then f ⟨i,h⟩ else 0
  have r (f : s → K) (i : s) : e f i = f i := by simp [e, i.property]
  refine ⟨e, ?_, r, ?_⟩
  · intro f g h
    funext i
    rw [← r f i, ← r g i, h]
  · ext g
    constructor
    · rintro ⟨f,rfl⟩ i hi
      simp [e, hi]
    · intro hg
      refine ⟨fun i => g i, ?_⟩
      funext i
      by_cases hi : i ∈ s
      · simp [e, hi]
      · simp [e, hi, hg i hi]

import OMAStatements.S_mo_273249

/-!
Source: https://mathoverflow.net/questions/273249
Credit: @Kay0k1

Abstract reconstruction up to isomorphism: on any family where isomorphic fundamental groups force equivalent curves, every invariant constant on equivalent curves factors through group isomorphism classes on the realized image. Applies to the isomorphism class of the differential sheaf with its curve, not an effective algorithm or proof of anabelian rigidity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273249.main := by
  intro C G W π ω iso s rigid inv q
  let f : Set.range q → W := fun z => ω (Classical.choose z.property)
  refine ⟨f, ?_, ?_⟩
  · intro x
    apply inv
    apply rigid
    exact Quotient.exact (Classical.choose_spec (show q x ∈ Set.range q from ⟨x, rfl⟩))
  · intro g hg
    funext z
    let x := Classical.choose z.property
    have e : (⟨q x, x, rfl⟩ : Set.range q) = z := Subtype.ext (Classical.choose_spec z.property)
    exact (congrArg g e.symm).trans (hg x)

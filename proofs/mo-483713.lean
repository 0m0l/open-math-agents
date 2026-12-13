import OMAStatements.S_mo_483713

open Polynomial

private theorem transcendental_of_polynomial_embedding
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : Polynomial R →ₐ[R] A) (hf : Function.Injective f) : Algebra.Transcendental R A := by
  have heval : f = aeval (f X) :=
    algHom_ext (aeval_X _).symm
  refine ⟨⟨f X, transcendental_iff_injective.mpr ?_⟩⟩
  rwa [← heval]

/-- Apply Jz Pan's Mathlib theorem after taking the image of the indeterminate in each algebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_483713.main := by
  rintro R _ A _ B _ _ _ _ _ ⟨f, hf⟩ hB
  obtain ⟨g, hg⟩ := hB
  have : Algebra.Transcendental R A := transcendental_of_polynomial_embedding f hf
  have : Algebra.Transcendental R B := transcendental_of_polynomial_embedding g hg
  exact Algebra.TensorProduct.not_isField_of_transcendental R A B

import OMAStatements.S_mo_290316

/-!
Source: https://mathoverflow.net/questions/290316
Credit: @Kay0k1

Discrete abelian infinite loop spaces, degree-zero integral model. A group map induces a multiplicative augmented map on integral monoid algebras, with augmentation given by the trivial character. No simplicial spectrum realization.
-/

open OMA.S_mo_290316

theorem OMA.solution : type_of% @OMA.S_mo_290316.main := by
  intro A B _ _ f
  refine ⟨MonoidAlgebra.lift ℤ _ A ((MonoidAlgebra.of ℤ B).comp f), ?_, ?_⟩
  · intro a
    simp
  · ext a
    simp

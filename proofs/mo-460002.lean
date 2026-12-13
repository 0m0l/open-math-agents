import OMAStatements.S_mo_460002

/-!
Proof: Mathlib's `Matrix.circulant_mul` (the product of circulant matrices is the circulant of
`circulant v *ᵥ w`) and `Matrix.circulant_mul_comm` (circulant matrices over a commutative ring
commute), for the index group `Fin (n + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_460002.main := by
  intro p n _ v w
  exact ⟨Matrix.circulant_mul v w, Matrix.circulant_mul_comm v w⟩

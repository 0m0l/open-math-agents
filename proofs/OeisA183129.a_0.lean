import FormalConjectures.OEIS.«183129»

/-! The degree-zero summand gives the constant coefficient, as in the merged A181076 proof. -/

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_0 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop

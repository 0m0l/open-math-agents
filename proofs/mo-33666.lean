import OMAStatements.S_mo_33666

open OMA.S_mo_33666

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_33666.main := by
  intro K _ _ _ n U V W _ _ _
  haveI : Invertible (Nat.card (Matrix.GeneralLinearGroup (Fin n) K) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := FDRep.scalar_product_char_eq_finrank_equivariant U (V ⊗ W)
  rw [← h, Nat.card_eq_fintype_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [FDRep.char_tensor, Pi.mul_apply]

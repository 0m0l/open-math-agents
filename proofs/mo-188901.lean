import OMAStatements.S_mo_188901

/-!
Source: https://mathoverflow.net/questions/188901
Credit: @Kay0k1

Point-count zeta via a split Severi-Brauer conic fiber at each finite-field point. Dividing out the projective-line count recovers the ordinary local zeta coefficients. Assumes fiber charts, not global splitting or a derived equivalence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_188901.main := by
  intro Y C F _ _ _ _ π h
  classical
  let e : C ≃ Y × Option F :=
    (Equiv.sigmaFiberEquiv π).symm.trans
      ((Equiv.sigmaCongrRight fun y => Classical.choice (h y)).trans
        (Equiv.sigmaEquivProd Y (Option F)))
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_option,
    Nat.mul_div_cancel _ (Nat.succ_pos _)]

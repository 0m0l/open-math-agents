import OMAStatements.S_mo_158429

open OMA.S_mo_158429
open CategoryTheory


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158429.main) := by
  intro h
  let G := ULift (Multiplicative (ZMod 2))
  letI : IsCyclic G := isCyclic_of_surjective
    (MulEquiv.ulift.symm : Multiplicative (ZMod 2) ≃* G)
    MulEquiv.ulift.symm.surjective
  have he := congrFun (h G) (SingleObj.star Unit)
  change (Fintype.card Unit : ℚ) / (Fintype.card G : ℚ) * 1 = 1 at he
  have hc : Fintype.card G = 2 := by
    dsimp [G]
    rw [Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
  rw [hc, Fintype.card_unit] at he
  norm_num at he

import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1
import Mathlib

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R1.H1 := fun n hn L ⟨G, _, f, g, h, hfg⟩ => by
  have : Finite G := .of_equiv _ f
  obtain ⟨k, hk⟩ : Odd (Nat.card G) := by rwa [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]
  have S (x : G) : x = (x * x) ^ (k + 1) := by
    rw [← sq, ← pow_mul, show 2 * (k + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one', one_mul]
  refine ⟨Fin.castLE (n.sub_le 1), fun i => g.symm (f (Fin.castLE (n.sub_le 1) i)), Fin.castLE_injective _, fun a b e => Fin.castLE_injective _ (f.injective (g.symm.injective e)), fun a b e => Fin.castLE_injective (n.sub_le 1) (f.injective ?_)⟩
  have := congrArg h e
  simp only [hfg, Equiv.apply_symm_apply] at this
  rw [S (f _), this, ← S]

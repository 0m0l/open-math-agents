import OMAStatements.S_mo_391272
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_391272.main := by
  intro d L I hdeg hev n k
  have hinj : Set.InjOn (fun i : Fin (d + 1) => -((i.val + 1 : ℕ) : ℚ)) (Finset.univ : Finset (Fin (d + 1))) := by
    intro i _ j _ hij
    simp only [neg_inj, Nat.cast_inj] at hij
    exact Fin.ext (by omega)
  have hdeg' : L.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (degree_le_natDegree).trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le hdeg
  have hL := Lagrange.eq_interpolate_of_eval_eq (r := fun i : Fin (d + 1) => (-1 : ℚ) ^ d * I (i.val + 1))
    hinj hdeg' (fun i _ => hev (i.val + 1) (Nat.succ_pos _))
  rw [← hL, ← X_pow_dvd_iff]
  have hX : taylor (-(n : ℚ)) (X - C (-(n : ℚ))) = X := by
    rw [map_sub, taylor_X, taylor_C]; ring
  rw [← map_dvd_iff (taylorEquiv (-(n : ℚ))), map_pow]
  show (taylor (-(n : ℚ)) (X - C (-(n : ℚ)))) ^ k ∣ taylor (-(n : ℚ)) L ↔ _
  rw [hX]

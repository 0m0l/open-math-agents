import OMAStatements.S_mo_390387
import Mathlib

-- Problem: mo-390387
-- Upstream: https://mathoverflow.net/questions/390387
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_390387
open OMA.S_mo_390387

lemma shiftVal {n : Nat} (i : Fin (n + 1)) :
    (cycShift i).val = if i.val = n then 0 else i.val + 1 := by
  change (i.val + 1) % (n + 1) = _
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma divides (n : Nat) : orderCyclic n ∣ orderSym n := by
  cases n with
  | zero => exact one_dvd _
  | succ n => exact dvd_mul_right (n + 2) (orderSym n)

end OMA.Aux_mo_390387

open OMA.S_mo_390387 OMA.Aux_mo_390387

theorem OMA.solution : type_of% @OMA.S_mo_390387.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      simp only [cycIter, cycShift, Nat.mod_add_mod, Nat.add_assoc]
    · apply Fin.ext
      simp only [cycIter, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm b a]
    · apply Fin.ext
      simp only [cycIter, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · intro j
      apply Fin.ext
      simp only [shiftVal, coface, apply_ite Fin.val]
      split_ifs <;> omega
    · apply Fin.ext
      simp only [shiftVal, coface, apply_ite Fin.val]
      split_ifs <;> omega
  · intro n i
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext
      simp only [reflOp]
      omega
    · apply Fin.ext
      simp only [reflOp, shiftVal]
      split_ifs <;> omega
    · intro j
      apply Fin.ext
      by_cases h : i.val < j.val <;> by_cases k : n - i.val < n + 1 - j.val <;>
        simp only [reflOp, coface, h, k, if_true, if_false] <;> omega
    · intro j k
      apply Fin.ext
      unfold codeg
      by_cases h : k.val ≤ j.val <;> by_cases l : (reflOp k).val ≤ (reflOp j).val <;>
        simp only [dif_pos, h, l, dite_false] <;>
        simp only [reflOp] at * <;> omega
  · intro S G ms es mg eg s g as hs ag hg ss gs sg gg he hf
    constructor
    · intro x y z
      simp only [zsMul, as, ag, ss, gs, sg, gg]
    · intro x
      simp only [zsMul, (he _).1, (he _).2, (hf _).1, (hf _).2,
        (hs _).1, (hs _).2, (hg _).1, (hg _).2, Prod.mk.eta, and_self]
  · intro n
    refine ⟨rfl, divides n, dvd_mul_left _ _, ?_⟩
    exact mul_dvd_mul (dvd_pow_self 2 (Nat.succ_ne_zero n)) (divides n)

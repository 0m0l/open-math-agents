import OMAStatements.S_oeis_a290650
import Mathlib

open OMA.S_oeis_a290650

-- Shortening of the bounded-tail argument in the existing A290650 proof.
theorem OMA.solution : type_of% @OMA.S_oeis_a290650.main := by
  intro B
  by_contra! h
  have pos (i) : 0 < term i := by induction i <;> grind [term, Nat.mul_pos]
  refine not_strictAnti_of_wellFoundedLT (fun i => term (B + i))
    (strictAnti_nat_of_succ_lt fun i => ?_)
  have := pos (B + i)
  have hb := h (B + i + 1)
  change term (B + i + 1) < _
  rw [term] at hb ⊢
  split at hb <;> first | grind | nlinarith

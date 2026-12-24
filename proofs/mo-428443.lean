import OMAStatements.S_mo_428443

/-!
Source: https://mathoverflow.net/questions/428443
Credit: @Kay0k1

Rigid threefold obstruction at the Hodge-number level. A positive diagonal h11 cannot exchange with zero h21 within the positive class. On rank two, a nilpotent logarithm with fourth power zero cannot have nonzero cube (given its quadratic Cayley-Hamilton relation). No geometric realization asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_428443.main := by
  intro h k hh hk
  refine ⟨by omega, ?_⟩
  intro N hn a b e
  have t : N ^ 3 = a • N ^ 2 + b • N := by
    rw [pow_succ N 2, e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, e]
  have u := congrArg (fun M => M * N) t
  change N ^ 3 * N = (a • N ^ 2 + b • N) * N at u
  rw [← pow_succ, hn, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_succ, ← pow_two] at u
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at t u
    by_cases ha : a = 0
    · simpa [ha] using t
    exact (smul_eq_zero.mp u.symm).resolve_left ha
  have v := congrArg (fun M => M * N) u
  change (0 : Matrix (Fin 2) (Fin 2) ℂ) * N = (a • N ^ 3 + b • N ^ 2) * N at v
  rw [zero_mul, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_succ, hn, smul_zero, zero_add, ← pow_succ] at v
  exact (smul_eq_zero.mp v.symm).resolve_left hb

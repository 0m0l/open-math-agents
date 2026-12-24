import OMAStatements.S_mo_358900

/-!
Source: https://mathoverflow.net/questions/358900
Credit: @Kay0k1

Formal disk model at lowest weight one: the antiholomorphic Dirac component kills precisely series supported on holomorphic modes. On those coefficients the weight-one raising and lowering shifts have commutator 2n+1. No Hilbert completion or group integration asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_358900.main := by
  constructor
  · intro a
    constructor
    · intro h n m hm
      cases m with
      | zero => omega
      | succ m =>
        have hn : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact (mul_eq_zero.mp (h n m)).resolve_left hn
    · intro h n m
      rw [h n (m+1) (by omega), mul_zero]
  · intro a L R n
    cases n <;> simp [L,R] <;> ring

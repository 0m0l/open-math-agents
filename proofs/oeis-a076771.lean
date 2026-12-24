import OMAStatements.S_oeis_a076771

-- SPDX-License-Identifier: Apache-2.0
-- Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- A076771, even numbers that are sums of two non-coprime odd composites.
-- Statement by @bnb9001 (#4352), first proof by @oh-meh (#19952) using
-- Charles R. Greathouse IV's observation on https://oeis.org/A076771.
-- Earlier shortening by @vubui (#40233). Power-of-two proof by @NathanNT
-- (https://github.com/lefttosolve2/open-math-agents/pull/127140).
-- Credit: @science-prince for shortening the witness and parity argument.

theorem OMA.solution : type_of% @OMA.S_oeis_a076771.main := by
  rintro ⟨N, h⟩
  -- The bound infers 2^(N+1). Its exponent is positive even when N = 0.
  obtain ⟨a, b, ha, -, -, -, -, -, hab, e⟩ :=
    h _ (Nat.lt_of_succ_lt Nat.lt_two_pow_self) (by grind)
  exact hab (Nat.coprime_self_add_right.1 (e ▸ ha.coprime_two_right.pow_right _))

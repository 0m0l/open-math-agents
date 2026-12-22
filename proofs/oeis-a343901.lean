import OMAStatements.S_oeis_a343901

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2f33a8829816a0892b4861bc0c9270cd6e3c941/proofs/oeis-a343901.lean#L3-L7 (via LTS Wiki)
-- Every such prime is at most φ(n) + 1, and 2 always qualifies.
theorem OMA.solution : type_of% @OMA.S_oeis_a343901.main := fun n hn =>
  (Set.ncard_pos ((Set.finite_Iic _).subset fun p hp =>
    Nat.le_add_of_sub_le (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hp.2))).2
    ⟨2, Nat.prime_two, one_dvd _⟩

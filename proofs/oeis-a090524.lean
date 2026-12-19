import OMAStatements.S_oeis_a090524

open OMA.S_oeis_a090524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090524.main := fun n hn => by
  have := (Nat.factorial_le hn).trans' (by decide : 4 ≤ Nat.factorial 3)
  obtain ⟨p, hp, _, _⟩ := Nat.exists_prime_lt_and_le_two_mul (n.factorial / 4) (by omega)
  have := (Nat.le_div_iff_mul_le hp.pos).2 (by omega : 2 * p ≤ n.factorial)
  have := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega : n.factorial < 4 * p)
  have h := Nat.sInf_mem (s := {p | p.Prime ∧ (n.factorial / p).Prime})
    ⟨p, hp, by interval_cases n.factorial / p <;> decide⟩
  rw [a, a090523, if_neg h.1.ne_zero]
  exact h.2.ne_zero

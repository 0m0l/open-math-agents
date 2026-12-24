import OMAStatements.S_oeis_a054271

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a054271.main) := fun h =>
  h 36 (by decide) (by decide) (by decide) ((Set.finite_le_nat 7).subset fun p ⟨_, _, hp, _⟩ => by
    change (p ^ 2 - 6 ^ 2).Prime at hp
    rw [Nat.sq_sub_sq, Nat.prime_mul_iff] at hp
    change p ≤ 7
    omega)

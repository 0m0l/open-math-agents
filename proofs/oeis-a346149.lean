import OMAStatements.S_oeis_a346149

def n := 951606924227890904759488566726512397343902
def m := 475801894518721986382778359349702743105555

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a346149.main) := by
  intro h
  have ⟨k, _, hp⟩ := h n (by decide) (by decide)
  have : m < n ∧ m ≠ 0 := by decide
  have : _ = 1 := Nat.coprime_of_lt_prime this.2 (by omega) hp
  rw [← k.mod_add_div 84, pow_add, pow_mul, (((((by decide : n ^ 84 ≡ 1 [MOD m]).pow _).mul_left _).add rfl).add rfl).gcd_eq, one_pow, mul_one] at this
  exact (by decide +kernel : ∀ r < 84, (n ^ r + n + 1).gcd m ≠ 1) _ (by omega) this

import OMAStatements.S_oeis_a388275
open OMA.S_oeis_a388275 ArithmeticFunction
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388275.main) := fun h => by
  have s : sigma 1 5168315881 = 5584589829 := by
    rw [show 5168315881 = 29 ^ 2 * (37 ^ 2 * 67 ^ 2) by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide), isMultiplicative_sigma.map_mul_of_coprime (by decide)]
    decide +kernel
  have := h 5168315881 ⟨by decide, by rw [s]; decide +kernel⟩ ⟨by decide, fun p hp d => by
    have := Nat.mem_primeFactors.2 ⟨hp, d, by decide⟩
    rw [show Nat.primeFactors 5168315881 = {29, 37, 67} by decide +kernel] at this
    fin_cases this <;> decide⟩
  omega


import OMAStatements.S_oeis_a372313

/-!
# Rows of A372313 that end in 33

Source: OEIS A372313, conjectured by Ali Sada.
Proof by @DomTheDeveloper.
-/

open OMA.S_oeis_a372313

-- Induction from k = 1; the next argument is 2*(2y+1), whose 2-adic factorization is 1, so transform gives 4(2y+1)+1.
theorem OMA.solution : type_of% @OMA.S_oeis_a372313.main := fun n _ h => Nat.le_induction h fun k _ _ => by
  rcases k with _ | k
  omega
  simp only [entry] at *
  generalize hx : entry n (k+1) + (2*n-1) = x
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * (2 * y + 1) := ⟨x / 4, by omega⟩
  simp [transform, Nat.prime_two.factorization, Nat.factorization_eq_zero_of_remainder]
  omega

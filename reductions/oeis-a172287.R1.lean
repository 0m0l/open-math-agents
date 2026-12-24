import OMAStatements.S_oeis_a172287

/-!
# A172287 via counts on dyadic intervals

Source: https://oeis.org/A172287
Credit: @tyagishubham177

This develops the earlier desk observation about sieving out prime triples.
Count a prime once if either shifted value is prime, even if both are.
It suffices for these counts to exceed every constant multiple of the
three-form sieve scale on arbitrarily late blocks. No asymptotic formula
or lower bound for either individual pair on every block is required.
-/

namespace OMA.R_oeis_a172287_R1

/-- Pair counts exceed the triple scale along a subsequence. -/
def H1 : Prop :=
  ∀ C B : ℕ, ∃ n : ℕ, B < 2 ^ n ∧
    C * 2 ^ n < n ^ 3 * ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
      (fun p : ℕ => p.Prime ∧ ((2 * p - 3).Prime ∨ (3 * p - 2).Prime))).card

/-- Uniform upper bound for the three simultaneous primality conditions. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    n ^ 3 * ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
      (fun p : ℕ => p.Prime ∧ (2 * p - 3).Prime ∧ (3 * p - 2).Prime)).card ≤ C * 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a172287.main := by
  intro hpairs htriples hfinite
  change Set.Finite OMA.S_oeis_a172287.a172287Set at hfinite
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  obtain ⟨C, hC⟩ := htriples
  obtain ⟨n, hn, hlarge⟩ := hpairs C B
  -- Above B every pair would have to be a triple.
  refine (not_lt_of_ge (le_trans ?_ (hC n))) hlarge
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hblock, hprime, heither⟩ := Finset.mem_filter.mp hp
  have hout : p ∉ OMA.S_oeis_a172287.a172287Set := by
    intro hmem
    exact (not_lt_of_ge (hB hmem)) (lt_of_lt_of_le hn (Finset.mem_Ico.mp hblock).1)
  refine Finset.mem_filter.mpr ⟨hblock, hprime, ?_⟩
  rcases heither with h | h
  · refine ⟨h, ?_⟩
    by_contra hno
    exact hout ⟨hprime, Or.inl ⟨h, hno⟩⟩
  · refine ⟨?_, h⟩
    by_contra hno
    exact hout ⟨hprime, Or.inr ⟨h, hno⟩⟩

end OMA.R_oeis_a172287_R1

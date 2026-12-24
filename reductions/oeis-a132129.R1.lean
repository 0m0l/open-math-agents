import OMAStatements.S_oeis_a132129

-- Reduction oeis-a132129.R1 of A132129: Largest prime with distinct digits when written in base n.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the open core (existence of an (n-1)-digit distinct-digit prime in every base n > 3).
-- H2 is the elementary upper bound (a number using all n base-n digits has digit sum n(n-1)/2,
-- so it shares the factor gcd(n(n-1)/2, n-1) >= 2 with n-1 and cannot be prime).
-- main builds the greatest element as the supremum of the (bounded) set.

namespace OMA.R_oeis_a132129_R1

/-- Open core: in every base `n > 3` some prime has `n - 1` pairwise distinct digits. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → ∃ p : ℕ, p.Prime ∧ (Nat.digits n p).Nodup ∧
  (Nat.digits n p).length = n - 1

/-- Upper bound: a prime with pairwise distinct base-`n` digits has at most `n - 1` digits. -/
def H2 : Prop := ∀ n p : ℕ, 3 < n → p.Prime → (Nat.digits n p).Nodup →
  (Nat.digits n p).length ≤ n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132129.main := by
  intro h1 h2 n hn
  obtain ⟨p0, hp0, hnd0, hl0⟩ := h1 n hn
  have hbdd : BddAbove (OMA.S_oeis_a132129.DistinctDigitPrimes n) := by
    refine ⟨n ^ (n - 1), fun p hp => ?_⟩
    have := Nat.lt_base_pow_length_digits (b := n) (m := p) (by omega)
    have hl := h2 n p hn hp.1 hp.2
    exact (lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl)).le
  have hne : (OMA.S_oeis_a132129.DistinctDigitPrimes n).Nonempty := ⟨p0, hp0, hnd0⟩
  have hmem := Nat.sSup_mem hne hbdd
  refine ⟨sSup (OMA.S_oeis_a132129.DistinctDigitPrimes n),
    ⟨hmem, fun q hq => le_csSup hbdd hq⟩, ?_⟩
  apply le_antisymm (h2 n _ hn hmem.1 hmem.2)
  rw [← hl0]
  exact Nat.le_length_digits_le n p0 _ (le_csSup hbdd ⟨hp0, hnd0⟩)

end OMA.R_oeis_a132129_R1

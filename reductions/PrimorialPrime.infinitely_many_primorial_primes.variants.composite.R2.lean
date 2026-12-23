import FormalConjectures.Wikipedia.PrimorialPrime

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.variants.composite.R2 of Infinitude of primorial primes — composite

/-!
# Composite primorial neighbours from the failure of twin primality

For each index `n` the two neighbours `p_n# - 1` and `p_n# + 1` of the primorial are both
of the required form. If they are not both prime, one of them is composite as soon as it
exceeds `1`. So the target follows from two facts of a different nature:

* `H1` (the open core): for arbitrarily large `n`, the pair `(p_n# - 1, p_n# + 1)` is not a
  pair of twin primes. This is stated with a witness `q = p_n# - 1` and no subtraction.
* `H2` (elementary growth): `2 ^ n ≤ p_n#`, which makes the composite neighbour larger than
  any given bound and larger than `1`.

`main` does the bookkeeping: it picks the composite neighbour and checks its size.
Unlike the reduction R1, no divisibility by a specific prime is asked for.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2

/-- For arbitrarily large `n`, the neighbours `p_n# - 1` and `p_n# + 1` are not twin primes. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial n

/-- The `n`-th primorial is at least `2 ^ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ^ n ≤ Nat.kthPrimorial n

theorem main : H1 → H2 → type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite := by
  intro hnot hgrow
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hBn, htwin⟩ := hnot (B + 2)
  have hP : n < Nat.kthPrimorial n := lt_of_lt_of_le Nat.lt_two_pow_self (hgrow n)
  by_cases hplus : (Nat.kthPrimorial n + 1).Prime
  · refine ⟨Nat.kthPrimorial n - 1, ⟨⟨by omega, fun hminus => htwin ⟨Nat.kthPrimorial n - 1, hminus, ?_, by omega⟩⟩,
      n, Or.inr (by omega)⟩, by omega⟩
    have he : Nat.kthPrimorial n - 1 + 2 = Nat.kthPrimorial n + 1 := by omega
    rw [he]
    exact hplus
  · exact ⟨Nat.kthPrimorial n + 1, ⟨⟨by omega, hplus⟩, n,
      Or.inl (PrimorialPrime.euclid_eq_kthPrimorial_add_one n).symm⟩, by omega⟩

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2

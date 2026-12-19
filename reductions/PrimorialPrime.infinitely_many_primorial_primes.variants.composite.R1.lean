import FormalConjectures.Wikipedia.PrimorialPrime

/-!
# A residue criterion for composite primorial neighbors

A prime dividing one of the two neighbors of its preceding primorial is a proper
divisor when the prime exceeds five. Arbitrarily large primes with this
property therefore give infinitely many composite Euclid or Kummer numbers.
-/

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.variants.composite.R1 of Infinitude of primorial primes — composite
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1

open scoped BigOperators

/-- For arbitrarily large primes, the product of all smaller primes has residue ±1. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ 5 < q ∧ B < q ∧
    let P := ∏ p ∈ (Finset.range q).filter Nat.Prime, p
    P % q = 1 ∨ P % q = q - 1

/-- Beyond 5, a prime is strictly below the preceding primorial minus one. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 5 < q → q < (∏ p ∈ (Finset.range q).filter Nat.Prime, p) - 1

private lemma prime_product_eq_kthPrimorial {q : ℕ} (hq : q.Prime) :
    (∏ p ∈ (Finset.range q).filter Nat.Prime, p) = Nat.kthPrimorial (Nat.count Nat.Prime q) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hqindex := Nat.nth_count hq
  have hset : (Finset.range q).filter Nat.Prime =
      (Finset.range (Nat.count Nat.Prime q)).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hpq, hp⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
      exact hmono.lt_iff_lt.mp (by rwa [Nat.nth_count hp, hqindex])
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hqindex ▸ hmono hi, Nat.prime_nth_prime i⟩
  rw [hset, Nat.kthPrimorial, Finset.prod_image]
  exact fun _ _ _ _ he => hmono.injective he

private lemma composite_of_proper_prime_dvd {q m : ℕ}
    (hq : q.Prime) (hqm : q < m) (hdvd : q ∣ m) : m.Composite :=
  ⟨by have := hq.two_le; omega,
    fun hm => (ne_of_lt hqm) ((Nat.prime_dvd_prime_iff_eq hq hm).mp hdvd)⟩

theorem main : H1 → H2 → type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite := by
  intro hresidue hbound
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨q, hq, hq5, hBq, hres⟩ := hresidue B
  let P := ∏ p ∈ (Finset.range q).filter Nat.Prime, p
  let n := Nat.count Nat.Prime q
  have hP : P = Nat.kthPrimorial n := prime_product_eq_kthPrimorial hq
  have hsize : q < P - 1 := hbound q hq hq5
  change P % q = 1 ∨ P % q = q - 1 at hres
  rcases hres with hminus | hplus
  · have hdvd : q ∣ P - 1 := by
      have hdvd : q ∣ P - P % q := Nat.dvd_sub_mod P
      simpa only [hminus] using hdvd
    refine ⟨P - 1, ⟨composite_of_proper_prime_dvd hq hsize hdvd, n, Or.inr ?_⟩,
      hBq.trans hsize⟩
    omega
  · have hsize' : q < P + 1 := by omega
    have hdvd : q ∣ P + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hplus, Nat.mod_eq_of_lt (show 1 < q by omega),
        show q - 1 + 1 = q by omega, Nat.mod_self]
    refine ⟨P + 1, ⟨composite_of_proper_prime_dvd hq hsize' hdvd, n, Or.inl ?_⟩,
      hBq.trans hsize'⟩
    rw [PrimorialPrime.euclid_eq_kthPrimorial_add_one, hP]

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1

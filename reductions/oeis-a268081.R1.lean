import OMAStatements.S_oeis_a268081

-- Reduction oeis-a268081.R1 of A268081: Least positive integer k such that 3^n-1 and k^n-1 are relatively prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a268081_R1

/-- Eventually at most half the prime exponents in each dyadic interval
have a common prime factor at most one hundred times the exponent. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let primes := (Finset.Icc N (2 * N)).filter Nat.Prime
    2 * (primes.filter fun n =>
      Nat.gcd (3 ^ n - 1) (2 ^ n - 1) ≠ 1 ∧
        (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac ≤ 100 * n).card ≤ primes.card

/-- In arbitrarily late dyadic intervals, strictly fewer than half of the
prime exponents have a nontrivial gcd whose least prime factor is large. -/
def H2 : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀,
    let primes := (Finset.Icc N (2 * N)).filter Nat.Prime
    2 * (primes.filter fun n =>
      Nat.gcd (3 ^ n - 1) (2 ^ n - 1) ≠ 1 ∧
        100 * n < (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac).card < primes.card

private lemma least_eq_two {n : ℕ} (hn : 1 ≤ n)
    (hg : Nat.gcd (3 ^ n - 1) (2 ^ n - 1) = 1) : OMA.S_oeis_a268081.a n = 2 := by
  let candidates : Set ℕ := {k | 0 < k ∧ Nat.gcd (3 ^ n - 1) (k ^ n - 1) = 1}
  change sInf candidates = 2
  have htwo : 2 ∈ candidates := ⟨by decide, hg⟩
  have hle := Nat.sInf_le htwo
  have hmem := Nat.sInf_mem ⟨2, htwo⟩
  have hpos : 0 < sInf candidates := hmem.1
  rcases (show sInf candidates = 1 ∨ sInf candidates = 2 by omega) with h | h
  · rw [h] at hmem
    have hsub : 3 ^ n - 1 = 1 := by simpa using hmem.2
    have hpow : 3 ≤ 3 ^ n := le_self_pow (by decide : 1 ≤ (3 : ℕ)) (by omega : n ≠ 0)
    omega
  · exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268081.main := by
  rintro ⟨N₀, hsmall⟩ hlarge
  refine Set.infinite_of_forall_exists_gt ?_
  intro bound
  obtain ⟨N, hN, hlarge⟩ := hlarge (max N₀ (bound + 1))
  let primes := (Finset.Icc N (2 * N)).filter Nat.Prime
  let small := primes.filter fun n =>
    Nat.gcd (3 ^ n - 1) (2 ^ n - 1) ≠ 1 ∧
      (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac ≤ 100 * n
  let large := primes.filter fun n =>
    Nat.gcd (3 ^ n - 1) (2 ^ n - 1) ≠ 1 ∧
      100 * n < (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac
  have hs : 2 * small.card ≤ primes.card := hsmall N ((le_max_left _ _).trans hN)
  have hl : 2 * large.card < primes.card := hlarge
  have hcard : (small ∪ large).card < primes.card := by
    have hsum := Finset.card_union_le small large
    omega
  obtain ⟨n, hn, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hNn : N ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hbound : bound < n := by
    have h : bound + 1 ≤ max N₀ (bound + 1) := le_max_right _ _
    omega
  have hgcd : Nat.gcd (3 ^ n - 1) (2 ^ n - 1) = 1 := by
    by_contra hbad
    apply hgood
    rcases le_or_gt (Nat.gcd (3 ^ n - 1) (2 ^ n - 1)).minFac (100 * n) with ht | ht
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hbad, ht⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hbad, ht⟩)
  have hpos : 1 ≤ n := by omega
  exact ⟨n, ⟨hpos, least_eq_two hpos hgcd⟩, hbound⟩

end OMA.R_oeis_a268081_R1

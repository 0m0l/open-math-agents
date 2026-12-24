import OMAStatements.S_oeis_a305398

-- Reduction oeis-a305398.R1 of A305398: with p = A073918(n), the least prime such that p - 1 is
-- squarefree with exactly n prime factors, a(n) is the index of the least prime not dividing p - 1;
-- the target says a(n) tends to infinity.
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write P(k) for the product of the first k primes. What is proved here, with no gaps:
-- (a) A product of k distinct primes is at least P(k).
-- (b) If m is not 0, m has exactly n distinct prime factors and the prime q does not divide m,
--     then P(n + 1) is at most q * m. (Squarefreeness is not needed for this bound.)
-- (c) So if C * (A073918(n) - 1) < P(n + 1), every prime q at most C divides A073918(n) - 1.
--     Given H1 (A073918(n) is a real prime for all large n) and H2 (this holds for every C
--     and all large n), the least prime not dividing A073918(n) - 1 exceeds any bound,
--     so its index a(n) tends to infinity.
-- What is left:
-- H1: for all large n there is a prime p with p - 1 squarefree with exactly n prime factors.
--     The target implies H1 (if no such prime exists, sInf of the empty set is 0 and a(n) = 0).
-- H2: (A073918(n) - 1) / P(n + 1) tends to 0, written as: for every C, C * (A073918(n) - 1) is
--     below P(n + 1) for all large n. Since P(n + 1) / P(n) is the (n + 1)-th prime, this says that
--     A073918(n) - 1 exceeds P(n) by a factor that is small compared with that prime.

namespace OMA.R_oeis_a305398_R1

/-- For all large n some prime p has p - 1 squarefree with exactly n prime factors. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = n

/-- For every C, C * (A073918(n) - 1) is less than the product of the first n + 1 primes
for all large n. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    C * (OMA.S_oeis_a305398.A073918 n - 1) <
      ∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i

/-- A product of k distinct primes is at least the product of the first k primes. -/
theorem prod_nth_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ i ∈ Finset.range s.card, Nat.nth Nat.Prime i ≤ ∏ p ∈ s, p := by
  revert hs
  refine Finset.induction_on_max s ?_ ?_
  · intro _
    simp
  · intro a s hlt ih hs
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.card_insert_of_notMem ha, Finset.prod_range_succ, Finset.prod_insert ha]
    have hcard : s.card < Nat.count Nat.Prime (a + 1) := by
      rw [Nat.count_eq_card_filter_range]
      calc s.card < (insert a s).card := by
            rw [Finset.card_insert_of_notMem ha]
            omega
        _ ≤ _ := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hs x hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · have := hlt x hx
            omega
    have hnth : Nat.nth Nat.Prime s.card < a + 1 := Nat.nth_lt_of_lt_count hcard
    rw [mul_comm a]
    exact Nat.mul_le_mul (ih hs') (by omega)

/-- If m is not 0, has exactly n prime factors and the prime q does not divide m, then the product of
the first n + 1 primes is at most q * m. -/
theorem prod_nth_le_mul (m n q : ℕ) (hm : m ≠ 0) (hc : m.primeFactors.card = n)
    (hq : q.Prime) (hqm : ¬ q ∣ m) :
    ∏ i ∈ Finset.range (n + 1), Nat.nth Nat.Prime i ≤ q * m := by
  have hnot : q ∉ m.primeFactors := fun h => hqm (Nat.dvd_of_mem_primeFactors h)
  have hs : ∀ p ∈ insert q m.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq
    · exact Nat.prime_of_mem_primeFactors hp
  have h1 := prod_nth_le (insert q m.primeFactors) hs
  rw [Finset.card_insert_of_notMem hnot, hc, Finset.prod_insert hnot] at h1
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  exact le_trans h1 (Nat.mul_le_mul_left q h2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305398.main := by
  intro h1 h2
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2 (Nat.nth Nat.Prime M)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hA : OMA.S_oeis_a305398.A073918 n ∈
      {p : ℕ | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = n} :=
    Nat.sInf_mem (hN1 n hn1)
  obtain ⟨hp, -, hc⟩ := hA
  have hbound := hN2 n hn2
  set p := OMA.S_oeis_a305398.A073918 n with hpdef
  have hp2 := hp.two_le
  have hm : p - 1 ≠ 0 := by omega
  have hdvd : ∀ q : ℕ, q.Prime → q ≤ Nat.nth Nat.Prime M → q ∣ p - 1 := by
    intro q hq hqB
    by_contra hqm
    have hle := prod_nth_le_mul (p - 1) n q hm hc hq hqm
    have : q * (p - 1) ≤ Nat.nth Nat.Prime M * (p - 1) := Nat.mul_le_mul_right _ hqB
    omega
  have hT : {q : ℕ | q.Prime ∧ ¬ q ∣ (p - 1)}.Nonempty := by
    obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes p
    refine ⟨q, hq, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hr := Nat.sInf_mem hT
  obtain ⟨hrp, hrd⟩ := hr
  have hgt : Nat.nth Nat.Prime M < sInf {q : ℕ | q.Prime ∧ ¬ q ∣ (p - 1)} := by
    by_contra hle
    exact hrd (hdvd _ hrp (not_lt.mp hle))
  show M ≤ Nat.primeCounting (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ (p - 1)})
  have hmono := Nat.monotone_primeCounting'
    (show Nat.nth Nat.Prime M ≤ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ (p - 1)} + 1 by omega)
  rw [Nat.primeCounting'_nth_eq] at hmono
  exact hmono

end OMA.R_oeis_a305398_R1

import OMAReductions.R_oeis_a095017_R1

-- Credit: @Falcury

/-!
For B = n + 1 take primes p in the prescribed dyadic interval for which
m = p+2 has no prime divisor at most 2^(B/5). Write Ω for the number of
prime factors with multiplicity. On this sifted set we ask separately
for a bound on a sum of small-factor weights and a one-sided parity
estimate. No cancellation on the full sequence of shifts is assumed.

The weight of a prime factor q is max(0, B - floor(log₂(q²))).
Every composite m with odd Ω has at least three factors, hence total
weight at least B, since m² < 2^(2B+1). The resulting lower bound
for twins works for any subset of the dyadic interval of primes.
Both estimates on the particular sifted set remain open.
-/

namespace OMA.R_oeis_a095017_R1_H2_R1

private theorem factor_budget (B : ℕ) (l : List ℕ) (h : l.prod ≠ 0) :
    B * l.length ≤
      (l.map fun q => B - Nat.log 2 (q^2)).sum + Nat.log 2 (l.prod^2) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.prod_cons] at h
    obtain ⟨hq,hl⟩ := mul_ne_zero_iff.mp h
    have mul : Nat.log 2 (q^2) + Nat.log 2 (l.prod^2) ≤ Nat.log 2 ((q*l.prod)^2) := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_add, mul_pow]
      exact Nat.mul_le_mul (Nat.pow_log_le_self _ (pow_ne_zero _ hq))
        (Nat.pow_log_le_self _ (pow_ne_zero _ hl))
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, List.prod_cons]
    have := ih hl
    omega

private theorem odd_composite_cost {m B : ℕ} (hm : 1 < m) (hB : 3 ≤ B)
    (hub : m ≤ 2^B + 2) (odd : m.primeFactorsList.length % 2 = 1)
    (hc : ¬ m.Prime) :
    B ≤ (m.primeFactorsList.map fun q => B - Nat.log 2 (q^2)).sum := by
  have prod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  have ne : m.primeFactorsList.length ≠ 1 := by
    intro he
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp he
    have hp : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hq]; simp : q ∈ m.primeFactorsList)
    rw [hq, List.prod_singleton] at prod
    exact hc (prod ▸ hp)
  have len := Nat.mul_le_mul_left B (show 3 ≤ m.primeFactorsList.length by omega)
  have budget := factor_budget B m.primeFactorsList (by rw [prod]; omega)
  rw [prod] at budget
  have log : Nat.log 2 (m^2) < 2*B+1 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    have big : 8 ≤ 2^B := Nat.pow_le_pow_right (by decide : 0 < 2) hB
    rw [pow_succ (2 : ℕ) (2*B), Nat.mul_comm 2 B, pow_mul]
    nlinarith [Nat.pow_le_pow_left hub 2]
  omega

/-- Count odd-parity candidates by charging composites to small factors. -/
theorem odd_count (B : ℕ) (hB : 3 ≤ B) (S : Finset ℕ) (hs : ∀ p ∈ S, p ≤ 2^B) :
    B * (S.filter fun p => (p+2).primeFactorsList.length % 2 = 1).card ≤
      (∑ p ∈ S, ((p+2).primeFactorsList.map fun q => B - Nat.log 2 (q^2)).sum) +
      B * (S.filter fun p => (p+2).Prime).card := by
  have h (p : ℕ) (hp : p ∈ S) :
      (if (p+2).primeFactorsList.length % 2 = 1 then B else 0) ≤
      ((p+2).primeFactorsList.map fun q => B - Nat.log 2 (q^2)).sum +
      (if (p+2).Prime then B else 0) := by
    split_ifs with ho hc hc
    · omega
    · exact (odd_composite_cost (by omega) hB (Nat.add_le_add_right (hs p hp) 2) ho hc).trans
        (Nat.le_add_right _ _)
    · omega
    · omega
  have bound := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at bound
  simpa [Nat.mul_comm] using bound

/-- Dyadic Richert weights. Only factors below the square-root cutoff contribute. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 < n →
    let B := n+1
    let S := (Finset.Ioc (2^n) (2^B)).filter fun p : ℕ => p.Prime ∧ 2^B < (p+2).minFac^5
    8 * (∑ p ∈ S, ((p+2).primeFactorsList.map fun q => B - Nat.log 2 (q^2)).sum)
      ≤ 3 * B * S.card

/-- More than two fifths of the sifted shifts have negative Liouville value. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 < n →
    let B := n+1
    let S := (Finset.Ioc (2^n) (2^B)).filter fun p : ℕ => p.Prime ∧ 2^B < (p+2).minFac^5
    2 * S.card < 5 * (S.filter fun p => (p+2).primeFactorsList.length % 2 = 1).card

theorem main : H1 → H2 → OMA.R_oeis_a095017_R1.H2 := by
  intro hw ho n hn _
  let B := n+1
  let S := (Finset.Ioc (2^n) (2^B)).filter fun p : ℕ => p.Prime ∧ 2^B < (p+2).minFac^5
  have hB : 3 ≤ B := by unfold B; omega
  have bound := odd_count B hB S fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have w := hw n hn
  have o := Nat.mul_lt_mul_of_pos_left (ho n hn) (show 0 < B by omega)
  let T := S.filter fun p => (p+2).Prime
  have density : S.card < 40 * T.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    dsimp only [T, S, B] at *
    linarith only [bound,w,o]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hpS,ht⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi,hp',_⟩ := Finset.mem_filter.mp hpS
  exact ⟨p, (Finset.mem_Ioc.mp hi).1, (Finset.mem_Ioc.mp hi).2, hp', ht⟩

end OMA.R_oeis_a095017_R1_H2_R1

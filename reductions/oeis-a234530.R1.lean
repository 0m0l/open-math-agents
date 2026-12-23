import OMAStatements.S_oeis_a234530

-- Reduction oeis-a234530.R1 of A234530: Primes p with q(p) + 1 also prime,
-- where q(.) is the strict partition function (A000009).
-- Credit: @gawydion
-- Splits the infinitude of A234530 into:
--   H1: parity of q(p) for primes p > 7 (via Euler pentagonal number theorem mod 2),
--   H2: infinitely many primes p with q(p) + 1 free of odd prime factors <= sqrt(q(p) + 1).

namespace OMA.R_oeis_a234530_R1

private lemma two_le_q {n : ℕ} (hn : 3 ≤ n) : 2 ≤ OMA.S_oeis_a234530.q n := by
  let p1 : Nat.Partition n :=
    { parts := ({n} : Multiset ℕ)
      parts_pos := fun {x} hx => by
        simp only [Multiset.mem_singleton] at hx
        omega
      parts_sum := by simp }
  let p2 : Nat.Partition n :=
    { parts := (1 ::ₘ ({n - 1} : Multiset ℕ))
      parts_pos := fun {x} hx => by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega }
  have hp1 : p1 ∈ Nat.Partition.distincts n := by
    simp [Nat.Partition.distincts, p1]
  have hp2 : p2 ∈ Nat.Partition.distincts n := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, p2,
      Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
    omega
  have hne : p1 ≠ p2 := by
    intro h
    have hcard : p1.parts.card = p2.parts.card := congrArg (fun p => Multiset.card p.parts) h
    simp [p1, p2] at hcard
  have hsub : ({p1, p2} : Finset (Nat.Partition n)) ⊆ Nat.Partition.distincts n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp1
    · exact hp2
  have hcard : ({p1, p2} : Finset (Nat.Partition n)).card = 2 := Finset.card_pair hne
  simpa [OMA.S_oeis_a234530.q, hcard] using Finset.card_le_card hsub

/-- For every prime `p > 7`, the strict partition count `q(p)` is even
(a consequence of Euler pentagonal number theorem mod 2, since no generalized
pentagonal number `k(3k +- 1)/2` with `k >= 3` is prime). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → Even (OMA.S_oeis_a234530.q p)

/-- Infinitely many primes `p` have `q(p) + 1` free of odd prime divisors `r`
with `r * r <= q(p) + 1`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
    ∀ r : ℕ, r.Prime → Odd r → r * r ≤ OMA.S_oeis_a234530.q p + 1 →
      ¬ r ∣ OMA.S_oeis_a234530.q p + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234530.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp_gt, hp_prime, hp_nodvd⟩ := h2 (max N 7)
  have hN : N < p := lt_of_le_of_lt (le_max_left N 7) hp_gt
  have h7 : 7 < p := lt_of_le_of_lt (le_max_right N 7) hp_gt
  refine ⟨p, ?_, hN⟩
  refine ⟨hp_prime, ?_⟩
  have hq_even : Even (OMA.S_oeis_a234530.q p) := h1 p hp_prime h7
  have hq_ge : 2 ≤ OMA.S_oeis_a234530.q p := two_le_q (by omega)
  by_contra hnotprime
  set m := OMA.S_oeis_a234530.q p + 1 with hm_def
  have hm_ne1 : m ≠ 1 := by omega
  have hr_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have hr_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hr_sq : m.minFac * m.minFac ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnotprime
  have hr_ne2 : m.minFac ≠ 2 := by
    intro h2eq
    rw [h2eq] at hr_dvd
    obtain ⟨k, hk⟩ := hq_even
    obtain ⟨t, ht⟩ := hr_dvd
    omega
  have hr_odd : Odd m.minFac := hr_prime.eq_two_or_odd'.resolve_left hr_ne2
  exact hp_nodvd m.minFac hr_prime hr_odd hr_sq hr_dvd

end OMA.R_oeis_a234530_R1

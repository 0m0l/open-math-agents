import OMAStatements.S_oeis_a090304

namespace OMA.R_oeis_a090304_R1

def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∃ r : ℕ, 1 ≤ r ∧ (n - OMA.S_oeis_a090304.primeSum r).Prime

def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    ∃ r : ℕ, 1 ≤ r ∧ (n - OMA.S_oeis_a090304.primeSum r).Prime

section Helpers

open OMA.S_oeis_a090304

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← h]; exact Nat.nth_count Nat.prime_two

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have h : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← h]; exact Nat.nth_count Nat.prime_three

private lemma nth_prime_two : Nat.nth Nat.Prime 2 = 5 := by
  have h : Nat.count Nat.Prime 5 = 2 := by decide
  rw [← h]; exact Nat.nth_count (by decide : Nat.Prime 5)

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have h : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← h]; exact Nat.nth_count (by decide : Nat.Prime 7)

private lemma primeSum_one : primeSum 1 = 2 := by
  unfold primeSum
  simp [nth_prime_zero]

private lemma primeSum_two : primeSum 2 = 5 := by
  unfold primeSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    nth_prime_zero, nth_prime_one]

private lemma primeSum_three : primeSum 3 = 10 := by
  unfold primeSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    nth_prime_zero, nth_prime_one, nth_prime_two]

private lemma primeSum_four : primeSum 4 = 17 := by
  unfold primeSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero,
    nth_prime_zero, nth_prime_one, nth_prime_two, nth_prime_three]

private lemma odd_nth_prime_succ (i : ℕ) : Odd (Nat.nth Nat.Prime (i + 1)) := by
  have hp : (Nat.nth Nat.Prime (i + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  have hgt : 2 < Nat.nth Nat.Prime (i + 1) := by
    rw [← nth_prime_zero]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma primeSum_parity (r : ℕ) (hr : 1 ≤ r) :
    (Odd r → Even (primeSum r)) ∧ (Even r → Odd (primeSum r)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨fun _ => by rw [primeSum_one]; exact even_two,
        fun h => by simp at h⟩
    · have ih' := ih (by omega)
      have hstep : primeSum (r + 1) = primeSum r + Nat.nth Nat.Prime r := by
        unfold primeSum
        rw [Finset.sum_range_succ]
      have hodd_p : Odd (Nat.nth Nat.Prime r) := by
        have h := odd_nth_prime_succ (r - 1)
        rwa [show r - 1 + 1 = r by omega] at h
      constructor
      · intro ho
        have he : Even r := by rcases ho with ⟨k, hk⟩; exact ⟨k, by omega⟩
        rw [hstep]
        exact (ih'.2 he).add_odd hodd_p
      · intro he
        have ho : Odd r := by rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        rw [hstep]
        exact (ih'.1 ho).add_odd hodd_p

private lemma even_r_of_even_n_gt_two {n r : ℕ}
    (hn : Even n) (hr : 1 ≤ r) (hp : (n - primeSum r).Prime) (hgt : 2 < n - primeSum r) :
    Even r := by
  have hodd_d : Odd (n - primeSum r) := hp.odd_of_ne_two (by omega)
  have hodd_s : Odd (primeSum r) := by
    have hle : primeSum r ≤ n := by omega
    rcases hn with ⟨a, ha⟩
    rcases hodd_d with ⟨b, hb⟩
    refine ⟨a - b - 1, ?_⟩
    omega
  by_contra hne
  have hodd_r : Odd r := Nat.not_even_iff_odd.mp hne
  have heven_s : Even (primeSum r) := (primeSum_parity r hr).1 hodd_r
  rcases hodd_s with ⟨a, ha⟩
  rcases heven_s with ⟨b, hb⟩
  omega

private lemma primeSum_ge_two {r : ℕ} (hr : 1 ≤ r) : 2 ≤ primeSum r := by
  rw [← primeSum_one]
  unfold primeSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

private lemma noPrime_three : NoPrime 3 := by
  intro r hr hp
  have hs := primeSum_ge_two hr
  have hle : 3 - primeSum r ≤ 1 := by omega
  have h2 := hp.two_le
  omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090304.main := by
  intro ⟨N1, hN1⟩ ⟨N2, hN2⟩
  have _ := primeSum_two
  have _ := primeSum_three
  have _ := primeSum_four
  have _ := @even_r_of_even_n_gt_two
  have _ := noPrime_three
  refine (Set.finite_Iio (max N1 N2)).subset fun n ⟨_, hno⟩ => ?_
  by_contra hlt
  have hge : max N1 N2 ≤ n := by simpa [Set.mem_Iio] using hlt
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨r, hr, hp⟩ := hN1 n (le_trans (le_max_left _ _) hge) he
    exact hno r hr hp
  · obtain ⟨r, hr, hp⟩ := hN2 n (le_trans (le_max_right _ _) hge) ho
    exact hno r hr hp

end OMA.R_oeis_a090304_R1

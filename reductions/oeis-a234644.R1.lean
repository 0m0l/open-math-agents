import OMAStatements.S_oeis_a234644

/-!
# Reduction of OEIS A234644

By Euler's pentagonal number theorem modulo 2, the strict partition count `q(m)` is odd
if and only if `m` is a generalized pentagonal number `k * (3 * k ± 1) / 2`. For `k ≥ 3`
these values factor nontrivially, so no prime `p > 7` is generalized pentagonal, and
therefore `q(p)` is even and `q(p) - 1` is odd for every prime `p > 7`.

Here we prove unconditionally that `q(n) ≥ 3` for all `n ≥ 5` (by exhibiting the three
distinct-part partitions `{n}`, `{n - 1, 1}`, and `{n - 2, 2}`), so `q(p) - 1 ≥ 2` for
every prime `p > 7`. An odd integer at least 2 is prime as soon as it has no proper odd
prime divisor. This splits A234644 into:
- `H1`: the parity theorem that `q(p) - 1` is odd for every prime `p > 7`;
- `H2`: infinitely many primes `p > 7` for which `q(p) - 1` has no proper odd prime divisor.
-/

-- Credit: @gawydion

namespace OMA.R_oeis_a234644_R1

open OMA.S_oeis_a234644

private def part1 (n : ℕ) (hn : 5 ≤ n) : Nat.Partition n where
  parts := {n}
  parts_pos := by
    intro a ha
    simp only [Multiset.mem_singleton] at ha
    omega
  parts_sum := by simp

private def part2 (n : ℕ) (hn : 5 ≤ n) : Nat.Partition n where
  parts := (n - 1) ::ₘ {1}
  parts_pos := by
    intro a ha
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    omega

private def part3 (n : ℕ) (hn : 5 ≤ n) : Nat.Partition n where
  parts := (n - 2) ::ₘ {2}
  parts_pos := by
    intro a ha
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_singleton]
    omega

private lemma part1_mem_distincts (n : ℕ) (hn : 5 ≤ n) :
    part1 n hn ∈ Nat.Partition.distincts n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  change Multiset.Nodup ({n} : Multiset ℕ)
  simp

private lemma part2_mem_distincts (n : ℕ) (hn : 5 ≤ n) :
    part2 n hn ∈ Nat.Partition.distincts n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  change Multiset.Nodup ((n - 1) ::ₘ ({1} : Multiset ℕ))
  simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
  omega

private lemma part3_mem_distincts (n : ℕ) (hn : 5 ≤ n) :
    part3 n hn ∈ Nat.Partition.distincts n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  change Multiset.Nodup ((n - 2) ::ₘ ({2} : Multiset ℕ))
  simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
  omega

private lemma three_le_q (n : ℕ) (hn : 5 ≤ n) : 3 ≤ q n := by
  unfold q
  have h12 : part1 n hn ≠ part2 n hn := by
    intro h
    have hc := congrArg (fun x : Nat.Partition n => x.parts.card) h
    simp [part1, part2] at hc
  have h13 : part1 n hn ≠ part3 n hn := by
    intro h
    have hc := congrArg (fun x : Nat.Partition n => x.parts.card) h
    simp [part1, part3] at hc
  have h23 : part2 n hn ≠ part3 n hn := by
    intro h
    have hm : 1 ∈ (part2 n hn).parts := by simp [part2]
    rw [h] at hm
    simp [part3] at hm
    omega
  have hsub : ({part1 n hn, part2 n hn, part3 n hn} : Finset (Nat.Partition n)) ⊆
      Nat.Partition.distincts n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact part1_mem_distincts n hn
    · exact part2_mem_distincts n hn
    · exact part3_mem_distincts n hn
  have hcard : ({part1 n hn, part2 n hn, part3 n hn} : Finset (Nat.Partition n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  exact hcard ▸ Finset.card_le_card hsub

private lemma prime_of_odd_of_no_proper_odd_prime_dvd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    (hdiv : ∀ d : ℕ, d.Prime → Odd d → d ∣ m → d = m) : m.Prime := by
  have hd_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hd_odd : Odd m.minFac := by
    by_cases h2 : m.minFac % 2 = 0
    · exfalso
      have h2d : 2 ∣ m.minFac := Nat.dvd_of_mod_eq_zero h2
      have h2m : 2 ∣ m := dvd_trans h2d hd_dvd
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨r, hr⟩ := h2m
      omega
    · exact ⟨m.minFac / 2, by omega⟩
  have heq : m.minFac = m := hdiv m.minFac hd_prime hd_odd hd_dvd
  rw [← heq]
  exact hd_prime

/-- For every prime `p > 7`, `q(p) - 1` is odd (via Euler's pentagonal number theorem). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → Odd (q p - 1)

/-- Infinitely many primes `p > 7` have no proper odd prime divisor of `q(p) - 1`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 7 < p ∧ ∀ d : ℕ, d.Prime → Odd d → d ∣ q p - 1 → d = q p - 1}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234644.main := by
  intro h1 h2
  refine h2.mono ?_
  rintro p ⟨hp, hp7, hdiv⟩
  refine ⟨hp, ?_⟩
  have hq : 3 ≤ q p := three_le_q p (by omega)
  exact prime_of_odd_of_no_proper_odd_prime_dvd (by omega) (h1 p hp hp7) hdiv

end OMA.R_oeis_a234644_R1

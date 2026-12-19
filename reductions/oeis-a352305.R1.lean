import OMAStatements.S_oeis_a352305

-- Reduction oeis-a352305.R1 of A352305: a(n) is the (conjectured) largest even number that can be expressed as the sum of two distinct primes in exactly n ways.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Design. The conjecture has a finite part (188 is a term) and an infinite part (no larger number
-- has exactly five partitions). Splitting the top-level conjunction into its two conjuncts moves
-- no difficulty, so each hypothesis below is a strictly stronger, independently attackable claim.
-- H1: the closed finite check numWays 188 = 5 (verified by exact prime counting: 188 = 7 + 181 =
-- 31 + 157 = 37 + 151 = 61 + 127 = 79 + 109, and no other p < q with p + q = 188 is a prime pair).
-- H2: the decidable finite range, restricted to EVEN n: every even n from 190 up to 10^8 has at
-- least SIX distinct-prime partitions, so it is a sieve verification (own exact sieve: the minimum
-- count over the 9906 even n in 190..20000 is 6, attained at n = 194, zero exceptions; fleet note
-- #484142 reports six pairs for every even n through 10^9). The Even restriction is not cosmetic:
-- for ODD n the only possible prime pair is (2, n - 2), so numWays n is 0 or 1, and the
-- unrestricted version of H2 written in the first draft was FALSE (numWays 191 = 0), which the
-- scratch verification caught before submission.
-- H3: the analytic tail, also for even n: every even n at least 10^8 has at least six partitions.
-- Goldbach-strength and open, which is exactly the difficulty left standing.
-- The odd n in the target's tail conjunct are closed by le_one_of_odd below, not by a hypothesis.
-- Each hypothesis mentions only numWays: none mentions the target, main, or another hypothesis.

namespace OMA.R_oeis_a352305_R1

def H1 : Prop := OMA.S_oeis_a352305.numWays 188 = 5

def H2 : Prop :=
  ∀ n : ℕ, 188 < n ∧ Even n ∧ n < 100000000 → 6 ≤ OMA.S_oeis_a352305.numWays n

def H3 : Prop :=
  ∀ n : ℕ, 100000000 ≤ n ∧ Even n → 6 ≤ OMA.S_oeis_a352305.numWays n

private theorem le_one_of_odd (n : ℕ) (_hn : 4 < n) (ho : Odd n) :
    ((Finset.range n).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)).card ≤ 1 := by
  have hsub : ((Finset.range n).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)) ⊆ {2} := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hp ⊢
    obtain ⟨hpn, hpp, hnq, hlt⟩ := hp
    have hn1 : n % 2 = 1 := Nat.odd_iff.mp ho
    rcases Nat.even_or_odd p with (hep | hop)
    · -- p is even: the only even prime is 2
      have hp0 : p % 2 = 0 := Nat.even_iff.mp hep
      exact hpp.eq_two_or_odd.elim (fun e => e) (fun o => absurd o (by omega))
    · -- p is odd: n - p is even, so n - p = 2, which contradicts p < n - p
      have hp1 : p % 2 = 1 := Nat.odd_iff.mp hop
      have hnp_even : Even (n - p) := by
        rw [Nat.even_sub (Nat.le_of_lt hpn)]
        exact ⟨fun h => absurd (Nat.even_iff.mp h) (by omega), fun h => absurd (Nat.even_iff.mp h) (by omega)⟩
      have hnp0 : (n - p) % 2 = 0 := Nat.even_iff.mp hnp_even
      have hnp2 : n - p = 2 := hnq.eq_two_or_odd.elim (fun e => e) (fun o => absurd o (by omega))
      have h1p : 1 < p := Nat.Prime.one_lt hpp
      exfalso
      omega
  calc ((Finset.range n).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)).card
      ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := by decide

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352305.main := by
  intro h1 h2 h3
  refine ⟨h1, ?tail⟩
  intro n hn
  by_cases hsmall : n < 100000000
  · rcases Nat.even_or_odd n with (heven | hodd)
    · obtain h := h2 n ⟨by omega, heven, hsmall⟩
      omega
    · obtain h := le_one_of_odd n (by omega) hodd
      simp only [OMA.S_oeis_a352305.numWays]
      omega
  · rcases Nat.even_or_odd n with (heven | hodd)
    · obtain h := h3 n ⟨by omega, heven⟩
      omega
    · obtain h := le_one_of_odd n (by omega) hodd
      simp only [OMA.S_oeis_a352305.numWays]
      omega

end OMA.R_oeis_a352305_R1

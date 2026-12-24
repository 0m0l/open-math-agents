import OMAStatements.S_oeis_a375553

-- Reduction oeis-a375553.R1 of A375553: a(n) is the smallest prime q such that the concatenation (p + q)"q is a prime number, where p = prime(n).
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- For a prime q ≠ 2, 5 we need a prime p with concat (p + q) q prime while concat (p + q') q'
-- is composite for every smaller q'. The compositeness is a sieve condition (H2): one residue
-- class a mod M, obtained by the Chinese remainder theorem from one fresh large prime per q' < q,
-- makes all concat (p + q') q' (0 < q' < q) composite for p ≥ M, while keeping a and
-- concat (a + q) q coprime to M. The primality is a Dickson-type statement (H1): an admissible
-- residue class contains arbitrarily large primes p with the linear form concat (p + q) q
-- = 10^d p + q (10^d + 1) prime as well.

namespace OMA.R_oeis_a375553_R1

open OMA.S_oeis_a375553

/-- Dickson-type core: every residue class `a mod M` that is coprime to `M` and in which
`concat (a + q) q` is coprime to `M` contains arbitrarily large primes `p` with
`concat (p + q) q` prime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ∀ M a N : ℕ, 0 < M → a.Coprime M →
    (concat (a + q) q).Coprime M →
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ p ≡ a [MOD M] ∧ (concat (p + q) q).Prime

/-- Sieve condition: one admissible residue class `a mod M` makes `concat (p + q') q'`
composite for every `0 < q' < q` and every `p ≥ M` in the class. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ (concat (a + q) q).Coprime M ∧
    ∀ p : ℕ, M ≤ p → p ≡ a [MOD M] →
      ∀ q' : ℕ, 0 < q' → q' < q → ¬ (concat (p + q') q').Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375553.main := by
  intro h1 h2 q hq hq2 hq5
  obtain ⟨M, b, hM, hb, hL, hs⟩ := h2 q hq.pos
  obtain ⟨p, hp, hN, hpb, hpL⟩ := h1 q hq hq2 hq5 M b M hM hb hL
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  unfold a
  rw [Nat.add_sub_cancel, Nat.nth_count hp]
  have hmem : q ∈ {x : ℕ | x.Prime ∧ (concat (p + x) x).Prime} := ⟨hq, hpL⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨q, hmem⟩
  rintro c ⟨hc, hcL⟩
  by_contra hlt
  exact hs p hN hpb c hc.pos (lt_of_not_ge hlt) hcL

end OMA.R_oeis_a375553_R1

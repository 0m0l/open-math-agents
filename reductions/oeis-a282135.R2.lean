-- Credit: @MBimrose
import OMAStatements.S_oeis_a282135
import Mathlib

/-!
# A282135: every `n > 15` is a sum of three products of two primes, from a two-block statement

The OEIS entry A282135 conjectures `a(n) > 0` for `n > 15`, i.e. that every integer `n > 15` is a sum of
three numbers `p * q` with `p`, `q` prime (products of two primes, `2 * 2 = 4` and `3 * 3 = 9` included).

This file reduces the target `main` below to a single open statement `H1` about **two** such products, and
proves everything else:

* `H1` asks for two blocks instead of three, and only for even `N ≥ 24`: `N = p * q + r * s`. The binary
  Goldbach statement `N = p + q` also asks for two blocks, but its blocks are single primes and it is open;
  in `H1` each block is a product of two primes, so four primes enter with four degrees of freedom instead
  of two. `H1` is the even part of a labelled open conjecture (OEIS A199331: only
  `1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33` (A072966) are not sums of two semiprimes), whose even exceptions
  are exactly `2, 4, 6, 22` — this is why the bound below is `24 ≤ N` and not `18 ≤ N`: `22` has no such
  split (`22 = 4+18 = 6+16 = 9+13 = 10+12 = 14+8 = 15+7 = 21+1` always meets a non-semiprime).
  Caraccioli Abrego’s 2025 preprint (DOI:10.20944/preprints202510.2442.v1) claims that every sufficiently
  large even integer is a sum of two semiprimes. Campbell (arXiv:2608.09488) and Dudek–Dunn
  (J. Number Theory 291 (2027) 232–242) give explicit all-`N` almost-prime bounds: every sufficiently
  large integer is a sum of two numbers whose product has at most 33 (respectively 40) prime factors;
  `2 + 2 = 4` prime factors is the parity barrier.
* `H2` is the finite part: the sixteen base cases `16 ≤ n ≤ 31`. It is **proved outright** below
  (`lemma base_cases : H2`), so the effective content of this file is `H1 → main`.

The arithmetic of the split: `4 = 2 * 2` and `9 = 3 * 3` are themselves products of two primes, so
* an even `n > 31` is `4 + (n - 4)` with `n - 4` even and at least `28 ≥ 24`, and `H1` gives
  `n - 4 = p * q + r * s`;
* an odd `n > 31` is `9 + (n - 9)` with `n - 9` even and at least `24` (as `n ≥ 33`), and `H1` gives
  `n - 9 = p * q + r * s`;
* the sixteen remaining cases `16 ≤ n ≤ 31` are `H2`, proved below with explicit decompositions.

The only other reduction of this target in the repository, `reductions/oeis-a282135.R1.lean`, needs the
ternary Goldbach theorem (Helfgott 2013, unformalized) and binary Goldbach (open since 1742) — and the
latter is strictly stronger than the target itself. This file replaces that pair by the single weaker
statement `H1`.
-/

namespace OMA.R_oeis_a282135_R2

/-- Every even `N ≥ 24` is a sum of two products of two primes. The bound `24` is sharp: `22` is not. -/
def H1 : Prop := ∀ N : ℕ, Even N → 24 ≤ N → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p * q + r * s = N

/-- The sixteen base cases `16 ≤ n ≤ 31` of the conjecture. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → n ≤ 31 → ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ, p₁.Prime ∧ q₁.Prime ∧
  p₂.Prime ∧ q₂.Prime ∧ p₃.Prime ∧ q₃.Prime ∧ p₁ * q₁ + p₂ * q₂ + p₃ * q₃ = n

lemma p2 : Nat.Prime 2 := Nat.prime_two

lemma p3 : Nat.Prime 3 := Nat.prime_three

lemma p5 : Nat.Prime 5 := Nat.prime_five

lemma p7 : Nat.Prime 7 := by norm_num

/-- The finite part `H2`, proved unconditionally:
`16 = 2*2 + 2*3 + 2*3`, `17 = 2*2 + 2*2 + 3*3`, `18 = 2*3 + 2*3 + 2*3`, `19 = 2*2 + 2*3 + 3*3`,
`20 = 2*2 + 2*3 + 2*5`, `21 = 2*3 + 2*3 + 3*3`, `22 = 2*2 + 3*3 + 3*3`, `23 = 2*2 + 3*3 + 2*5`,
`24 = 2*3 + 3*3 + 3*3`, `25 = 2*3 + 3*3 + 2*5`, `26 = 2*3 + 2*5 + 2*5`, `27 = 2*2 + 3*3 + 2*7`,
`28 = 2*2 + 2*5 + 2*7`, `29 = 2*2 + 2*2 + 3*7`, `30 = 2*3 + 2*5 + 2*7`, `31 = 2*2 + 2*3 + 3*7`. -/
lemma base_cases : H2 := by
  intro n h15 h31
  interval_cases n
  · exact ⟨2, 2, 2, 3, 2, 3, p2, p2, p2, p3, p2, p3, by norm_num⟩
  · exact ⟨2, 2, 2, 2, 3, 3, p2, p2, p2, p2, p3, p3, by norm_num⟩
  · exact ⟨2, 3, 2, 3, 2, 3, p2, p3, p2, p3, p2, p3, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 3, 3, p2, p2, p2, p3, p3, p3, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 2, 5, p2, p2, p2, p3, p2, p5, by norm_num⟩
  · exact ⟨2, 3, 2, 3, 3, 3, p2, p3, p2, p3, p3, p3, by norm_num⟩
  · exact ⟨2, 2, 3, 3, 3, 3, p2, p2, p3, p3, p3, p3, by norm_num⟩
  · exact ⟨2, 2, 3, 3, 2, 5, p2, p2, p3, p3, p2, p5, by norm_num⟩
  · exact ⟨2, 3, 3, 3, 3, 3, p2, p3, p3, p3, p3, p3, by norm_num⟩
  · exact ⟨2, 3, 3, 3, 2, 5, p2, p3, p3, p3, p2, p5, by norm_num⟩
  · exact ⟨2, 3, 2, 5, 2, 5, p2, p3, p2, p5, p2, p5, by norm_num⟩
  · exact ⟨2, 2, 3, 3, 2, 7, p2, p2, p3, p3, p2, p7, by norm_num⟩
  · exact ⟨2, 2, 2, 5, 2, 7, p2, p2, p2, p5, p2, p7, by norm_num⟩
  · exact ⟨2, 2, 2, 2, 3, 7, p2, p2, p2, p2, p3, p7, by norm_num⟩
  · exact ⟨2, 3, 2, 5, 2, 7, p2, p3, p2, p5, p2, p7, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 3, 7, p2, p2, p2, p3, p3, p7, by norm_num⟩

/-- The reduction: `H1` and the finite part `H2` imply the conjecture. `n ≤ 31` is `H2`; for `n > 31` an
even `n` is `4 + (n - 4)` and an odd `n` is `9 + (n - 9)`, with `n - 4 ≥ 28` and `n - 9 ≥ 24` even, so
`H1` supplies the last two blocks. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282135.main := by
  intro h1 h2 n hn
  by_cases h31 : n ≤ 31
  · exact h2 n hn h31
  · have h32 : 31 < n := by omega
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq⟩ := h1 (k + k - 4) ⟨k - 2, by omega⟩ (by omega)
      exact ⟨2, 2, p, q, r, s, p2, p2, hp, hq, hr, hs, by omega⟩
    · obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq⟩ := h1 (2 * k + 1 - 9) ⟨k - 4, by omega⟩ (by omega)
      exact ⟨3, 3, p, q, r, s, p3, p3, hp, hq, hr, hs, by omega⟩

end OMA.R_oeis_a282135_R2

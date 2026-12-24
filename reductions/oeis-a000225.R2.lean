import OMAStatements.S_oeis_a000225

-- Reduction oeis-a000225.R2 of A000225: a(n) = 2^n - 1. (Sometimes called Mersenne numbers, although that name is usually reserved for A001348.)
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting Chai Wah Wu's characterization along the parity of `m + 1`

The target says: `AllComposite m` (no prime `2^(m+1) - 2^j - 2^k - 1`, `0 ≤ j < k ≤ m`) holds iff
`m = 2^n - 1` and `m ≠ 3`.

This reduction splits the hard, open direction `AllComposite m → m = 2^n - 1` by the parity of the
length `L = m + 1`, and keeps the known direction as its own step:

* `H1` (odd length, `L ≥ 3` odd): `AllComposite m` fails.  The forced-divisor argument that settles
  power-of-two lengths produces no divisor here (for odd `L` the order of `2` modulo a Fermat number
  `2^(2^t) + 1` does not divide `L`), so this is the genuinely different half of the open direction.
  It is also where the small residue obstructions live: for odd `L`, both `j` and `k` odd gives
  `2^L - 2^j - 2^k - 1 ≡ 0 (mod 3)`.
* `H2` (even length): `AllComposite m → m = 2^n - 1`.  Here `L = 2^s · u` with `s ≥ 1`; every pair
  with `v₂(k - j) < s` is killed by the Fermat number `2^(2^t) + 1` with `t = v₂(k - j)`, so only
  pairs `j ≡ k (mod 2^s)` remain (this is the family the certificate scans at `L = 24576` attack).
* `H3` (known direction, Fermat-number divisors): `AllComposite (2^n - 1)` for `n ≥ 3`.

`main` proves the target from `H1`, `H2`, `H3`; the small cases `m = 0`, `m = 1` and the excluded
`m = 3` (`2^4 - 2^1 - 2^3 - 1 = 5` is prime) are handled directly.
-/

namespace OMA.R_oeis_a000225_R2

open OMA.S_oeis_a000225

/-- Odd length case of the open direction: every odd `m + 1 ≥ 3` admits a prime pair. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m + 1 → Odd (m + 1) → ¬ AllComposite m

/-- Even length case of the open direction: an even length with no prime pair forces `m = 2^n - 1`. -/
def H2 : Prop := ∀ m : ℕ, Even (m + 1) → AllComposite m → ∃ n : ℕ, m = 2 ^ n - 1

/-- The known direction for `n ≥ 3` (Fermat-number divisors). -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n → AllComposite (2 ^ n - 1)

lemma not_allComposite_three : ¬ AllComposite 3 := by
  intro h
  exact h 1 3 (by norm_num) le_rfl (by norm_num)

lemma allComposite_zero : AllComposite 0 := by
  intro j k hjk hk
  omega

lemma allComposite_one : AllComposite 1 := by
  intro j k hjk hk
  have hk1 : k = 1 := by omega
  have hj0 : j = 0 := by omega
  subst hk1
  subst hj0
  norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000225.main := by
  intro h1 h2 h3 m
  constructor
  · intro hm
    have hne : m ≠ 3 := fun h3m => not_allComposite_three (h3m ▸ hm)
    refine ⟨?_, hne⟩
    rcases Nat.even_or_odd (m + 1) with he | ho
    · exact h2 m he hm
    · rcases Nat.lt_or_ge m 2 with hlt | hge
      · interval_cases m
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
      · exact absurd hm (h1 m (by omega) ho)
  · rintro ⟨⟨n, rfl⟩, hne⟩
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n
      · simpa using allComposite_zero
      · simpa using allComposite_one
      · exact absurd (by norm_num) hne
    · exact h3 n hn

end OMA.R_oeis_a000225_R2

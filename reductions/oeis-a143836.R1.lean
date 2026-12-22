import OMAStatements.S_oeis_a143836

-- Reduction oeis-a143836.R1 of A143836: every integer >= 4 is (prime(r+2) + prime(c+1))/2, c <= r.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A143836 is Goldbach with two distinct primes

An entry `T(r, c)` with `1 ≤ c ≤ r` is `(p + q) / 2` for odd primes `q < p`: the index of `q` is
`c + 1 ≥ 2` and the index of `p` is `r + 2 > c + 1`. So the statement says that every even number
`2 m ≥ 8` is a sum of two distinct primes.

* `H1` is Goldbach's conjecture.
* `H2` is the extra part: for a prime `p ≥ 5`, the number `2 p` is a sum of two distinct primes
  (Goldbach only gives `p + p`). Both are open; `H2` is not known to follow from `H1`.

In `main`, Goldbach gives `2 m = p + q`. If `p ≠ q` we are done; if `p = q` then `m = p` is prime
and `H2` applies. The prime `2` cannot occur, since `2 m - 2` is even and at least `6`. The indices
are recovered with `Nat.count`.
-/

namespace OMA.R_oeis_a143836_R1

open OMA.S_oeis_a143836

/-- Goldbach's conjecture. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Twice a prime `p ≥ 5` is a sum of two distinct primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143836.main := by
  intro h1 h2 m hm
  have key : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * m := by
    obtain ⟨p, q, hp, hq, hpq⟩ := h1 (2 * m) (by omega) ⟨m, by ring⟩
    rcases Nat.lt_trichotomy p q with h | h | h
    · exact ⟨p, q, hp, hq, h, hpq⟩
    · subst h
      have : p = m := by omega
      subst this
      exact h2 p hp (by
        by_contra hlt
        have : p = 4 := by omega
        subst this
        exact absurd hp (by norm_num))
    · exact ⟨q, p, hq, hp, h, by omega⟩
  obtain ⟨a, b, ha, hb, hab, hsum⟩ := key
  have ha3 : 3 ≤ a := by
    by_contra hlt
    have ha2 : a = 2 := by have := ha.two_le; omega
    subst ha2
    have hbe : b = 2 * (m - 1) := by omega
    have : ¬ b.Prime := by
      rw [hbe]
      exact Nat.not_prime_mul (by norm_num) (by omega)
    exact this hb
  have hb5 : 5 ≤ b := by
    by_contra hlt
    have : b = 4 := by omega
    subst this
    exact absurd hb (by norm_num)
  have c3 : Nat.count Nat.Prime 3 = 1 := by decide
  have c5 : Nat.count Nat.Prime 5 = 2 := by decide
  have hca : 1 ≤ Nat.count Nat.Prime a := c3 ▸ Nat.count_monotone Nat.Prime ha3
  have hcb : 2 ≤ Nat.count Nat.Prime b := c5 ▸ Nat.count_monotone Nat.Prime hb5
  have hlt : Nat.count Nat.Prime a < Nat.count Nat.Prime b := Nat.count_strict_mono ha hab
  refine ⟨Nat.count Nat.Prime b - 1, Nat.count Nat.Prime a, hca, by omega, ?_⟩
  unfold T prime
  have e1 : Nat.count Nat.Prime b - 1 + 2 - 1 = Nat.count Nat.Prime b := by omega
  have e2 : Nat.count Nat.Prime a + 1 - 1 = Nat.count Nat.Prime a := by omega
  rw [e1, e2, Nat.nth_count hb, Nat.nth_count ha]
  omega

end OMA.R_oeis_a143836_R1

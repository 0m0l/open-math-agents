import OMAReductions.R_oeis_a020665_R1
import Mathlib

-- Credit: @pankajarm
/-!
# A020665, a decimal suffix sieve for bases coprime to ten

https://oeis.org/A020665, statement by @bear20252026, parent by @Value-DD (#126231).

For a block of d+2 decimal places, test one period of length 20·10^d.
If every residue has a zero (counting leading zeroes in the block), the
only possible exceptions are powers shorter than the block. For example,
when n ends in 0781249 the last seven places alternate between 0000001 and
0781249 because 781249² is 1 modulo 10^7. This covers entire progressions
of bases outside the parent's 1 modulo 100 case.

For the remaining bases every block length must admit a surviving residue.
At length two keep only the exponent classes passing the tens-digit test.
H4 concerns these survivors and is open.
-/

namespace OMA.R_oeis_a020665_R1_H1_R1

/-- A missing place in a suffix really is a zero if the number reaches that place. -/
def H1 : Prop := ∀ x j : ℕ, 10^j ≤ x → x % (10^(j+1)) < 10^j → 0 ∈ Nat.digits 10 x

/-- A period for the whole block controls every shorter suffix, including the last place. -/
def H2 : Prop := ∀ n d t : ℕ, n^t % (10^d) = 1 → ∀ k j : ℕ, j < d →
  n^k % (10^(j+1)) = n^(k%t) % (10^(j+1))

/-- Uniform periods for the last d+2 places, for all bases prime to ten. -/
def H3 : Prop := ∀ n : ℕ, n % 2 = 1 → n % 5 ≠ 0 → ∀ d : ℕ,
  n ^ (20 * 10 ^ d) % (10 ^ (d + 2)) = 1

/-- Only bases surviving every finite suffix test and exponents passing the two-place test. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 5 ≠ 0 → n % 100 ≠ 1 →
  (∀ d : ℕ, ∃ r < 20 * 10^d, ∀ j < d+2, 10^j ≤ n^r % (10^(j+1))) →
  {k : ℕ | 10 ≤ n^(k%20) % 100 ∧ ∀ a ∈ Nat.digits 10 (n^k), a ≠ 0}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a020665_R1.H1 := by
  intro digit periodic period survivors n hn h2 h5 h100
  have safe (k : ℕ) (hk : ∀ a ∈ Nat.digits 10 (n^k), a ≠ 0) (d j : ℕ)
      (hj : j < d+2) (hx : 10^j ≤ n^k) :
      10^j ≤ n^(k % (20 * 10^d)) % (10^(j+1)) := by
    rw [← periodic n _ _ (period n h2 h5 d) k j hj]
    exact le_of_not_gt fun h => hk 0 (digit _ _ hx h) rfl
  by_cases all : ∀ d : ℕ, ∃ r < 20 * 10^d, ∀ j < d+2, 10^j ≤ n^r % (10^(j+1))
  · refine ((Set.finite_lt_nat 10).union (survivors n hn h2 h5 h100 all)).subset ?_
    intro k hk
    by_cases h : k < 10
    · exact Or.inl h
    have hx : 10 ≤ n^k := by have := Nat.lt_pow_self hn (n := k); omega
    exact Or.inr ⟨by simpa using safe k hk 0 1 (by decide) hx, hk⟩
  · push Not at all
    obtain ⟨d,hd⟩ := all
    refine (Set.finite_lt_nat (10^(d+2))).subset ?_
    intro k hk
    change k < 10^(d+2)
    by_contra h
    obtain ⟨j,hj,hbad⟩ := hd (k % (20 * 10^d)) (Nat.mod_lt _ (by positivity))
    have hx : 10^j ≤ n^k :=
      (Nat.pow_le_pow_right (by decide : 0 < 10) hj.le).trans
        ((le_of_not_gt h).trans (Nat.lt_pow_self hn).le)
    exact (safe k hk d j hj hx).not_gt hbad

end OMA.R_oeis_a020665_R1_H1_R1

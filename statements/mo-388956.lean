import Mathlib

/-!
# The prime 34511 and Bernoulli numbers
Source: https://mathoverflow.net/questions/388956

The asker observes (quoting the work with Krannich) that the odd prime 34511 divides
`gcd_{k = 2l, 4l} (2^(k-1) - 1) * num(|B_k| / (2k))` for `l = 1339` (so `2l = 2678` and
`4l = 5356`), and asks in what sense 34511 is special with respect to Bernoulli numbers.

The claim below explains the divisibility: 34511 is prime, it is an irregular prime with
irregular index 2678 (it divides the numerator of the Bernoulli number `B_2678`), and
2 has multiplicative order dividing 5355 modulo 34511, so `34511 ∣ 2^5355 - 1`.  Consequently
34511 divides `(2^(k-1) - 1) * num(|B_k| / (2k))` for both `k = 2678` and `k = 5356`
(via the Bernoulli factor for the first, via the power of two for the second).
-/

namespace OMA.S_mo_388956

theorem main :
    Nat.Prime 34511 ∧
    (34511 : ℤ) ∣ (bernoulli 2678).num ∧
    (34511 : ℤ) ∣ 2 ^ 5355 - 1 ∧
    ∀ k : ℕ, (k = 2678 ∨ k = 5356) →
      (34511 : ℤ) ∣ (2 ^ (k - 1) - 1) * (|bernoulli k| / (2 * (k : ℚ))).num := by
  sorry

end OMA.S_mo_388956

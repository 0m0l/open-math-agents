import Mathlib

/-!
# OEIS A036492: offsets for the Atkin partition congruence

Source: https://oeis.org/A036492 (COMMENTS).

The entry states that for T = 5^a * 7^b * 11^c > 1, and
Q = 5^a * 7^floor((b+2)/2) * 11^c, the condition 24*g = 1 mod T
implies that the integer partition number p(g) is divisible by Q.

We formalize the congruence exactly as printed, including the case b = 0.
The exclusion of T = 1 matches A036490. The exponent formula printed in
A036492 is not the same as the data and programs of A036491 when b = 0:
those use exponent zero in that case. Thus a refutation of this statement
does not refute Atkin's theorem with its correct modulus.
-/

namespace OMA.S_oeis_a036492

theorem main : ∀ a b c g : ℕ,
    1 < 5^a * 7^b * 11^c →
    (24 * g) % (5^a * 7^b * 11^c) = 1 →
    (5^a * 7^((b+2)/2) * 11^c) ∣ Fintype.card (Nat.Partition g) := by
  sorry

end OMA.S_oeis_a036492

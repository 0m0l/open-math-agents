import Mathlib

namespace OMA.S_oeis_a346115

/--
Karl-Heinz Hofmann's first numerical claim in the comments on OEIS A346115 is that
(a(6)le 15697403475). Here (a(n)) is the least positive (k) whose square
is (x^2+y^4) in exactly (n) ways with (x,y) positive integers.

The existence of such a (k) at or below the bound is the upper-bound claim.
The solutions are counted as ordered pairs ((x,y)). The two bounds for
(a(7)), the prime-factor observations, and the sharpness of the bound for
(a(6)) are outside the scope of this theorem. OEIS credits Hofmann with
confirming (a(6)) on October 15, 2021. Jon E. Schoenfield's A349324 lists the
six representations at the bound.
-/
theorem main :
    ∃ k : ℕ, 0 < k ∧ k ≤ 15697403475 ∧
      {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 4 = k ^ 2}.ncard = 6 := by
  sorry

end OMA.S_oeis_a346115

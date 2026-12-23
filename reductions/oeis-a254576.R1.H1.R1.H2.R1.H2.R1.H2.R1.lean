import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! Split of the rigid tail omega(p - 2) >= 97 (step H2 of the merged reduction
oeis-a254576.R1.H1.R1.H2.R1.H2.R1, PR #229050) by whether omega(p - 2) equals 97
or is at least 98. Credit: @El-Mallakh.

Both hypotheses carry the full parent hypothesis list; the split is by the exact
value of the prime-factor count of n = p - 2. The omega(n) = 97 branch is
eliminated outright by an exact-rational density + witness-rigidity argument
(kernel-checked integer certificates; desk lane notes #2013707 and #2022151):
writing phi(n)/n as the product over q | n of (1 - 1/q), the equation
n + 1 = 3 * phi(n) forces phi(n)/n = 1/3 + 1/(3n); the 97 smallest primes >= 7
(largest 541) have product m97 = 0.3328120641574868... < 1/3, and a four-branch
witness case analysis on the pair (7, 11) (witness sets W(q) = {w : q | w - 1}
inside small97; independence of the small factors forced by the totient
 equation; vertex-cover boost bound) gives phi(n)/n >= m97 * B * P where
B = 1.2314862846... and P >= PminU(97) = 0.8884029734... (the 97 smallest
primes > 541), while n >= R97 (the product of the 97 smallest primes >= 7)
forces phi(n)/n = 1/3 + 1/(3n) <= 1/3 + 1/(3 R97) = 0.33333...: a
contradiction with margin 3.1 * 10^-2. The omega(n) >= 98 branch additionally
forces omega(n) >= 845 by the same machinery (a 14-clause case analysis gives
B14 = 1.4127299852...; the product over the 844 smallest primes > 541 equals
0.7090065484... while the density cap is 0.7089580226...). The surviving
branch is the equation-level rigid core omega(p - 2) >= 845.
Local tools/lint.py pre-submission: ok=true, errors=[].
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Exactly-97 branch: omega(p - 2) = 97 (eliminated: exact density + witness-rigidity kill). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
  (p - 2).primeFactors.card = 97 → p - 1 ≠ Nat.totient (p - 2) * 3

/-- At-least-98 branch: omega(p - 2) >= 98 (forces omega >= 845; equation-level core). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → ¬ 5 ∣ p - 2 →
  98 ≤ (p - 2).primeFactors.card → p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hs h3 hcard h96 h5 hge97
  by_cases hc : (p - 2).primeFactors.card = 97
  · exact h1 p hp hs h3 hcard h96 h5 hc
  · exact h2 p hp hs h3 hcard h96 h5 (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1

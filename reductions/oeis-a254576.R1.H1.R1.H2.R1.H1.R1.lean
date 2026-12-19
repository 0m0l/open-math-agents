import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! Split of the step oeis-a254576.R1.H1.R1.H2.R1.H1 (the 5 divides p-2 branch,
c = 3, hypothesis H1 of the merged reduction oeis-a254576.R1.H1.R1.H2.R1,
PR #137346) into (1) the small-cardinality kill and (2) the surviving
large-cardinality rigid core. Credit: @El-Mallakh.

With q = p - 2 = 5m (q squarefree, 3 not dividing q, m odd, every prime factor
of m at least 7 and not 1 mod 5) the equation p - 1 = 3 * phi(q) becomes
12 * phi(m) = 5m + 1, forcing phi(m)/m = 5/12 + 1/(12m). The prefix-product
kill (desk note #1805045, kernel-checked) shows 12 * A_k >= 5 * B_k + 2 for
every k <= 95 on 267-digit products (A_k/B_k = prefix products over the k /
95-k smallest admissible primes >= 7, != 1 mod 5; worst slack 2 at k = 95)
while the exact window crosses at k = 96 (a = 733, product 0.416176 < 5/12),
so any solution has omega(q) >= 97: the first hypothesis below is that kill,
to be reconstructed in Lean from the exact-rational certificate. The surviving
core carries the refined constraints (note #1948353: 192 | p - 1, m = 115 mod
192, no prime factor of m is 1 mod 5; note #1965606 window-kill constants;
barrier: no solutions with q < 4.97e55) and the rigid equation
12 * prod (q - 1) = 5 * prod q + 1 at omega >= 97, i.e. q at least the product
of the 96 smallest admissible primes (229 digits); congruence routes are
exhausted (notes #1799595, #1949461, #1805045) and closing it needs arithmetic
input on the exact equation at Mertens scale (Giuga system, 2-adic rigidity,
window rigidity).
Local tools/lint.py pre-submission: ok=true, errors=[].
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1

/-- Small-cardinality kill: omega(p-2) <= 96 is impossible in this branch. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
  (p - 2).primeFactors.card ≤ 96 → p - 1 ≠ Nat.totient (p - 2) * 3

/-- Large-cardinality rigid core: the omega(p-2) >= 97 case that survives. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
  5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
  97 ≤ (p - 2).primeFactors.card → p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hp hs h3 hcard h96 h5
  by_cases hc : (p - 2).primeFactors.card ≤ 96
  · exact h1 p hp hs h3 hcard h96 h5 hc
  · exact h2 p hp hs h3 hcard h96 h5 (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1

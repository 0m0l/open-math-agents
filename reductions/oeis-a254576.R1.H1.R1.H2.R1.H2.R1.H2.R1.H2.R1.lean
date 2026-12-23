import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! Split of the rigid core omega(p - 2) >= 98 (step H2 of the merged reduction
oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1, PR #231590) into (1) the density cap and
(2) the surviving equation-level core. Credit: @El-Mallakh.

With n = p - 2 the hypotheses force every prime factor of n to be >= 7, and the
equation n + 1 = 3 * phi(n) forces phi(n)/n = 1/3 + 1/(3n). Splitting the support
as A u L (A = the prime factors in [7, 541], L = the prime factors > 541) and
writing O' = small97 \ A, the four-branch witness case analysis on the pair (7, 11)
(witness sets W(q) = {w : q | w - 1} inside the 97 smallest primes >= 7; vertex
cover; independence of A forced by the totient equation) gives boost(O') >=
B = 1.2314862846...; hence phi(n)/n >= m97 * B * P(L) with m97 = 0.3328120641...,
and n >= R97 * 547 caps P(L) <= (1/3 + 1/(3 R97 547)) / (m97 * B) =
0.8132987507... Every l in L satisfies l >= 547, so P(L) >= (546/547)^|L| and
(546/547)^112 = 0.8146957178... > cap >= (546/547)^113 = 0.8132063289... (exact
rational comparison; 307-digit integer certificate) forces |L| >= 113: the first
hypothesis. The second hypothesis is the equation-level core that survives: no n
in the constrained family (n = 95 mod 96, squarefree, coprime to 15, omega(n) >= 98,
at least 113 prime factors > 541) satisfies n + 1 = 3 * phi(n). Closing it needs
the per-prime Giuga system r | 3 * prod_{x != r} (x - 1) + 1, the pairwise
rigidity s does not divide r - 1 for distinct large factors, the 2-adic rigidity
3 * 2^97 | n + 1 and the exact window equation at the equation level: the density
route alone is saturated (the 14-clause refinement B14 = 1.4127299852... gives
|L| >= 845 at best, since the product over the 844 smallest primes > 541 equals
0.7090065484... against the cap 0.7089580226..., while any feasible vertex cover
bounds B* <= 1.4245, capping such arguments at 909). Desk notes #2070111 and
#2069859; exact-rational evidence scripts cnf_bound2_t63 / window_kill_t63 /
oneliner_t63 and the T62/T63 sections of the working draft.
Local tools/lint.py pre-submission: ok=true, errors=[].
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Density cap: at least 113 prime factors > 541 (exact-rational certificate). -/
def H1 : Prop := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 2 = 1 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  n + 1 = 3 * n.totient → 98 ≤ n.primeFactors.card →
  113 ≤ (n.primeFactors.filter (fun q => 541 < q)).card

/-- Equation core: the constrained family admits no solution of n + 1 = 3 * phi(n). -/
def H2 : Prop := ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  98 ≤ n.primeFactors.card → 113 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
  n + 1 ≠ 3 * n.totient

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hs h3 hcard h96 h5 hge98 heq
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp
  have hn0 : p - 2 ≠ 0 := by omega
  have hodd : (p - 2) % 2 = 1 := by omega
  have hn96 : (p - 2) % 96 = 95 := by omega
  have heq' : (p - 2) + 1 = 3 * Nat.totient (p - 2) := by omega
  exact h2 (p - 2) hn0 hs hn96 h3 h5 hge98 (h1 (p - 2) hn0 hs hodd h3 h5 heq' hge98) heq'

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

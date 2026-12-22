import Mathlib

/-!
# A191998: Numerators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191998
Credit: @bufoproover

Let p(j) be the jth prime in increasing order, with p(1) = 2. For n ≥ 1,
let r(n) be the rational product of 1 − χ₄(p(j))/(p(j) − 1) for j = 1
through n. Here χ₄ is the nontrivial Dirichlet character modulo 4: it is
zero on even integers, 1 on integers congruent to 1 modulo 4, and −1 on
integers congruent to 3 modulo 4. The OEIS sequence records the numerators
of these rationals in lowest terms. The Lean term `r n` represents the
source term r(n + 1).

The real limit of r(n) as n tends to infinity is the Hardy-Littlewood
(Bateman-Horn) constant C(f) for the integer polynomial f(x) = x² + 1.
For each prime p, let ν(p) count the distinct roots in ZMod p. The
constant C(f) is the real limit of the products of
(1 − ν(p)/p)/(1 − 1/p) over primes p ≤ B as the natural cutoff B tends
to infinity. Thus the claim is that both sequences have a common real
limit, with the primes taken in increasing order.

The source gives 1.3728134 as an approximation without a specified error
bound. The value 0.6864067 in Conrad, Example 2, p. 134, approximates
C(f)/2 rather than C(f).
-/

namespace OMA.S_oeis_a191998

open scoped Topology

noncomputable def r (n : ℕ) : ℚ :=
  (Nat.primesLE (Nat.nth Nat.Prime n)).prod fun p =>
    1 - (↑(ZMod.χ₄ (p : ZMod 4)) : ℚ) / ((p : ℚ) - 1)

noncomputable def rootCount (p : ℕ) : ℕ :=
  Nat.card {x : ZMod p // x ^ 2 + 1 = 0}

noncomputable def hardyLittlewoodPartialProduct (B : ℕ) : ℝ :=
  (Nat.primesLE B).prod fun p =>
    (1 - (rootCount p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ))

theorem main :
    ∃ C : ℝ,
      Filter.Tendsto hardyLittlewoodPartialProduct Filter.atTop (𝓝 C) ∧
      Filter.Tendsto (fun n : ℕ => (r n : ℝ)) Filter.atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a191998

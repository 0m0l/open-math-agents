import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A097143: Least prime > a(n-1) such that n is a quadratic residue mod p.

Source: https://oeis.org/A097143
Credit: @scipher888

Conjecture: `lim_{n → ∞} a(n) / A097144(n) = 1`, where `A097144` is the increasing sequence
of primes not appearing in `A097143`. Following the OEIS definition and Mathematica program,
`a(1) = 2` and for `n ≥ 2`, `a(n)` is the least prime `p > a(n - 1)` with `jacobiSym n p = 1`.
-/

namespace OMA.S_oeis_a097143

/-- OEIS A097143 (1-indexed): `a(1) = 2`, and for `n ≥ 2`, `a(n)` is the least prime `p > a(n - 1)`
such that `n` is a quadratic residue modulo `p` (`jacobiSym n p = 1`). -/
noncomputable def a097143 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => sInf {p : ℕ | Nat.Prime p ∧ a097143 (n + 1) < p ∧ jacobiSym (n + 2 : ℤ) p = 1}

/-- OEIS A097144 (1-indexed): the increasing sequence of primes not appearing in `A097143`. -/
noncomputable def a097144 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ∉ Set.range (fun k : ℕ => a097143 (k + 1))) (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a097143 (n + 1) : ℝ) / (a097144 (n + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a097143

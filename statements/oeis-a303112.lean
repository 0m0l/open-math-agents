import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A303112: Primes p such that (r-q)/(q-p) = 2 or 1/2 for consecutive primes p < q < r.

Source: https://oeis.org/A303112
Credit: @scipher888

Formula conjecture: `lim_{n → ∞} n / primepi(a(n)) > k > 0` for some `k`, i.e., the asymptotic
relative density of `A303112` among the primes exists and is strictly positive.
-/

namespace OMA.S_oeis_a303112

/-- `p` belongs to OEIS A303112: `p < q < r` are three consecutive primes with
`(r - q) / (q - p) = 2` or `1 / 2`. -/
def InA303112 (p : ℕ) : Prop :=
  ∃ i : ℕ,
    p = Nat.nth Nat.Prime i ∧
    let q := Nat.nth Nat.Prime (i + 1)
    let r := Nat.nth Nat.Prime (i + 2)
    r - q = 2 * (q - p) ∨ 2 * (r - q) = q - p

/-- OEIS A303112 (1-indexed): the increasing sequence of primes in `InA303112`. -/
noncomputable def a303112 (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth InA303112 (n - 1)

theorem main :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (Nat.primeCounting (a303112 (n + 1)) : ℝ))
        Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a303112

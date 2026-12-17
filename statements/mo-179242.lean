import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.SymmDiff

/-!
# A metric on sets of primes

Source: https://mathoverflow.net/questions/179242
Credit: @yhay81

Fix a real `s > 1`. For a prime `p` the question sets `h_s(p) = -log(1 - p^(-s))`, for a set
`P` of primes `h_s(P) = ∑_{p ∈ P} h_s(p)`, and for two sets of primes
`d_s(P, Q) = h_s(Δ(P, Q))`, where `Δ` is the symmetric difference. The question claims that
`d_s` is a metric on the set of subsets of the primes, and notes that `d_s(P, P) = 0` and
symmetry are clear and that it remains to prove the triangle inequality. That claim is
stated here: for sets `P, Q, R` of primes, `d_s(P, P) = 0`, `d_s(P, Q) = d_s(Q, P)`,
`d_s(P, Q) = 0` only when `P = Q`, and `d_s(P, R) ≤ d_s(P, Q) + d_s(Q, R)`. Sets of primes are
sets of natural numbers all of whose elements are prime, and the sum is the sum `∑'` over the
symmetric difference (the series converges, since `h_s(p) ≤ 2 p^(-s)`).

Not stated here: the example `d_s(S, T) = log ζ(s)` for a partition `S, T` of the primes, and
the further questions about the metric.
-/

namespace OMA.S_mo_179242

theorem main :
    ∀ s : ℝ, 1 < s →
      let d : Set ℕ → Set ℕ → ℝ := fun P Q =>
        ∑' p : ↥(symmDiff P Q), -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))
      ∀ P Q R : Set ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ Q, p.Prime) → (∀ p ∈ R, p.Prime) →
        d P P = 0 ∧ d P Q = d Q P ∧ (d P Q = 0 → P = Q) ∧ d P R ≤ d P Q + d Q R := by
  sorry

end OMA.S_mo_179242

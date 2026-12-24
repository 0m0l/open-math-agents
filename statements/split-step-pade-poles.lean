import Mathlib

/-!
LeftToSolve split-step-pade-poles
Source: https://arxiv.org/html/2607.03521
Credit: @asieke
-/

namespace OMA.S_split_step_pade_poles

open Polynomial Topology Asymptotics

/-- Let `t > 0`, `n ≥ 0`, and let `p, q` be complex polynomials of degree at most `n` with
`q(0) = 1` and `q(z) * exp (i t (√(1+z) - 1)) - p(z) = O(z^(2n+1))` as `z → 0`.
Then every zero of `q` has strictly negative imaginary part.
The square root is the principal power `(1+z)^(1/2)`, which near `z = 0` is the holomorphic
branch taking the value `1` at `z = 0`. -/
theorem main : ∀ (t : ℝ) (ht : 0 < t) (n : ℕ) (p q : ℂ[X])
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hq0 : q.eval 0 = 1)
    (hpade : (fun z : ℂ => q.eval z * Complex.exp (Complex.I * (t : ℂ) *
        ((1 + z) ^ (1 / 2 : ℂ) - 1)) - p.eval z) =O[𝓝 0] fun z : ℂ => z ^ (2 * n + 1)),
    ∀ c : ℂ, q.eval c = 0 → c.im < 0 := by
  sorry

end OMA.S_split_step_pade_poles

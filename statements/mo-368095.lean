import Mathlib

/-!
# Multinomial sums with every block count multiplied by B
Source: https://mathoverflow.net/questions/368095

For probabilities `p_1, ..., p_K` the asker considers
`S_m = sum over m_1+...+m_K = m of (B m)! / prod (B m_i)! * prod p_i^(B m_i)`
(which is the probability that a multinomial vector with `B m` trials has all counts
divisible by `B`) and asks for a closed form or asymptotic bounds.

Claim:
1. (closed form) for every `K`, `B >= 1`, `m` and probability vector `p`,
   `S_m = B^(-K) * sum over j : Fin K -> Fin B of (sum_i p_i * zeta^(j i))^(B m)`,
   where `zeta = exp(2 pi i / B)` (roots-of-unity filter).
2. (asymptotics) if all `p_i > 0`, then `B^(K-1) * S_m -> 1` as `m -> infinity`,
   i.e. `S_m ~ B^(1-K)`.
-/

namespace OMA.S_mo_368095

open Filter Topology

/-- The asker's sum, with the multinomial coefficient `(B m)! / prod (B m_i)!`. -/
noncomputable def S (K B m : ℕ) (p : Fin K → ℝ) : ℝ :=
  ∑ x ∈ Finset.Nat.antidiagonalTuple K m,
    (Nat.multinomial Finset.univ (fun i => B * x i) : ℝ) * ∏ i, p i ^ (B * x i)

theorem main : ∀ (K B : ℕ) (p : Fin K → ℝ), 0 < B → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    (∀ m : ℕ, ((S K B m p : ℝ) : ℂ) =
      ((B : ℂ) ^ K)⁻¹ * ∑ j : Fin K → Fin B,
        (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m)) ∧
    ((∀ i, 0 < p i) →
      Tendsto (fun m : ℕ => (B : ℝ) ^ (K - 1) * S K B m p) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_368095

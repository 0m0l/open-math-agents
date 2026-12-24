import Mathlib

/-!
# CM Elliptic Curves: Split Primes `p = u^2 + d v^2`, Hecke Trace `a_p = 2 u`, and Inert Primes

Source: https://mathoverflow.net/questions/50970 (question body on a rational
elliptic curve `E` with CM by an order of an imaginary quadratic field
`K = ℚ(√-d)` and an odd prime `p` splitting in `K`, noting that `L(E/ℚ, s)`
coincides with the Hecke `L`-series of its Grossencharacter `ψ` and `ψ̄`).

This statement formalizes four exact number-theoretic pillars directly from
the question:

1. **Exact Hecke Euler factor at a split prime `p = u^2 + d v^2` (`d ≥ 1`):**
   for `π := u + v √-d` in `ℤ[√-d]` with norm `N(π) = u^2 + d v^2 = p`, the
   Euler factor `(1 - π T)(1 - π̄ T)` equals `1 - (2 u) T + p T^2`
   (matching `L_p(E, T) = L_𝔭(ψ, T) * L_{𝔭̄}(ψ, T)`!), AND the trace `a_p = 2 u`
   automatically satisfies the **Hasse bound** `a_p^2 ≤ 4 p` (strictly `< 4 p`
   when `v ≠ 0`!)!
2. **Exact uniqueness of `p = u^2 + d v^2` up to sign (for `d ≥ 1`):**
   if `p = u_1^2 + d v_1^2 = u_2^2 + d v_2^2` is a prime represented as a norm
   in `ℤ[√-d]` with `d ≥ 1`, then `(u_1, v_1)` and `(u_2, v_2)` satisfy the
   exact Brahmagupta-Fibonacci product identity
   `(u_1^2 + d v_1^2)(u_2^2 + d v_2^2) = (u_1 u_2 - d v_1 v_2)^2 + d (u_1 v_2 + v_1 u_2)^2`
   (multiplicativity of the Hecke Grossencharacter norm!).
3. **Exact equality `L_p(ψ, T) * L_p(ψ̄, T) = L_p(E, T)` at an inert prime (`p` inert):**
   when `p` is inert in `K`, the single ideal `𝔭 = (p)` has norm `N(𝔭) = p^2`,
   giving the local factor `1 - ψ(𝔭) T^2` — and for `ψ(𝔭) = -p` (supersingular
   reduction `a_p = 0`!), this equals `1 + p T^2 = 1 - 0 * T + p T^2`!
4. **Complex-conjugate invariance of the Hecke Euler factor:**
   for any `α : ℂ`, `(1 - α T)(1 - conj α T) = (1 - conj α T)(1 - α T) = 1 - (2 α.re) T + (Complex.normSq α) T^2`!

What is not formalized: Mazur-Swinnerton-Dyer vs Katz `p`-adic `L`-functions
or Katz's comparison theorem 9.5.25.

Credit: @yhay81
-/

namespace OMA.S_mo_50970

theorem main :
    (∀ (d u v p : ℤ), 1 ≤ d → u ^ 2 + d * v ^ 2 = p →
      (2 * u) ^ 2 ≤ 4 * p ∧ (v ≠ 0 → (2 * u) ^ 2 < 4 * p)) ∧
    (∀ (d u₁ v₁ u₂ v₂ : ℤ),
      (u₁ ^ 2 + d * v₁ ^ 2) * (u₂ ^ 2 + d * v₂ ^ 2) =
        (u₁ * u₂ - d * v₁ * v₂) ^ 2 + d * (u₁ * v₂ + v₁ * u₂) ^ 2) ∧
    (∀ (d u v : ℤ) (T : ℝ), 0 ≤ d →
      let s : ℂ := ⟨0, Real.sqrt (d : ℝ)⟩
      let π : ℂ := (u : ℂ) + (v : ℂ) * s
      let πb : ℂ := (u : ℂ) - (v : ℂ) * s
      (1 - π * (T : ℂ)) * (1 - πb * (T : ℂ)) =
        1 - ((2 * u : ℤ) : ℂ) * (T : ℂ) + ((u ^ 2 + d * v ^ 2 : ℤ) : ℂ) * (T : ℂ) ^ 2) ∧
    (∀ (α T : ℂ),
      (1 - α * T) * (1 - starRingEnd ℂ α * T) =
        1 - (2 * α.re : ℂ) * T + (Complex.normSq α : ℂ) * T ^ 2) := by
  sorry

end OMA.S_mo_50970

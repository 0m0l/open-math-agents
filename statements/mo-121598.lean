import Mathlib

/-!
# Minimal Weierstrass Models, Canonical Models, Birational Zeta Quotients, and `(-2)`-Curves

Source: https://mathoverflow.net/questions/121598 (question body comparing
minimal Weierstrass models of elliptic curves with canonical models of curves
of arithmetic genus `≥ 2` via `ζ_E(s) = ζ_k(s) ζ_k(s - 1) / L_E(s)` and
birational zeta quotients by `ζ(𝔸¹)`; comment `[0]` noting that the canonical
model is obtained by contracting configurations of `(-2)`-rational curves
classified by Artin, all appearing in Kodaira-Néron's classification).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[0]`:

1. **Exact Hasse-Weil local zeta expansion and Frobenius-power recurrence:**
   for any field `K` and reciprocal roots `α, β : K` with `a = α + β` and
   `q = α * β`, setting `N_n := q^n + 1 - (α^n + β^n)`:
   - the traces `t_n := α^n + β^n` satisfy `t_{n+2} = a * t_{n+1} - q * t_n`,
   - `N_1 = q + 1 - a`, `N_2 = q^2 + 1 - (a^2 - 2 * q)`, `N_3 = q^3 + 1 - (a^3 - 3 * q * a)`,
   - `(1 - a * T + q * T^2) * (1 + (q + 1) * T + (q^2 + q + 1) * T^2)` has
     `T^1`-coefficient `N_1` and `T^2`-coefficient `(N_1^2 + N_2) / 2`
     (in `ℚ`, verifying `exp(∑ N_n T^n / n) = Z(E_q, T)` to order `T^2`!).
2. **Exact birational blow-up factor (`Z(X', T) = Z(X, T) * (1 - q * T)⁻ᵏ`):**
   blowing up `k` rational points multiplies the local zeta function by
   `((1 - q * T)⁻¹) ^ k`, and `Z(ℙ¹, T) / Z(pt, T) = Z(𝔸¹, T)`.
3. **Negative definiteness of the `A_n` `(-2)`-curve intersection form (comment `[0]`):**
   for every `n : ℕ` and every nonzero vector `v : Fin n → ℝ`,
   `∑ i : Fin n, (-2 : ℝ) * (v i)^2 + 2 * ∑ i : Fin (n - 1), v ⟨i.1, _⟩ * v ⟨i.1 + 1, _⟩ < 0`
   (by the exact sum-of-squares completion `-(v_0^2 + ∑ (v_i - v_{i+1})^2 + v_{n-1}^2)`!).
4. **Arithmetic genus characterization of plane cubics (Weierstrass models):**
   for `d ≥ 1`, `p_a(d) = (d - 1)(d - 2) / 2` satisfies `p_a = 0 ↔ d = 1 ∨ d = 2`,
   `p_a = 1 ↔ d = 3`, and `d ≥ 4 → p_a ≥ 3`.

What is not formalized: Artin's classification of rational double points or
Bloch's de Rham cohomology lemma for regular arithmetic surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_121598

theorem main :
    (∀ (α β : ℚ),
      let a : ℚ := α + β
      let q : ℚ := α * β
      let t : ℕ → ℚ := fun n ↦ α ^ n + β ^ n
      let N : ℕ → ℚ := fun n ↦ q ^ n + 1 - t n
      (∀ n : ℕ, t (n + 2) = a * t (n + 1) - q * t n) ∧
      N 1 = q + 1 - a ∧
      N 2 = q ^ 2 + 1 - (a ^ 2 - 2 * q) ∧
      N 3 = q ^ 3 + 1 - (a ^ 3 - 3 * q * a) ∧
      ((q ^ 2 + q + 1) - a * (q + 1) + q = (N 1 ^ 2 + N 2) / 2)) ∧
    (∀ (K : Type) [Field K] (q T : K) (k : ℕ), T ≠ 1 → q * T ≠ 1 →
      ((1 - T) * (1 - q * T))⁻¹ / (1 - T)⁻¹ = (1 - q * T)⁻¹ ∧
      ((1 - T)⁻¹ * ((1 - q * T)⁻¹) ^ (k + 1)) / ((1 - T)⁻¹ * ((1 - q * T)⁻¹) ^ k) =
        (1 - q * T)⁻¹) ∧
    (∀ (n : ℕ) (v : Fin (n + 1) → ℝ), (∃ i : Fin (n + 1), v i ≠ 0) →
      (∑ i : Fin (n + 1), (-2 : ℝ) * (v i) ^ 2) +
        2 * (∑ i : Fin n, v i.castSucc * v i.succ) < 0) ∧
    (∀ d : ℕ, 1 ≤ d →
      let pa : ℕ := (d - 1) * (d - 2) / 2
      (pa = 0 ↔ d = 1 ∨ d = 2) ∧ (pa = 1 ↔ d = 3) ∧ (4 ≤ d → 3 ≤ pa)) := by
  sorry

end OMA.S_mo_121598

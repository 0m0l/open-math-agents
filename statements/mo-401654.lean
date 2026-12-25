import Mathlib

/-!
# Semiclassical Virasoro `φ_{n,1}` `sl₂` representations, Casimir, and Bol intertwining

Source: https://mathoverflow.net/q/401654 (question body: semiclassical limit of
the irreducible Virasoro representation `φ_{n,1}` with highest weight
`h_{n,1} → -(n - 1)/2`, its `n`-dimensional irreducible `sl₂`-representation
via `L_{-1}, L_0, L_1`, and the `n`-th order differential operator
`ℱ_{-(n-1)/2} → ℱ_{(n+1)/2}` matching the null vector `N_n`).

Formalized results (for ALL integers `n ≥ 1` on `ℝ[X]`):
1. Primary-field `sl₂` differential-operator action of weight `h : ℝ`:
   `L_m^{(h)} p = -X^{m+1} p' - h (m + 1) X^m p` (`m = -1, 0, 1`) satisfies the
   exact Virasoro/Witt commutation relations `[L_0, L_{-1}] = L_{-1}`,
   `[L_1, L_0] = L_1`, and `[L_1, L_{-1}] = 2 L_0` for every `h : ℝ`.
2. At the degenerate weight `h_{n,1} = -(n - 1)/2`:
   - The `n`-dimensional subspace `{p ∈ ℝ[X] : deg p < n}` is invariant under
     `L_{-1}, L_0, L_1` (with `L_1(X^{n-1}) = 0`!).
   - The `sl₂` Casimir operator `C = L_0² - (1/2)(L_1 L_{-1} + L_{-1} L_1)` acts
     as the exact scalar `(n² - 1) / 4` on every polynomial `p ∈ ℝ[X]`.
3. Exact Bol intertwining theorem: the `n`-th order differential operator
   `∂^n : ℝ[X] → ℝ[X]` is an exact `sl₂`-equivariant map from weight
   `h_- = -(n - 1)/2` to weight `h_+ = (n + 1)/2`:
   `∂^n (L_m^{(h_-)} p) = L_m^{(h_+)} (∂^n p)` for all `m ∈ {-1, 0, 1}` and
   all `p ∈ ℝ[X]`, whose kernel is precisely `{p ∈ ℝ[X] : deg p < n}`.

Not formalized: KdV second Poisson structure on `ℂ[L_{-2}, L_{-3}, ...]` or
Virasoro singular vector formulas beyond the semiclassical `sl₂` intertwining.

Credit: @yhay81
-/

namespace OMA.S_mo_401654

/-- Primary-field generator `L_{-1}^{(h)} p = -p'`. -/
noncomputable def virLm1 (p : Polynomial ℝ) : Polynomial ℝ :=
  -Polynomial.derivative p

/-- Primary-field generator `L_0^{(h)} p = -X p' - h p`. -/
noncomputable def virL0 (h : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  -Polynomial.X * Polynomial.derivative p - h • p

/-- Primary-field generator `L_1^{(h)} p = -X^2 p' - 2 h X p`. -/
noncomputable def virL1 (h : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  -(Polynomial.X ^ 2) * Polynomial.derivative p - (2 * h) • (Polynomial.X * p)

/-- `sl₂` Casimir operator `L_0² - (1/2)(L_1 L_{-1} + L_{-1} L_1)` of weight `h`. -/
noncomputable def virCas (h : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  virL0 h (virL0 h p) - (1 / 2 : ℝ) • (virL1 h (virLm1 p) + virLm1 (virL1 h p))

/-- Exact `sl₂` commutation relations for `L_{-1}, L_0, L_1`, finite-dimensional invariance and Casimir eigenvalue `(n^2 - 1)/4` at `h = -(n-1)/2`, and exact Bol `∂^n` intertwining `ℱ_{-(n-1)/2} → ℱ_{(n+1)/2}` with kernel `{deg p < n}`. -/
theorem main : (∀ (h : ℝ) (p : Polynomial ℝ), virL0 h (virLm1 p) - virLm1 (virL0 h p) = virLm1 p ∧ virL1 h (virL0 h p) - virL0 h (virL1 h p) = virL1 h p ∧ virL1 h (virLm1 p) - virLm1 (virL1 h p) = (2 : ℝ) • virL0 h p) ∧ (∀ (n : ℕ), 1 ≤ n → let h := -(((n : ℝ) - 1) / 2); (∀ p : Polynomial ℝ, p.degree < (n : WithBot ℕ) → (virLm1 p).degree < n ∧ (virL0 h p).degree < n ∧ (virL1 h p).degree < n) ∧ virL1 h (Polynomial.X ^ (n - 1)) = 0 ∧ (∀ p : Polynomial ℝ, virCas h p = (((n : ℝ) ^ 2 - 1) / 4) • p)) ∧ (∀ (n : ℕ), 1 ≤ n → let hm := -(((n : ℝ) - 1) / 2); let hp := ((n : ℝ) + 1) / 2; ∀ p : Polynomial ℝ, Polynomial.derivative^[n] (virLm1 p) = virLm1 (Polynomial.derivative^[n] p) ∧ Polynomial.derivative^[n] (virL0 hm p) = virL0 hp (Polynomial.derivative^[n] p) ∧ Polynomial.derivative^[n] (virL1 hm p) = virL1 hp (Polynomial.derivative^[n] p) ∧ (Polynomial.derivative^[n] p = 0 ↔ p.degree < (n : WithBot ℕ))) := by sorry

end OMA.S_mo_401654

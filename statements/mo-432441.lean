import Mathlib

namespace OMA.S_mo_432441

/-!
# Variational and Scaling Properties of Escobar's Robin Yamabe Problem

Source: https://mathoverflow.net/questions/432441
(question body: Escobar's Yamabe problem on a compact manifold `(M, g)` with boundary,
energy `E(phi) = int_M (|nabla phi|^2 + c_n R phi^2) dv + ((n-2)/2) int_{dM} h phi^2 dsigma`,
quotient `Q_alpha(phi) = E(phi) / (int_M |phi|^{alpha+1} dv)^{2/(alpha+1)}`,
`c_n = (n-2)/(4(n-1))`, `alpha in (1, (n+2)/(n-2))`, and the Euler-Lagrange PDE with
Robin boundary condition `du/deta + ((n-2)/2) h u = 0`).

Conventions mapped to Mathlib:
- `c_n = (n - 2) / (4 * (n - 1))` for `n >= 3` as a real number.
- Parts 1 and 3 use the 1D interval `[a, b]` (`a < b`) with outward normal `+1` at `b`
  and `-1` at `a`, boundary mean curvatures `h_a, h_b : ℝ`, smooth functions
  `ContDiff ℝ 2 u` and `ContDiff ℝ 1 φ` on `ℝ`, and `intervalIntegral` over `volume`.
- Part 2 uses Euclidean space `Fin n → ℝ` with Lebesgue `volume` and `fderiv ℝ`.
- Part 4 treats the linear (`alpha = 1`), zero-scalar-curvature (`R = 0`), symmetric Robin
  eigenvalue problem on `[-L, L]` (`L > 0`, `h > 0`), showing existence and uniqueness of
  a principal frequency `mu in (0, pi/(2L))` giving a strictly positive `C^2` eigenfunction
  `cos (mu * x)` with quotient `mu^2 < (pi/(2L))^2`.

What is NOT stated:
- Higher-dimensional elliptic regularity up to the boundary (the reference question in the
  MO post), existence of smooth positive minimizers `u_alpha` for the nonlinear problem
  on a general compact Riemannian manifold with boundary, or the conformal geometry of
  the scalar and mean curvatures.

Credit: @yhay81
-/

theorem main :
    -- 1. 1D Escobar energy, bilinearized integration by parts, and Robin Euler-Lagrange variation
    (∀ (n : ℕ), 3 ≤ n →
      ∀ (a b : ℝ), a < b →
      ∀ (R : ℝ → ℝ), ContinuousOn R (Set.Icc a b) →
      ∀ (h_a h_b : ℝ),
      let c_n : ℝ := (n - 2 : ℝ) / (4 * (n - 1 : ℝ))
      let E (φ : ℝ → ℝ) : ℝ :=
        (∫ x in a..b, (deriv φ x) ^ 2 + c_n * R x * (φ x) ^ 2) +
          ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2)
      let B (u ψ : ℝ → ℝ) : ℝ :=
        (∫ x in a..b, deriv u x * deriv ψ x + c_n * R x * u x * ψ x) +
          ((n - 2 : ℝ) / 2) * (h_b * u b * ψ b + h_a * u a * ψ a)
      (∀ (u ψ : ℝ → ℝ),
        ContDiff ℝ 2 u →
        ContDiff ℝ 1 ψ →
        B u ψ =
          (∫ x in a..b, (-deriv (deriv u) x + c_n * R x * u x) * ψ x) +
            (deriv u b + ((n - 2 : ℝ) / 2) * h_b * u b) * ψ b +
            (-deriv u a + ((n - 2 : ℝ) / 2) * h_a * u a) * ψ a) ∧
      (∀ (α : ℝ), 1 < α →
        ∀ (u ψ : ℝ → ℝ),
          ContDiff ℝ 2 u →
          ContDiff ℝ 1 ψ →
          (∀ x ∈ Set.Icc a b, 0 < u x) →
          let J (φ : ℝ → ℝ) : ℝ := ∫ x in a..b, (φ x) ^ (α + 1)
          let Q (φ : ℝ → ℝ) : ℝ := E φ / (J φ) ^ (2 / (α + 1))
          0 < J u ∧
          HasDerivAt (fun t : ℝ => Q (fun x => u x + t * ψ x))
            (2 * (J u) ^ (-(2 / (α + 1))) *
              (B u ψ - Q u * (J u) ^ (2 / (α + 1) - 1) *
                ∫ x in a..b, (u x) ^ α * ψ x)) 0)) ∧
    -- 2. Homogeneity and critical scaling exponent alpha = (n+2)/(n-2) on R^n
    (∀ (n : ℕ), 3 ≤ n →
      ∀ (α : ℝ), 1 < α →
      ∀ (φ : (Fin n → ℝ) → ℝ),
      ∀ (c : ℝ), c ≠ 0 →
      let E₀ (f : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2
      let J₀ (f : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, |f x| ^ (α + 1)
      let Q₀ (f : (Fin n → ℝ) → ℝ) : ℝ := E₀ f / (J₀ f) ^ (2 / (α + 1))
      Q₀ (fun x => c * φ x) = Q₀ φ ∧
      ∀ (lam : ℝ), 0 < lam →
      let φ_lam : (Fin n → ℝ) → ℝ := fun x => lam ^ ((n - 2 : ℝ) / 2) * φ (lam • x)
      E₀ φ_lam = E₀ φ ∧
      J₀ φ_lam = lam ^ ((n - 2 : ℝ) * (α + 1) / 2 - (n : ℝ)) * J₀ φ ∧
      Q₀ φ_lam = lam ^ (2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ)) * Q₀ φ ∧
      (α < (n + 2 : ℝ) / (n - 2 : ℝ) ↔ 0 < 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ)) ∧
      (α = (n + 2 : ℝ) / (n - 2 : ℝ) ↔ 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) = 0) ∧
      ((n + 2 : ℝ) / (n - 2 : ℝ) < α ↔ 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) < 0)) ∧
    -- 3. Nonnegativity and trivial kernel when R >= 0, h >= 0 with at least one strict positivity
    (∀ (n : ℕ), 3 ≤ n →
      ∀ (a b : ℝ), a < b →
      ∀ (R : ℝ → ℝ), ContinuousOn R (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 ≤ R x) →
      ∀ (h_a h_b : ℝ), 0 ≤ h_a → 0 ≤ h_b →
      let c_n : ℝ := (n - 2 : ℝ) / (4 * (n - 1 : ℝ))
      let E (φ : ℝ → ℝ) : ℝ :=
        (∫ x in a..b, (deriv φ x) ^ 2 + c_n * R x * (φ x) ^ 2) +
          ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2)
      (∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → 0 ≤ E φ) ∧
      ((0 < h_a ∨ 0 < h_b ∨ ∃ x ∈ Set.Icc a b, 0 < R x) →
        ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ →
          (E φ = 0 ↔ ∀ x ∈ Set.Icc a b, φ x = 0))) ∧
    -- 4. Linear (alpha = 1), R = 0 symmetric Robin problem on [-L, L]: principal positive eigenfunction
    (∀ (n : ℕ), 3 ≤ n →
      ∀ (L h : ℝ), 0 < L → 0 < h →
      ∃! (μ : ℝ), μ ∈ Set.Ioo 0 (Real.pi / (2 * L)) ∧
        μ * Real.tan (μ * L) = ((n - 2 : ℝ) / 2) * h ∧
        let u : ℝ → ℝ := fun x => Real.cos (μ * x)
        (∀ x ∈ Set.Icc (-L) L, 0 < u x) ∧
        (∀ x : ℝ, deriv (deriv u) x + μ ^ 2 * u x = 0) ∧
        (deriv u L + ((n - 2 : ℝ) / 2) * h * u L = 0) ∧
        (-deriv u (-L) + ((n - 2 : ℝ) / 2) * h * u (-L) = 0) ∧
        (((∫ x in (-L)..L, (deriv u x) ^ 2) +
            ((n - 2 : ℝ) / 2) * (h * (u L) ^ 2 + h * (u (-L)) ^ 2)) /
            (∫ x in (-L)..L, (u x) ^ 2) = μ ^ 2) ∧
        μ ^ 2 < (Real.pi / (2 * L)) ^ 2) := by
  sorry

end OMA.S_mo_432441

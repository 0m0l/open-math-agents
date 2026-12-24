import Mathlib

/-!
# Conditioned diffusions: adjoint eigenfunctions and non-equivalence for OU, drift, and non-isotropic operators

Source: https://mathoverflow.net/q/108472 (question on whether the limiting behavior of Brownian
motion conditioned to stay in a domain `D` extends to general diffusion processes, and comment [0]
noting that it fails for an Ornstein–Uhlenbeck process and for non-isotropic diffusion processes).

The question asks about references for the fact that Brownian motion conditioned to stay in a
domain `D` behaves like a diffusion whose invariant/quasi-stationary distribution is governed by
the first Dirichlet eigenfunction of the Laplacian, and remarks that this should work for more
general diffusion processes. Comment [0] observes that this does not work for an arbitrary
diffusion process, citing the Ornstein–Uhlenbeck (OU) process and non-isotropic diffusions.

We formalize four exact generator/adjoint results (using `deriv` for 1D and partial derivatives):
1. Constant-drift diffusion `L_c u = u'' + 2 c u'` on `(0, π)` (`c ≠ 0`):
   `φ_c(x) = e^{-cx} sin x` is a positive Dirichlet eigenfunction of `L_c` with eigenvalue
   `-(1 + c²)`, `ψ_c(x) = e^{cx} sin x` is a positive Dirichlet eigenfunction of the formal
   adjoint `L_c^* v = v'' - 2 c v'` with the same eigenvalue, yet `φ_c` is NOT an eigenfunction
   of `L_c^*`, `ψ_c` is NOT a scalar multiple of `φ_c`, and `ψ_c` is NOT a scalar multiple of
   the Laplacian eigenfunction `sin`.
2. Ornstein–Uhlenbeck operator `L_OU u = u'' - x u'` on any bounded interval `(-a, a)` (`a > 0`):
   for every `C²` function `φ : ℝ → ℝ` with `φ > 0` on `(-a, a)`, `φ a = 0`, and `L_OU φ = -λ φ`
   on `(-a, a)`, the Gaussian-weighted function `ψ(x) = e^{-x²/2} φ(x)` solves the formal adjoint
   eigenproblem `L_OU^* ψ = ψ'' + x ψ' + ψ = -λ ψ` on `(-a, a)`, yet `ψ` is NOT a scalar multiple
   of `φ`, and `φ` itself is NOT an eigenfunction of `L_OU^*` for any eigenvalue `-μ`.
3. Non-isotropic (sheared) uniformly elliptic operator `L_c u = u_{xx} + 2 c u_{xy} + u_{yy}`
   (`|c| < 1`) on `(0, π)²`: the Dirichlet Laplacian first eigenfunction `φ(x, y) = sin x sin y`
   is an eigenfunction of `L_c` on `(0, π)²` if and only if `c = 0`.
4. Symmetric model case on `(0, π)`: for `L_0 u = u''`, `φ(x) = sin x` satisfies `L_0 φ = -φ`,
   `φ(0) = φ(π) = 0`, `φ > 0` on `(0, π)`, and the Doob `h`-transform invariant density
   `ρ(x) = φ(x)² = sin² x` satisfies the zero-adjoint equation `(ρ' - 2 (φ'/φ) ρ)' = 0` on
   `(0, π)`, while `φ` itself does NOT satisfy `(φ' - 2 (φ'/φ) φ)' = 0` on `(0, π)`.

What is not stated: probabilistic construction of the conditioned Brownian motion, existence of
the first Dirichlet eigenfunction for general domains in `ℝ^d`, or the `T → ∞` semigroup limit.

Credit: @yhay81
-/

namespace OMA.S_mo_108472

theorem main :
    -- 1. Constant-drift diffusion on (0, π): L_c and L_c* have distinct positive eigenfunctions.
    (∀ c : ℝ, c ≠ 0 →
      let φ : ℝ → ℝ := fun x => Real.exp (-c * x) * Real.sin x
      let ψ : ℝ → ℝ := fun x => Real.exp (c * x) * Real.sin x
      let lam : ℝ := 1 + c ^ 2
      φ 0 = 0 ∧ φ Real.pi = 0 ∧ (∀ x ∈ Set.Ioo 0 Real.pi, 0 < φ x) ∧
      ψ 0 = 0 ∧ ψ Real.pi = 0 ∧ (∀ x ∈ Set.Ioo 0 Real.pi, 0 < ψ x) ∧
      (∀ x : ℝ, deriv (deriv φ) x + 2 * c * deriv φ x = -lam * φ x) ∧
      (∀ x : ℝ, deriv (deriv ψ) x - 2 * c * deriv ψ x = -lam * ψ x) ∧
      (¬ ∃ μ : ℝ, ∀ x ∈ Set.Ioo 0 Real.pi,
        deriv (deriv φ) x - 2 * c * deriv φ x = -μ * φ x) ∧
      (¬ ∃ κ : ℝ, ∀ x ∈ Set.Ioo 0 Real.pi, ψ x = κ * φ x) ∧
      (¬ ∃ κ : ℝ, ∀ x ∈ Set.Ioo 0 Real.pi, ψ x = κ * Real.sin x)) ∧
    -- 2. Ornstein–Uhlenbeck operator on (-a, a): adjoint eigenfunction is e^{-x²/2} φ, never φ.
    (∀ (a lam : ℝ) (φ : ℝ → ℝ),
      0 < a →
      ContDiff ℝ (2 : ℕ) φ →
      (∀ x ∈ Set.Ioo (-a) a, 0 < φ x) →
      φ a = 0 →
      (∀ x ∈ Set.Ioo (-a) a, deriv (deriv φ) x - x * deriv φ x = -lam * φ x) →
      let ψ : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2) * φ x
      (∀ x ∈ Set.Ioo (-a) a,
        deriv (deriv ψ) x + x * deriv ψ x + ψ x = -lam * ψ x) ∧
      (¬ ∃ κ : ℝ, ∀ x ∈ Set.Ioo (-a) a, ψ x = κ * φ x) ∧
      (¬ ∃ μ : ℝ, ∀ x ∈ Set.Ioo (-a) a,
        deriv (deriv φ) x + x * deriv φ x + φ x = -μ * φ x)) ∧
    -- 3. Non-isotropic elliptic operator u_xx + 2c u_xy + u_yy on (0, π)².
    (∀ c : ℝ, |c| < 1 →
      let φ : ℝ × ℝ → ℝ := fun p => Real.sin p.1 * Real.sin p.2
      (∃ lam : ℝ, ∀ x ∈ Set.Ioo 0 Real.pi, ∀ y ∈ Set.Ioo 0 Real.pi,
        deriv (deriv (fun s => φ (s, y))) x +
          2 * c * deriv (fun s => deriv (fun t => φ (s, t)) y) x +
          deriv (deriv (fun t => φ (x, t))) y = -lam * φ (x, y)) ↔ c = 0) ∧
    -- 4. Doob h-transform of Laplacian on (0, π): φ² (not φ) is invariant for the Q-process.
    (let φ : ℝ → ℝ := Real.sin
     let ρ : ℝ → ℝ := fun x => φ x ^ 2
     (∀ x ∈ Set.Ioo 0 Real.pi,
       deriv (fun y => deriv ρ y - 2 * (deriv φ y / φ y) * ρ y) x = 0) ∧
     (¬ ∀ x ∈ Set.Ioo 0 Real.pi,
       deriv (fun y => deriv φ y - 2 * (deriv φ y / φ y) * φ y) x = 0)) := by
  sorry

end OMA.S_mo_108472

import Mathlib

/-!
# Abelian theta heat equation, projective flatness, and Atiyah algebra twist

Source: https://mathoverflow.net/q/252074 (question body: Hitchin projective
connection following Welters' heat equation on abelian theta functions,
flat projective connections on vector bundles, and the Atiyah algebra of
first-order differential operators twisted by central charge `c / 2`).

Formalized results:
1. Welters' abelian theta heat equation for Fourier modes
   `θ_n(z, τ) = exp(i π n² τ + 2 π i n z)` and finite theta sums
   `∑ c_j θ_{n_j}(z, τ)`:
   `∂_τ θ(z, τ) = (1 / (4 π i)) ∂_{zz} θ(z, τ)` for all `z, τ : ℂ`.
2. Projective flatness in `Mat_m(ℂ)`:
   if a curvature matrix `F = α • I` is scalar, its adjoint action `[F, X]`
   vanishes for every `X ∈ Mat_m(ℂ)`; shifting a connection `(A, B)` by a
   scalar 1-form `(φ • I, ψ • I)` leaves the commutator `[A, B]` unchanged and
   shifts curvature `d₁ B - d₂ A + [A, B]` by `(d₁ ψ - d₂ φ) • I`.
3. Atiyah algebra of first-order differential operators on `C²(ℝ, ℂ)`:
   for `D(a, b) f = a * f' + b * f`, the commutator `[D(a₁, b₁), D(a₂, b₂)]`
   equals `D(a₁ a₂' - a₂ a₁', a₁ b₂' - a₂ b₁')`, and for every central charge
   `c : ℂ`, the twist `(a, b) ↦ (a, (c / 2) * b)` is a Lie-algebra
   homomorphism for this bracket.

Not formalized: Laszlo's global isomorphism between the Hitchin connection and
the TUY/WZW conformal blocks connection over `ℳ_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_252074

/-- Single Fourier mode `exp(i π n² τ + 2 π i n z)` of the abelian theta function. -/
noncomputable def thetaMode (n : ℤ) (z τ : ℂ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (n : ℂ) ^ 2 * τ + 2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- First-order differential operator `D(a, b) f(x) = a(x) f'(x) + b(x) f(x)`. -/
noncomputable def atiyahOp (a b f : ℝ → ℂ) (x : ℝ) : ℂ :=
  a x * deriv f x + b x * f x

/-- Abelian theta heat equation on Fourier sums, projective flatness of scalar curvature matrices, and the Lie bracket and central-charge twist of the Atiyah algebra of first-order differential operators. -/
theorem main : (∀ (m : ℕ) (coef : Fin m → ℂ) (freq : Fin m → ℤ) (z τ : ℂ), let θ := fun w t => ∑ j : Fin m, coef j * thetaMode (freq j) w t; deriv (fun t => θ z t) τ = (1 / (4 * (Real.pi : ℂ) * Complex.I)) * deriv (fun s => deriv (fun w => θ w τ) s) z) ∧ (∀ (m : ℕ) (α φ ψ dφ dψ : ℂ) (A B dA dB X : Matrix (Fin m) (Fin m) ℂ), (α • (1 : Matrix (Fin m) (Fin m) ℂ)) * X - X * (α • 1) = 0 ∧ (dB + dψ • 1) - (dA + dφ • 1) + ((A + φ • 1) * (B + ψ • 1) - (B + ψ • 1) * (A + φ • 1)) = (dB - dA + (A * B - B * A)) + (dψ - dφ) • 1) ∧ (∀ (a₁ b₁ a₂ b₂ f : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ a₁ x → DifferentiableAt ℝ a₂ x → DifferentiableAt ℝ b₁ x → DifferentiableAt ℝ b₂ x → ContDiff ℝ 2 f → atiyahOp a₁ b₁ (atiyahOp a₂ b₂ f) x - atiyahOp a₂ b₂ (atiyahOp a₁ b₁ f) x = atiyahOp (fun t => a₁ t * deriv a₂ t - a₂ t * deriv a₁ t) (fun t => a₁ t * deriv b₂ t - a₂ t * deriv b₁ t) f x) ∧ (∀ (c : ℂ) (a₁ b₁ a₂ b₂ : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ b₁ x → DifferentiableAt ℝ b₂ x → a₁ x * deriv (fun t => c / 2 * b₂ t) x - a₂ x * deriv (fun t => c / 2 * b₁ t) x = c / 2 * (a₁ x * deriv b₂ x - a₂ x * deriv b₁ x)) := by sorry

end OMA.S_mo_252074

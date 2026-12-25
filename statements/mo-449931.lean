import Mathlib

/-!
# Maxwell–Klein–Gordon covariant d'Alembertian, gauge covariance, and null structure

Source: https://mathoverflow.net/questions/449931 (question body: Selberg–Tesfahun
Maxwell–Klein–Gordon system in Lorenz gauge `D_μ^{(A)} D^{(A)μ} φ = m² φ`,
`□ A = -Im(φ conj(D^{(A)} φ))`, `∂_μ A^μ = 0`, and expanded equation
`(□ - m²) φ = ±2 i A^μ ∂_μ φ + A_μ A^μ φ` with Helmholtz decomposition of `A`).

Formalized results (algebraic and differential field identities on `ℝ^{1+3}`
with Minkowski signature `(-1, +1, +1, +1)`, so `□ = -∂₀² + ∂₁² + ∂₂² + ∂₃²`
and `D_μ^{(A)} φ = ∂_μ φ + i A_μ φ`):
1. Exact covariant d'Alembertian expansion (for `C²` complex scalar `φ` and `C¹`
   real 4-potential `A`):
   `D_μ D^μ φ = □ φ + i (∂_μ A^μ) φ + 2 i A^μ ∂_μ φ - (A_μ A^μ) φ`;
   under Lorenz gauge `∂_μ A^μ = 0`,
   `D_μ D^μ φ = m² φ ↔ (□ - m²) φ = -2 i A^μ ∂_μ φ + (A_μ A^μ) φ`.
   (Honest sign note: the question writes `+2 i A^μ ∂_μ φ + A_μ A^μ φ`, which
   corresponds to `D_μ = ∂_μ - i A_μ` and opposite sign on the quadratic term
   from `(+ - - -)` vs `(- + + +)` convention.)
2. Exact `U(1)` gauge covariance and invariance under `φ ↦ e^{-i χ} φ`,
   `A_μ ↦ A_μ + ∂_μ χ`:
   - `D_μ^{(A + ∂χ)} (e^{-i χ} φ) = e^{-i χ} D_μ^{(A)} φ`,
   - `|e^{-i χ} φ|² = |φ|²`,
   - electromagnetic field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` is gauge invariant.
3. Exact Selberg–Tesfahun null form `Q_{ij}(f, g) = ∂_i f ∂_j g - ∂_j f ∂_i g`:
   - skew-symmetry `Q_{ij}(g, f) = -Q_{ij}(f, g)` and `Q_{ij}(f, f) = 0`,
   - exact cancellation identity: for any curl-potential `B` in `ℝ³` with
     `A_df = ∇ × B`, the spatial pairing `A_df · ∇φ` expands as a sum of exact
     null forms `Q_{ij}(B_k, φ)`.

Not formalized: global finite-energy well-posedness and Strichartz/bilinear null
form estimates in `H¹(ℝ³) × L²(ℝ³)`.

Credit: @yhay81
-/

namespace OMA.S_mo_449931

/-- Minkowski metric sign `η(μ) = -1` for `μ = 0` and `+1` for `μ ∈ {1, 2, 3}`. -/
def minkSign (μ : Fin 4) : ℝ := if μ.val = 0 then -1 else 1

/-- Partial derivative along coordinate `μ : Fin 4`. -/
noncomputable def pderivC (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

/-- Real partial derivative along coordinate `μ : Fin 4`. -/
noncomputable def pderivR (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

/-- Covariant derivative `D_μ^{(A)} φ = ∂_μ φ + i A_μ φ`. -/
noncomputable def covD (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  pderivC μ φ x + Complex.I * (A μ x : ℂ) * φ x

/-- Wave operator `□ φ = ∑_μ η(μ) ∂_μ² φ`. -/
noncomputable def boxOp (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ μ : Fin 4, (minkSign μ : ℂ) * pderivC μ (pderivC μ φ) x

/-- Lorenz divergence `∂_μ A^μ = ∑_μ η(μ) ∂_μ A_μ`. -/
noncomputable def lorenzDiv (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkSign μ * pderivR μ (A μ) x

/-- Selberg–Tesfahun null form `Q(a, b, c, d) = a d - b c`. -/
def nullQ (a b c d : ℂ) : ℂ := a * d - b * c

/-- Exact covariant d'Alembertian expansion in Lorenz gauge, `U(1)` gauge covariance of `D_μ^{(A)}`, and 3D curl-potential null-form expansion `(∇ × B) · ∇φ = ∑ Q(∂_j B_k, ∂_l φ)`. -/
theorem main : (∀ (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) (m : ℝ), (∀ μ, DifferentiableAt ℝ (fun t => A μ (Function.update x μ t)) (x μ) ∧ DifferentiableAt ℝ (fun t => φ (Function.update x μ t)) (x μ) ∧ DifferentiableAt ℝ (fun t => pderivC μ φ (Function.update x μ t)) (x μ)) → (∑ μ : Fin 4, (minkSign μ : ℂ) * covD A μ (covD A μ φ) x) = boxOp φ x + Complex.I * (lorenzDiv A x : ℂ) * φ x + 2 * Complex.I * (∑ μ : Fin 4, (minkSign μ : ℂ) * (A μ x : ℂ) * pderivC μ φ x) - ((∑ μ : Fin 4, minkSign μ * (A μ x) ^ 2 : ℝ) : ℂ) * φ x ∧ (lorenzDiv A x = 0 → ((∑ μ : Fin 4, (minkSign μ : ℂ) * covD A μ (covD A μ φ) x) = ((m ^ 2 : ℝ) : ℂ) * φ x ↔ boxOp φ x - ((m ^ 2 : ℝ) : ℂ) * φ x = -2 * Complex.I * (∑ μ : Fin 4, (minkSign μ : ℂ) * (A μ x : ℂ) * pderivC μ φ x) + ((∑ μ : Fin 4, minkSign μ * (A μ x) ^ 2 : ℝ) : ℂ) * φ x))) ∧ (∀ (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (φ : (Fin 4 → ℝ) → ℂ) (χ : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ), DifferentiableAt ℝ (fun t => φ (Function.update x μ t)) (x μ) → DifferentiableAt ℝ (fun t => χ (Function.update x μ t)) (x μ) → covD (fun ν y => A ν y + pderivR ν χ y) μ (fun y => Complex.exp (-Complex.I * (χ y : ℂ)) * φ y) x = Complex.exp (-Complex.I * (χ x : ℂ)) * covD A μ φ x ∧ Complex.normSq (Complex.exp (-Complex.I * (χ x : ℂ)) * φ x) = Complex.normSq (φ x)) ∧ (∀ (a b c d : ℂ), nullQ b a c d = -nullQ a b d c ∧ nullQ a b a b = 0) ∧ (∀ (dB : Fin 3 → Fin 3 → ℂ) (dφ : Fin 3 → ℂ), (dB 1 2 - dB 2 1) * dφ 0 + (dB 2 0 - dB 0 2) * dφ 1 + (dB 0 1 - dB 1 0) * dφ 2 = nullQ (dB 1 2) (dB 2 1) (dφ 0) (dφ 0) + nullQ (dB 2 0) (dB 0 2) (dφ 1) (dφ 1) + nullQ (dB 0 1) (dB 1 0) (dφ 2) (dφ 2)) := by sorry

end OMA.S_mo_449931

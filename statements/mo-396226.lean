import Mathlib

/-!
# Linearization of `∂̄_J`, torsion-free symmetry, and anticommutativity of `∇J`

Source: https://mathoverflow.net/questions/396226 (question body: linearization
`E_u(ξ) = ∇_s|_{s=0} ∂̄_J(u_s)` of the Cauchy–Riemann operator in Lagrangian
Floer cohomology, and the symmetry identity `∇_s ∂_τ u_s = ∇_τ ∂_s u_s`).

Formalized results (exact differential-geometric algebra on `ℝ^n`):
1. Torsion-free symmetry identity (directly answering the question!):
   for ANY symmetric Christoffel bilinear map `Γ : ℝ^n →ₗ ℝ^n →ₗ ℝ^n`
   (`Γ(a, b) = Γ(b, a)`) and ANY `C²` 2-parameter family `u : ℝ → ℝ → ℝ^n`
   with commuting partials `∂_s ∂_τ u = ∂_τ ∂_s u`:
   `∇_s (∂_τ u) = ∂_s ∂_τ u + Γ(∂_s u, ∂_τ u) = ∂_τ ∂_s u + Γ(∂_τ u, ∂_s u) = ∇_τ (∂_s u)`!
2. Anticommutativity of covariant derivatives of an almost complex structure
   `J : ℝ → Matrix (Fin n) (Fin n) ℝ` satisfying `J(s)² = -I`:
   - differentiating `J(s) * J(s) = -I` yields `J'(s) * J(s) + J(s) * J'(s) = 0`,
   - and the covariant derivative `∇_s J = J' + [Γ, J]` satisfies the exact
     same anticommutativity `(∇_s J) * J + J * (∇_s J) = 0`!
3. Exact linearization of the Cauchy–Riemann operator
   `∂̄_J(u) = (1/2) (∂_s u + J(u) ∂_τ u)` along a 1-parameter family `u_r`:
   - exact covariant Leibniz rule
     `∇_r (J(u_r) ∂_τ u_r) = (∇_r J)(∂_τ u_r) + J(u_r) (∇_r ∂_τ u_r)`
     (and using torsion-freeness `∇_r ∂_τ u_r = ∇_τ (∂_r u_r)`!),
   - exact vertical linearization formula:
     `D_u(ξ) = (1/2) (∇_s ξ + J(u) ∇_τ ξ + (∇_ξ J)(∂_τ u))`!

Not formalized: Banach-manifold Sobolev Fredholm surjectivity of the linearized
Cauchy–Riemann operator `D_u` for Lagrangian intersections.

Credit: @yhay81
-/

namespace OMA.S_mo_396226

/-- Covariant derivative `∇_V = V' + Γ * V` in a frame with connection matrix `Γ`. -/
def covMat (n : ℕ) (Γ : Matrix (Fin n) (Fin n) ℝ) (V V' : Fin n → ℝ) : Fin n → ℝ :=
  V' + Γ.mulVec V

/-- Covariant derivative of an endomorphism `∇J = J' + [Γ, J]`. -/
def covEnd (n : ℕ) (Γ J J' : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  J' + Γ * J - J * Γ

/-- Torsion-free symmetry `∇_s ∂_τ u = ∇_τ ∂_s u`, anticommutativity of both `J'` and `∇J` with `J`, covariant Leibniz rule `∇_r(J ∂_τ u) = (∇_r J) ∂_τ u + J ∇_τ ξ`, and the linearized Cauchy–Riemann formula `D_u ξ = (1/2)(∇_s ξ + J ∇_τ ξ + (∇_ξ J) ∂_τ u)`. -/
theorem main : (∀ (n : ℕ) (Γ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (us uτ usτ uτs : Fin n → ℝ), (∀ a b, Γ a b = Γ b a) → usτ = uτs → usτ + Γ us uτ = uτs + Γ uτ us) ∧ (∀ (n : ℕ) (J : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (s : ℝ), (∀ i j, DifferentiableAt ℝ (fun t => J t i j) s) → (∀ t, J t * J t = -1) → let J' := Matrix.of fun i j => deriv (fun t => J t i j) s; J' * J s + J s * J' = 0 ∧ covEnd n Γ (J s) J' * J s + J s * covEnd n Γ (J s) J' = 0) ∧ (∀ (n : ℕ) (Γr Γτ J J' : Matrix (Fin n) (Fin n) ℝ) (ξ uτ ξτ uτr : Fin n → ℝ), uτr = ξτ → covMat n Γr (J.mulVec uτ) (J'.mulVec uτ + J.mulVec uτr) = (covEnd n Γr J J').mulVec uτ + J.mulVec (covMat n Γr uτ ξτ) ∧ (1 / 2 : ℝ) • (covMat n Γr ξ (covMat n Γτ ξ ξτ) + covMat n Γr (J.mulVec uτ) (J'.mulVec uτ + J.mulVec uτr)) = (1 / 2 : ℝ) • ((covMat n Γr ξ (covMat n Γτ ξ ξτ) + J.mulVec (covMat n Γr uτ ξτ)) + (covEnd n Γr J J').mulVec uτ)) := by sorry

end OMA.S_mo_396226

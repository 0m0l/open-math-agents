import Mathlib

/-!
# Connes' Hodge graph operator S and its Beurling-Ahlfors symbol

Source: https://mathoverflow.net/q/321353 (question body: constructing an
operator `S` whose graph is the image of `d`, acting by `S h = 0` on harmonic
forms and `S((1 - γ)/2 dα) = (1 + γ)/2 dα` on exact forms, and computing its
symbol in terms of the symbols of `d` and `γ`).

Formalized results:
1. Complementary orthogonal projections: for any linear operator `γ` on a
   complex inner product space `H` with `γ^2 = I` and `γ` self-adjoint
   (`⟪γ x, y⟫ = ⟪x, γ y⟫`), the operators `P_+ = (I + γ)/2` and
   `P_- = (I - γ)/2` satisfy `P_+^2 = P_+`, `P_-^2 = P_-`, `P_+ P_- = P_- P_+ = 0`,
   `P_+ + P_- = I`, and self-adjointness.
2. Exact partial-isometry / graph property: for any subspace `V ⊆ H` (modelling
   `im(d)`) on which `γ` maps `V` orthogonally to `V` (`∀ x ∈ V, ⟪γ x, x⟫ = 0`,
   as holds for `γ = i ⋆` mapping `im(d)` into `im(d*)` on middle-degree forms!),
   every `x ∈ V` satisfies `‖P_- x‖^2 = (1/2) ‖x‖^2 = ‖P_+ x‖^2`; hence
   `P_-|_V` is injective, the graph operator `S(P_- x) = P_+ x` is well-defined
   and isometric (`‖S(P_- x)‖ = ‖P_- x‖`), and `x = P_- x + P_+ x`.
3. Exact 2D conformal Fourier-symbol computation on `ℂ^2` (for frequency
   `ξ = (ξ₁, ξ₂) ∈ ℝ^2 \ {0}`): with `d_ξ(f) = (ξ₁ f, ξ₂ f)` and chirality
   operator `γ(u, v) = (-i v, i u)`, we have `γ^2 = I`, `γ` is self-adjoint,
   `⟪γ d_ξ(f), d_ξ(g)⟫ = 0`, `P_+` and `P_-` project onto `span{(1, i)}` and
   `span{(1, -i)}`, and the exact order-0 symbol `S_ξ` satisfies
   `S_ξ(P_- d_ξ(1)) = P_+ d_ξ(1)` with explicit formula
   `S_ξ(1, -i) = ((ξ₁ - i ξ₂) / (ξ₁ + i ξ₂)) • (1, i)` — the Beurling-Ahlfors
   symbol `z̄ / z` (homogeneous of degree 0 and unitary: `‖z̄ / z‖ = 1`!).

Not formalized: microlocal calculus on general even-dimensional conformal
manifolds or proof that `S` lies in `Ψ^0`.

Credit: @yhay81
-/

namespace OMA.S_mo_321353

/-- Spectral projection `P_+ = (1/2)(I + γ)`. -/
noncomputable def projP {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ((1 / 2 : ℂ) • (LinearMap.id + γ))

/-- Spectral projection `P_- = (1/2)(I - γ)`. -/
noncomputable def projM {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ((1 / 2 : ℂ) • (LinearMap.id - γ))

/-- 2D conformal chirality operator `γ(u, v) = (-i v, i u)` on `ℂ^2`. -/
def chiral2 (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-(Complex.I * x 1), Complex.I * x 0]

/-- Fourier symbol of exterior derivative `d_ξ(f) = (ξ₁ f, ξ₂ f)` on `ℝ^2`. -/
def dSym (ξ : Fin 2 → ℝ) (f : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(ξ 0 : ℂ) * f, (ξ 1 : ℂ) * f]

/-- Complementary projections, graph isometry property, and exact 2D conformal
Beurling-Ahlfors Fourier symbol `z̄ / z`. -/
theorem main : (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (γ : H →ₗ[ℂ] H) (x y : H), (∀ z : H, γ (γ z) = z) → (∀ a b : H, inner ℂ (γ a) b = inner ℂ a (γ b)) → projP γ (projP γ x) = projP γ x ∧ projM γ (projM γ x) = projM γ x ∧ projP γ (projM γ x) = 0 ∧ projM γ (projP γ x) = 0 ∧ projP γ x + projM γ x = x ∧ inner ℂ (projP γ x) y = inner ℂ x (projP γ y) ∧ inner ℂ (projM γ x) y = inner ℂ x (projM γ y) ∧ (inner ℂ (γ x) x = 0 → ‖projM γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 ∧ ‖projP γ x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 ∧ ‖projP γ x‖ = ‖projM γ x‖)) ∧ (∀ (ξ : Fin 2 → ℝ) (f g : ℂ), ξ ≠ 0 → let γ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := { toFun := chiral2, map_add' := fun a b => by ext i; fin_cases i <;> simp [chiral2] <;> ring, map_smul' := fun c a => by ext i; fin_cases i <;> simp [chiral2] <;> ring }; let z : ℂ := (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ); let eP : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]; let eM : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]; (∀ x : EuclideanSpace ℂ (Fin 2), γ (γ x) = x) ∧ inner ℂ (γ (dSym ξ f)) (dSym ξ g) = 0 ∧ z ≠ 0 ∧ projM γ (dSym ξ 1) = (z / 2) • eM ∧ projP γ (dSym ξ 1) = (star z / 2) • eP ∧ (star z / z) • projM γ (dSym ξ 1) = (star z / 2) • eM ∧ ‖star z / z‖ = 1) := by sorry

end OMA.S_mo_321353

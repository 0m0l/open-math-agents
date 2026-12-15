import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic

/-!
# Definition of a moment map with physical context

Source: https://mathoverflow.net/questions/347668

The question asks about the equivalence between the modern symplectic definition of a moment
map `μ : M → g*` (or its dual comoment map `μ* : g → C^∞(M)`, highlighted in the comment) and
classical angular momentum on `T*ℝ³ = ℝ³ × ℝ³` under the diagonal `SO(3)`-action:
1. For any real vector space `V` and any type `M`, maps `μ : M → Module.Dual ℝ V` are in
   canonical bijection with linear maps `μ* : V →ₗ[ℝ] (M → ℝ)` via `(μ* v) x = μ x v`.
2. On `T*ℝ³` with coordinates `(q, p) : (Fin 3 → ℝ) × (Fin 3 → ℝ)`, the comoment map
   `H_v(q, p) = ⟪v, q × p⟫` (dual to the classical angular momentum `μ(q, p) = q × p`) has
   Hamiltonian vector field `(∇_p H_v, -∇_q H_v) = (v × q, v × p)` — the exact infinitesimal
   generator of the diagonal `SO(3)`-action — and is a Lie algebra homomorphism from
   `(ℝ³, ×)` to the canonical Poisson bracket: `{H_u, H_v} = H_{u × v}`.
-/

namespace OMA.S_mo_347668

/-- Standard cross product on `ℝ³ = Fin 3 → ℝ`. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Standard dot product on `ℝ³ = Fin 3 → ℝ`. -/
def dot (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Angular momentum comoment map `H_v(q, p) = v · (q × p)` on `T*ℝ³`. -/
def angMomComoment (v : Fin 3 → ℝ) (qp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  dot v (cross qp.1 qp.2)

/-- Gradient `(∇_q H_v, ∇_p H_v)` of `H_v(q, p) = v · (q × p)` with respect to `q` and `p`. -/
def angMomGradQ (v : Fin 3 → ℝ) (qp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  cross qp.2 v

def angMomGradP (v : Fin 3 → ℝ) (qp : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  cross v qp.1

/-- Canonical Poisson bracket `{F, G} = ∇_q F · ∇_p G - ∇_p F · ∇_q G` evaluated via gradients. -/
def poissonBracket (gFq gFp gGq gGp : Fin 3 → ℝ) : ℝ :=
  dot gFq gGp - dot gFp gGq

/-- Moment maps `M → V*` are in canonical bijection with comoment maps `V →ₗ[ℝ] (M → ℝ)`, and
the classical angular momentum on `T*ℝ³` yields a comoment map whose Hamiltonian vector field
is the infinitesimal `so(3)`-action `(v × q, v × p)` and which preserves the Lie/Poisson bracket. -/
theorem main :
    (∀ (V M : Type) [AddCommGroup V] [Module ℝ V],
      Nonempty ((M → Module.Dual ℝ V) ≃ (V →ₗ[ℝ] (M → ℝ)))) ∧
    (∀ (u v q p δq δp : Fin 3 → ℝ),
      angMomComoment v (q + δq, p + δp) - angMomComoment v (q, p) =
        dot (angMomGradQ v (q, p)) δq + dot (angMomGradP v (q, p)) δp +
        dot v (cross δq δp) ∧
      (angMomGradP v (q, p) = cross v q ∧ -(angMomGradQ v (q, p)) = cross v p) ∧
      poissonBracket (angMomGradQ u (q, p)) (angMomGradP u (q, p))
        (angMomGradQ v (q, p)) (angMomGradP v (q, p)) =
        angMomComoment (cross u v) (q, p)) := by
  sorry

end OMA.S_mo_347668

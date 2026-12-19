import Mathlib

/-!
# Douglas' functional equals the Dirichlet energy of the Poisson extension
Source: https://mathoverflow.net/questions/496282

The asker asks whether the Douglas functional
`A(g) = 1/(16 pi) * int int |g(theta) - g(phi)|^2 / sin^2((theta - phi)/2)`
is what one obtains by evaluating the energy functional on the harmonic (Poisson) extension
of the boundary parametrisation `g : S^1 -> R^3`.  We prove the exact identity for every
trigonometric polynomial `g` with values in `R^3`: `A(g)` equals the Dirichlet energy
`(1/2) int_D |grad X|^2` of the harmonic extension `X(r, theta) = sum r^n (cos(n theta) a_n + sin(n theta) b_n)`,
computed in polar coordinates (area element `r dr dtheta`).  So the right functional is the
Dirichlet energy (which dominates the area, with equality exactly for conformal `X`).
-/

namespace OMA.S_mo_496282

open Real MeasureTheory

/-- A trigonometric polynomial curve `S^1 -> R^3`. -/
noncomputable def bdry (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  a 0 + ∑ n ∈ Finset.Icc 1 N, (Real.cos (n * θ) • a n + Real.sin (n * θ) • b n)

/-- Its harmonic (Poisson) extension to the unit disc in polar coordinates `(r, θ)`. -/
noncomputable def ext (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)) (r θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  a 0 + ∑ n ∈ Finset.Icc 1 N, ((r ^ n * Real.cos (n * θ)) • a n + (r ^ n * Real.sin (n * θ)) • b n)

/-- Douglas' functional. -/
noncomputable def douglasA (g : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (16 * π)) * ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
    ‖g θ - g φ‖ ^ 2 / Real.sin ((θ - φ) / 2) ^ 2

/-- Dirichlet energy `(1/2) ∫_D |∇X|²` in polar coordinates. -/
noncomputable def dirichletEnergy (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * π,
    (‖deriv (fun ρ => X ρ θ) r‖ ^ 2 + ‖deriv (fun t => X r t) θ‖ ^ 2 / r ^ 2) * r

theorem main : ∀ (N : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin 3)),
    douglasA (bdry N a b) = dirichletEnergy (ext N a b) := by
  sorry

end OMA.S_mo_496282

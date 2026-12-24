import Mathlib

/-!
# Can a quadratic chemical system without linear terms be chaotic?

Source: T. Plesa and J. C. Sprott, https://arxiv.org/abs/2601.02787 (2026)
Problem: https://lefttosolve.com/p/chem-chaos-no-linear-term
Credit: @nlhoahiep

Question, as the source states it: "A chemical dynamical system (CDS) in three concentrations
x,y,z ≥ 0 is a system of ordinary differential equations x'=f, y'=g, z'=h with real polynomials
f,g,h in which every monomial with a negative coefficient in f contains the factor x, every one in
g contains y, and every one in h contains z. 'Chaotic' here means: there is a compact set K
contained in {x,y,z ≥ 0}, invariant under the flow (all its solutions exist for all times and stay
in K), on which the time-one map has positive topological entropy. Consider CDS in which every
monomial is either constant or of degree exactly 2 (no linear monomial in any equation). Question:
can such a system be chaotic? The conjectured answer is no."

Conventions:
* The three concentrations are `v : Fin 3 → ℝ` (`v 0 = x`, `v 1 = y`, `v 2 = z`); the right-hand
  sides are `F : Fin 3 → MvPolynomial (Fin 3) ℝ`. A monomial of `F i` is a `d` in its support,
  with coefficient `(F i).coeff d`; it contains the factor of variable `i` when `1 ≤ d i`; its
  degree is `∑_j d j`.
* Chaotic: a compact `K` in the closed nonnegative orthant and a flow `Φ t v` defined for all real
  `t` and all `v ∈ K`, with `Φ 0 v = v`, `Φ t v ∈ K` and `d/dt Φ t v = F(Φ t v)`; the time-one map
  `Φ 1` has positive topological entropy on `K` (Mathlib's `coverEntropy`, for the product uniform
  structure on `Fin 3 → ℝ`, which on the compact `K` is the topological entropy). The vector field
  is polynomial, hence locally Lipschitz, so the solutions through points of `K` are unique and
  `Φ` is the flow of the source.

`main` states the conjectured answer: no such system is chaotic. Its negation (one chaotic system
of this form) disproves it.
-/

namespace OMA.S_chem_chaos_no_linear_term

open BigOperators

/-- `F` is a chemical dynamical system: a monomial with a negative coefficient in the equation of
variable `i` contains the factor `v i`. -/
def IsCDS (F : Fin 3 → MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ i (d : Fin 3 →₀ ℕ), (F i).coeff d < 0 → 1 ≤ d i

/-- The vector field of the polynomial system `F`. -/
noncomputable def field (F : Fin 3 → MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => MvPolynomial.eval v (F i)

/-- The system `v' = V v` is chaotic in the sense of the source. -/
def Chaotic (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (K : Set (Fin 3 → ℝ)) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
    IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 ≤ v i) ∧
    (∀ v ∈ K, Φ 0 v = v ∧ ∀ t, Φ t v ∈ K ∧ HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t) ∧
    0 < Dynamics.coverEntropy (Φ 1) K

/-- A three-variable chemical system whose monomials are all constant or quadratic is never
chaotic. -/
theorem main :
    ∀ F : Fin 3 → MvPolynomial (Fin 3) ℝ, IsCDS F →
      (∀ i, ∀ d ∈ (F i).support, (∑ j, d j) = 0 ∨ (∑ j, d j) = 2) →
      ¬ Chaotic (field F) := by
  sorry

end OMA.S_chem_chaos_no_linear_term

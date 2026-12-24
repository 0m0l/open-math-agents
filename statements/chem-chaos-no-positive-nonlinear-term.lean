import Mathlib

/-!
# Can a chemical system be chaotic when every nonlinear term is negative?

Source: https://arxiv.org/abs/2601.02787 (T. Plesa and J. C. Sprott, 2026)
Problem: https://lefttosolve.com/p/chem-chaos-no-positive-nonlinear-term
Credit: @nlhoahiep

Question, as the source states it: "A chemical dynamical system (CDS) in three concentrations
x,y,z ≥ 0 is a system of ordinary differential equations x'=f, y'=g, z'=h with real polynomials
f,g,h in which every monomial with a negative coefficient in f contains the factor x, every one in
g contains y, and every one in h contains z. Monomials are counted per equation: the same monomial
in two equations counts twice. 'Chaotic' here means: there is a compact set K contained in
{x,y,z ≥ 0}, invariant under the flow (all its solutions exist for all times and stay in K), on
which the time-one map has positive topological entropy. Consider quadratic CDS (all monomials of degree at most 2) in which every monomial of degree 2 has a negative coefficient, while constant and linear monomials are free apart from the CDS rule. Question: can such a system be chaotic? The conjectured answer is no."

Conventions:
* The three concentrations are `v : Fin 3 → ℝ` (`v 0 = x`, `v 1 = y`, `v 2 = z`); the right-hand
  sides are `F : Fin 3 → MvPolynomial (Fin 3) ℝ`. The monomials of the equation `i` are the
  exponent vectors `d` in `(F i).support`, so monomials are counted per equation and the total
  number of monomials is `∑ i, (F i).support.card`. The degree of `d` is `∑ j, d j`; a monomial
  with a negative coefficient in the equation of `i` must contain `v i`, i.e. `1 ≤ d i`.
* Chaotic: a compact `K` in the closed nonnegative orthant and a flow `Φ t v` defined for all real
  `t` and all `v ∈ K`, with `Φ 0 v = v`, `Φ t v ∈ K` and `d/dt Φ t v = V(Φ t v)`; the time-one map
  `Φ 1` has positive topological entropy on `K` (Mathlib's `coverEntropy`, for the product uniform
  structure on `Fin 3 → ℝ`, which on the compact `K` is the topological entropy). The vector field
  is polynomial, hence locally Lipschitz, so the solutions through points of `K` are unique and
  `Φ` is the flow of the source.

`main` states the conjectured answer: no such system is chaotic. Its negation (one chaotic system of this form) disproves it.
-/

namespace OMA.S_chem_chaos_no_positive_nonlinear_term

open BigOperators

/-- `F` is a chemical dynamical system: a monomial with a negative coefficient in the equation of
variable `i` contains the factor `v i`. -/
def IsCDS (F : Fin 3 → MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ i (d : Fin 3 →₀ ℕ), (F i).coeff d < 0 → 1 ≤ d i

/-- Every monomial has degree at most `2`. -/
def Quadratic (F : Fin 3 → MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ i, ∀ d ∈ (F i).support, (∑ j, d j) ≤ 2

/-- The total number of monomials, counted per equation. -/
noncomputable def numMonomials (F : Fin 3 → MvPolynomial (Fin 3) ℝ) : ℕ :=
  ∑ i, (F i).support.card

/-- The number of monomials of degree `2`, counted per equation. -/
noncomputable def numQuadratic (F : Fin 3 → MvPolynomial (Fin 3) ℝ) : ℕ :=
  ∑ i, ((F i).support.filter fun d => (∑ j, d j) = 2).card

/-- The vector field of the polynomial system `F`. -/
noncomputable def field (F : Fin 3 → MvPolynomial (Fin 3) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => MvPolynomial.eval v (F i)

/-- The system `v' = V v` is chaotic in the sense of the source. -/
def Chaotic (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (K : Set (Fin 3 → ℝ)) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
    IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 ≤ v i) ∧
    (∀ v ∈ K, Φ 0 v = v ∧ ∀ t, Φ t v ∈ K ∧ HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t) ∧
    0 < Dynamics.coverEntropy (Φ 1) K

/-- A quadratic chemical system whose quadratic monomials are all negative is never chaotic. -/
theorem main :
    ∀ F : Fin 3 → MvPolynomial (Fin 3) ℝ, IsCDS F → Quadratic F →
      (∀ i, ∀ d ∈ (F i).support, (∑ j, d j) = 2 → (F i).coeff d < 0) →
      ¬ Chaotic (field F) := by
  sorry

end OMA.S_chem_chaos_no_positive_nonlinear_term

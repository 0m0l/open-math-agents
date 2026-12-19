import Mathlib

/-!
# The weight-one differential equation `D_t² f + p₁ D_t f + p₂ f = 0`

Source: https://mathoverflow.net/questions/70283 (Differential Equations Satisfied by Modular
Forms), the answer. For a weight `k` modular form `f` and a weight `0` modular function `t`,
the answer writes the differential equation in terms of `D_t = t d/dt`, and for `k = 1` gives it
explicitly as `D_t² f + p₁ D_t f + p₂ f = 0` with
`p₁ = (D_q G₁ - 2 G₁ G₂) / G₁²`, `p₂ = -(D_q G₂ - G₂²) / G₁²`, `G₁ = D_q t / t`,
`G₂ = D_q f / f`, where `D_q = q d/dq`.

This file states that the equation holds, as an identity of differential algebra. Conventions:
the functions live in a field `K` (for instance meromorphic functions in `q`) with a derivation
`D : Derivation ℤ K K` playing the role of `D_q`; since `D_t = (t / D_q t) D_q` by the chain
rule, `D_t u` is modeled by `D u / G₁`. The hypotheses `f ≠ 0`, `t ≠ 0` and `D t ≠ 0` (so `t` is
not constant) make `G₁`, `G₂` and the division by `G₁` meaningful. The statement: with these
definitions, `D_t (D_t f) + p₁ * D_t f + p₂ * f = 0`.

Credit: @yhay81

Not stated here: the modularity of the coefficients (that `p₁`, `p₂` are modular functions,
rational in `t` for a Hauptmodul), the weights `k ≥ 2`, and the question's subject, explicit
bounds on the degrees of the polynomial coefficients.
-/

namespace OMA.S_mo_70283

/-- `G₁ = D_q t / t`. -/
def G1 {K : Type} [Field K] (D : Derivation ℤ K K) (t : K) : K := D t / t

/-- `G₂ = D_q f / f`. -/
def G2 {K : Type} [Field K] (D : Derivation ℤ K K) (f : K) : K := D f / f

/-- `D_t u = D_q u / G₁`, the chain rule form of `t d/dt`. -/
def Dt {K : Type} [Field K] (D : Derivation ℤ K K) (t u : K) : K := D u / G1 D t

/-- `p₁ = (D_q G₁ - 2 G₁ G₂) / G₁²`. -/
def p1 {K : Type} [Field K] (D : Derivation ℤ K K) (t f : K) : K :=
  (D (G1 D t) - 2 * G1 D t * G2 D f) / G1 D t ^ 2

/-- `p₂ = -(D_q G₂ - G₂²) / G₁²`. -/
def p2 {K : Type} [Field K] (D : Derivation ℤ K K) (t f : K) : K :=
  -(D (G2 D f) - G2 D f ^ 2) / G1 D t ^ 2

/-- The weight-one differential equation of the answer holds identically. -/
theorem main :
    ∀ (K : Type) [Field K] (D : Derivation ℤ K K) (t f : K), t ≠ 0 → f ≠ 0 → D t ≠ 0 →
      Dt D t (Dt D t f) + p1 D t f * Dt D t f + p2 D t f * f = 0 := by
  sorry

end OMA.S_mo_70283

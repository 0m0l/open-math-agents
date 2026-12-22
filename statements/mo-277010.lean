import Mathlib

namespace OMA.S_mo_277010

/-- The ADE family of simple plane curve singularity polynomials in `ℂ[x, y]`. -/
inductive ADEType : Type
  | A (n : ℕ) (hn : 1 ≤ n)
  | D (n : ℕ) (hn : 4 ≤ n)
  | E6
  | E7
  | E8

/-- The defining polynomial `f(x, y) ∈ ℂ[x, y]` of each ADE simple singularity. -/
noncomputable def adePoly : ADEType → MvPolynomial (Fin 2) ℂ
  | .A n _ => MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (n + 1)
  | .D n _ => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ (n - 1)
  | .E6    => MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 4
  | .E7    => MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
  | .E8    => MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 5

/-- A point `p ∈ ℂ²` is a singular point of `f ∈ ℂ[x, y]` if `f` and both partial
    derivatives `∂f/∂x`, `∂f/∂y` vanish at `p`. -/
def isSingularAt (f : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Prop :=
  MvPolynomial.eval p f = 0 ∧
  MvPolynomial.eval p (MvPolynomial.pderiv 0 f) = 0 ∧
  MvPolynomial.eval p (MvPolynomial.pderiv 1 f) = 0

/-- Every ADE simple singularity polynomial (`A_n` for `n ≥ 1`, `D_n` for `n ≥ 4`,
    `E_6`, `E_7`, `E_8`) has an isolated singularity at the origin `(0, 0) ∈ ℂ²`
    (MathOverflow 277010). -/
theorem main :
    ∀ (t : ADEType) (p : Fin 2 → ℂ),
      isSingularAt (adePoly t) p ↔ p = 0 := by
  sorry

end OMA.S_mo_277010

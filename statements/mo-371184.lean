import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Zariski closure and complex curve selection

Source: https://mathoverflow.net/questions/371184

Let `X ⊆ ℂ^n` be a quasi-affine variety (a locally closed subset in the Zariski topology), and
let `x ∈ closure(X) \ X` be a point in the Zariski closure of `X` outside `X`. Then there exists
a `ℂ`-algebra morphism `Spec(ℂ[[t]]) → closure(X)` (equivalently, a `ℂ`-algebra homomorphism
`ℂ[x_1, ..., x_n] →ₐ[ℂ] ℂ[[t]]` given by `f : Fin n → PowerSeries ℂ` killing the vanishing
ideal of `X`) such that the closed point `(t)` maps to `x` (`constantCoeff (f i) = x i`) and
the generic point `(0)` maps into `X` (there exists a polynomial `g` vanishing on
`closure(X) \ X` with `aeval f g ≠ 0`).
-/

namespace OMA.S_mo_371184

/-- Formal complex curve selection for quasi-affine varieties over `ℂ`: if `X ⊆ ℂ^n` is
locally closed in the Zariski topology and `x` lies in the Zariski closure of `X` outside `X`,
then there is a formal power series curve `f : Fin n → PowerSeries ℂ` factoring through the
Zariski closure of `X`, evaluating at `t = 0` to `x`, and whose generic point lies in `X`. -/
theorem main : ∀ (n : ℕ) (X : Set (Fin n → ℂ))
    (_hX : ∃ I J : Ideal (MvPolynomial (Fin n) ℂ),
      X = MvPolynomial.zeroLocus ℂ I \ MvPolynomial.zeroLocus ℂ J)
    (x : Fin n → ℂ)
    (_hx_cl : x ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X))
    (_hx_not : x ∉ X),
    ∃ f : Fin n → PowerSeries ℂ,
      (∀ p ∈ MvPolynomial.vanishingIdeal ℂ X, MvPolynomial.aeval f p = 0) ∧
      (∀ i, PowerSeries.constantCoeff (f i) = x i) ∧
      ∃ g : MvPolynomial (Fin n) ℂ,
        (∀ y ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X) \ X,
          MvPolynomial.eval y g = 0) ∧
        MvPolynomial.aeval f g ≠ 0 := by sorry

end OMA.S_mo_371184

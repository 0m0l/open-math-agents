import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# MathOverflow 355810 — Triviality of the canonical module for smooth affine plane curves in `D(q)`

If a smooth affine curve `C = Spec R` admits a closed immersion into a principal open subset
`D(q) = Spec k[x, y, q⁻¹] ⊆ 𝔸²_k`, then `R = k[x, y, q⁻¹] / (f)` where the Jacobian ideal
`(f, ∂_x f, ∂_y f)` is the unit ideal in `k[x, y, q⁻¹]`. Consequently, the module of Kähler
differentials `Ω_{R/k} = (R dx ⊕ R dy) / (∂_x f dx + ∂_y f dy)` is a free `R`-module of rank `1`
(trivial canonical bundle), obstructing closed immersions into `D(q)` for smooth affine curves
with nontrivial canonical bundle.
-/

namespace OMA.S_mo_355810

/-- For any commutative ring `k`, polynomials `q f : k[X_0, X_1]`, letting
`A = Localization.Away q`, `R = A / (f)`, and `π : k[X_0, X_1] →+* R` be the canonical map,
if `(f, ∂_0 f, ∂_1 f) = (1)` in `A`, then the module of differentials
`(R × R) ⧸ Submodule.span R {(π (∂_0 f), π (∂_1 f))}` is isomorphic to `R` as an `R`-module. -/
theorem main :
    ∀ (k : Type) [CommRing k] (q f : MvPolynomial (Fin 2) k),
      let A := Localization.Away q
      let ι : MvPolynomial (Fin 2) k →+* A := algebraMap (MvPolynomial (Fin 2) k) A
      let I : Ideal A := Ideal.span {ι f}
      let R := A ⧸ I
      let π : MvPolynomial (Fin 2) k →+* R := (Ideal.Quotient.mk I).comp ι
      Ideal.span ({ι f, ι (MvPolynomial.pderiv 0 f), ι (MvPolynomial.pderiv 1 f)} : Set A) = ⊤ →
      Nonempty
        (((R × R) ⧸ Submodule.span R
            ({(π (MvPolynomial.pderiv 0 f), π (MvPolynomial.pderiv 1 f))} : Set (R × R))) ≃ₗ[R] R) := by
  sorry

end OMA.S_mo_355810

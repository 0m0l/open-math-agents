import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# MathOverflow 497924 — Grassmannians of finite presentation

Over an affine base `Spec R`, if a finitely presented `R`-module `E` is presented as a quotient
of `R^(Fin e ⊕ Fin d)` by a finitely generated submodule `K`, then on the standard affine chart
`Spec R[x_{i,j}]` of `Grass^e(R^(e+d))` parametrizing rank-`e` quotients that restrict to the
identity on the `Fin e` summand, the closed subscheme `Grass^e(E)` is cut out by the ideal
`grassIdeal R e d K` expressing that the universal quotient vanishes on `K`.

Because `K` is finitely generated (the finite presentation hypothesis on `E`), `grassIdeal R e d K`
is finitely generated, so the affine chart coordinate ring `R[x_{i,j}] ⧸ grassIdeal R e d K` is
of finite presentation over `R`, and its `B`-points are precisely the rank-`e` quotients on the
chart that vanish on the base change of `K`.
-/

namespace OMA.S_mo_497924

/-- The polynomial in `R[x_{i,j}]` giving the `i`-th coordinate of the universal rank-`e`
quotient map evaluated at a relation `w : Fin e ⊕ Fin d → R`. -/
noncomputable def evalRel {R : Type} [CommRing R] {e d : ℕ}
    (w : Fin e ⊕ Fin d → R) (i : Fin e) : MvPolynomial (Fin e × Fin d) R :=
  MvPolynomial.C (w (Sum.inl i)) +
    ∑ j : Fin d, MvPolynomial.X (i, j) * MvPolynomial.C (w (Sum.inr j))

/-- The ideal in the standard Grassmannian chart `R[x_{i,j}]` cutting out rank-`e` quotients
that vanish on a submodule of relations `K`. -/
noncomputable def grassIdeal (R : Type) [CommRing R] (e d : ℕ)
    (K : Submodule R (Fin e ⊕ Fin d → R)) : Ideal (MvPolynomial (Fin e × Fin d) R) :=
  Ideal.span { p | ∃ w ∈ K, ∃ i : Fin e, p = evalRel w i }

/-- For a finitely generated relation submodule `K` (corresponding to a finitely presented
quotient module `E = R^(e+d) / K`), the chart ideal `grassIdeal R e d K` is finitely generated,
the chart coordinate ring of `Grass^e(E)` is a finitely presented `R`-algebra, and for every
`R`-algebra `B` a chart point `φ : R[x_{i,j}] →ₐ[R] B` lies in `Grass^e(E)(B)` if and only if
the induced quotient map vanishes on `K`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (e d : ℕ)
      (K : Submodule R (Fin e ⊕ Fin d → R)),
      K.FG →
      (grassIdeal R e d K).FG ∧
      Algebra.FinitePresentation R
        (MvPolynomial (Fin e × Fin d) R ⧸ grassIdeal R e d K) ∧
      ∀ (B : Type) [CommRing B] [Algebra R B]
        (φ : MvPolynomial (Fin e × Fin d) R →ₐ[R] B),
        grassIdeal R e d K ≤ RingHom.ker φ.toRingHom ↔
          ∀ w ∈ K, ∀ i : Fin e,
            algebraMap R B (w (Sum.inl i)) +
              ∑ j : Fin d, φ (MvPolynomial.X (i, j)) * algebraMap R B (w (Sum.inr j)) = 0 := by
  sorry

end OMA.S_mo_497924

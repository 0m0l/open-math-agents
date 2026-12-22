import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1

-- Reduction JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1 of step JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2

/-!
# Linear-part normalization (`DF(0) = I₂`) for the two-dimensional Jacobian Conjecture

Reduces `JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2` (origin-fixing
unit-Jacobian regular self-maps of `k²`) to the classical Bass–Connell–Wright normalized form
`F(0) = 0`, `DF(0) = I₂`, `det DF = 1`:

* `H1`: Any origin-fixing `F : RegularFunction k (Fin 2) (Fin 2)` with `F.Jacobian.det = 1` can be
  post-composed with the invertible linear map `(DF(0))⁻¹` to obtain `F̃` satisfying `F̃(0) = 0`,
  `F̃.Jacobian.det = 1`, and `∀ i j, constantCoeff (F̃.Jacobian i j) = if i = j then 1 else 0`,
  transferring any polynomial inverse of `F̃` directly back to `F`.
* `H2`: Invertibility of origin-fixing unit-Jacobian maps of `k²` with identity linear part
  `DF(0) = I₂`.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

open MvPolynomial RegularFunction

/-- Bass–Connell–Wright linear-part normalization: over any field `k`, an origin-fixing
unit-Jacobian regular map `F` on `k²` admits an invertible linear post-composition `F̃` with
`DF̃(0) = I₂` whose polynomial inverse transfers back to `F`. -/
def H1 : Prop :=
  ∀ {k : Type} [Field k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
    ∃ F' : RegularFunction k (Fin 2) (Fin 2),
      (∀ i : Fin 2, MvPolynomial.constantCoeff (F' i) = 0) ∧
      F'.Jacobian.det = 1 ∧
      (∀ i j : Fin 2, MvPolynomial.constantCoeff (F'.Jacobian i j) = if i = j then 1 else 0) ∧
      ((∃ G' : RegularFunction k (Fin 2) (Fin 2),
          G'.comp F' = id k (Fin 2) ∧ F'.comp G' = id k (Fin 2)) →
        ∃ G : RegularFunction k (Fin 2) (Fin 2),
          G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2))

/-- Two-dimensional Jacobian Conjecture normalized to `F(0) = 0`, `DF(0) = I₂`, and
`det DF = 1`. -/
def H2 : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (F : RegularFunction k (Fin 2) (Fin 2)),
    (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
    (∀ i j : Fin 2, MvPolynomial.constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    ∃ G : RegularFunction k (Fin 2) (Fin 2),
      G.comp F = id k (Fin 2) ∧ F.comp G = id k (Fin 2)

theorem main : H1 → H2 →
    OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1.H2 := by
  intro hnorm hjac k _ _ F h0 hdet
  obtain ⟨F', hF'0, hF'det, hF'lin, hback⟩ := hnorm F h0 hdet
  exact hback (hjac F' hF'0 hF'det hF'lin)

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1

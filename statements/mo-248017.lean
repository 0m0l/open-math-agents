import Mathlib

/- Source: https://mathoverflow.net/questions/248017
   The residual conic is a quadratic form on O² ⊕ O(-1) valued in O(1).
   Its discriminant is the determinant of the associated map to the
   twisted dual. Thus its determinant line is
   (det E*)² ⊗ O(1)³ = O(5), explaining the degree independently
   of the first Chern class of the rank-six bundle of quadratic forms.
   The cubic substitution below gives the coefficients of this form. -/

namespace OMA.S_mo_248017

open scoped Matrix

abbrev BaseRing := MvPolynomial (Fin 3) ℂ
abbrev FiberRing := MvPolynomial (Fin 3) BaseRing

noncomputable def restrictToLine :
    MvPolynomial (Fin 5) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (MvPolynomial.X 0) (Fin.cases (MvPolynomial.X 1) (fun _ => 0)))

noncomputable def restrictToPlane :
    MvPolynomial (Fin 5) ℂ →+* FiberRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.cases (MvPolynomial.X 0) (Fin.cases (MvPolynomial.X 1)
      (fun i : Fin 3 => MvPolynomial.X 2 * MvPolynomial.C (MvPolynomial.X i))))

def weight (i : Fin 3) : ℕ := if i = 2 then 1 else 0

noncomputable def quadratic (Q : Matrix (Fin 3) (Fin 3) BaseRing) : FiberRing :=
  ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j

theorem main :
    (∀ F : MvPolynomial (Fin 5) ℂ, F.IsHomogeneous 3 → restrictToLine F = 0 →
      ∃! Q : Matrix (Fin 3) (Fin 3) BaseRing, Qᵀ = Q ∧
        restrictToPlane F = MvPolynomial.X 2 * quadratic Q ∧
        (∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j))) ∧
    (∀ Q : Matrix (Fin 3) (Fin 3) BaseRing,
      (∀ i j, (Q i j).IsHomogeneous (1 + weight i + weight j)) →
      Q.det.IsHomogeneous 5 ∧ (Q.det ≠ 0 → Q.det.totalDegree = 5)) ∧
    (∀ (Q P : Matrix (Fin 3) (Fin 3) BaseRing) (t : BaseRing),
      (t • (Pᵀ * Q * P)).det = t^3 * (P.det)^2 * Q.det) := by
  sorry

end OMA.S_mo_248017

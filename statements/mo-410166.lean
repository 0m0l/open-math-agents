import Mathlib

/-!
# Maximum number of linearly independent quadrics containing a curve in $\mathbb{P}^4$ not contained in a hyperplane?

Source: https://mathoverflow.net/questions/410166
Credit: @bufoproover

Work over $\mathbb{C}$. What is the largest number $k$ of linearly independent
homogeneous quadratic forms $Q_1,\ldots,Q_k$ in five variables for which the
common zero locus in $\mathbb{P}^4$ has a connected component of positive
dimension that is not contained in any hyperplane? The proposed maximum is
six, with the quartic rational normal curve as the motivating example.

The five variables are indexed by `Fin 5`, and the family is indexed by
`Fin k`, so index `0` represents $Q_1$ when the family is nonempty. The size
`k` ranges over the natural numbers; the empty family has the whole
projective space as its zero locus. Projective points are the closed points
of the projective spectrum for the total-degree grading, with the induced
Zariski topology. The component is a connected component of the common
zero locus, not necessarily an irreducible component. Dimension is Krull
dimension, and a hyperplane is the zero locus of a nonzero homogeneous
linear form. The assertion requires that six be attained and that no
larger size be attained.
-/

namespace OMA.S_mo_410166

abbrev CoordinateRing := MvPolynomial (Fin 5) ℂ

abbrev grading : ℕ → Submodule ℂ CoordinateRing :=
  MvPolynomial.homogeneousSubmodule (Fin 5) ℂ

noncomputable def Admissible (k : ℕ) : Prop :=
  letI : GradedAlgebra grading := by
    apply MvPolynomial.gradedAlgebra
  let P : Set ↥(ProjectiveSpectrum.top grading) := {x | IsClosed {x}}
  let V (S : Set CoordinateRing) : Set ↥P :=
    {x | (x.val : ProjectiveSpectrum grading) ∈ ProjectiveSpectrum.zeroLocus grading S}
  ∃ Q : Fin k → CoordinateRing,
    LinearIndependent ℂ Q ∧
      (∀ i, (Q i).IsHomogeneous 2) ∧
      let Z := V (Set.range Q)
      ∃ x ∈ Z,
        let C := connectedComponentIn Z x
        0 < topologicalKrullDim ↥C ∧
          ∀ L : CoordinateRing, L.IsHomogeneous 1 → L ≠ 0 → ¬ (C ⊆ V {L})

theorem main : IsGreatest {k : ℕ | Admissible k} 6 := by
  sorry

end OMA.S_mo_410166

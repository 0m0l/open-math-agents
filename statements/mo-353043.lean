import Mathlib

/-!
# The quasinet in Berkovich gluing

Source: https://mathoverflow.net/questions/353043/gluing-berkovich-spaces

Q2 asks whether the images of the pieces in Berkovich's Proposition 1.3.3
form a quasinet. For each point, there must be finitely many pieces that all
contain it and whose union is a neighborhood of it. This holds in both cases
of the proposition: open overlaps, or closed overlaps with finitely many
nonempty overlaps for each piece.

This is a claim about the underlying topology. The paper constructs the
glued space with the quotient topology from the disjoint union. In the
notation below, the overlap Xᵢⱼ is the preimage of the j-th image in Xᵢ,
by property (3) and injectivity of the chart map in property (1).

For Q1, the closed-image conclusion of case (b) requires closed overlaps:
an image is closed in the quotient exactly when its preimage in every piece
is closed. This records the role of closedness in the quotient construction
and the quasinet argument. The theorem concerns the quotient topology and
does not assert a criterion for existence of an analytic structure.
-/

namespace OMA.S_mo_353043

open Set Filter Topology

/-- A family is a quasinet if the pieces containing any point include a
finite subfamily whose union is a neighborhood of the point. -/
def IsQuasinet {ι X : Type*} [TopologicalSpace X] (A : ι → Set X) : Prop :=
  ∀ x : X, ∃ J : Set ι, J.Finite ∧ (∀ j ∈ J, x ∈ A j) ∧
    (⋃ j ∈ J, A j) ∈ 𝓝 x

theorem main :
    ∀ {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y]
    (q : (Σ i, X i) → Y), IsQuotientMap q →
    let A : ι → Set Y := fun i => range (q ∘ Sigma.mk i)
    let overlap : (i j : ι) → Set (X i) := fun i j => (q ∘ Sigma.mk i) ⁻¹' A j
    (∀ j, IsClosed (A j) ↔ ∀ i, IsClosed (overlap i j)) ∧
    (((∀ i j, IsOpen (overlap i j)) ∨
      (∀ i j, IsClosed (overlap i j)) ∧ ∀ i, {j | (overlap i j).Nonempty}.Finite) →
      IsQuasinet A) := by
  sorry

end OMA.S_mo_353043

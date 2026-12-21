import Mathlib

/-!
# H-space structure on the Calkin algebra

Source: https://mathoverflow.net/questions/69793
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls the Atiyah-Janich theorem: for compact `X`,
  `K^0(X)` is represented by homotopy classes `[X, U(Q)]`, where
  `Q = B(H)/K(H)` is the Calkin algebra of a separable
  infinite-dimensional Hilbert space `H`. Since `K^0(X)` is a ring
  under tensor product of vector bundles, this should induce an
  H-space structure on the unitaries `U(Q)`, coming from the tensor
  product of Fredholm operators, and the source asks for an explicit
  description of the multiplication map `U(Q) x U(Q) -> U(Q)`. The
  comments clarify that there are two H-space structures on `U(Q)`:
  the sum structure, which is easy (composition in the group `U(Q)`,
  equivalently direct sum along an isomorphism `H ~= H + H`) and is
  explicitly not the question, and the product/tensor structure,
  which is the subject of the question and for which the commenter
  could not think of an explicit description. The main statement
  therefore asks for the tensor-product H-space structure: a
  candidate multiplication `mu` descending from the tensor product
  of unitary lifts along a unitary isomorphism of `H` with its
  completed tensor square, continuous, with unit, commutativity and
  associativity laws up to homotopy (paths in `U(Q)`), as befits an
  H-space structure inducing the ring product on `K^0`.
* Encoding: Mathlib has compact operators, Fredholm operators,
  unitary subgroups of star rings, C-star algebras and (completed)
  tensor products of inner product spaces, but no Calkin algebra as
  the quotient `B(H)/K(H)`, no Atiyah-Janich theorem or topological
  K-theory, and no unitary lifting theorem for the Calkin quotient
  (grep-verified). The data therefore record the intended quotient
  map onto `Q` with kernel exactly the compact operators, a unitary
  identification of `H` with its tensor square, a tensor product
  operation on operators preserving unitaries and compact
  differences (so that it descends modulo compacts on unitary
  lifts), and a candidate multiplication `mu` tied to that descended
  tensor product on every pair of unitary lifts. Degenerate data in
  which some unitaries of `Q` have no unitary lifts satisfy the
  tying field vacuously at those points, with `mu` arbitrary there,
  so continuity and the homotopy laws do not follow from the fields:
  the missing inputs are exactly the Calkin algebra, unitary
  lifting, continuity of the descended tensor product, and the
  K-theory identification. This is therefore a statement-only
  formalization, with the body of `main` staying `sorry` by design.
-/

namespace OMA.S_mo_69793

/-- Tensor-product data for the Calkin algebra: a separable
infinite-dimensional Hilbert space `H`, its intended completed
tensor square `Ht`, the intended Calkin quotient `Q` of `B(H)` by
the compact operators, a unitary identification of `Ht` with `H`, a
tensor product operation on operators descending modulo compacts,
and a candidate H-space multiplication on the unitaries of `Q`
tied to that descended tensor product on unitary lifts. -/
structure CalkinTensorData (H Ht Q : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup Ht] [InnerProductSpace ℂ Ht] [CompleteSpace Ht]
    [CStarAlgebra Q] where
  /-- `H` is infinite-dimensional. -/
  infiniteDim : ¬ FiniteDimensional ℂ H
  /-- The quotient map from `B(H)` onto the Calkin algebra. -/
  π : (H →L[ℂ] H) →⋆ₐ[ℂ] Q
  /-- The quotient map is surjective. -/
  π_surjective : Function.Surjective π
  /-- The kernel of the quotient map is exactly the compact
  operators. -/
  π_eq_zero_iff_compact : ∀ T : H →L[ℂ] H,
    π T = 0 ↔ IsCompactOperator (T : H → H)
  /-- A unitary identification of the completed tensor square with
  `H` itself. -/
  iso : Ht ≃ₗᵢ[ℂ] H
  /-- The tensor product of two bounded operators. -/
  tensorOp : (H →L[ℂ] H) → (H →L[ℂ] H) → (Ht →L[ℂ] Ht)
  /-- The tensor product of unitaries is unitary. -/
  tensorOp_unitary : ∀ A B : H →L[ℂ] H,
    A ∈ unitary (H →L[ℂ] H) → B ∈ unitary (H →L[ℂ] H) →
    tensorOp A B ∈ unitary (Ht →L[ℂ] Ht)
  /-- Changing the left factor by a compact operator changes the
  tensor product by a compact operator, so it descends modulo
  compacts. -/
  tensorOp_compact_sub_left : ∀ A A' B : H →L[ℂ] H,
    IsCompactOperator ((A - A' : H →L[ℂ] H) : H → H) →
    IsCompactOperator ((tensorOp A B - tensorOp A' B : Ht →L[ℂ] Ht) : Ht → Ht)
  /-- Changing the right factor by a compact operator changes the
  tensor product by a compact operator, so it descends modulo
  compacts. -/
  tensorOp_compact_sub_right : ∀ A B B' : H →L[ℂ] H,
    IsCompactOperator ((B - B' : H →L[ℂ] H) : H → H) →
    IsCompactOperator ((tensorOp A B - tensorOp A B' : Ht →L[ℂ] Ht) : Ht → Ht)
  /-- The candidate H-space multiplication on the unitaries of the
  Calkin algebra. -/
  μ : ↥(unitary Q) → ↥(unitary Q) → ↥(unitary Q)
  /-- On unitary lifts, `mu` is the descended tensor product:
  conjugate the tensor product by the identification of `Ht` with
  `H` and pass to the Calkin quotient. -/
  μ_eq_tensor : ∀ (a b : ↥(unitary Q)) (A B : H →L[ℂ] H),
    π A = a.1 → π B = b.1 →
    A ∈ unitary (H →L[ℂ] H) → B ∈ unitary (H →L[ℂ] H) →
    ((μ a b) : Q) = π ((iso.toLinearIsometry.toContinuousLinearMap).comp
      ((tensorOp A B).comp (iso.symm.toLinearIsometry.toContinuousLinearMap)))

/-- The tensor-product H-space structure on `U(Q)` asked for in the
source: the descended tensor multiplication is continuous and
satisfies the unit, commutativity and associativity laws up to
homotopy. -/
theorem main :
    ∀ {H Ht Q : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      [NormedAddCommGroup Ht] [InnerProductSpace ℂ Ht] [CompleteSpace Ht]
      [CStarAlgebra Q]
      (D : CalkinTensorData H Ht Q),
      Continuous (fun p : ↥(unitary Q) × ↥(unitary Q) => D.μ p.1 p.2) ∧
        (∀ a : ↥(unitary Q), Nonempty (Path (D.μ 1 a) a)) ∧
        (∀ a : ↥(unitary Q), Nonempty (Path (D.μ a 1) a)) ∧
        (∀ a b : ↥(unitary Q), Nonempty (Path (D.μ a b) (D.μ b a))) ∧
        (∀ a b c : ↥(unitary Q),
          Nonempty (Path (D.μ (D.μ a b) c) (D.μ a (D.μ b c)))) := by
  sorry

end OMA.S_mo_69793

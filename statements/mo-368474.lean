import Mathlib

/-!
# Galois representation with finite local images and infinite global image

Source: https://mathoverflow.net/questions/368474 (user158636, 2020-08-06; CC BY-SA).
Credit: @Toolbloxindex

The question fixes a prime $l$ and considers a semisimple continuous representation
$\phi:\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})\to GL_n(\mathbb{Q}_l)$ whose restriction
to $\mathrm{Gal}(\overline{\mathbb{Q}_p}/\mathbb{Q}_p)$ has finite image at every prime $p$,
including $p=l$. It asks, “Can $\phi$ have infinite image?”

Conventions: The coefficient prime $l$ is arbitrary and fixed before choosing the
representation and its dimension $n$. The primes $l$ and $p$ are natural numbers
with primality instances, and $n$ is a natural number with matrix indices in
`Fin n` starting at zero. Dimension zero has a trivial general linear group.
The quantifier over $p$ ranges over the finite primes. The fields are `ℚ` and
Mathlib's `Padic` fields. The absolute Galois groups are Mathlib's automorphism
groups of algebraic closures with their Krull topologies. Local restriction uses
the inclusion of rationals into $\mathbb{Q}_p$ and a chosen embedding of algebraic
closures over $\mathbb{Q}$, with other choices giving conjugate images. The target
is the matrix general linear group with its topology as units of the matrix
ring over $\mathbb{Q}_l$. Continuity is `Continuous`, semisimplicity is
`IsSemisimpleModule` for the induced action of the group algebra, and image
cardinality is expressed by `Set.Finite` and `Set.Infinite` on function ranges.

Not stated here: The background assertions about the de Rham property, infinite
ramification and its density, and examples of infinitely ramified representations.
The source comment also cites Corollary 13 of Khare, Larsen, and Ramakrishna.
-/

namespace OMA.S_mo_368474

open scoped Padic

/-- Restrict absolute Galois automorphisms along a chosen embedding of algebraic closures
extending the given inclusion of fields. -/
noncomputable def restrictAbsoluteGalois (K L : Type) [Field K] [Field L] [Algebra K L] :
    Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K :=
  let embedding : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := embedding.toRingHom.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq' embedding.comp_algebraMap.symm
  letI : Normal K (AlgebraicClosure K) := IsAlgClosure.normal K (AlgebraicClosure K)
  (AlgEquiv.restrictNormalHom (F := K) (AlgebraicClosure K)).comp
    (AlgEquiv.restrictScalarsHom (S := L) (A := AlgebraicClosure L) K)

/-- The group algebra module given by the matrix action on column vectors is semisimple. -/
def IsSemisimpleRepresentation (l n : ℕ) [Fact l.Prime]
    (φ : Field.absoluteGaloisGroup ℚ →* GL (Fin n) ℚ_[l]) : Prop :=
  let rep : Representation ℚ_[l] (Field.absoluteGaloisGroup ℚ) (Fin n → ℚ_[l]) :=
    (Units.coeHom (Module.End ℚ_[l] (Fin n → ℚ_[l]))).comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp φ)
  IsSemisimpleModule (MonoidAlgebra ℚ_[l] (Field.absoluteGaloisGroup ℚ)) rep.asModule

theorem main :
    ∀ (l : ℕ) [Fact l.Prime],
      ∃ (n : ℕ) (φ : Field.absoluteGaloisGroup ℚ →* GL (Fin n) ℚ_[l]),
        IsSemisimpleRepresentation l n φ ∧ Continuous φ ∧
          (∀ (p : ℕ) [Fact p.Prime],
            (Set.range (φ.comp (restrictAbsoluteGalois ℚ ℚ_[p]))).Finite) ∧
          (Set.range φ).Infinite := by
  sorry

end OMA.S_mo_368474

import Mathlib

/-!
# Product of subgroups of a unipotent algebraic group

Source: https://mathoverflow.net/questions/401750 (P.E., 2021-08-14; CC BY-SA).
Credit: @Toolbloxindex

Let $G$ be a unipotent algebraic group over an algebraically closed field $k$ of
characteristic zero, and let $H$ and $K$ be algebraic subgroups of $G$. Give the closed
set $HK$ its reduced closed subvariety structure $(HK)_a$. The source asks about an
arbitrary commutative $k$-algebra $R$.
Is it true that
$$(HK)_a(R) = H(R)K(R) \,?$$

Conventions: A closed embedding in a general linear group presents $G$ as a Zariski
closed subgroup of the affine space of matrices indexed by `Fin n` for `n : ℕ`.
Unipotence means
that each matrix minus the identity is `IsNilpotent`. The subgroups $H$ and $K$ are
closed subgroups in the same coordinates. The reduced closed subvariety determined by
a set of $k$-points uses `MvPolynomial.vanishingIdeal` in the matrix entries. Its
$R$-points are matrices whose entries evaluate every polynomial in this ideal to zero
using `algebraMap k R`. Both products of point sets use matrix multiplication in the
written order. The commutative $k$-algebra may be the zero ring and need not be reduced
or finitely generated.

Not stated here: The Kostant–Rosenlicht closedness result and the known equality over
$k$ as separate statements, or the comments about finitely generated algebras, torsors,
and cohomology.
-/

namespace OMA.S_mo_401750

open scoped Pointwise

universe u v

/-- The matrices of the elements of a subgroup of a general linear group. -/
def subgroupMatrices {k : Type u} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  Set.range (fun h : H => h.val.val)

/-- The points over a commutative algebra of the reduced closed subvariety determined
by a set of matrices over the base field. -/
def affinePoints {k : Type u} [Field k] {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) k))
    (R : Type v) [CommRing R] [Algebra k R] : Set (Matrix (Fin n) (Fin n) R) :=
  let coordinates := fun (A : Matrix (Fin n) (Fin n) k) (ij : Fin n × Fin n) => A ij.1 ij.2
  let I := MvPolynomial.vanishingIdeal k (coordinates '' S)
  {A | ∀ p ∈ I, MvPolynomial.eval₂ (algebraMap k R) (fun ij => A ij.1 ij.2) p = 0}

/-- A set of matrices is Zariski closed if it is the full zero set of its vanishing
ideal over the base field. -/
def IsZariskiClosed {k : Type u} [Field k] {n : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) k)) : Prop :=
  affinePoints S k = S

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
      (hGclosed : IsZariskiClosed (subgroupMatrices G))
      (hGunipotent : ∀ g : G, IsNilpotent (g.val.val - 1))
      (H K : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
      (hH : H ≤ G) (hK : K ≤ G)
      (hHclosed : IsZariskiClosed (subgroupMatrices H))
      (hKclosed : IsZariskiClosed (subgroupMatrices K))
      (R : Type v) [CommRing R] [Algebra k R],
      affinePoints (subgroupMatrices H * subgroupMatrices K) R =
        affinePoints (subgroupMatrices H) R * affinePoints (subgroupMatrices K) R := by
  sorry

end OMA.S_mo_401750

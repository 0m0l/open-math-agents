import Mathlib

/-!
Source: https://mathoverflow.net/questions/223404/order-of-elements-in-a-mapping-space

Let B be a finite CW complex and let ξ be the real permutation bundle obtained from a
principal Σ_n-bundle over B. Does the class [ξ] − [ℝ^n] have finite additive order in
reduced real K-theory? We formalize the image-of-[B,BΣ_n] question identified in the
source comments.

A principal cover is given by its free, fiberwise transitive left action and its
local trivializations. Associated bundles are written in the frames over the principal
cover. A continuous, pointwise invertible equivariant matrix in those frames gives a
bundle isomorphism. The theorem asks whether a positive number of copies of ξ can
become isomorphic to the same number of copies of the trivial rank-n bundle after
adding a common summand. The common summand is also an associated permutation bundle.
This is the Grothendieck-group torsion condition: a trivial stabilizing bundle is of
this form, and over a compact Hausdorff base any stabilizing bundle has a complementary
bundle in a trivial bundle. No connectedness or positive-rank restriction is imposed.
-/

namespace OMA.S_mo_223404

open scoped Classical

/-- A principal bundle for a discrete group, using local sheet labels. -/
structure PrincipalCover (G B P : Type*) [Group G] [TopologicalSpace B]
    [TopologicalSpace P] where
  proj : C(P, B)
  act : G →* Equiv.Perm P
  onto : Function.Surjective proj
  openMap : IsOpenMap proj
  invariant : ∀ g p, proj (act g p) = proj p
  torsor : ∀ p q, proj p = proj q → ∃! g, act g p = q
  charts : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ label : P → G,
      (∀ g, IsOpen (proj ⁻¹' U ∩ label ⁻¹' {g})) ∧
      (∀ p, proj p ∈ U → ∀ g, label (act g p) = g * label p)

def sumPerm {G I J : Type*} [Group G] (a : G →* Equiv.Perm I)
    (b : G →* Equiv.Perm J) : G →* Equiv.Perm (I ⊕ J) where
  toFun g := Equiv.sumCongr (a g) (b g)
  map_one' := by ext (i | j) <;> simp
  map_mul' g h := by ext (i | j) <;> simp [Equiv.Perm.mul_apply]

def prodPerm {G I J : Type*} [Group G] (a : G →* Equiv.Perm I)
    (b : G →* Equiv.Perm J) : G →* Equiv.Perm (I × J) where
  toFun g := Equiv.prodCongr (a g) (b g)
  map_one' := by ext i <;> simp
  map_mul' g h := by ext i <;> simp [Equiv.Perm.mul_apply]

/-- Matrix coefficients of an equivariant map in two permutation frames. -/
def EquivariantMatrix {G P I J : Type*} [Group G] (act : G →* Equiv.Perm P)
    (src : G →* Equiv.Perm I) (dst : G →* Equiv.Perm J)
    (A : P → Matrix J I ℝ) : Prop :=
  ∀ g p i j, A (act g p) (dst g i) (src g j) = A p i j

theorem main : ∀ (B P : Type) [TopologicalSpace B] [T2Space B] [TopologicalSpace P]
    [Topology.CWComplex (Set.univ : Set B)]
    [Topology.CWComplex.Finite (Set.univ : Set B)]
    (n : ℕ) (cover : PrincipalCover (Equiv.Perm (Fin n)) B P),
    ∃ (K J : Type) (_ : Fintype K) (_ : Fintype J)
      (a : Equiv.Perm (Fin n) →* Equiv.Perm J)
      (A : P → Matrix ((Fin n × K) ⊕ J) ((Fin n × K) ⊕ J) ℝ),
      Nonempty K ∧ Continuous A ∧ (∀ p, IsUnit (A p)) ∧
      EquivariantMatrix cover.act
        (sumPerm (prodPerm (MonoidHom.id _) 1) a)
        (sumPerm 1 a) A := by
  sorry

end OMA.S_mo_223404

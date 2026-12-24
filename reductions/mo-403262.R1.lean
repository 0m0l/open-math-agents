import OMAStatements.S_mo_403262

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_403262_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_403262
open scoped MonoidalCategory

/-- The Artin case. A smooth projective zero-dimensional scheme is finite étale.
Over a finite Galois splitting field, cycles on its square are orbit-constant
matrices on geometric points: a closed point contributes its coefficient once
at each point of its orbit. This representation is injective over any of the
allowed coefficient rings, without dividing by the splitting degree.
There are no positive-dimensional points giving principal divisors on the
square or cube. On the cube the pointwise intersection formula has only the
Tor term in degree zero, of length one when the points coincide. The residue
degree in pushforward counts the geometric triples above each geometric pair
in the corresponding orbit. Thus the composite is matrix multiplication and
the diagonal is the identity matrix. A one-sided inverse is two-sided by the
determinant and adjugate over a commutative ring. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S],
    IsUnit (ringExpChar K : S) →
    ∀ (X : Space K), SmoothProjective X 0 →
    ∀ a b : Cycle (X ⊗ X).left S, Pure 0 a → Pure 0 b →
      CompositeIsIdentity X 0 a b → CompositeIsIdentity X 0 b a

/-- The positive-dimensional remainder, where the finite orbit-matrix argument
 does not control rational equivalence. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S],
    IsUnit (ringExpChar K : S) →
    ∀ (X : Space K) (d : ℕ), 0 < d → SmoothProjective X d →
    ∀ a b : Cycle (X ⊗ X).left S, Pure d a → Pure d b →
      CompositeIsIdentity X d a b → CompositeIsIdentity X d b a

theorem main : H1 → H2 → type_of% @OMA.S_mo_403262.main := by
  intro hArtin hPos K _ _ S _ hChar X d hX a b ha hb hab
  cases d with
  | zero => exact hArtin K S hChar X hX a b ha hb hab
  | succ n => exact hPos K S hChar X (n + 1) (Nat.zero_lt_succ n) hX a b ha hb hab

end OMA.R_mo_403262_R1

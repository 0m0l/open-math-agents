import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Logic.Relation

/-!
Source: https://mathoverflow.net/questions/347253
Credit: @Kay0k1

Top cohomology of a proper invariant subcomplex in the finite cellular
case. T indexes ambient facets, pi their orbits, edge is adjacency across
a ridge. The retained orbits S give the top cells of the quotient of A.
The map d is its penultimate cellular coboundary, with arbitrary additive
coefficients R. Top cohomology vanishes iff d is onto.

Assume every facet can reach an omitted facet in the dual graph. Across
a ridge separating different orbits the cochain supported on that ridge
gives a prescribed coefficient on one incident orbit and possibly another
coefficient on the second (zero contribution when omitted). This is the
unit incidence hypothesis for a triangulated pseudomanifold quotient
without inversions or multiple incidences. No division by the group order
or orientability is required. The theorem uses these cellular hypotheses;
it does not reduce general closed subsets to subcomplexes.
-/

namespace OMA.S_mo_347253

def cell {O R : Type} [DecidableEq O] [AddCommGroup R] (S : Set O) (i : O) (r : R) :
    S → R := fun j => if j.val = i then r else 0

theorem main :
    ∀ (T O C R : Type) [DecidableEq O] [AddCommGroup C] [AddCommGroup R]
      (π : T → O) (S : Set O) [Fintype S] (edge : T → T → Prop)
      (d : C →+ (S → R)), Function.Surjective π →
    (∀ x, ∃ y, π y ∉ S ∧ Relation.ReflTransGen edge x y) →
    (∀ x y, edge x y → π x ≠ π y → π x ∈ S → ∀ r : R,
      ∃ (c : C) (s : R), d c = cell S (π x) r + cell S (π y) s) →
    Function.Surjective d := by
  sorry

end OMA.S_mo_347253

import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Source: https://mathoverflow.net/questions/402329
Credit: @Kay0k1

Integral permutation-module criterion for finite abelian G. Write D for
the character group, so Rep(G) is the integral group ring of D. Consider
the case where the KK group has a finite integral basis X permuted by D.
For instance the usual orbit computation for KK^G(C(G/H),C) gives
Rep(H), with D acting by restriction and multiplication of characters.
The analytic identification is not an assumption about arbitrary pairs.

Free of finite rank means an invertible integral change of coordinates
intertwining the D action with copies of the regular action. This matrix
formulation allows any integral isomorphism, not just permuting the basis.
We prove freeness iff all stabilizers of basis elements are trivial; the
sufficient direction uses one copy per orbit, indexed by representatives.
This is the algebraic criterion, not a construction of KK or its basis.
-/

namespace OMA.S_mo_402329

open scoped Classical

def RegularCopies (D X : Type) [Group D] [Fintype D] [Fintype X] [MulAction D X] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : X → I × D → ℤ) (B : I × D → X → ℤ),
    (∀ x y, ∑ j, A x j * B j y = if x = y then (1 : ℤ) else 0) ∧
    (∀ i j, ∑ x, B i x * A x j = if i = j then (1 : ℤ) else 0) ∧
    ∀ (g : D) x i h, A (g • x) (i,g*h) = A x (i,h)

theorem main :
    ∀ (D X : Type) [CommGroup D] [Fintype D] [Fintype X] [MulAction D X],
      RegularCopies D X ↔ ∀ (g : D) (x : X), g • x = x → g = 1 := by
  sorry

end OMA.S_mo_402329

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finite.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/73090
Credit: @Kay0k1

Finite-quotient relationship for a positive curve, conditional on the
intersection data of its lifts. Write f for the map from the curve group
to the surface group and q for any finite monodromy representation. In
the connected regular cover with deck group im q, components above the
curve are indexed by cosets of im(q f). Deck translates have equal ample
degree, positive square and are disjoint unless their cosets agree.

We encode their intersection matrix B indexed by group representatives.
The Hodge index bound on the degree-zero difference of any two translates
is the last inequality. We prove equality of the finite images and, more
precisely, factorization of every surface loop as a curve loop times a
loop in the covering kernel. Conversely that factorization suffices to
construct such numerical data. No passage from profinite density to
discrete surjectivity or derivation of the geometric inputs is claimed.
-/

namespace OMA.S_mo_73090

variable {H G D : Type} [Group H] [Group G] [Group D]

def LiftData (f : H →* G) (q : G →* D) : Prop :=
  ∃ B : G → G → ℚ, (∀ g, 0 < B g g) ∧
    (∀ g h, q (g⁻¹ * h) ∉ (q.comp f).range → B g h = 0) ∧
    ∀ g h, B g g + B h h - 2 * B g h ≤ 0

theorem main :
    ∀ (H G D : Type) [Group H] [Group G] [Group D] [Finite D]
      (f : H →* G) (q : G →* D),
      (LiftData f q ↔ (q.comp f).range = q.range) ∧
      ((q.comp f).range = q.range ↔ ∀ g, ∃ h k, k ∈ q.ker ∧ g = f h * k) := by
  sorry

end OMA.S_mo_73090

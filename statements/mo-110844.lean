import Mathlib.Algebra.Order.Ring.Int
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# MO 110844. A double cover with smooth big and nef branch

In the complex projective surface setting of the question, let R_i be
the disjoint ramification curves, d_i their self-intersections. Since
π*B = 2R, nefness gives d_i ≥ 0 and bigness gives 2∑d_i = B² > 0.
The Hodge index input for disjoint curves of squares d,e is recorded
on integral combinations orthogonal to an ample divisor (degrees u,v).

Use the universal cover of X. Let G be the group of lifts of the
identity and the covering involution, H = π₁(X) the subgroup over the
identity. For each R_i pick a lift of a base point on it and the unique
lift s_i of the involution fixing that point. Then s_i has square one,
represents the other coset of H, and centralizes the image K_i of π₁(R_i)
since the involution fixes R_i pointwise. Use paths for change of base
point. The stabilizers upstairs are precisely the trivial group and the
conjugates of ⟨s_i⟩, by lifting paths on each R_i. Thus Armstrong's
orbit space theorem presents π₁(Y) as the quotient q of G by the normal
closure of these s_i. The map in the question is the restriction to H.

For d_i positive Nori's finite-index theorem makes the connected cover
of X belonging to K_i finite étale. The pullback of R_i has a section.
If the index is m>1, the section and the residual divisor are disjoint,
of squares d_i and (m-1)d_i by the projection formula. Use the very
same Hodge index inequality on this cover. In particular, surjectivity
from a ramification curve and triviality of the deck action on all of
π₁(X) are conclusions of the argument, not assumptions.
-/

namespace OMA.S_mo_110844

def hodge (d e : ℤ) : Prop :=
  ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
    ∀ a b : ℤ, a*u + b*v = 0 → a^2*d + b^2*e ≤ 0

theorem main : ∀ (I : Type) [Fintype I] (d : I → ℤ)
    (G : Type) [Group G] (H : Subgroup G) (s : I → G) (K : I → Subgroup H)
    (Y : Type) [Group Y] (q : G →* Y),
    (∀ i, 0 ≤ d i) → 0 < ∑ i, d i →
    (∀ i j, i ≠ j → hodge (d i) (d j)) →
    (∀ i, 0 < d i → (K i).FiniteIndex) →
    (∀ i, (K i).FiniteIndex → 1 < (K i).index →
      hodge (d i) ((((K i).index : ℤ) - 1) * d i)) →
    (∀ i, s i ∉ H) → (∀ i, s i * s i = 1) →
    (∀ i g, g ∈ H ∨ g * s i ∈ H) →
    (∀ i, ∀ h : H, h ∈ K i → (h:G) * s i = s i * h) →
    Function.Surjective q → q.ker = Subgroup.normalClosure (Set.range s) →
    (∀ i, K i = ⊤) ∧ Function.Bijective (q.comp H.subtype) := by
  sorry

end OMA.S_mo_110844

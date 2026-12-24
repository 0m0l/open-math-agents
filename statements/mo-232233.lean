import Mathlib

/-!
MathOverflow 232233. Each letter denotes the positive Dehn twist
about the corresponding curve. In the picture a,b,c form a three-chain:
adjacent curves meet once and the ends are disjoint. Thus the twists
satisfy the two braid relations and end commutation. We prove a universal
identity, applicable in particular to the mapping class group fixing
both boundary circles pointwise.

We use the two-chain formula for d in the question and the expression
for e given by the questioner in the comment on answer 232264.
The first alternative is a freely reduced word involving all four
twists, with inverses allowed as in that comment. The second gives
a positive alternative using only a and b.
-/

namespace OMA.S_mo_232233

theorem main :
    ∀ (G : Type) [Group G] (a b c d e : G),
      a * b * a = b * a * b →
      b * c * b = c * b * c →
      a * c = c * a →
      d = (a * b) ^ 6 →
      e = b⁻¹ * (a ^ 2)⁻¹ * c * b * c⁻¹ * a ^ 2 * b →
      d = c⁻¹ * (a * b) ^ 3 * e * (a * b) ^ 3 ∧
      d = (a ^ 2 * b * a ^ 2 * b) ^ 2 := by sorry

end OMA.S_mo_232233

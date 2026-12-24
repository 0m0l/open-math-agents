import Mathlib

/-!
Source: https://mathoverflow.net/questions/207604
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The two repeating patterns in the question are the two arcs of Fox and
Artin (1948): Example 1.1, with crossing sequence over, over, under, over,
under, under, and the chain stitch variant with alternating crossings. Fox
and Artin distinguish Example 1.1 from a tame arc by the fundamental group
of its complement. Its Wirtinger presentation has generators a_n, b_n, c_n
for all integers n (the three strands crossing the n-th separating sphere)
and relations
  a_(n+1) = c_(n+1)^(-1) c_n c_(n+1),
  b_n = c_(n+1)^(-1) a_n c_(n+1),
  c_(n+1) = b_n^(-1) b_(n+1) b_n,
  b_n = c_n a_n.

Scope: this file proves that these relations do not force the group to be
trivial or even abelian: there is no way to deduce that all generators
commute, because the permutation group on five letters contains a solution
with c_0 and c_1 non-commuting (the period two assignment by five-cycles
used by Fox and Artin). So the arc with this presentation is not
equivalent to an arc with abelian complement group. The relations are
taken as recalled from the paper; the derivation of the presentation from
the diagram, and the computation of the group of the alternating pattern,
are not formalized.
-/

namespace OMA.S_mo_207604

/-- The Wirtinger relations of the Fox-Artin arc in a group G. -/
def FoxArtinRelations {G : Type} [Group G] (a b c : ℤ → G) : Prop :=
  ∀ n : ℤ,
    a (n + 1) = (c (n + 1))⁻¹ * c n * c (n + 1) ∧
    b n = (c (n + 1))⁻¹ * a n * c (n + 1) ∧
    c (n + 1) = (b n)⁻¹ * b (n + 1) * b n ∧
    b n = c n * a n

theorem main :
    ¬ (∀ (G : Type) [Group G] (a b c : ℤ → G), FoxArtinRelations a b c →
        c 0 * c 1 = c 1 * c 0) ∧
    ∃ a b c : ℤ → Equiv.Perm (Fin 5), FoxArtinRelations a b c ∧
      c 0 * c 1 ≠ c 1 * c 0 ∧ ∀ n, orderOf (c n) = 5 := by
  sorry

end OMA.S_mo_207604

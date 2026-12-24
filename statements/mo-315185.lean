import Mathlib

/-!
# MathOverflow 315185: Which countable discrete groups have a metrisable group compactification?

Source: https://mathoverflow.net/questions/315185
Credit: @YevhenDiachenko0

A group compactification of a discrete group `G` is a compact Hausdorff topological group `H`
with a group homomorphism `ι : G → H` of dense image. The post recalls that a finitely generated
group embeds in a compact group iff it is residually finite, notes that every residually finite
group embeds injectively in a metrisable compactification, and then asks its one precise yes/no
question: are there any OTHER countable discrete groups embedded injectively into compact
metrisable groups? We state exactly that: there is a countable group that is not residually
finite (Mathlib's `Group.ResiduallyFinite`: the finite index normal subgroups intersect
trivially) with an injective homomorphism of dense image into a compact Hausdorff metrisable
topological group. The remaining parts of the post (which groups, largest compactification)
are open-ended and are not formalized.
-/

namespace OMA.S_mo_315185

theorem main : ∃ (G : Type) (_ : Group G), Countable G ∧ ¬ Group.ResiduallyFinite G ∧
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
      IsTopologicalGroup H ∧ CompactSpace H ∧ T2Space H ∧
      TopologicalSpace.MetrizableSpace H ∧
      ∃ ι : G →* H, Function.Injective ι ∧ DenseRange ι := by
  sorry

end OMA.S_mo_315185

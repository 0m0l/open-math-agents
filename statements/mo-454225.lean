import Mathlib

/-!
# A bound on the number of relations in a group algebra presentation

Source: https://mathoverflow.net/questions/454225
Credit: @kent234535

For a finite group `G`, every surjective presentation of `K[G]` on `d`
free variables has a kernel generated as a two-sided ideal by at most
`d * |G|` elements. The product index of the generating family records
this bound, with repetitions and zero relations allowed. In particular,
for the admissible presentations in the question, set `d` to the
Frattini rank of the finite `p`-group.
-/

namespace OMA.S_mo_454225

/-- The relation ideal of any such presentation has a generating family
indexed by a variable and a group element. -/
theorem main :
    ∀ (K G : Type) [Field K] [Group G] [Fintype G]
      (d : ℕ) (f : FreeAlgebra K (Fin d) →ₐ[K] MonoidAlgebra K G),
      Function.Surjective f →
      ∃ relations : Fin d × G → FreeAlgebra K (Fin d),
        TwoSidedIdeal.span (Set.range relations) = TwoSidedIdeal.ker f.toRingHom := by
  sorry

end OMA.S_mo_454225

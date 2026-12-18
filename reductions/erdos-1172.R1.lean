import OMAStatements.S_erdos_1172

/-!
# Reduction of `erdos-1172`

The target is a **three-fold conjunction of ordinal Ramsey statements, all conditional on the GCH**:

  `GCH → OrdinalRamsey (ω₃) (ω₂) (ω₁+2) ∧ OrdinalRamsey (ω₃) (ω₂+ω₁) (ω₂+ω) ∧ OrdinalRamsey (ω₂) (ω₁^(ω+2)+2) (ω₁+2)`

The three conjuncts are separate negative partition relations at different triples of ordinals, so establishing one
gives no information about another. The GCH hypothesis is shared, so each half stays a conditional statement of the
same form and `main` applies all three to the same hypothesis.
-/

namespace OMA.R_erdos_1172_R1

open Cardinal Ordinal
open OMA.S_erdos_1172

/-- The first ordinal Ramsey relation, under GCH. -/
def H1 : Prop := GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2)

/-- The second ordinal Ramsey relation, under GCH. -/
def H2 : Prop := GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω)

/-- The third ordinal Ramsey relation, under GCH. -/
def H3 : Prop := GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1172.main := by
  intro h1 h2 h3 hgch
  exact ⟨h1 hgch, h2 hgch, h3 hgch⟩

end OMA.R_erdos_1172_R1

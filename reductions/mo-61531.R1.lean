import OMAStatements.S_mo_61531

/-!
# Reduction of `mo-61531`

Splits the conjunction into NP-completeness for general cubic graphs and for planar cubic bipartite graphs.
-/

namespace OMA.R_mo_61531_R1

open OMA.S_mo_61531

/-- NP-completeness for cubic graphs. -/
def H1 : Prop :=
  IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
    Regular G 3 ∧ PairedFactors G}

/-- NP-completeness for planar cubic bipartite graphs. -/
def H2 : Prop :=
  IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
    Regular G 3 ∧ Planar G ∧ Bipartite G ∧ PairedFactors G}

theorem main : H1 → H2 → type_of% @OMA.S_mo_61531.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_61531_R1

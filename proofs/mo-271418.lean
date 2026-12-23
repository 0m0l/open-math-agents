import OMAStatements.S_mo_271418
open OMA.S_mo_271418 in
/-- Case analysis on the sign of v with linear arithmetic (grind) for each inclusion, then additivity and antisymmetry for mu. -/
theorem OMA.solution : type_of% @OMA.S_mo_271418.main := by
  intro K _ _ _ _ _ _ μ
  have h1 : ∀ u v : K, P u v ↔ B u v ∨ TP u v := by
    intro u v
    unfold TP P B
    grind
  have h2 : ∀ u v : K, ¬(B u v ∧ TP u v) := by
    intro u v
    unfold TP P B
    grind
  have h3 : ∀ u v : K, Q u v → RB u v := by
    intro u v
    unfold Q RB B
    grind
  refine ⟨h1, h2, h3, ?_⟩
  intro ha hb hc hd he
  have e1 := ha h1 h2
  have e2 := hb h3
  grind

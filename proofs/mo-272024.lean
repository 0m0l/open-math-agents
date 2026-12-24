import OMAStatements.S_mo_272024

/-!
Source: https://mathoverflow.net/questions/272024
Credit: @Kay0k1

Flat semi-flat tangent model for a two-torus fibration with reciprocal fibre scale. Explicit parallel constant quaternionic structures on the dual metric, including orthogonality and anticommutation. No global mirror identification or curved case.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272024.main := by
  intro r hr I J Q p
  dsimp [I,J,Q]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, Prod.ext_iff]
  all_goals split_ands <;> first | trivial | (field_simp <;> ring) | ring

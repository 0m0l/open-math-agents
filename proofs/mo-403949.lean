import OMAStatements.S_mo_403949

/-!
Source: https://mathoverflow.net/questions/403949
Credit: @Kay0k1

Affine complex line source: joint continuous contraction of the evaluation family to evaluation at zero, fixing constant maps. Compact-open exponential law gives the corresponding deformation; no regular-map claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403949.main := by
  intro Y _
  refine ⟨fun p => p.2.1 (p.1 • p.2.2), ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.fst.eval (continuous_fst.smul continuous_snd.snd)
  · simp
  · simp
  · intros; rfl

import OMAStatements.S_mo_200132
open OMA.S_mo_200132
theorem OMA.solution : type_of% @OMA.S_mo_200132.main := by
  classical
  intro S H _ _ _ _ _ _ _ _ hreg π hπ φ heq hS0
  refine ⟨⟨⟨Nat.rec (Classical.choice hS0) fun r x => (hπ r x).choose, fun r => (hπ r _).choose_spec⟩⟩,
    fun s t => ?_, isCompact_iff_compactSpace.1 (IsClosed.isCompact (s := {s : ∀ r, S r | ∀ r, π r (s (r + 1)) = s r}) ?_),
    inferInstance, inferInstance, ?_⟩
  · choose h hh hu using fun r => hreg r (s.1 r) (t.1 r)
    refine ⟨⟨h, fun r => hu r _ <| by dsimp only; rw [← s.2 r, ← heq, hh, t.2]⟩,
      Subtype.ext (funext hh), fun g hg => Subtype.ext <| funext fun r => hu r _ (congrFun (congrArg Subtype.val hg) r)⟩
  · rw [show {s : ∀ r, S r | ∀ r, π r (s (r + 1)) = s r} = ⋂ r, {s : ∀ n, S n | π r (s (r + 1)) = s r} by ext; simp]
    exact isClosed_iInter fun r => isClosed_eq
      (continuous_of_discreteTopology.comp (continuous_apply (r + 1))) (continuous_apply r)
  · refine (continuous_pi fun r => (continuous_of_discreteTopology (f := fun q : H r × S r => q.1 • q.2)).comp <|
      ((continuous_apply r).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

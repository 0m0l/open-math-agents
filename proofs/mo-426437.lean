import OMAStatements.S_mo_426437

open OMA.S_mo_426437

theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  letI : Countable ℚˣ := Function.Injective.countable
    (show Function.Injective (fun f : ℚˣ => f.val) from fun _ _ e => Units.ext e)
  let h : ℚˣ → ℝ := fun f => (principal f).2
  have hex : ∃ g : ℝ, g ∉ insert 0 (Set.range h) := by
    by_contra! hall
    exact Set.not_countable_univ ((Set.countable_range h).insert 0 |>.mono
      (fun g _ => hall g))
  obtain ⟨g, hg⟩ := hex
  refine ⟨0, g, 0, fun e => hg (Or.inl e), ?_⟩
  rintro ⟨f, hf⟩
  apply hg
  exact Or.inr ⟨f, by simpa [h] using (congrArg Prod.snd hf).symm⟩

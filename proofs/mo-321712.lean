import OMAStatements.S_mo_321712

-- Curry/uncurry through the induced topology on A, with intros and the instance recovered from the Set hypothesis.
theorem OMA.solution : type_of% @OMA.S_mo_321712.main := by
  intros
  let := OMA.S_mo_321712.familyTopology _ ‹Set _›
  refine ⟨fun ⟨f, hf⟩ => ⟨(ContinuousMap.mk _ (continuous_induced_rng.1 f.continuous)).uncurry.continuous.congr fun _ => hf .., fun s => ⟨f s, hf s⟩⟩, fun ⟨hg, h⟩ => ?_⟩
  choose f hf using h
  exact ⟨⟨f, continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ (hg.congr fun _ => (hf ..).symm))⟩, hf⟩

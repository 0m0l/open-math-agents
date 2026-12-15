import OMAStatements.S_mo_438082
open OMA.S_mo_438082
-- One helper e (the choose_spec of linear, flipped) drives every field; the inverse builds the action by a
-- structure instance, and both round trips reduce by congr to e and sigma_mk_injective.
theorem OMA.solution : type_of% @OMA.S_mo_438082.main := by
  intro G M _ _ E
  intros
  have e (A : EquivariantBundleAction (G := G) E) g x v := ((A.linear g x).choose_spec v).symm
  exact ⟨⟨fun A => ⟨⟨fun g x => (A.1.linear g x).choose, fun _ _ => (e ..).trans (A.1.action.one_smul _), fun _ _ _ _ => by simp only [e]; exact A.1.action.mul_smul ..⟩, by convert A.2 using 2; apply e⟩,
    fun R => ⟨⟨{ smul g p := ⟨g • p.1, R.1.map g p.1 p.2⟩, mul_smul _ _ _ := R.1.composition .., one_smul _ := R.1.identity .. }, fun _ _ => rfl, fun g x => ⟨_, fun _ => rfl⟩⟩, R.2⟩,
    fun ⟨⟨_, _, _⟩, _⟩ => by dsimp only; congr; funext; apply e, fun ⟨⟨_, _, _⟩, _⟩ => by dsimp only; congr with; exact sigma_mk_injective (e ..)⟩, fun A => e A.1⟩

import OMAStatements.S_mo_404667
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_404667.main := by
  constructor
  · refine ⟨Unit, fun _ _ => True, inferInstance, ⟨⟨()⟩, ?_⟩⟩
    refine ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun x y _ _ => Subsingleton.elim x y,
      fun _ _ h => (h trivial).elim, ?_⟩
    rintro S ⟨s, hs⟩
    exact ⟨(), fun _ => ⟨fun _ => ⟨s, hs, ⟨(), trivial, trivial⟩⟩, fun _ => ⟨(), trivial, trivial⟩⟩⟩
  · intro N mem ⟨_, ⟨e, he⟩, hpair⟩
    refine ⟨fun hfin => ?_⟩
    haveI : Finite N := hfin
    choose single hsingle using fun x : N => hpair x x
    have hinj : Function.Injective single := by
      intro x y hxy
      have hx : mem x (single x) := (hsingle x x).mpr (Or.inl rfl)
      rw [hxy] at hx
      rcases (hsingle y x).mp hx with h | h <;> exact h
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj e
    have hmem : mem x e := by
      rw [← hx]
      exact (hsingle x x).mpr (Or.inl rfl)
    exact he x hmem

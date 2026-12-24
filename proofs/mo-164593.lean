import OMAStatements.S_mo_164593
import Mathlib
open CategoryTheory OMA.S_mo_164593
theorem OMA.solution : type_of% @OMA.S_mo_164593.main := by
  intro I
  constructor
  · intro h a b c d hab _
    have k {A : Ambient} {X Y : Space A} : Same X Y → Acts LinearMap.id X Y ∧ Acts LinearMap.id Y X
      | ⟨e, h⟩ => ⟨⟨e, h⟩, e.symm, fun y => by simp [← h]⟩
    exact ⟨NatIso.ofComponents (fun X => { hom := ⟨_, (k (h X a b c hab)).1, (k (h X a b d hab)).1⟩, inv := ⟨_, (k (h X a b c hab)).2, (k (h X a b d hab)).2⟩ }) fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro h X a b t hab
    obtain ⟨η, hη⟩ := h a b t ⟨(1 + t) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ hab (by change t.1 < _; linarith [t.2.2])
    obtain ⟨f, hf⟩ := (η.hom.app X).2.1
    obtain ⟨g, hg⟩ := (η.inv.app X).2.1
    simp only [hη] at hf hg
    exact ⟨.equivOfInverse f g (fun x => Space.inj _ ((hg (f x)).trans (hf x))) fun y => Space.inj _ ((hf (g y)).trans (hg y)), hf⟩

import OMAStatements.S_mo_393592

open OMA.S_mo_393592

namespace OMA.P_mo_393592

theorem rel_eval {A B : Type u} (p q : Pack A B) (h : packRel p q) :
    packEval p = packEval q := by
  obtain ⟨g, hg, hc⟩ := h
  funext a
  unfold packEval
  rw [hc, hg]

theorem eqv_eval {A B : Type u} (p q : Pack A B)
    (h : Relation.EqvGen packRel p q) : packEval p = packEval q := by
  induction h with
  | rel x y hxy => exact rel_eval x y hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem unit_rel {A B : Type u} (p : Pack A B) :
    packRel (unitPack (packEval p)) p :=
  ⟨fun _ => p.2.1, rfl, fun _ _ => rfl⟩

end OMA.P_mo_393592

theorem OMA.solution : type_of% @OMA.S_mo_393592.main := by
  refine ⟨fun A B => ⟨fun ⟨E, e, h⟩ => h e, fun f => ⟨True, trivial, fun _ => f⟩⟩, ?_⟩
  intro A B
  let F : Quotient (packSetoid A B) → (A → B) :=
    Quotient.lift packEval (fun p q h => OMA.P_mo_393592.eqv_eval p q h)
  refine ⟨⟨F, fun f => Quotient.mk (packSetoid A B) (unitPack f), ?_, ?_⟩, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ (OMA.P_mo_393592.unit_rel p)
  · intro f
    rfl
  · intro p
    rfl
  · intro f
    rfl

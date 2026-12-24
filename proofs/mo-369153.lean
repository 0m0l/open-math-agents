import OMAStatements.S_mo_369153
import Mathlib

open OMA.S_mo_369153

theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R inst u hu
  have degrees : ∀ {d e : Int}, ChartIso (R := R) d e → d = e := by
    intro d e a
    apply le_antisymm
    · by_contra! h
      apply a.aUnit
      simpa using (a.glue d).trans (a.bZero (d - e) (by omega))
    · by_contra! h
      apply a.invAUnit
      simpa using (a.invGlue e).trans (a.invBZero (e - d) (by omega))
  refine ⟨?_, ?_, fun _ _ h x => x.property h, ?_, ?_⟩
  · intro d e a
    obtain rfl := degrees a
    have eq (i : Int) : a.a i = a.b i := by
      simpa using a.glue (i + d)
    refine ⟨rfl, eq 0, ?_⟩
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨a.aZero i h, (eq i).symm.trans (a.aZero i h)⟩
    · exact ⟨(eq i).trans (a.bZero i h), a.bZero i h⟩
  · refine ⟨fun {d e} a i x => ⟨x.val, fun h => x.property (fun hi => h (hi.trans (degrees a)))⟩,
      ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
  · intro d
    exact ⟨fun x => ⟨x, fun h => (h rfl).elim⟩, fun _ => rfl⟩
  · intro B H hH
    rintro ⟨φ, hinj⟩
    let d := B + 1
    let j : R → Term R d d := fun x => ⟨x, fun h => (h rfl).elim⟩
    have heq : j u = j 0 := hinj d d _ _ (hH d d (by dsimp [d]; omega) _ _)
    exact hu (congrArg Subtype.val heq)

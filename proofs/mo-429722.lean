import OMAStatements.S_mo_429722

open CategoryTheory OMA.S_mo_429722

theorem OMA.solution : type_of% @OMA.S_mo_429722.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W X Y Z f g h
    simp [dualComp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, add_assoc]
  · intro X Y f
    simp [dualComp]
  · intro d
    constructor
    · rintro ⟨hadd, hzero, hcomp⟩
      refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro X Y f g
        exact Prod.ext rfl (hadd f g)
      · intro X Y
        exact Prod.ext rfl (hzero X Y)
      · intro X
        have hid : d (𝟙 X) = d (𝟙 X) + d (𝟙 X) := by
          simpa using hcomp (𝟙 X) (𝟙 X)
        exact Prod.ext rfl (add_left_cancel (hid.symm.trans (add_zero _).symm))
      · intro X Y Z f g
        exact Prod.ext rfl (hcomp f g)
    · rintro ⟨_, hadd, hzero, _, hcomp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro X Y f g
        exact congrArg Prod.snd (hadd f g)
      · intro X Y
        exact congrArg Prod.snd (hzero X Y)
      · intro X Y Z f g
        exact congrArg Prod.snd (hcomp f g)
  · intro s hs
    obtain ⟨hfst, hadd, hzero, _, hcomp⟩ := hs
    refine ⟨fun f => (s f).2, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro X Y f g
        exact congrArg Prod.snd (hadd f g)
      · intro X Y
        exact congrArg Prod.snd (hzero X Y)
      · intro X Y Z f g
        simpa only [dualComp, hfst] using congrArg Prod.snd (hcomp f g)
    · intro X Y f
      exact Prod.ext (hfst f) rfl
    · rintro d ⟨_, hd⟩
      funext X Y f
      exact (congrArg Prod.snd (hd f)).symm

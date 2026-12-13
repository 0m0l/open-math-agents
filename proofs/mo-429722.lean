import OMAStatements.S_mo_429722
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429722.main := by
  intro C _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W X Y Z f g h
    simp only [OMA.S_mo_429722.dualComp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    congr 1; abel
  · intro X Y f
    constructor <;> simp [OMA.S_mo_429722.dualComp]
  · intro d
    constructor
    · rintro ⟨hadd, hzero, hcomp⟩
      have hid : ∀ X : C, d (𝟙 X) = 0 := by
        intro X
        have := hcomp (𝟙 X) (𝟙 X)
        simp only [Category.id_comp, Category.comp_id] at this
        calc d (𝟙 X) = (d (𝟙 X) + d (𝟙 X)) - d (𝟙 X) := by abel
          _ = d (𝟙 X) - d (𝟙 X) := by rw [← this]
          _ = 0 := sub_self _
      refine ⟨fun f => rfl, fun f g => ?_, fun X Y => ?_, fun X => ?_, fun f g => ?_⟩
      · simp [hadd]
      · simp [hzero]
      · simp [hid]
      · simp [OMA.S_mo_429722.dualComp, hcomp]
    · rintro ⟨-, hadd, hzero, hid, hcomp⟩
      refine ⟨fun f g => ?_, fun X Y => ?_, fun f g => ?_⟩
      · have := congrArg Prod.snd (hadd f g); simpa using this
      · have := congrArg Prod.snd (hzero X Y); simpa using this
      · have := congrArg Prod.snd (hcomp f g)
        simp only [OMA.S_mo_429722.dualComp] at this
        exact this
  · rintro s ⟨h1, hadd, hzero, hid, hcomp⟩
    have hs : ∀ {X Y : C} (f : X ⟶ Y), s f = (f, (s f).2) := fun f => Prod.ext (h1 f) rfl
    refine ⟨fun f => (s f).2, ⟨⟨fun f g => ?_, fun X Y => ?_, fun f g => ?_⟩, fun f => hs f⟩, ?_⟩
    · simp only [hadd, Prod.snd_add]
    · simp only [hzero, Prod.snd_zero]
    · simp only [hcomp, OMA.S_mo_429722.dualComp, h1]
    · rintro d' ⟨-, hd'⟩
      funext X Y f
      have := congrArg Prod.snd (hd' f)
      simpa using this.symm

import OMAStatements.S_mo_250325
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250325.main) := by
  intro h
  letI cat : Category.{u_1} ℕ :=
    { Hom := (fun _ _ => PUnit)
      id := (fun _ => PUnit.unit)
      comp := (fun _ _ => PUnit.unit) }
  have hsub : ∀ (X Y : ℕ) (a b : X ⟶ Y), a = b := fun X Y a b => rfl
  haveI hfp : HasFiniteProducts ℕ := by
    refine ⟨fun n => ⟨fun K => HasLimit.mk ?_⟩⟩
    exact
      { cone :=
          { pt := 0
            π :=
              { app := (fun _ => PUnit.unit)
                naturality := (fun _ _ _ => hsub _ _ _ _) } }
        isLimit :=
          { lift := (fun _ => PUnit.unit)
            fac := (fun _ _ => hsub _ _ _ _)
            uniq := (fun _ _ _ => hsub _ _ _ _) } }
  obtain ⟨M, -, hM⟩ := h ℕ (fun X _ => X + 1) (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun X Y => ⟨{ lift := (fun _ => PUnit.unit)
                   fac := (fun _ _ => hsub _ _ _ _)
                   uniq := (fun _ _ _ => hsub _ _ _ _) }⟩)
  have e := Discrete.eq_of_hom (@MonoidalCategoryStruct.associator (Discrete ℕ) _
    M.toMonoidalCategoryStruct (Discrete.mk 0) (Discrete.mk 0) (Discrete.mk 0)).hom
  rw [hM, hM, hM] at e
  simp at e

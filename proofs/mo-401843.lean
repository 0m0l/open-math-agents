import OMAStatements.S_mo_401843
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S hS
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    refine ⟨_, φ.s, φ.f, φ.hs, ?_⟩
    apply (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P _).mp
    rw [Q.map_sub, Q.map_comp, sub_eq_zero]
    have := Localization.inverts Q P.isoModSerre φ.s φ.hs
    rw [hφ, MorphismProperty.RightFraction.map] at hr
    simpa [Category.assoc] using congrArg (fun t => Q.map φ.s ≫ t) hr
  · rintro ⟨X, s, f, hs, h⟩
    have := Localization.inverts Q P.isoModSerre s hs
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    have hh := (ObjectProperty.SerreClassLocalization.map_eq_zero_iff Q P _).mpr h
    rw [Q.map_sub, Q.map_comp, sub_eq_zero] at hh
    simp [Category.assoc, hh]

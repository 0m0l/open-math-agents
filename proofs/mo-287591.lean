import OMAStatements.S_mo_287591
import Mathlib

-- Problem: mo-287591
-- Upstream: https://mathoverflow.net/questions/287591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hS
  obtain ⟨r, l, hr, hl⟩ := hS
  refine ⟨fun X Y => (a Y _).trans ((r _ _).trans (e X Y).dualMap),
    fun X Y => (b _ X).trans ((l _ _).trans (e X Y).dualMap), ?_, ?_⟩
  · intro X Y X' Y' f g t h
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, he, CategoryTheory.Functor.comp_map]
    rw [ha g t (S.map (I.map f)), hr]
    simp [CategoryTheory.Functor.map_comp]
  · intro X Y X' Y' f g t h
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, he, CategoryTheory.Functor.comp_map]
    rw [hb (T.map (I.map g)) t f, hl]
    simp [CategoryTheory.Functor.map_comp]

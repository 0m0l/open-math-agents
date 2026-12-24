import OMAStatements.S_mo_451977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451977.main := by
  intro V C D hb hu hm
  choose F hF using fun X Y => (hb X Y).2 (D.pre (D.gen X Y))
  refine ⟨F, ⟨hF, fun X => hu X ?_, fun X Y Z => hm X Y Z ?_⟩, fun G hG => funext₂ fun X Y => (hb X Y).1 ((hG.1 X Y).trans (hF X Y).symm)⟩ <;>
    rw [D.postSub, hF, ← D.preSub, D.genSub]
  rw [D.preUnit, D.postUnit]
  rw [D.right, hF, D.middle, hF, D.left]

import OMAStatements.S_mo_451977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451977.main := by
  intro V C D hb hu hm
  choose F hF using fun X Y => (hb X Y).2 (D.pre (D.gen X Y))
  refine ⟨F, ⟨hF, ?_, ?_⟩, ?_⟩
  · intro X
    apply hu X
    rw [D.postSub, hF, ← D.preSub, D.genSub, D.preUnit, D.postUnit]
  · intro X Y Z
    apply hm X Y Z
    rw [D.postSub, hF, ← D.preSub, D.genSub, D.right, hF, D.middle, hF, D.left]
  · intro G hG
    funext X Y
    exact (hb X Y).1 ((hG.1 X Y).trans (hF X Y).symm)

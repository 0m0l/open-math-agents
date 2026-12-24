import OMAStatements.S_mo_477361
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β hβ
  refine ⟨fun y => β a (𝟙 a, y), ?_, ?_⟩
  · intro h v x
    simp only
    rw [hβ h a v (𝟙 a) x, Category.comp_id]
  · intro u hu
    funext y
    have := hu a (𝟙 a) y
    rw [F.map_id] at this
    exact this

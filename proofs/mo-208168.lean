import OMAStatements.S_mo_208168
import Mathlib

/-!
Take every outer function to be the identity, the inner functions of the index `0` to be the
given summands `h p`, and all other inner functions to be zero. The outer sum then reduces to
its term at `0`, which is the separable function itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun _ => id, fun q p => if q = 0 then h p else fun _ => 0,
    fun _ => LipschitzWith.id, ?_, ?_⟩
  · intro q p
    show LipschitzWith L (if q = 0 then h p else fun _ => 0)
    split_ifs
    · exact hh p
    · exact LipschitzWith.const' 0
  · intro x
    simp [Fin.sum_univ_succ]

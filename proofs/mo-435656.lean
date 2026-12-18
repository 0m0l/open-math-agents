import OMAStatements.S_mo_435656
import Mathlib

/-!
If every commutator equals c, then c = [1, 1] = 1, so every generator of the derived
subgroup is trivial and the derived subgroup is trivial. The second part holds since
1 raised to any real power is 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨?_, ?_⟩
  · rintro G _ ⟨c, hc⟩
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [hc a b, ← hc 1 1]
    simp
  · rw [Real.one_rpow]
    exact lt_irrefl 1

import OMAStatements.S_mo_439588
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_439588.main := by
  intro I _
  constructor
  · intro hw
    have : WellFoundedLT I := ⟨hw⟩
    have : IsWellOrder I (· < ·) := isWellOrder_lt
    refine ⟨fun i => (Cardinal.aleph (Ordinal.typein (· < ·) i)).out, ?_⟩
    intro i j hij
    simp only [Cardinal.mk_out]
    rw [Cardinal.aleph_lt_aleph]
    exact (Ordinal.typein_lt_typein (· < ·)).2 hij
  · rintro ⟨X, hX⟩
    exact Subrelation.wf (fun {i j} h => hX i j h)
      (InvImage.wf (fun i => Cardinal.mk (X i)) Cardinal.lt_wf)

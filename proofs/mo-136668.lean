import OMAStatements.S_mo_136668

open OMA.S_mo_136668
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_136668.main := by
  classical
  intro I W _ _ inc inside
  dsimp only
  have split (wall : W → ℝ) :
      circulation inc inside wall =
      (∑ i, inc (.inl i) * inside i) + ∑ j, inc (.inr j) * wall j := by
    exact Fintype.sum_sum_type (fun e => inc e * Sum.elim inside wall e)
  refine ⟨by simp [split], ?_, ?_⟩
  · intro wall stored hs
    rw [split] at hs
    have he : (∑ j, inc (.inr j) * wall j) = stored - ∑ i, inc (.inl i) * inside i :=
      eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hs.symm)
    exact ⟨he, fun c hc => add_left_cancel (hc.symm.trans hs)⟩
  · intro j hj
    refine ⟨fun _ => 0, fun k => if k = j then 1 else 0, ?_⟩
    simpa [split, mul_ite, eq_comm] using hj.symm

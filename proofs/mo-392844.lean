import OMAStatements.S_mo_392844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ e
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_392844.ProfiniteProjective
    intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨⟨LinearMap.toSpanSingleton R X x, ?_⟩, ?_⟩
    · exact continuous_id.smul continuous_const
    · intro m
      show q (m • x) = f m
      rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one]
  · intro h
    have hs := h d (by omega)
    have h01 : e.symm 0 = e.symm 1 := Subsingleton.elim _ _
    exact zero_ne_one (e.symm.injective h01)

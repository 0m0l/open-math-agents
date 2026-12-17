import OMAStatements.S_mo_404460
import Mathlib

open OMA.S_mo_404460

theorem OMA.solution : type_of% @OMA.S_mo_404460.main := by
  intro t ht hlt
  have htπ : t < Real.pi := by linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], hlt⟩)
  constructor
  · change Real.sin t * Real.sin t + 0 * 0 + Real.cos t * Real.cos t = 1 ∧ 0 < Real.sin t + 0 + Real.cos t
    constructor
    · nlinarith [Real.sin_sq_add_cos_sq t]
    · linarith
  · intro h
    let m : U := ⟨side, by norm_num [side, dot]⟩
    have hm := congrArg Prod.fst (h m)
    simp [m, coords, sphereLog, meridian, tangent, side, dot, Real.arccos_cos ht.le htπ.le] at hm
    grind

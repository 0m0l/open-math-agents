import OMAStatements.S_mo_438422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hpos : ∀ z, 0 < OMA.S_mo_438422.G t z := fun z => by
    unfold OMA.S_mo_438422.G; positivity
  have hle : OMA.S_mo_438422.G t (x + y) ≤ OMA.S_mo_438422.G t (x - y) := by
    unfold OMA.S_mo_438422.G
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  exact ⟨by linarith, by linarith [hpos (x + y)]⟩

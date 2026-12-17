import OMAStatements.S_mo_227601
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨Cardinal.cantor, fun κ μ h => Cardinal.power_le_power_left two_ne_zero h, ?_⟩
  intro κ hκ
  refine ⟨Cardinal.lt_power_cof_ord hκ, ?_⟩
  by_contra h
  have hle : ((2 : Cardinal.{0}) ^ κ).ord.cof ≤ κ := not_lt.mp h
  have h2κ_inf : ℵ₀ ≤ (2 : Cardinal.{0}) ^ κ := hκ.trans (le_of_lt (Cardinal.cantor κ))
  have h2κ_ne : ((2 : Cardinal.{0}) ^ κ : Cardinal.{0}) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by exact aleph0_pos) h2κ_inf)
  have hlt : (2 : Cardinal.{0}) ^ κ < ((2 : Cardinal.{0}) ^ κ) ^ ((2 : Cardinal.{0}) ^ κ).ord.cof :=
    Cardinal.lt_power_cof_ord h2κ_inf
  have h1 : ((2 : Cardinal.{0}) ^ κ) ^ ((2 : Cardinal.{0}) ^ κ).ord.cof ≤ ((2 : Cardinal.{0}) ^ κ) ^ κ :=
    Cardinal.power_le_power_left h2κ_ne hle
  have h2 : ((2 : Cardinal.{0}) ^ κ) ^ κ = (2 : Cardinal.{0}) ^ κ := by
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  rw [h2] at h1
  exact lt_irrefl ((2 : Cardinal.{0}) ^ κ) (lt_of_lt_of_le hlt h1)

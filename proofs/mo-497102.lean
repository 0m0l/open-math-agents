import OMAStatements.S_mo_497102
import Mathlib

/-! The strong Nakayama clause fails for the zero module: every `Ext` out of a zero object
vanishes, so its grade is `⊤`. -/

open CategoryTheory CategoryTheory.Limits in
open scoped ZeroObject in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497102.main) := by
  intro h
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨-, -, hSN, -, -⟩ := h1 (ULift ℚ) (ULift ℚ)
  apply hSN (0 : ModuleCat (ULift ℚ))
  unfold OMA.S_mo_497102.grade
  rw [sInf_eq_top]
  rintro n ⟨i, -, hi⟩
  exfalso
  apply hi
  constructor
  intro a b
  rw [← Abelian.Ext.mk₀_id_comp a, ← Abelian.Ext.mk₀_id_comp b,
    (isZero_zero (ModuleCat (ULift ℚ))).eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero,
    Abelian.Ext.zero_comp, Abelian.Ext.zero_comp]

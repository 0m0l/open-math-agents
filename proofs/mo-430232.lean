import OMAStatements.S_mo_430232
import Mathlib

open OMA.S_mo_430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  have happ : ∀ x y : List α, evalWord letter (x ++ y) = evalWord letter x * evalWord letter y := by
    intro x y
    simp [evalWord, List.map_append, List.prod_append]
  set L : Language α := {w | evalWord letter w = 1} with hL
  have hmem : ∀ w, w ∈ L ↔ evalWord letter w = 1 := fun w => Iff.rfl
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  constructor
  · intro hfin
    choose w hw using hsurj
    have hinj : Function.Injective (fun g : G => (⟨L.leftQuotient (w g), w g, rfl⟩ :
        Set.range L.leftQuotient)) := by
      intro g h hgh
      have hgh' : L.leftQuotient (w g) = L.leftQuotient (w h) := congrArg Subtype.val hgh
      obtain ⟨y, hy⟩ : ∃ y, evalWord letter y = g⁻¹ := ⟨w g⁻¹, hw g⁻¹⟩
      have h1 : y ∈ L.leftQuotient (w g) := by
        rw [Language.mem_leftQuotient, hmem, happ, hw, hy, mul_inv_cancel]
      rw [hgh', Language.mem_leftQuotient, hmem, happ, hw, hy] at h1
      have := mul_inv_eq_one.mp h1
      exact this.symm
    have : Finite (Set.range L.leftQuotient) := hfin.to_subtype
    exact Finite.of_injective _ hinj
  · intro hG
    have : Set.range L.leftQuotient ⊆
        Set.range (fun g : G => ({y | g * evalWord letter y = 1} : Language α)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨evalWord letter x, ?_⟩
      ext y
      simp only [Language.mem_leftQuotient, hmem, happ]
      rfl
    exact (Set.finite_range _).subset this

import OMAStatements.S_mo_32798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_32798.main := by
  intro V P _ _ _ x y ε μ hε hμ
  obtain ⟨he0, he1⟩ := hε
  obtain ⟨hm0, hm1⟩ := hμ
  have h : 1 - ε * μ ≠ 0 := by nlinarith
  set t := (ε * (1 - μ)) / (1 - ε * μ) with htdef
  have ht : t * (1 - ε * μ) = ε * (1 - μ) := by rw [htdef]; field_simp
  refine ⟨t • (y -ᵥ x) +ᵥ x, ?_⟩
  ext p
  simp only [AffineMap.comp_apply, AffineMap.homothety_apply]
  rw [← vsub_vadd p x, ← vsub_vadd y x]
  simp only [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, vadd_vadd, vsub_self]
  congr 1
  linear_combination (norm := module) -(ht • (y -ᵥ x))

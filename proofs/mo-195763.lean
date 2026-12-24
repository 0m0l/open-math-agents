import OMAStatements.S_mo_195763
import Mathlib
open OMA.S_mo_195763
open Complex
private theorem twist (g : ℂ → ℂ) (hg : Gauge g) : ∃ e : Sections 1 ≃ Sections (-1), ∀ f z, (e f).val z = g z * f.val z := by
  refine ⟨{ toFun := fun f => ⟨fun z => g z * f.val z, hg.1.mul f.property.1, ?_⟩
            invFun := fun f => ⟨fun z => f.val z / g z, f.property.1.div hg.1 hg.2.1, ?_⟩
            left_inv := ?_, right_inv := ?_ }, fun _ _ => rfl⟩
  · intro z
    change g (z+I) * f.val (z+I) = -1 * (g z * f.val z)
    rw [hg.2.2, f.property.2]; ring
  · intro z
    change f.val (z+I) / g (z+I) = 1 * (f.val z / g z)
    rw [hg.2.2, f.property.2]; simp
  · intro f; apply Subtype.ext; funext z; dsimp; field_simp [hg.2.1 z]
  · intro f; apply Subtype.ext; funext z; dsimp; field_simp [hg.2.1 z]
theorem OMA.solution : type_of% @OMA.S_mo_195763.main := by
  constructor
  · let g := fun z : ℂ => exp (Real.pi * z)
    have h : Gauge g := by
      refine ⟨by dsimp [g]; fun_prop, fun z => exp_ne_zero _, ?_⟩
      intro z
      simp [g, mul_add, exp_add, exp_pi_mul_I]
    exact ⟨g,h,twist g h⟩
  · rintro ⟨g,h,hd⟩
    have he := is_const_of_deriv_eq_zero h.1 hd I 0
    have hn := h.2.2 0
    simp only [zero_add] at hn
    exact h.2.1 0 (by linear_combination (he - hn) / (-2))

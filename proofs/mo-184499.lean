import OMAStatements.S_mo_184499
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_184499.R85

/-- Units of `ℂ` acting on `ℂ` (viewed over `ℝ`) by multiplication. -/
noncomputable def rho : Representation ℝ ℂˣ ℂ :=
  (Algebra.lmul ℝ ℂ).toMonoidHom.comp (Units.coeHom ℂ)

lemma rho_apply (g : ℂˣ) (v : ℂ) : rho g v = (g : ℂ) * v := rfl

lemma rho_irred : IsIrred rho := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases h : ∃ v ∈ W, v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := h
    right
    rw [eq_top_iff]
    intro w _
    by_cases hw : w = 0
    · rw [hw]; exact W.zero_mem
    · have := hW (Units.mk0 (w / v) (div_ne_zero hw hv0)) v hv
      rw [rho_apply, Units.val_mk0, div_mul_cancel₀ _ hv0] at this
      exact this
  · left
    simp only [not_exists, not_and, not_not] at h
    exact (Submodule.eq_bot_iff W).2 h

/-- The `ℂ`-linear endomorphisms. -/
def P : Submodule ℝ (ℂ →ₗ[ℝ] ℂ) where
  carrier := {f | ∀ z, f (Complex.I * z) = Complex.I * f z}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro a b ha hb z
    simp only [LinearMap.add_apply, ha z, hb z, mul_add]
  smul_mem' := by
    intro c a ha z
    simp only [LinearMap.smul_apply, ha z, Complex.real_smul]
    ring

lemma conj_not_mem : (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) ∉ P := by
  intro h
  have := h 1
  simp only [AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, mul_one, map_one,
    Complex.conj_I] at this
  have h2 := congrArg Complex.im this
  norm_num at h2

end OMA.S_mo_184499.R85

open OMA.S_mo_184499.R85 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro H
  have hP := H ℝ ℂˣ ℂ rho rho_irred P (by
    intro g f hf z
    simp only [LinearMap.comp_apply, rho_apply, hf z]
    ring) (by intro z; rfl)
  apply conj_not_mem
  rw [hP]
  exact Submodule.mem_top

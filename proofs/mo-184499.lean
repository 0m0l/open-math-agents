import OMAStatements.S_mo_184499
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_184499.Pf

/-- `I` as a fourth root of unity in `ℂ`. -/
noncomputable def iRoot : rootsOfUnity 4 ℂ :=
  ⟨Units.mk0 Complex.I Complex.I_ne_zero, by
    rw [mem_rootsOfUnity]
    ext
    simp [pow_succ, Complex.I_mul_I]⟩

lemma iRoot_val : ((iRoot : ℂˣ) : ℂ) = Complex.I := rfl

/-- The group of fourth roots of unity acting on `ℂ`, viewed over `ℝ`, by multiplication. -/
noncomputable def rho : Representation ℝ (rootsOfUnity 4 ℂ) ℂ :=
  ((Algebra.lmul ℝ ℂ).toMonoidHom.comp (Units.coeHom ℂ)).comp (rootsOfUnity 4 ℂ).subtype

lemma rho_apply (g : rootsOfUnity 4 ℂ) (v : ℂ) : rho g v = ((g : ℂˣ) : ℂ) * v := rfl

lemma rho_irred : Irreducible' rho := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases h : ∃ v ∈ W, v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := h
    right
    rw [eq_top_iff]
    intro w _
    have hIv : Complex.I * v ∈ W := by
      have := hW iRoot v hv
      rwa [rho_apply, iRoot_val] at this
    have key : w = (w / v).re • v + (w / v).im • (Complex.I * v) := by
      have h1 : w = (w / v) * v := (div_mul_cancel₀ w hv0).symm
      conv_lhs => rw [h1, ← Complex.re_add_im (w / v)]
      simp only [Complex.real_smul]
      ring
    rw [key]
    exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hIv)
  · left
    simp only [not_exists, not_and, not_not] at h
    exact (Submodule.eq_bot_iff W).2 h

/-- The `ℂ`-linear endomorphisms of `ℂ`, as a real subspace. -/
def cLin : Submodule ℝ (ℂ →ₗ[ℝ] ℂ) where
  carrier := {f | ∀ z, f (Complex.I * z) = Complex.I * f z}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro a b ha hb z
    simp only [LinearMap.add_apply, ha z, hb z, mul_add]
  smul_mem' := by
    intro c a ha z
    simp only [LinearMap.smul_apply, ha z, Complex.real_smul]
    ring

lemma conj_not_mem : (Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) ∉ cLin := by
  intro h
  have := h 1
  simp only [AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, mul_one, map_one,
    Complex.conj_I] at this
  have h2 := congrArg Complex.im this
  norm_num at h2

lemma idHull_le : idHull rho ≤ cLin := by
  apply sInf_le
  refine ⟨fun z => rfl, ?_⟩
  intro g f hf z
  simp only [LinearMap.comp_apply, rho_apply, hf z]
  ring

end OMA.S_mo_184499.Pf

open OMA.S_mo_184499.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_184499.main := by
  refine ⟨ℝ, inferInstance, rootsOfUnity 4 ℂ, inferInstance, inferInstance, ℂ, inferInstance,
    inferInstance, inferInstance, rho, rho_irred, ?_⟩
  intro htop
  apply conj_not_mem
  apply idHull_le
  rw [htop]
  exact Submodule.mem_top

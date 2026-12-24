import OMAStatements.S_mo_383475
import Mathlib

open OMA.S_mo_383475

theorem OMA.solution : type_of% @OMA.S_mo_383475.main := by
  refine ⟨?_, ?_, ?_, fun g h ↦ ⟨by omega, by omega⟩⟩
  · intro p hp V _ _ ω F hF u v α β hu hv hα hβ
    have hmul : α * β * ω u v = (p : ℚ_[p]) * ω u v := by
      calc α * β * ω u v = ω (α • u) (β • v) := by
              rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        _ = ω (F u) (F v) := by rw [hu, hv]
        _ = (p : ℚ_[p]) * ω u v := hF u v
    have hdiff : (α * β - (p : ℚ_[p])) * ω u v = 0 := by linear_combination hmul
    have hne : α * β - (p : ℚ_[p]) ≠ 0 := by
      intro h0
      have heq : α * β = (p : ℚ_[p]) := sub_eq_zero.mp h0
      have hn := congrArg norm heq
      rw [norm_mul, hα, hβ, mul_one, Padic.norm_p] at hn
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
      have hinv : (p : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  · intro K V _ _ _ _ ω hnd W hW
    let Ψ : V →ₗ[K] Module.Dual K V := ω.flip
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      exact hnd v fun w ↦ by
        have := congrArg (fun f : Module.Dual K V ↦ f w) (LinearMap.mem_ker.mp hv)
        exact this
    have hdim_dual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
      Subspace.dual_finrank_eq
    have hΨ_surj : Function.Surjective Ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dual.symm).mp hΨ_inj
    let res : Module.Dual K V →ₗ[K] Module.Dual K W := W.subtype.dualMap
    have hres_surj : Function.Surjective res := by
      intro g
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
      let proj : V →ₗ[K] W := W.linearProjOfIsCompl C hC
      refine ⟨g.comp proj, ?_⟩
      ext ⟨w, hw⟩
      show g (proj w) = g ⟨w, hw⟩
      have : proj w = ⟨w, hw⟩ := Submodule.linearProjOfIsCompl_apply_left hC ⟨w, hw⟩
      rw [this]
    let Φ : V →ₗ[K] Module.Dual K W := res.comp Ψ
    have hΦ_surj : Function.Surjective Φ := hres_surj.comp hΨ_surj
    have hrange_dim : Module.finrank K (LinearMap.range Φ) = Module.finrank K W := by
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq]
    have hW_le : W ≤ LinearMap.ker Φ := fun v hv ↦ by
      rw [LinearMap.mem_ker]; ext ⟨u, hu⟩
      exact hW u hu v hv
    have hker_dim : Module.finrank K W ≤ Module.finrank K (LinearMap.ker Φ) :=
      Submodule.finrank_mono hW_le
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  · intro K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [J4]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]
    · have hdet : (J4 K).det = 1 := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp [J4, Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
      exact hdet
    · intro u v hu2 hu3 hv2 hv3
      simp [dotProduct, Matrix.mulVec, J4, Fin.sum_univ_four, hu2, hu3, hv2, hv3]

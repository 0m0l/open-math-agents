import OMAStatements.S_mo_100146
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_100146.main := by
  refine ⟨?_, ?_⟩
  · intro G _ g hg hzero
    let f : ℤ →+ G := zmultiplesHom G g
    have hf : Function.Injective f := by
      intro n m hnm
      by_contra hne
      have h1 : (n - m) • g = 0 := by
        have : n • g = m • g := hnm
        rw [sub_zsmul, this]; abel
      have : IsOfFinAddOrder g :=
        (isOfFinAddOrder_iff_zsmul_eq_zero).mpr ⟨n - m, sub_ne_zero.mpr hne, h1⟩
      exact (addOrderOf_eq_zero_iff.mp hg) this
    obtain ⟨φ, hφ⟩ :=
      (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom f hf (Int.castAddHom ℚ)
    have hφg : φ g = 1 := by
      have := congrArg (fun h : ℤ →+ ℚ => h 1) hφ
      simpa [f] using this
    let B : G →ₗ[ℤ] G →ₗ[ℤ] ℚ :=
      (LinearMap.mul ℤ ℚ).compl₁₂ φ.toIntLinearMap φ.toIntLinearMap
    have h := congrArg (TensorProduct.lift B) hzero
    simp [B, hφg] at h
  · have h2 : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
    have h4 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
    conv_lhs => rw [h2]
    rw [TensorProduct.smul_tmul, ← h2, h4, TensorProduct.tmul_zero]

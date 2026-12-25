import OMAStatements.S_mo_74329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74329.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp u v a m d hu hv
    have hun : ‖u‖ = 1 := PadicInt.isUnit_iff.mp hu
    have hvn : ‖v‖ = 1 := PadicInt.isUnit_iff.mp hv
    refine ⟨hun, by rw [norm_mul, hun, mul_one],
      by rw [norm_mul, norm_pow, norm_pow, hun, hvn, one_pow, one_pow, mul_one],
      (hu.pow m).mul (hv.pow d)⟩
  · intro K L _ _ _ x Ω₁ Ω₂ h1 h2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hk₂_ne : k₂ ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hk₂
      exact div_ne_zero h2 h1 hk₂.symm
    refine ⟨k₁ / k₂, ?_⟩
    rw [map_div₀, hk₁, hk₂]
    field_simp [h1, h2]
  · intro z m₀ d
    refine ⟨by rw [mul_pow, ← mul_assoc, ← pow_add], ?_⟩
    rw [Complex.mul_conj', Complex.ofReal_pow]

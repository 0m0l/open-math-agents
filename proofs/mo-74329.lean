import OMAStatements.S_mo_74329

open OMA.S_mo_74329

theorem OMA.solution : type_of% @OMA.S_mo_74329.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ u v a m d hu hv
    have hun : ‖u‖ = 1 := PadicInt.isUnit_iff.1 hu
    have hvn : ‖v‖ = 1 := PadicInt.isUnit_iff.1 hv
    refine ⟨hun, ?_, ?_, (hu.pow m).mul (hv.pow d)⟩
    · rw [norm_mul, hun, mul_one]
    · rw [norm_mul, norm_pow, norm_pow, hun, hvn]
      simp
  · intro K L _ _ _ x Ω₁ Ω₂ h₁ h₂ hx hΩ
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hΩ
    refine ⟨a / b, ?_⟩
    rw [map_div₀, ha, hb]
    field_simp
  · intro z m₀ d
    constructor
    · rw [mul_pow, pow_add, mul_assoc]
    · simpa [Complex.sq_norm] using Complex.mul_conj z

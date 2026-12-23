import OMAStatements.S_mo_506993
import Mathlib

/-- The diagonal bound is direct; the off-diagonal bound is Cauchy–Schwarz for the positive semidefinite symmetric form (discriminant argument); the kernel family is the image of an independent family under the injective map P u. -/
theorem OMA.solution : type_of% @OMA.S_mo_506993.main := by
  constructor
  · intro H _ _ G L B C hC hG hL hsymm hpsd hlow
    have hM1 : 1 ≤ max 1 C := le_max_left _ _
    have hMC : C ≤ max 1 C := le_max_right _ _
    have hM : 0 ≤ max 1 C := by linarith
    have hdiag : ∀ φ, B φ φ ≤ max 1 C * (G φ + L φ) := by
      intro φ
      have h1 := hlow φ
      nlinarith [mul_le_mul_of_nonneg_right hM1 (hG φ), mul_le_mul_of_nonneg_right hMC (hL φ)]
    refine ⟨hdiag, ?_⟩
    intro φ ψ
    have hcs : (B φ ψ) ^ 2 ≤ B φ φ * B ψ ψ := by
      have h : ∀ t : ℝ, 0 ≤ B ψ ψ * (t * t) + (2 * B φ ψ) * t + B φ φ := by
        intro t
        have h1 := hpsd (φ + t • ψ)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul] at h1
        rw [hsymm ψ φ] at h1
        nlinarith
      have h2 := discrim_le_zero h
      unfold discrim at h2
      nlinarith
    have ha : 0 ≤ G φ + L φ := add_nonneg (hG φ) (hL φ)
    have hb : 0 ≤ G ψ + L ψ := add_nonneg (hG ψ) (hL ψ)
    apply abs_le_of_sq_le_sq _
      (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have e : (max 1 C * √(G φ + L φ) * √(G ψ + L ψ)) ^ 2 =
        (max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    rw [e]
    exact hcs.trans (mul_le_mul (hdiag φ) (hdiag ψ) (hpsd ψ) (mul_nonneg hM ha))
  · intro U W Z _ _ _ _ _ _ A B T P ν u w hT hA hinj hB hw
    constructor
    · intro k
      rw [hT, hA, hB]; simp
    · have hker : LinearMap.ker (P u) = ⊥ := by
        rw [LinearMap.ker_eq_bot']; exact hinj
      exact hw.map' (P u) hker

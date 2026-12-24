import OMAStatements.S_mo_159189
import Mathlib

open UpperHalfPlane hiding I
open scoped ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_159189.main := by
  have hD : ∀ τ : ℍ, ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 := fun τ => rfl
  have hD0 : ∀ τ : ℍ, ModularForm.discriminant τ ≠ 0 := fun τ => ModularForm.discriminant_ne_zero τ
  have he : ∀ τ : ℍ, ModularForm.eta (τ : ℂ) ≠ 0 := fun τ h => hD0 τ (by rw [hD, h]; simp)
  have hth : ∀ τ : ℂ, OMA.S_mo_159189.theta τ = jacobiTheta (2 * τ) := by
    intro τ
    unfold OMA.S_mo_159189.theta jacobiTheta
    congr 1; funext n; congr 1; ring
  refine ⟨fun τ => ⟨hD τ, he τ, hD0 τ⟩, fun τ => ⟨?_, ?_⟩, ?_, hth, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_159189.jFunc
    rw [div_pow, ← pow_mul, hD]
  · unfold OMA.S_mo_159189.jFunc
    have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    have h0 := hD0 τ
    field_simp
    rw [h]; ring
  · intro γ τ
    have h4 : ModularForm.E₄ (γ • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (4:ℤ) * ModularForm.E₄ τ :=
      SlashInvariantForm.slash_action_eqn' (Γ := 𝒮ℒ) ModularForm.E₄ (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩ τ
    have h12 : ModularForm.discriminant (γ • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12:ℤ) * ModularForm.discriminant τ :=
      SlashInvariantForm.slash_action_eqn' (Γ := 𝒮ℒ) CuspForm.discriminant (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩ τ
    unfold OMA.S_mo_159189.jFunc
    have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ _
    rw [h4, h12, mul_pow, show (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (4:ℤ)) ^ 3 = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12:ℤ) by
      rw [← zpow_natCast, ← zpow_mul]; norm_num]
    exact mul_div_mul_left _ _ (zpow_ne_zero _ hd)
  · intro τ
    rw [hth, hth, mul_add, mul_one, add_comm, jacobiTheta_two_add]
  · intro τ hτ
    rw [hth, jacobiTheta_eq_tsum_nat (by simpa using hτ)]
    congr 2; congr 1; funext n; congr 1; ring
  · intro τ
    have h2 : (0:ℝ) < (2 * (τ:ℂ)).im := by
      have : 0 < (τ:ℂ).im := τ.2
      simpa using this
    have h := jacobiTheta_S_smul ⟨2 * (τ:ℂ), h2⟩
    rw [UpperHalfPlane.modular_S_smul] at h
    have e : (-2 * Complex.I * (τ:ℂ)) = -Complex.I * (2 * (τ:ℂ)) := by ring
    have e2 : 2 * (-1 / (4 * (τ:ℂ))) = (-(2 * (τ:ℂ)))⁻¹ := by
      have : (τ:ℂ) ≠ 0 := τ.ne_zero
      field_simp
      ring
    rw [hth, hth, e, e2]
    exact h

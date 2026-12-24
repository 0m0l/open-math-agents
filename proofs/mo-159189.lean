import OMAStatements.S_mo_159189
import Mathlib

open UpperHalfPlane hiding I
open Complex Real ModularForm OMA.S_mo_159189
open scoped ModularForm MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_159189.main := by
  have h1 : ∀ τ : ℍ, ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 ∧
      ModularForm.eta (τ : ℂ) ≠ 0 ∧ ModularForm.discriminant τ ≠ 0 := fun τ ↦
    ⟨rfl, ModularForm.eta_ne_zero τ.2, ModularForm.discriminant_ne_zero τ⟩
  have h2 : ∀ τ : ℍ,
      (ModularForm.E₄ τ / ModularForm.eta (τ : ℂ) ^ 8) ^ 3 = jFunc τ ∧
      jFunc τ = 1728 + ModularForm.E₆ τ ^ 2 / ModularForm.discriminant τ := fun τ ↦ by
    have hΔne := (h1 τ).2.2
    constructor
    · unfold jFunc
      rw [div_pow, ← pow_mul]
      change E₄ τ ^ 3 / ModularForm.eta (τ : ℂ) ^ 24 = E₄ τ ^ 3 / ModularForm.eta (τ : ℂ) ^ 24
      rfl
    · unfold jFunc
      have hrel := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
      have h1728 : E₄ τ ^ 3 = 1728 * ModularForm.discriminant τ + E₆ τ ^ 2 := by
        linear_combination -1728 * hrel
      rw [h1728]
      field_simp [hΔne]
  have h3 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), jFunc (γ • τ) = jFunc τ := fun γ τ ↦ by
    unfold jFunc
    let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
    have hE4_s := congr_fun (E₄.slash_action_eq' g ⟨γ, rfl⟩) τ
    have hΔ_s := congr_fun (CuspForm.discriminant.slash_action_eq' g ⟨γ, rfl⟩) τ
    have hσ : ∀ x : ℂ, UpperHalfPlane.σ g x = x := fun x ↦ by
      have hd : 0 < g.val.det := by
        have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det = 1 := by
          change ((Int.castRingHom ℝ).mapMatrix γ.1).det = 1
          rw [← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
        rw [hdet1]
        norm_num
      have : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
        simp [UpperHalfPlane.σ, hd]
      simp [this]
    have hdet : |(g.det.val : ℝ)| = 1 := by
      change |(Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val| = 1
      simp [Matrix.SpecialLinearGroup.mapGL]
    have hden : denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
    have hE4_eq : E₄ (γ • τ) = denom g τ ^ (4 : ℤ) * E₄ τ := by
      simp only [ModularForm.slash_apply, hσ, hdet, Complex.ofReal_one, one_zpow, mul_one] at hE4_s
      have h1' : E₄ (γ • τ) * denom g τ ^ (-(4 : ℤ)) = E₄ τ := hE4_s
      rw [← h1', mul_left_comm, ← zpow_add₀ hden]; simp
    have hΔ_eq : ModularForm.discriminant (γ • τ) =
        denom g τ ^ (12 : ℤ) * ModularForm.discriminant τ := by
      simp only [ModularForm.slash_apply, hσ, hdet, Complex.ofReal_one, one_zpow, mul_one] at hΔ_s
      have h1' : ModularForm.discriminant (γ • τ) * denom g τ ^ (-(12 : ℤ)) =
          ModularForm.discriminant τ := hΔ_s
      rw [← h1', mul_left_comm, ← zpow_add₀ hden]; simp
    rw [hE4_eq, hΔ_eq]
    have hpow : (denom g τ ^ (4 : ℤ)) ^ 3 = denom g τ ^ (12 : ℤ) := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl,
        zpow_natCast, zpow_natCast, ← pow_mul]
    rw [mul_pow, hpow, mul_div_mul_left _ _ (zpow_ne_zero 12 hden)]
  have h4 : ∀ τ : ℂ, theta τ = jacobiTheta (2 * τ) := fun τ ↦ by
    unfold theta jacobiTheta
    refine tsum_congr fun n ↦ ?_
    congr 1; ring
  have h5 : ∀ τ : ℂ, theta (τ + 1) = theta τ := fun τ ↦ by
    rw [h4, h4, show 2 * (τ + 1) = 2 + 2 * τ by ring, jacobiTheta_two_add]
  have h6 : ∀ τ : ℂ, 0 < τ.im →
      theta τ = 1 + 2 * ∑' n : ℕ, Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℂ) + 1) ^ 2 * τ) := by
    intro τ hτ
    have h2τ : 0 < (2 * τ).im := by simp [Complex.mul_im]; linarith
    rw [h4, jacobiTheta_eq_tsum_nat h2τ]
    congr 2
    refine tsum_congr fun n ↦ ?_
    congr 1; ring
  have h7 : ∀ τ : ℍ,
      theta (-1 / (4 * (τ : ℂ))) = (-2 * Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta (τ : ℂ) := by
    intro τ
    have him : 0 < (τ : ℂ).im := τ.2
    let τ2 : ℍ := ⟨2 * (τ : ℂ), by simp [Complex.mul_im]; exact him⟩
    have hS := jacobiTheta_S_smul τ2
    have hSval : ((ModularGroup.S • τ2 : ℍ) : ℂ) = 2 * (-1 / (4 * (τ : ℂ))) := by
      rw [UpperHalfPlane.modular_S_smul]
      have hne : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by change (τ : ℂ).im ≠ 0; exact him.ne')
      have h2 : (τ2 : ℂ) = 2 * (τ : ℂ) := rfl
      change (-(τ2 : ℂ))⁻¹ = 2 * (-1 / (4 * (τ : ℂ)))
      rw [h2]
      field_simp [hne]; ring
    rw [h4, h4, ← hSval, hS]
    congr 2
    change -Complex.I * (2 * (τ : ℂ)) = -2 * Complex.I * (τ : ℂ)
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

import OMAStatements.S_mo_176195

open OMA.S_mo_176195

theorem OMA.solution : type_of% @OMA.S_mo_176195.main := by
  intro k G L _ _ _ _ Ad m p φ hOne hMul hLie hInj _ hFix hZero hRem hInv hφ g h
  apply hInj
  have hInverse (x : L) : Ad g (Ad g⁻¹ x) = x := by
    have he : Ad g ∘ₗ Ad g⁻¹ = LinearMap.id := by
      rw [← hMul, mul_inv_cancel, hOne]
    exact LinearMap.congr_fun he x
  have hAd : Ad (g * h * g⁻¹) = Ad g ∘ₗ Ad h ∘ₗ Ad g⁻¹ := by
    rw [hMul, hMul]
    rfl
  have hAdMap :
      Ad g ∘ₗ p (Ad h) ∘ₗ Ad g⁻¹ = adMap k L (Ad g (φ h)) := by
    rw [← hφ h]
    ext x
    change Ad g ⁅φ h, Ad g⁻¹ x⁆ = ⁅Ad g (φ h), x⁆
    rw [hLie, hInverse]
  have hDiff :
      Ad g ∘ₗ (Ad h - p (Ad h)) ∘ₗ Ad g⁻¹ =
        Ad (g * h * g⁻¹) - adMap k L (Ad g (φ h)) := by
    rw [← hAdMap, hAd]
    ext x
    change Ad g (Ad h (Ad g⁻¹ x) - p (Ad h) (Ad g⁻¹ x)) =
      Ad g (Ad h (Ad g⁻¹ x)) - Ad g (p (Ad h) (Ad g⁻¹ x))
    rw [map_sub]
  have hz := hZero _ (hInv g _ (hRem (Ad h)))
  rw [hDiff, map_sub, hFix, sub_eq_zero] at hz
  exact (hφ _).trans hz

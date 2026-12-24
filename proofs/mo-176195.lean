import OMAStatements.S_mo_176195

/-!
Proof of `OMA.S_mo_176195.main` (MathOverflow 176195).
Credit: @yhay81
-/

open OMA.S_mo_176195

theorem OMA.solution : type_of% @OMA.S_mo_176195.main := by
  intro k G L _ _ _ _ Ad m p φ hAd1 hAdMul hAdLie hInj hpRange hpId hpKer hpCompl hmInv hφ g h
  have hAdInv : ∀ a : G, ∀ y : L, Ad a (Ad a⁻¹ y) = y := fun a y => by
    have h1 : Ad a ∘ₗ Ad a⁻¹ = LinearMap.id := by
      rw [← hAdMul, mul_inv_cancel, hAd1]
    exact congrArg (fun f : L →ₗ[k] L => f y) h1
  have hConjAd : ∀ a : G, ∀ x : L,
      Ad a ∘ₗ adMap k L x ∘ₗ Ad a⁻¹ = adMap k L (Ad a x) := fun a x => by
    ext y
    simp only [LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hAdLie, hAdInv]
  have hConjComp : ∀ T : L →ₗ[k] L,
      p (Ad g ∘ₗ T ∘ₗ Ad g⁻¹) = Ad g ∘ₗ p T ∘ₗ Ad g⁻¹ := by
    intro T
    obtain ⟨x, hx⟩ := hpRange T
    have hT : T = p T + (T - p T) := (add_sub_cancel (p T) T).symm
    have hdecomp : Ad g ∘ₗ T ∘ₗ Ad g⁻¹ =
        Ad g ∘ₗ p T ∘ₗ Ad g⁻¹ + Ad g ∘ₗ (T - p T) ∘ₗ Ad g⁻¹ := by
      ext y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
      rw [← map_add, add_sub_cancel]
    rw [hdecomp, map_add, hpKer _ (hmInv g _ (hpCompl T)), add_zero, hx, hConjAd, hpId]
  apply hInj
  rw [hφ (g * h * g⁻¹), hAdMul, hAdMul, LinearMap.comp_assoc, hConjComp, ← hφ h, hConjAd]

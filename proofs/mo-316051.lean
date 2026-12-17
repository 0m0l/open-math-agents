import OMAStatements.S_mo_316051

open NumberField OMA.S_mo_316051

theorem act_mul_aux (K : Type) [Field K] [NumberField K] (σ τ : K ≃ₐ[ℚ] K) (x : (𝓞 K)ˣ) :
    act K σ (act K τ x) = act K (σ * τ) x := by
  ext
  simp [act, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_316051.main := by
  intro K _ _ _ _ _ p _ χ _ d _ k η hη σ n hn
  obtain ⟨ν, c, hc, u, rfl⟩ := hη
  have key : ∀ τ, ∃ e : ℤ, c (τ * σ) = c τ * n + e * ((p ^ k : ℕ) : ℤ) := by
    intro τ
    have h1 : ((c (τ * σ) : ℤ) : ZMod (p ^ k)) = ((c τ * n : ℤ) : ZMod (p ^ k)) := by
      rw [hc, map_mul χ, Units.val_mul, ← mul_assoc, map_mul, ← hc, ← hn]
      push_cast
      ring
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨e, he⟩ := h1
    exact ⟨-e, by rw [← sub_eq_zero]; rw [← sub_eq_zero] at he; linear_combination -he⟩
  choose e he using key
  set N : ℕ := p ^ k with hN
  set P := ∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c τ with hP
  set Q := ∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ e τ with hQ
  refine ⟨Q * act K σ u * u ^ (-n), ?_⟩
  have hprod : act K σ P = ∏ τ : K ≃ₐ[ℚ] K, act K τ⁻¹ ν ^ c (τ * σ) := by
    rw [hP, map_prod]
    simp_rw [map_zpow, act_mul_aux]
    exact Fintype.prod_equiv (Equiv.mulRight σ⁻¹) _ _ (fun τ => by simp [mul_inv_rev])
  have hPQ : act K σ P = P ^ n * Q ^ N := by
    rw [hprod, hP, hQ, ← Finset.prod_zpow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    rw [he, zpow_add, zpow_mul, zpow_mul, zpow_natCast]
  rw [map_mul, map_pow, hPQ, mul_zpow, mul_pow, mul_pow, ← zpow_natCast (u ^ (-n)), ← zpow_mul,
    ← zpow_natCast u, ← zpow_mul, show -n * (N : ℤ) = -((N : ℤ) * n) by ring, zpow_neg]
  generalize u ^ ((N : ℤ) * n) = W
  rw [mul_comm (Q ^ N * act K σ u ^ N) W⁻¹, ← mul_assoc, mul_assoc (P ^ n) W W⁻¹, mul_inv_cancel,
    mul_one, mul_assoc]

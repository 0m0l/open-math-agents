import OMAStatements.S_mo_316051

open OMA.S_mo_316051 NumberField

theorem OMA.solution : type_of% @OMA.S_mo_316051.main := by
  classical
  intro K _ _ _ _ hc p _ χ hχ d hd k η hη σ n hn
  obtain ⟨ν,c,hc',v,rfl⟩ := hη
  have ha (a b : K ≃ₐ[ℚ] K) (x : (𝓞 K)ˣ) :
      act K a (act K b x) = act K (a*b) x := by
    apply Units.ext
    change a • (b • (x : 𝓞 K)) = (a*b) • (x : 𝓞 K)
    exact (mul_smul a b _).symm
  have hdvd (t : K ≃ₐ[ℚ] K) : (↑(p^k) : ℤ) ∣ c (t*σ) - c t * n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp only [hc', hn, map_mul, Units.val_mul]
    ring
  choose z hz using hdvd
  have he (t : K ≃ₐ[ℚ] K) : c (t*σ) = c t * n + z t * (↑(p^k) : ℤ) := by
    linarith [hz t]
  have hp : act K σ (∏ t : K ≃ₐ[ℚ] K, act K t⁻¹ ν ^ c t) =
      ∏ t : K ≃ₐ[ℚ] K, act K t⁻¹ ν ^ c (t*σ) := by
    rw [map_prod]
    simp_rw [map_zpow, ha]
    rw [← Equiv.prod_comp (Equiv.mulRight σ) (fun t => act K (σ*t⁻¹) ν ^ c t)]
    simp
  rw [map_mul, map_pow, hp, mul_zpow]
  simp_rw [he, zpow_add, zpow_mul, zpow_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_zpow]
  rw [Finset.prod_pow]
  refine ⟨(∏ t : K ≃ₐ[ℚ] K, act K t⁻¹ ν ^ z t) * act K σ v * (v^n)⁻¹, ?_⟩
  simp only [mul_pow, inv_pow]
  have hv : (v ^ (p^k)) ^ n = (v ^ n) ^ (p^k) := by
    simp only [← zpow_natCast, ← zpow_mul]
    rw [mul_comm]
  rw [hv]
  generalize (∏ t : K ≃ₐ[ℚ] K, act K t⁻¹ ν ^ c t) ^ n = A
  generalize (v ^ n) ^ (p^k) = D
  calc
    _ = (A * (∏ t : K ≃ₐ[ℚ] K, act K t⁻¹ ν ^ z t) ^ (p^k) * act K σ v ^ (p^k)) * (D * D⁻¹) := by simp
    _ = _ := by ac_rfl

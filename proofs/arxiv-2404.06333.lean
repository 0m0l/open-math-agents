import OMAStatements.S_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have hD : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [mul_assoc, ← zpow_add₀ hΔ]
    norm_num
    exact mul_inv_cancel₀ hΔ
  have e : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ)
      = ι (PowerSeries.C ((1/2) * (k:ℚ) * 8) * (PowerSeries.C (1 / 12) + PowerSeries.X * a)) *
        (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by
    simp only [C, ι, RingHom.comp_apply, map_mul]
    ring
  rw [e, hD, mul_one]
  show (HahnSeries.ofPowerSeries ℤ ℚ _).coeff 0 = _
  rw [show (0:ℤ) = ((0:ℕ):ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
  simp
  ring

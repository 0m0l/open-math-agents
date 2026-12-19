import OMAStatements.S_mo_442909
import Mathlib
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_442909.main := by
  classical
  intro p hp Γ₀ _ v hv hopen
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have vu : ∀ u : ℤ_[p]ˣ, v (u : ℤ_[p]) = 1 := by
    intro u
    apply le_antisymm (hv _)
    have h1 : v (u : ℤ_[p]) * v ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc (1:Γ₀) = v u * v ↑u⁻¹ := h1.symm
      _ ≤ v u * 1 := by gcongr <;> exact hv _
      _ = v u := mul_one _
  have hdec : ∀ x : ℤ_[p], x ≠ 0 → v x = v (p : ℤ_[p]) ^ x.valuation := by
    intro x hx
    conv_lhs => rw [PadicInt.unitCoeff_spec hx]
    rw [map_mul, map_pow, vu, one_mul]
  have hnorm : ∀ x : ℤ_[p], x ≠ 0 → ‖x‖ = (p:ℝ) ^ (-(x.valuation : ℤ)) :=
    fun x hx => PadicInt.norm_eq_zpow_neg_valuation hx
  have hunit : ∀ x : ℤ_[p], x ≠ 0 → (IsUnit x ↔ x.valuation = 0) := by
    intro x hx
    rw [PadicInt.isUnit_iff, hnorm x hx, zpow_eq_one_iff_right₀ (by positivity) hp1.ne']
    omega
  have hγ : v (p : ℤ_[p]) < 1 := by
    have h0 : (0:ℤ_[p]) ∈ {x | v x < 1} := by simp
    have hn : Tendsto (fun k : ℕ => (p:ℤ_[p]) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨k, hk⟩ := (hn.eventually (hopen.mem_nhds h0)).exists
    simp only [Set.mem_setOf_eq, map_pow] at hk
    rcases lt_or_eq_of_le (hv (p : ℤ_[p])) with h | h
    · exact h
    · rw [h, one_pow] at hk
      exact absurd hk (lt_irrefl 1)
  by_cases hz : v (p : ℤ_[p]) = 0
  · right
    have hval : ∀ x : ℤ_[p], v x = if IsUnit x then 1 else 0 := by
      intro x
      split_ifs with hx
      · obtain ⟨u, rfl⟩ := hx
        exact vu u
      · by_cases h0 : x = 0
        · rw [h0, map_zero]
        · rw [hdec x h0, hz, zero_pow]
          intro hk
          exact hx ((hunit x h0).mpr hk)
    have h10 : ¬ (1:Γ₀) ≤ 0 := not_le.mpr zero_lt_one
    intro x y
    rw [hval x, hval y]
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;> simp [hx, hy, h10]
  · left
    have hpos : 0 < v (p : ℤ_[p]) := zero_lt_iff.mpr hz
    intro x y
    by_cases hx : x = 0
    · subst hx
      simp
    · by_cases hy : y = 0
      · subst hy
        simp only [map_zero, norm_zero]
        constructor
        · intro h
          rw [hdec x hx] at h
          exact absurd (le_antisymm h zero_le') (pow_ne_zero _ hz)
        · intro h
          exact absurd (norm_le_zero_iff.mp h) hx
      · rw [hdec x hx, hdec y hy, hnorm x hx, hnorm y hy,
          pow_le_pow_iff_right_of_lt_one₀ hpos hγ, zpow_le_zpow_iff_right₀ hp1]
        omega

import OMAStatements.S_mo_460951

open OMA.S_mo_460951

theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p hp
  constructor
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (padicIntSubgroup p) x
    by_cases hq : q = 0
    · exact ⟨0, by simp [hq]⟩
    have h : 0 < ‖q‖ := norm_pos_iff.mpr hq
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr h)
      (Padic.norm_p_lt_one (p := p))
    refine ⟨k, ?_⟩
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change ‖(p ^ k) • q‖ ≤ 1
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact ((lt_div_iff₀ h).mp hk).le
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (padicIntSubgroup p) x
    have h : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    refine ⟨QuotientAddGroup.mk' (padicIntSubgroup p) (q / p), ?_⟩
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ h]

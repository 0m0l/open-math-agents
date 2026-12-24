import OMAStatements.S_mo_460951

open OMA.S_mo_460951

theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp.out.one_lt.le
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · intro x
    refine QuotientAddGroup.induction_on x fun q => ?_
    by_cases hq0 : q = 0
    · refine ⟨0, ?_⟩
      subst hq0
      simp
    · let k : ℕ := (-q.valuation).toNat
      refine ⟨k, ?_⟩
      change (p ^ k) • (q : Prufer p) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      change ‖(p ^ k) • q‖ ≤ 1
      rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p,
        Padic.norm_eq_zpow_neg_valuation hq0]
      have hpow : ((p : ℝ)⁻¹) ^ k = (p : ℝ) ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hpow, ← zpow_add₀ hp_pos.ne']
      have hle : -(k : ℤ) + -q.valuation ≤ 0 := by
        have hk : -q.valuation ≤ (k : ℤ) := Int.self_le_toNat (-q.valuation)
        omega
      calc (p : ℝ) ^ (-(k : ℤ) + -q.valuation)
          ≤ (p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp_one hle
        _ = 1 := zpow_zero _
  · intro x
    refine QuotientAddGroup.induction_on x fun q => ?_
    refine ⟨(((p : ℚ_[p])⁻¹ * q : ℚ_[p]) : Prufer p), ?_⟩
    change p • (((p : ℚ_[p])⁻¹ * q : ℚ_[p]) : Prufer p) = (q : Prufer p)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]

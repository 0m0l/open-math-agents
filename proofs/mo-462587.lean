import OMAStatements.S_mo_462587

open OMA.S_mo_462587

theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  have variable_ne_zero (s : Bool) : (MvPowerSeries.X s : R) ≠ 0 := by
    intro h
    have hc := congrArg (MvPowerSeries.coeff (R := ℂ) (Finsupp.single s 1)) h
    simpa [MvPowerSeries.coeff_index_single_self_X] using hc
  have ht : t ≠ 0 := mul_ne_zero (variable_ne_zero false) (variable_ne_zero true)
  have cancel (f : R) : t ^ 2 ∣ t * f ↔ t ∣ f := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, mul_left_cancel₀ ht ?_⟩
      simpa only [pow_two, mul_assoc] using hk
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [pow_two, mul_assoc]⟩
  refine ⟨cancel, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    have ha' : a = x + t * c := by
      rw [← hc]
      ring
    have hb' : b = y + t * d := by
      rw [← hd]
      ring
    have factor : a * b = t * (1 + x * d + y * c + t * c * d) := by
      rw [ha', hb']
      unfold t
      ring
    rw [factor] at hab
    obtain ⟨k, hk⟩ := (cancel _).mp hab
    have h := congrArg (MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ)) hk
    simpa [t, x, y, MvPowerSeries.constantCoeff_X] using h
  · intro A inst e he n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, he, zero_mul]
  · intro A L inst r u hu label special hlabel n m hn hm
    rw [hlabel, hlabel, map_pow, map_pow, hu, zero_pow (Nat.ne_of_gt hn),
      zero_pow (Nat.ne_of_gt hm)]

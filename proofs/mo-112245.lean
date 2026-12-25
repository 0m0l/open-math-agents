import OMAStatements.S_mo_112245

open OMA.S_mo_112245

theorem OMA.solution : type_of% @OMA.S_mo_112245.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ N h
    rw [pow_two] at h
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun h x
    · calc
        (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
        _ = 1 := by rw [h, sub_zero]
    · intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, add_mul, one_mul,
          mul_add, mul_one, Algebra.smul_mul_assoc, h, smul_zero, add_zero]
        abel
  · intro K _ N h
    rw [pow_two] at h
    have hd : N.det = 0 := by
      have e := congrArg Matrix.det h
      rw [Matrix.det_mul, Matrix.det_zero] at e
      exact mul_eq_zero.mp e |>.elim id id
    refine ⟨?_, hd⟩
    have e₀ := congrFun (congrFun h 0) 0
    have e₁ := congrFun (congrFun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e₀ e₁
    rw [Matrix.det_fin_two] at hd
    have ha : N 0 0 * (N 0 0 + N 1 1) = 0 := by
      linear_combination e₀ + hd
    have hb : N 1 1 * (N 0 0 + N 1 1) = 0 := by
      linear_combination e₁ + hd
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    by_contra hn
    have hb₀ := (mul_eq_zero.mp hb).resolve_right hn
    rw [(mul_eq_zero.mp ha).resolve_right hn, hb₀,
      add_zero] at hn
    exact hn rfl
  · intro q hq hq₁
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq hq₁
    have he (n : ℤ) : Real.log ‖q ^ n‖ = (n : ℝ) * Real.log ‖q‖ := by
      rw [norm_zpow, Real.log_zpow]
    refine ⟨?_, ?_⟩
    · intro n m hn
      have e := congrArg (fun w : ℂ ↦ Real.log ‖w‖) hn
      change Real.log ‖q ^ n‖ = Real.log ‖q ^ m‖ at e
      rw [he, he] at e
      exact_mod_cast mul_right_cancel₀ hlog.ne e
    · intro z
      have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
      let t : ℝ := Real.log ‖(z : ℂ)‖ / (-Real.log ‖q‖)
      have ht (n : ℤ) : Real.log ‖(z : ℂ) * q ^ n‖ =
          (t - n) * (-Real.log ‖q‖) := by
        rw [norm_mul, Real.log_mul (ne_of_gt hz) (by rw [norm_zpow]; exact
          (zpow_pos hq n).ne'), he]
        dsimp [t]
        rw [sub_mul, div_mul_cancel₀ _ (neg_ne_zero.mpr hlog.ne)]
        ring
      have hc (n : ℤ) : (‖q‖ < ‖(z : ℂ) * q ^ n‖ ∧ ‖(z : ℂ) * q ^ n‖ ≤ 1) ↔
          (t ≤ (n : ℝ) ∧ (n : ℝ) < t + 1) := by
        have hp : 0 < ‖(z : ℂ) * q ^ n‖ := by
          rw [norm_mul, norm_zpow]
          exact mul_pos hz (zpow_pos hq n)
        rw [← Real.log_lt_log_iff hq hp, ← Real.log_le_log_iff hp zero_lt_one,
          Real.log_one, ht]
        have hl : 0 < -Real.log ‖q‖ := neg_pos.mpr hlog
        have e : Real.log ‖q‖ = -1 * (-Real.log ‖q‖) := by ring
        nth_rw 1 [e]
        have hnonpos : (t - (n : ℝ)) * (-Real.log ‖q‖) ≤ 0 ↔ t - (n : ℝ) ≤ 0 := by
          simpa only [zero_mul] using
            (mul_le_mul_iff_of_pos_right hl : (t - (n : ℝ)) * _ ≤ 0 * _ ↔ _)
        rw [mul_lt_mul_iff_of_pos_right hl, hnonpos]
        constructor <;> intro h <;> constructor <;> linarith
      refine ⟨⌈t⌉, (hc _).mpr ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩, ?_⟩
      intro n hn
      obtain ⟨h₁, h₂⟩ := (hc n).mp hn
      apply le_antisymm
      · have hs : (n : ℝ) < (⌈t⌉ : ℤ) + 1 := by linarith [Int.le_ceil t]
        exact Int.lt_add_one_iff.mp (by exact_mod_cast hs)
      · exact Int.ceil_le.mpr h₁
  · intro p l a b hp hl hpl G H _ _ _ _ hG hH f g
    have hcop : Nat.Coprime (p ^ a) (l ^ b) :=
      ((hp.coprime_iff_not_dvd.mpr (fun h ↦ hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp h))).pow_left a).pow_right b
    have h₁ : orderOf (f g) ∣ p ^ a := by
      rw [← hG]
      exact (orderOf_map_dvd f g).trans orderOf_dvd_card
    have h₂ : orderOf (f g) ∣ l ^ b := by rw [← hH]; exact orderOf_dvd_card
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂))

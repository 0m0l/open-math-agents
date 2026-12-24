import OMAReductions.R_mo_401719_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_401719 (L)

private theorem harmonic_step (k : ℕ) :
    (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
  rw [harmonic_succ]
  push_cast
  rfl

private theorem harmonic_increasing : StrictMono (fun k : ℕ => (harmonic k : ℝ)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change (harmonic k : ℝ) < (harmonic (k + 1) : ℝ)
  rw [harmonic_step]
  exact lt_add_of_pos_right _ (by positivity)

private theorem harmonic_le_index (k : ℕ) : (harmonic k : ℝ) ≤ (k : ℝ) := by
  induction k with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_step, Nat.cast_add, Nat.cast_one]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    exact add_le_add ih (inv_le_one_of_one_le₀ (by linarith))

private theorem index_le_sigma (k : ℕ) (hk : k ≠ 0) : k ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d)
    (Nat.mem_divisors.mpr ⟨dvd_refl k, hk⟩)

theorem OMA.solution : OMA.R_mo_401719_R2.H1 := by
  intro m n hm hmn hs
  have hH : (harmonic m : ℝ) < (harmonic n : ℝ) := harmonic_increasing hmn
  have hOne : (harmonic 1 : ℝ) = 1 := by
    norm_num [harmonic_step 0, harmonic_zero]
  have hmH : (1 : ℝ) < (harmonic m : ℝ) := by
    rw [← hOne]
    exact harmonic_increasing (by omega : 1 < m)
  have hmLog := Real.log_pos hmH
  have hnLog := Real.log_pos (hmH.trans hH)
  have hmDen := mul_pos (Real.exp_pos (harmonic m : ℝ)) hmLog
  have hnDen := mul_pos (Real.exp_pos (harmonic n : ℝ)) hnLog
  have hDen : Real.exp (harmonic m : ℝ) * Real.log (harmonic m : ℝ) ≤
      Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) :=
    mul_le_mul (Real.exp_le_exp.mpr hH.le)
      (Real.log_le_log (by linarith) hH.le) hmLog.le (Real.exp_pos _).le
  have hsReal : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤
      ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) := by exact_mod_cast hs
  have hmIndex : (m : ℝ) ≤ ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) := by
    exact_mod_cast index_le_sigma m (by omega)
  have hmNum : 0 ≤ ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) - (harmonic m : ℝ) :=
    sub_nonneg.mpr ((harmonic_le_index m).trans hmIndex)
  have hNum : ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) - (harmonic n : ℝ) <
      ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) - (harmonic m : ℝ) := by
    linarith only [hsReal, hH]
  unfold L
  exact (div_lt_div_of_pos_right hNum hnDen).trans_le
    (div_le_div_of_nonneg_left hmNum hmDen hDen)

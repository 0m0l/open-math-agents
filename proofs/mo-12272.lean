import OMAStatements.S_mo_12272

open OMA.S_mo_12272

theorem OMA.solution : type_of% @OMA.S_mo_12272.main := by
  intro d hd t
  let f : ℂ → ℂ := fun w => w ^ d + t
  have hstep_sub : ∀ w : ℂ, ‖w‖ ^ d - ‖t‖ ≤ ‖f w‖ := by
    intro w
    have htri : ‖w ^ d‖ ≤ ‖w ^ d + t‖ + ‖t‖ := by
      have h := norm_add_le (w ^ d + t) (-t)
      have heq : w ^ d + t + -t = w ^ d := add_neg_cancel_right (w ^ d) t
      rw [heq, norm_neg] at h
      exact h
    rw [norm_pow] at htri
    exact sub_le_iff_le_add.mpr htri
  have hpart1 : ∀ z : ℂ, max 2 ‖t‖ < ‖z‖ →
      Filter.Tendsto (fun n : ℕ => ‖f^[n] z‖) Filter.atTop Filter.atTop := by
    intro z hz
    have h2z : (2 : ℝ) < ‖z‖ := (le_max_left 2 ‖t‖).trans_lt hz
    have htz : ‖t‖ < ‖z‖ := (le_max_right 2 ‖t‖).trans_lt hz
    set ε : ℝ := ‖z‖ - 2 with hε_def
    have hε : 0 < ε := sub_pos.mpr h2z
    have hstep : ∀ w : ℂ, ‖z‖ ≤ ‖w‖ → ‖w‖ + ε ≤ ‖f w‖ := by
      intro w hw
      have h1w : (1 : ℝ) ≤ ‖w‖ := by linarith
      have htw : ‖t‖ ≤ ‖w‖ := htz.le.trans hw
      have hpow : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ h1w hd
      have hsub : ‖w‖ ^ d - ‖t‖ ≤ ‖f w‖ := hstep_sub w
      have hquad : ‖w‖ + ε ≤ ‖w‖ ^ 2 - ‖t‖ := by nlinarith
      exact hquad.trans ((sub_le_sub_right hpow ‖t‖).trans hsub)
    have hind : ∀ n : ℕ, ‖z‖ + (n : ℝ) * ε ≤ ‖f^[n] z‖ := by
      intro n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        have hnn : 0 ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε.le
        have hzw : ‖z‖ ≤ ‖f^[n] z‖ := by linarith
        have hs := hstep (f^[n] z) hzw
        rw [Function.iterate_succ_apply']
        have hcast : ((n + 1 : ℕ) : ℝ) * ε = (n : ℝ) * ε + ε := by
          push_cast
          ring
        linarith
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - ‖z‖) / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (b - ‖z‖) / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hmul : b - ‖z‖ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn'
    have hbn : b ≤ ‖z‖ + (n : ℝ) * ε := by linarith
    exact hbn.trans (hind n)
  refine ⟨hpart1, ?_⟩
  intro ht
  have hf2 : f^[2] 0 = t ^ d + t := by
    have hd0 : d ≠ 0 := by omega
    simp [f, Function.iterate_succ_apply', hd0]
  have hlt2 : max 2 ‖t‖ < ‖f^[2] 0‖ := by
    rw [hf2]
    have h1t : (1 : ℝ) ≤ ‖t‖ := by linarith
    have hpow : ‖t‖ ^ 2 ≤ ‖t‖ ^ d := pow_le_pow_right₀ h1t hd
    have hsub : ‖t‖ ^ d - ‖t‖ ≤ ‖t ^ d + t‖ := hstep_sub t
    have ht_lt : ‖t‖ < ‖t‖ ^ 2 - ‖t‖ := by nlinarith
    have ht_lt' : ‖t‖ < ‖t ^ d + t‖ := ht_lt.trans_le ((sub_le_sub_right hpow ‖t‖).trans hsub)
    exact max_lt (ht.trans ht_lt') ht_lt'
  have htail := hpart1 (f^[2] 0) hlt2
  rw [Filter.tendsto_atTop_atTop] at htail ⊢
  intro b
  obtain ⟨N, hN⟩ := htail b
  refine ⟨N + 2, fun n hn => ?_⟩
  have hk : N ≤ n - 2 := Nat.le_sub_of_add_le hn
  have hsplit : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
  have hb := hN (n - 2) hk
  rw [← Function.iterate_add_apply, hsplit] at hb
  exact hb

import FormalConjectures.OEIS.«206911»

/-! Bounds from the monotonicity of the two Euler–Mascheroni sequences. -/

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: Genbox. Prior shortening: joshuadc11.

open OeisA206911 Real

theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  by_cases h : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  let E (k : ℕ) := exp (harmonic k : ℝ)
  have down {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : E j / j ≤ E i / i := by
    have h := exp_le_exp.mpr (strictAnti_eulerMascheroniSeq'.antitone hij)
    simp only [eulerMascheroniSeq', if_neg hi.ne', if_neg (hi.trans_le hij).ne', exp_sub] at h
    unfold E
    rwa [exp_log (Nat.cast_pos.mpr (hi.trans_le hij)), exp_log (Nat.cast_pos.mpr hi)] at h
  have low := exp_le_exp.mpr (log_add_one_le_harmonic n)
  rw [exp_log (by positivity), Nat.cast_add_one] at low
  have base : E 5 / 5 ≤ 2 := by
    have ha := a_5
    change 5 + ⌊E 5 - 1⌋₊ = 13 at ha
    have := Nat.lt_floor_add_one (E 5 - 1)
    norm_num [show ⌊E 5 - 1⌋₊ = 8 by omega] at this
    linarith
  have lo : E n + 1 ≤ E (n + 1) := by
    have h := exp_le_exp.mpr (strictMono_eulerMascheroniSeq.monotone (Nat.le_succ n))
    simp only [eulerMascheroniSeq, exp_sub] at h
    rw [exp_log (by positivity), exp_log (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)] at h
    push_cast at h
    exact le_of_mul_le_mul_right (by nlinarith only [h, low]) (by positivity : 0 < (n : ℝ) + 1)
  have hi : E (n + 1) ≤ E n + 2 := by
    have hn' : 0 < (n : ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hn'
    have := (div_le_div_iff₀ (by positivity) hn').mp (down hn (Nat.le_succ n))
    have hb := (div_le_iff₀ hn').mp ((down (by decide : 0 < 5) (by omega)).trans base)
    push_cast at this
    nlinarith only [this, hb]
  have h0 : 0 ≤ E n - 1 := by linarith [low, Nat.cast_nonneg (α := ℝ) n]
  have fl := Nat.floor_le_floor (show E n - 1 + 1 ≤ E (n + 1) - 1 by linarith)
  have fu := Nat.floor_le_floor (show E (n + 1) - 1 ≤ E n - 1 + (2 : ℕ) by norm_num; linarith)
  rw [Nat.floor_add_one h0] at fl
  rw [Nat.floor_add_natCast h0] at fu
  simp only [diff, a, Int.floor_toNat]
  dsimp only [E] at fl fu
  omega

import OMAReductions.R_NormalNumber_pi_normal_base_ten_R1

-- Proof of NormalNumber.pi_normal_base_ten.R1.H1
-- Credit: @Oceanswave

/-!
Proves `NormalNumber.pi_normal_base_ten.R1.H1`: discharges the empty word `k = 0` unconditionally
and lifts the pure-integer discrepancy bound into `Filter.Tendsto` via `Metric.tendsto_atTop`.
-/

theorem OMA.solution : OMA.R_NormalNumber_pi_normal_base_ten_R1.H1 := by
  intro z11 k w hw
  rw [Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos k with rfl | z8
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    have z14 : (Finset.range n).filter
        (fun i => ∀ j : Fin 0, NormalNumber.digitSeq 10 Real.pi (i + j) = w j) =
        Finset.range n :=
      Finset.filter_true_of_mem fun _ _ j => Fin.elim0 j
    have z17 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [z14, Finset.card_range, div_self z17, pow_zero, div_one, dist_self]
    exact hε
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have z2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have z12 : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ z2]
      have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      nlinarith
    obtain ⟨N, hN⟩ := z11 k z8 w hw m
    refine ⟨max N 1, fun n hn => ?_⟩
    have z10 : N ≤ n := le_trans (le_max_left N 1) hn
    have z9 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have z1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast z9
    have z0 : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
    let c : ℕ := ((Finset.range n).filter
      (fun i => ∀ j : Fin k, NormalNumber.digitSeq 10 Real.pi (i + j) = w j)).card
    have z15 : (c : ℝ) / (n : ℝ) - 1 / (10 : ℝ) ^ k =
        ((10 : ℝ) ^ k * (c : ℝ) - (n : ℝ)) / ((10 : ℝ) ^ k * (n : ℝ)) := by
      have h1 : (10 : ℝ) ^ k * (c : ℝ) / ((10 : ℝ) ^ k * (n : ℝ)) = (c : ℝ) / (n : ℝ) :=
        mul_div_mul_left (c : ℝ) (n : ℝ) z0.ne'
      have h2 : (n : ℝ) / ((10 : ℝ) ^ k * (n : ℝ)) = 1 / (10 : ℝ) ^ k := by
        rw [mul_comm ((10 : ℝ) ^ k), div_mul_eq_div_div, div_self z1.ne']
      rw [sub_div, h1, h2]
    have z4 : ∀ z : ℤ, ((|z| : ℤ) : ℝ) = |(z : ℝ)| := fun z => by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, abs_of_nonneg (by exact_mod_cast hz)]
      · rw [abs_of_nonpos hz, abs_of_nonpos (by exact_mod_cast hz), Int.cast_neg]
    have z5 : ((m : ℤ) + 1) * |(10 ^ k : ℤ) * (c : ℤ) - (n : ℤ)| ≤
        (10 ^ k : ℤ) * (n : ℤ) := hN n z10
    have z16 : ((m : ℝ) + 1) * |(10 : ℝ) ^ k * (c : ℝ) - (n : ℝ)| ≤
        (10 : ℝ) ^ k * (n : ℝ) := by
      have z3 : (((m : ℤ) + 1 : ℤ) : ℝ) * ((|(10 ^ k : ℤ) * (c : ℤ) - (n : ℤ)| : ℤ) : ℝ) ≤
          (((10 ^ k : ℤ) * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast z5
      rw [z4] at z3
      push_cast at z3
      exact z3
    have z7 : |(10 : ℝ) ^ k * (c : ℝ) - (n : ℝ)| / ((10 : ℝ) ^ k * (n : ℝ)) ≤
        1 / ((m : ℝ) + 1) := by
      have z6 : 0 < (10 : ℝ) ^ k * (n : ℝ) := mul_pos z0 z1
      rw [div_le_iff₀ z6]
      have z13 : |(10 : ℝ) ^ k * (c : ℝ) - (n : ℝ)| ≤
          ((10 : ℝ) ^ k * (n : ℝ)) / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ z2]
        linarith
      calc |(10 : ℝ) ^ k * (c : ℝ) - (n : ℝ)|
          ≤ ((10 : ℝ) ^ k * (n : ℝ)) / ((m : ℝ) + 1) := z13
        _ = 1 / ((m : ℝ) + 1) * ((10 : ℝ) ^ k * (n : ℝ)) := by ring
    change dist ((c : ℝ) / (n : ℝ)) (1 / (10 : ℝ) ^ k) < ε
    rw [Real.dist_eq, z15, abs_div, abs_of_pos (mul_pos z0 z1)]
    exact lt_of_le_of_lt z7 z12

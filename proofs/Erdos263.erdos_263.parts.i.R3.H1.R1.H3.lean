import OMAReductions.R_Erdos263_erdos_263_parts_i_R3_H1_R1

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos263_erdos_263_parts_i_R3_H1_R1.H3 := by
  intro b hb ht hr
  let a : ℕ → ℕ := fun n => 2 ^ 2 ^ n
  have ha (n : ℕ) : 1 < a n := by
    exact one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by positivity : (2 : ℕ) ^ n ≠ 0)
  have sq (n : ℕ) : a (n+1) = a n * a n := by
    simp only [a, pow_succ 2 n, mul_two, pow_add]
  change Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 1) at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  have pos (n : ℕ) : (0 : ℝ) < b n := by exact_mod_cast hb n
  -- Below the target, b grows at most by squaring.
  by_cases h : b N ≤ a N
  · let m := N + 1
    have hm : b m < a m := by
      dsimp [m]
      rw [sq]
      have := hN N le_rfl
      have := ha N
      have := hb N
      rcases h.eq_or_lt with e | e
      · simp only [e] at *
        omega
      · nlinarith
    have bound (n : ℕ) (hn : m ≤ n) :
        b n ≤ a n ∧ a m * b n ≤ b m * a n := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨hm.le, (mul_comm _ _).le⟩
      | succ n hn ih =>
        rw [sq]
        have step : b (n+1) ≤ b n * a n := by
          have := hN n (by omega)
          have := hb n
          nlinarith [ih.1]
        refine ⟨step.trans (Nat.mul_le_mul_right _ ih.1), ?_⟩
        rw [← mul_assoc]
        exact (Nat.mul_le_mul_left _ step).trans (by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ ih.2)
    have lim : (a m : ℝ) / b m ≤ 1 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [div_le_div_iff₀ (pos m) (pos n), mul_comm (a n : ℝ)]
      exact_mod_cast (bound n hn).2
    rw [div_le_iff₀ (pos m), one_mul] at lim
    exact hm.not_ge (by exact_mod_cast lim)
  -- Above the target, b - 1 grows at least by squaring.
  let c : ℕ → ℕ := fun n => b n - 1
  have hc (n : ℕ) : b n = c n + 1 := by
    dsimp [c]
    have := hb n
    omega
  have step (n : ℕ) (hn : N ≤ n) : c (n+1) = c n * c n + c n := by
    have e := hN n hn
    rw [hc (n+1), hc n] at e
    nlinarith
  let m := N + 1
  have hm : a m < c m := by
    dsimp [m]
    rw [sq, step N le_rfl]
    have := hc N
    have := ha N
    nlinarith
  have bound (n : ℕ) (hn : m ≤ n) :
      a n ≤ c n ∧ c m * a n ≤ a m * c n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hm.le, (mul_comm _ _).le⟩
    | succ n hn ih =>
      rw [sq]
      have grow : c n * a n ≤ c (n+1) := by
        rw [step n (by omega)]
        exact (Nat.mul_le_mul_left _ ih.1).trans (Nat.le_add_right _ _)
      refine ⟨(Nat.mul_le_mul_right _ ih.1).trans grow, ?_⟩
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ ih.2).trans (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ grow)
  have pc : (0 : ℝ) < c m := by exact_mod_cast Nat.zero_lt_one.trans ((ha m).trans hm)
  have lim : 1 ≤ (a m : ℝ) / c m := by
    apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [div_le_div_iff₀ (pos n) pc, mul_comm (a n : ℝ)]
    exact_mod_cast (bound n hn).2.trans (Nat.mul_le_mul_left (a m) (Nat.sub_le (b n) 1))
  rw [le_div_iff₀ pc, one_mul] at lim
  exact hm.not_ge (by exact_mod_cast lim)

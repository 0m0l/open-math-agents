import OMAStatements.S_mo_365050

open Filter Finset OMA.S_mo_365050
open scoped BigOperators Topology

private theorem wp {n : ℕ} (w : Fin n → Bool) (k : ℕ) : 0 < wealth (1/4) 8 w k := by
  unfold wealth
  apply prod_pos
  intro i _
  split
  · split <;> norm_num
  · norm_num

private theorem step (n : ℕ) (w : Fin (n+1) → Bool) :
    wealth (1/4) 8 w (n+1) ≤ 8 * wealth (1/4) 8 w n := by
  unfold wealth
  rw [prod_range_succ, dif_pos (by omega)]
  have hw := (wp w n).le
  change wealth (1/4) 8 w n * (if w ⟨n, Nat.lt_succ_self n⟩ then 1/4 else 8) ≤ _
  rw [mul_comm (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hw
  split <;> norm_num

private theorem path (n : ℕ) (w : Fin (n+1) → Bool) :
    wealth (1/4) 8 w (n+1) / (∑ k ∈ range (n+1), wealth (1/4) 8 w k)^2 ≤ 8 := by
  let S := ∑ k ∈ range (n+1), wealth (1/4) 8 w k
  have hw k := (wp w k).le
  have hs : 1 ≤ S := by
    have H := single_le_sum (f := wealth (1/4) 8 w) (fun i (_ : i ∈ range (n+1)) => hw i)
      (mem_range.mpr (Nat.zero_lt_succ n))
    simpa [wealth, S] using H
  have hlast : wealth (1/4) 8 w n ≤ S :=
    single_le_sum (fun i _ => hw i) (mem_range.mpr (by omega))
  change wealth (1/4) 8 w (n+1) / S^2 ≤ 8
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < S))).2
  calc
    wealth (1/4) 8 w (n+1) ≤ 8 * wealth (1/4) 8 w n := step n w
    _ ≤ 8*S := by linarith
    _ ≤ 8*S^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ S) (by linarith : 0 ≤ S-1)]

private theorem qle (n : ℕ) : quotientExpectation (1/4) 8 n ≤ 8 := by
  cases n with
  | zero => norm_num [quotientExpectation, wealth]
  | succ n =>
    unfold quotientExpectation
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ∑ _w : Fin (n+1) → Bool, (8:ℝ) := sum_le_sum fun w _ => path n w
      _ = _ := by simp [Fintype.card_pi, mul_comm]

private theorem qnonneg (n : ℕ) : 0 ≤ quotientExpectation (1/4) 8 n := by
  unfold quotientExpectation
  exact div_nonneg
    (sum_nonneg fun w _ =>
      div_nonneg (wp w n).le (sq_nonneg _))
    (by positivity)

private theorem norm_ge (n : ℕ) :
    (2:ℝ)^n ≤ guessedNormalizer (1/4) 8 n := by
  let w : Fin n → Bool := fun _ => true
  have hh : wealth (1/4) 8 w n = (1/4:ℝ)^n := by
    unfold wealth
    calc
      _ = ∏ _i ∈ range n, (1/4:ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp only [dif_pos (mem_range.mp hi), w, if_true]
      _ = _ := by simp
  have hw : 1 / wealth (1/4) 8 w n ≤
      ∑ v : Fin n → Bool, 1 / wealth (1/4) 8 v n :=
    single_le_sum (fun v _ => one_div_nonneg.mpr (wp v n).le)
      (mem_univ w)
  unfold guessedNormalizer
  apply (le_div_iff₀ (by positivity)).2
  have he : (2:ℝ)^n * 2^n = 1 / (1/4:ℝ)^n := by
    rw [← mul_pow, ← one_div_pow]
    norm_num
  rwa [he, ← hh]

private theorem limit_zero :
    Tendsto (fun n => quotientExpectation (1/4) 8 n / guessedNormalizer (1/4) 8 n) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => 8 / (2:ℝ)^n) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (8:ℝ)
    simp only [mul_zero] at H
    convert H using 1
    ext n
    rw [one_div_pow, div_eq_mul_inv, one_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · intro n
    exact div_nonneg (qnonneg n) (le_trans (by positivity) (norm_ge n))
  · intro n
    exact div_le_div₀ (by norm_num) (qle n) (by positivity) (norm_ge n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) := by
  intro h
  obtain ⟨c, hc, hlim⟩ := h (1/4) 8 (by norm_num) (by norm_num) (by norm_num)
  exact hc.ne' (tendsto_nhds_unique hlim limit_zero)

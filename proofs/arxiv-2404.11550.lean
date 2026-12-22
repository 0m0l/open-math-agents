import OMAStatements.S_arxiv_2404_11550

open Filter Asymptotics
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α h ε hε
  let β := α + ε
  let w : ℕ → ℝ := fun m => ‖A m‖ / ((m : ℝ) + 1) ^ β
  have hw : Summable w := h β (lt_add_of_pos_right α hε)
  have hbase (n : ℕ) : 1 ≤ (n : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos (n : ℕ) (s : ℝ) : 0 < ((n : ℝ) + 1) ^ s :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (hbase n)) s
  have hwnonneg (n : ℕ) : 0 ≤ w n := div_nonneg (norm_nonneg _) (hpos n β).le
  constructor
  · exact isLittleO_of_tendsto (fun n hn => ((hpos n β).ne' hn).elim)
      hw.tendsto_atTop_zero
  · refine isBigO_of_le' (c := ∑' m, w m) atTop (fun N => ?_)
    let b := ((N : ℝ) + 1) ^ max 0 β
    have hb : 0 ≤ b := (hpos N (max 0 β)).le
    change ‖∑ m ∈ Finset.range N, ‖A m‖‖ ≤ (∑' m, w m) * ‖b‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg (A m)),
      Real.norm_of_nonneg hb]
    calc
      ∑ m ∈ Finset.range N, ‖A m‖ ≤ ∑ m ∈ Finset.range N, w m * b := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hmn : (m : ℝ) + 1 ≤ (N : ℝ) + 1 :=
          add_le_add (Nat.cast_le.mpr (Finset.mem_range.mp hm).le) le_rfl
        have hpow : ((m : ℝ) + 1) ^ β ≤ b :=
          (Real.rpow_le_rpow_of_exponent_le (hbase m) (le_max_right 0 β)).trans
            (Real.rpow_le_rpow ((zero_le_one : (0 : ℝ) ≤ 1).trans (hbase m))
              hmn (le_max_left 0 β))
        calc
          ‖A m‖ = w m * ((m : ℝ) + 1) ^ β :=
            (div_mul_cancel₀ _ (hpos m β).ne').symm
          _ ≤ w m * b := mul_le_mul_of_nonneg_left hpow (hwnonneg m)
      _ = (∑ m ∈ Finset.range N, w m) * b := (Finset.sum_mul ..).symm
      _ ≤ (∑' m, w m) * b :=
        mul_le_mul_of_nonneg_right (hw.sum_le_tsum _ (fun m _ => hwnonneg m)) hb

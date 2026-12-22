import OMAStatements.S_arxiv_2003_10940
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10940.main := by
  intro θ ε s hθ0 hθ1 hε hs
  set c : ℝ := (2 : ℝ) ^ (-s) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 / θ + (1 - θ) / ε + 1) / c)
  have hpos1 : 0 < 1 / θ + (1 - θ) / ε + 1 := by
    have : 0 < 1 / θ := by positivity
    have : 0 ≤ (1 - θ) / ε := div_nonneg (by linarith) hε.le
    linarith
  have hMc : 1 / θ + (1 - θ) / ε + 1 < (M : ℝ) * c := by
    rw [div_lt_iff₀ hc0] at hM; exact hM
  have hMpos : 0 < (M : ℝ) := by
    rcases le_or_gt (M : ℝ) 0 with h | h
    · nlinarith
    · exact h
  have hM0 : 0 < M := by exact_mod_cast hMpos
  set q : ℝ := (2 : ℝ) ^ (-s / (M : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hMpos.le)
  have hqM : q ^ M = c := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  set S : ℝ := ∑ j ∈ range M, q ^ j with hS
  have hSc : (M : ℝ) * c ≤ S := by
    have : ∑ j ∈ range M, c ≤ S := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← hqM]
      exact pow_le_pow_of_le_one hq0.le hq1 (le_of_lt (Finset.mem_range.mp hj))
    simpa using this
  have hS1 : 1 / θ + (1 - θ) / ε + 1 < S := lt_of_lt_of_le hMc hSc
  have hθS : 1 < θ * S := by
    have : 0 ≤ (1 - θ) / ε := div_nonneg (by linarith) hε.le
    have h2 : 1 / θ < S := by linarith
    rw [div_lt_iff₀ hθ0] at h2; linarith
  have hT : 0 < S - 1 := by nlinarith
  have hεS : 1 - θ < ε * (S - 1) := by
    have h2 : (1 - θ) / ε < S - 1 := by
      have : 0 < 1 / θ := by positivity
      linarith
    rw [div_lt_iff₀ hε] at h2; linarith
  refine ⟨M, (θ * S - 1) / (S - 1), s / (2 * M), hM0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hT
  · rw [div_lt_iff₀ hT]; nlinarith
  · have : θ - (θ * S - 1) / (S - 1) = (1 - θ) / (S - 1) := by
      field_simp; ring
    have h3 : (1 - θ) / (S - 1) < ε := by rw [div_lt_iff₀ hT]; linarith
    linarith
  · positivity
  · have : s / (2 * M) * (M : ℝ) = s / 2 := by field_simp
    rw [this]; linarith
  · show (θ * S - 1) / (S - 1) + (1 - (θ * S - 1) / (S - 1)) / S = θ
    have hS0 : S ≠ 0 := by intro h; rw [h] at hT; linarith
    have hT0 : S - 1 ≠ 0 := ne_of_gt hT
    field_simp
    ring
  · intro N E hN hE B
    have hαM : s / (2 * M) * (M : ℝ) = s / 2 := by field_simp
    rw [hαM] at hE
    set r : ℝ := (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(s / 2 + s)) with hr
    have hr1 : 1 < r := by
      rw [hr, ← Real.rpow_add (by norm_num)]
      apply Real.one_lt_rpow (by norm_num); linarith
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt B hr1
    refine ⟨l, lt_of_lt_of_le hl ?_⟩
    rw [hr, mul_pow, ← hE l]
    have hE0 : 0 ≤ E l := by rw [hE l]; positivity
    apply mul_le_mul_of_nonneg_right _ hE0
    have h1 : ((2 : ℝ) ^ (2 * s)) ^ l = ((2 : ℝ) ^ l) ^ (2 * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [h1]
    have h2 : ((2 : ℝ) ^ l) ^ (2 * s) ≤ ((M : ℝ) * 2 ^ l) ^ (2 * s) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) l]
    exact le_trans h2 (Real.rpow_le_rpow (by positivity) (hN l) (by linarith))

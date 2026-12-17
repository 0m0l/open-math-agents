import OMAStatements.S_arxiv_2103_14143
import Mathlib

open OMA.S_arxiv_2103_14143

private lemma lt_one {n : ℕ} (hn : 4 ≤ n) {g : ℝ} (hg : 0 < g) (h : f n g = 0) : g < 1 := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold f at h
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) - 2) * (g + 1) +
    ((n : ℝ) ^ 2 - 4 * n + 5))]

private lemma uniq {n : ℕ} (hn : 4 ≤ n) {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') (h : f n g = 0)
    (h' : f n g' = 0) : g = g' := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold f at h h'
  have hpos : 0 < ((n : ℝ) - 2) * (g + g') + ((n : ℝ) ^ 2 - 4 * n + 5) := by nlinarith
  have : (g - g') * (((n : ℝ) - 2) * (g + g') + ((n : ℝ) ^ 2 - 4 * n + 5)) = 0 := by
    linear_combination h - h'
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

private lemma exists_root {n : ℕ} (hn : 4 ≤ n) : ∃ g : ℝ, 0 < g ∧ f n g = 0 := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ContinuousOn (f n) (Set.Icc 0 1) := by
    unfold f; fun_prop
  have h0 : f n 0 < 0 := by unfold f; nlinarith
  have h1 : 0 < f n 1 := by unfold f; nlinarith
  obtain ⟨g, hg, hfg⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hc ⟨h0, h1⟩
  exact ⟨g, hg.1, hfg⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14143.main := by
  refine ⟨fun n hn => ⟨?_, fun g hg h => lt_one hn hg h⟩, ?_, ?_, ?_⟩
  · obtain ⟨g, hg, h⟩ := exists_root hn
    exact ⟨g, ⟨hg, h⟩, fun g' ⟨hg', h'⟩ => (uniq hn hg hg' h h').symm⟩
  · intro n hn g g' hg h hg' h'
    have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hg1 := lt_one hn hg h
    have hn1 : 4 ≤ n + 1 := by omega
    have hg1' := lt_one hn1 hg' h'
    unfold f at h h'
    push_cast at h'
    -- f_{n+1}(g) < 0
    have hneg : ((n : ℝ) + 1 - 2) * g ^ 2 + (((n : ℝ) + 1) ^ 2 - 4 * ((n : ℝ) + 1) + 5) * g -
        (((n : ℝ) + 1) ^ 2 - 5 * ((n : ℝ) + 1) + 5) < 0 := by
      have hid : ((n : ℝ) - 2) * (g ^ 2 + (2 * n - 3) * g - (2 * n - 4)) =
          ((n : ℝ) ^ 2 - 3 * n + 1) * g - ((n : ℝ) ^ 2 - 3 * n + 3) := by
        linear_combination h
      have hh : g ^ 2 + (2 * (n : ℝ) - 3) * g - (2 * n - 4) < 0 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2) hc]
      nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) + 1 - 2) * (g + g') +
      (((n : ℝ) + 1) ^ 2 - 4 * ((n : ℝ) + 1) + 5))]
  · intro s hs
    have hb : ∀ n : ℕ, 4 ≤ n → 1 - 6 / (n : ℝ) ≤ s n ∧ s n ≤ 1 := by
      intro n hn
      have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨hp, h⟩ := hs n hn
      have h1 := lt_one hn hp h
      unfold f at h
      refine ⟨?_, h1.le⟩
      have hD : 0 < (n : ℝ) ^ 2 - 4 * n + 5 := by nlinarith
      have hA : ((n : ℝ) ^ 2 - 4 * n + 5) * (1 - s n) ≤ 2 * n - 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : s n ^ 2 ≤ 1)
          (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)]
      have hB : (n : ℝ) * (1 - s n) ≤ 6 := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_lt_mul_of_pos_left hc hD, mul_le_mul_of_nonneg_left hA
          (by linarith : (0 : ℝ) ≤ n)]
      rw [sub_le_comm, le_div_iff₀ (by linarith)]
      linarith
    have hlow : Filter.Tendsto (fun n : ℕ => 1 - 6 / (n : ℝ)) Filter.atTop (nhds 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 6)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn using (hb n hn).1
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn using (hb n hn).2
  · intro g hg
    unfold f
    constructor <;> norm_num <;> nlinarith

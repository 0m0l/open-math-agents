import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1
open Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1.H2 := by
  intro η hη
  set K : ℕ := ⌈1 / η⌉₊ + 1 with hK
  have hKr : (K : ℝ) = (⌈1 / η⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hKpos : (0 : ℝ) < K := by rw [hKr]; positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_pos _
  have hKη : 1 ≤ η * K := by
    rw [hKr]; nlinarith [(div_le_iff₀ hη).mp (Nat.le_ceil (1 / η : ℝ))]
  refine ⟨η / K, div_pos hη hKpos, 1, fun U C hn hcap hlow => ?_⟩
  let d (u : Fin 3 → ℝ) := (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card
  set n := U.card
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set m := ⌈η * (n : ℝ)⌉₊
  have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmr : η * n ≤ m := Nat.le_ceil _
  have hdn : ∀ u ∈ U, d u < n := fun u hu => by have := hcap u hu; dsimp only [d]; omega
  have hnm : n ≤ K * m := by
    exact_mod_cast (calc (n : ℝ) ≤ K * (η * n) := by nlinarith
      _ ≤ K * m := mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg K))
  have hq : ∀ u ∈ U, 1 ≤ d u / m := fun u hu => Nat.div_pos (Nat.ceil_le.mpr (hlow u hu)) hmpos
  have hj : ∀ u ∈ U, m * (d u / m) ≤ d u ∧ d u < 2 * (m * (d u / m)) := fun u hu =>
    ⟨Nat.mul_div_le _ _, by
      nlinarith [Nat.div_add_mod (d u) m, Nat.mod_lt (d u) hmpos, Nat.mul_le_mul_left m (hq u hu)]⟩
  have hjK : ∀ u ∈ U, d u / m < K := fun u hu =>
    (Nat.div_lt_iff_lt_mul hmpos).mpr ((hdn u hu).trans_le hnm)
  obtain ⟨k, -, hW⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (show ∑ _k ∈ range K, ((n : ℝ) / K) ≤ ∑ k ∈ range K, ((U.filter (fun u => d u / m = k)).card : ℝ) by
      rw [sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum,
        ← card_eq_sum_card_fiberwise fun u hu => mem_range.mpr (hjK u hu),
        mul_div_cancel₀ _ hKpos.ne'] <;> exact le_rfl)
  set W := U.filter (fun u => d u / m = k)
  have hWpos : (0 : ℝ) < W.card := (div_pos hnr hKpos).trans_le hW
  obtain ⟨w, hw⟩ := card_pos.mp (by exact_mod_cast hWpos)
  obtain ⟨hwU, hwk⟩ := mem_filter.mp hw
  have hk : 1 ≤ k := hwk ▸ hq w hwU
  have hη1 : η ≤ 1 := by
    have := hlow w hwU; have : (d w : ℝ) < n := by exact_mod_cast hdn w hwU
    dsimp only [d] at *; by_contra! h; nlinarith
  have hDm : η * n ≤ ((m * k : ℕ) : ℝ) := hmr.trans (by exact_mod_cast Nat.le_mul_of_pos_right m hk)
  have hc_le : η / K ≤ η := div_le_self hη.le hK1
  have hcn : η / K * n ≤ n / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hKpos]; nlinarith
  refine ⟨W, m * k, filter_subset _ _, by linarith,
    (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)).trans hDm, ?_, ?_, fun u hu => ?_⟩
  · have a1 := hwk ▸ (hj w hwU).1; have a2 := hcap w hwU; dsimp only [d] at a1; omega
  · rw [show η / K * (n : ℝ) ^ 2 = n / K * (η * n) by ring]
    exact mul_le_mul hW hDm (mul_nonneg hη.le (Nat.cast_nonneg _)) hWpos.le
  · obtain ⟨huU, rfl⟩ := mem_filter.mp hu; exact hj u huU

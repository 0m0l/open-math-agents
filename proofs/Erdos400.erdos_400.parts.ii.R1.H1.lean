import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1

-- Step Erdos400.erdos_400.parts.ii.R1.H1: hypothesis H1 of reduction Erdos400.erdos_400.parts.ii.R1
-- Credit: @xor2k

open Filter Finset
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R1.H1 := by
  intro h k hk
  obtain ⟨c, hc⟩ := h k hk
  refine ⟨c, fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le_δ2 : η ≤ δ / 2 := min_le_left _ _
  have hη_lt_one : η < 1 := lt_of_le_of_lt hη_le_half (by norm_num)
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt_one
  have h1 := Metric.tendsto_atTop.mp (hc (ε / 2) (half_pos hε)) (δ / 2) (half_pos hδ)
  obtain ⟨X1, hX1⟩ := h1
  have hlog_tend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp
    (hlog_tend.eventually_ge_atTop ((|c| * (-Real.log η)) / (ε / 2)))
  refine ⟨max (max X1 X2) 2, fun x hx => ?_⟩
  have hx1 : X1 ≤ x := ((le_max_left X1 X2).trans (le_max_left _ 2)).trans hx
  have hx2 : X2 ≤ x := ((le_max_right X1 X2).trans (le_max_left _ 2)).trans hx
  have hx_ge2 : 2 ≤ x := (le_max_right _ 2).trans hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  set GoodN := (Icc 1 x).filter (fun n =>
    |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ (ε / 2) * Real.log (n : ℝ))
  set GoodX := (Icc 1 x).filter (fun n =>
    |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤ ε * Real.log (x : ℝ))
  set Cut := Icc 1 ⌊η * (x : ℝ)⌋₊
  have hsub : GoodN \ Cut ⊆ GoodX := by
    intro n hn
    obtain ⟨hnN, hnCut⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hnIcc, hng⟩ := Finset.mem_filter.mp hnN
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hnIcc
    have hn_gt_fl : ⌊η * (x : ℝ)⌋₊ < n := by
      by_contra hle
      exact hnCut (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
    have hηx_lt_n : η * (x : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one (η * (x : ℝ))) (by exact_mod_cast hn_gt_fl)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast hnx)
    have hlog_diff : Real.log (x : ℝ) - Real.log (n : ℝ) ≤ -Real.log η := by
      have h1' : Real.log (η * (x : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (mul_pos hη_pos hx_pos) (le_of_lt hηx_lt_n)
      rw [Real.log_mul hη_pos.ne' hx_pos.ne'] at h1'
      linarith
    have hlog_diff_nonneg : 0 ≤ Real.log (x : ℝ) - Real.log (n : ℝ) := sub_nonneg.mpr hlog_le
    have hX2x : (|c| * (-Real.log η)) / (ε / 2) ≤ Real.log (x : ℝ) := hX2 x hx2
    have hc_bound : |c| * (-Real.log η) ≤ (ε / 2) * Real.log (x : ℝ) := by
      have := (div_le_iff₀ (half_pos hε)).mp hX2x
      linarith
    have hεlog : (ε / 2) * Real.log (n : ℝ) ≤ (ε / 2) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have htri : |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤
        |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| +
        |c * Real.log (n : ℝ) - c * Real.log (x : ℝ)| := by
      have := abs_add_le ((Erdos400.g k n : ℝ) - c * Real.log (n : ℝ))
        (c * Real.log (n : ℝ) - c * Real.log (x : ℝ))
      simpa only [sub_add_sub_cancel] using this
    have hc_term : |c * Real.log (n : ℝ) - c * Real.log (x : ℝ)| ≤ |c| * (-Real.log η) := by
      have hfac : c * Real.log (n : ℝ) - c * Real.log (x : ℝ) =
          -(c * (Real.log (x : ℝ) - Real.log (n : ℝ))) := by ring
      rw [hfac, abs_neg, abs_mul, abs_of_nonneg hlog_diff_nonneg]
      exact mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg c)
    refine Finset.mem_filter.mpr ⟨hnIcc, ?_⟩
    linarith
  have hcard_ge : GoodN.card - Cut.card ≤ GoodX.card :=
    (Finset.le_card_sdiff Cut GoodN).trans (Finset.card_le_card hsub)
  have hCut_card : Cut.card = ⌊η * (x : ℝ)⌋₊ := by
    simp [Cut]
  have hCut_le : (Cut.card : ℝ) ≤ η * (x : ℝ) := by
    rw [hCut_card]
    exact Nat.floor_le (by positivity)
  have hGoodX_ge : (GoodN.card : ℝ) / (x : ℝ) - η ≤ (GoodX.card : ℝ) / (x : ℝ) := by
    have h1' : (GoodN.card : ℝ) - (Cut.card : ℝ) ≤ (GoodX.card : ℝ) := by
      by_cases hle : Cut.card ≤ GoodN.card
      · have hcast : ((GoodN.card - Cut.card : ℕ) : ℝ) = (GoodN.card : ℝ) - (Cut.card : ℝ) :=
          Nat.cast_sub hle
        rw [← hcast]
        exact_mod_cast hcard_ge
      · have : (GoodN.card : ℝ) - (Cut.card : ℝ) ≤ 0 := by
          have : (GoodN.card : ℝ) ≤ (Cut.card : ℝ) := by exact_mod_cast (le_of_not_ge hle)
          linarith
        exact this.trans (Nat.cast_nonneg _)
    have h2' : (GoodN.card : ℝ) - η * (x : ℝ) ≤ (GoodX.card : ℝ) := by linarith
    have h3' : ((GoodN.card : ℝ) - η * (x : ℝ)) / (x : ℝ) ≤ (GoodX.card : ℝ) / (x : ℝ) :=
      div_le_div_of_nonneg_right h2' (le_of_lt hx_pos)
    rw [sub_div, mul_div_cancel_right₀ η hx_pos.ne'] at h3'
    exact h3'
  have hGoodX_le : (GoodX.card : ℝ) / (x : ℝ) ≤ 1 := by
    have hle : GoodX.card ≤ x := by
      calc GoodX.card ≤ (Icc 1 x).card := Finset.card_filter_le _ _
        _ = x := by simp
    exact (div_le_one hx_pos).mpr (by exact_mod_cast hle)
  have hGoodN_near := hX1 x hx1
  rw [Real.dist_eq] at hGoodN_near ⊢
  have hGoodN_gt : 1 - δ / 2 < (GoodN.card : ℝ) / (x : ℝ) := by
    have := (abs_lt.mp hGoodN_near).1
    linarith
  rw [abs_lt]
  constructor <;> linarith

import OMAStatements.S_mo_469748
import Mathlib
-- Credit: @pankajarm


namespace OMA.W469748
open MeasureTheory Set OMA.S_mo_469748
open scoped ENNReal

theorem bw_pos (t : ℝ) : 0 < bandWeight t := by
  unfold bandWeight; positivity

theorem bw_lt_one (t : ℝ) : bandWeight t < 1 := by
  unfold bandWeight
  rw [inv_lt_one₀ (by positivity)]
  linarith [Real.exp_pos t]

theorem one_sub_bw (t : ℝ) : 1 - bandWeight t = bandWeight t * Real.exp t := by
  unfold bandWeight
  have : (1 + Real.exp t) ≠ 0 := by positivity
  field_simp
  ring

theorem part1 (t x : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    bandWeight t * (density 0 x ^ (1 - t) * density 1 x ^ t) =
      (bandWeight 0 ^ (1 - t) * bandWeight 1 ^ t) * density t x := by
  unfold density
  split_ifs with hL hR
  · ring
  · rw [one_sub_bw, one_sub_bw, one_sub_bw, Real.mul_rpow (bw_pos 0).le (Real.exp_pos 0).le,
      Real.mul_rpow (bw_pos 1).le (Real.exp_pos 1).le, Real.exp_zero, Real.one_rpow,
      Real.exp_one_rpow]
    ring
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring

theorem interp_L (t : ℝ) : interpolant t leftBand = ENNReal.ofReal (bandWeight t) := by
  have hLR : leftBand ∩ rightBand = ∅ := by
    ext x; simp only [leftBand, rightBand, mem_inter_iff, mem_Icc, mem_empty_iff_false,
      iff_false]; intro h; linarith [h.1.2, h.2.1]
  simp [interpolant, Measure.restrict_apply measurableSet_Icc, leftBand, rightBand]
  rw [show Icc (0:ℝ) 1 ∩ Icc 2 3 = ∅ from hLR]
  simp

theorem interp_out (t : ℝ) : interpolant t (leftBand ∪ rightBand)ᶜ = 0 := by
  have hm : MeasurableSet (leftBand ∪ rightBand)ᶜ :=
    (measurableSet_Icc.union measurableSet_Icc).compl
  simp only [interpolant, Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply hm, smul_eq_mul]
  have a : (leftBand ∪ rightBand)ᶜ ∩ leftBand = ∅ := by
    ext x; simp; tauto
  have b : (leftBand ∪ rightBand)ᶜ ∩ rightBand = ∅ := by
    ext x; simp
  rw [a, b]; simp

theorem part2 (t : ℝ) : IsProbabilityMeasure (interpolant t) ∧ interpolant t (Icc 0 3)ᶜ = 0 := by
  constructor
  · constructor
    simp [interpolant, leftBand, rightBand]
    norm_num
    rw [← ENNReal.ofReal_add (bw_pos t).le (by linarith [bw_lt_one t])]
    simp
  · apply measure_mono_null _ (interp_out t)
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    simp only [leftBand, rightBand, mem_compl_iff, mem_union, mem_Icc, not_or, not_and_or,
      not_le]
    rcases hx with hx | hx
    · exact ⟨Or.inl hx, Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), Or.inr hx⟩

theorem part3 (s t : ℝ) : ENNReal.ofReal (bandWeight s - bandWeight t) ≤
    transportSq (interpolant s) (interpolant t) := by
  unfold transportSq
  apply le_sInf
  rintro c ⟨π, h1, h2, rfl⟩
  have mL : MeasurableSet leftBand := measurableSet_Icc
  have mR : MeasurableSet rightBand := measurableSet_Icc
  have mO : MeasurableSet (leftBand ∪ rightBand)ᶜ := (mL.union mR).compl
  have hLs : π (Prod.fst ⁻¹' leftBand) = ENNReal.ofReal (bandWeight s) := by
    rw [← Measure.map_apply measurable_fst mL, h1, interp_L]
  have hLt : π (Prod.snd ⁻¹' leftBand) = ENNReal.ofReal (bandWeight t) := by
    rw [← Measure.map_apply measurable_snd mL, h2, interp_L]
  have hOt : π (Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd mO, h2, interp_out]
  have cover : Prod.fst ⁻¹' leftBand ⊆
      (leftBand ×ˢ rightBand ∪ Prod.snd ⁻¹' leftBand) ∪ Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ := by
    intro z hz
    simp only [mem_preimage, mem_union, mem_prod, mem_compl_iff] at hz ⊢
    tauto
  have key : ENNReal.ofReal (bandWeight s) ≤
      π (leftBand ×ˢ rightBand) + ENNReal.ofReal (bandWeight t) := by
    calc ENNReal.ofReal (bandWeight s) = π (Prod.fst ⁻¹' leftBand) := hLs.symm
      _ ≤ π ((leftBand ×ˢ rightBand ∪ Prod.snd ⁻¹' leftBand) ∪
            Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) := measure_mono cover
      _ ≤ π (leftBand ×ˢ rightBand ∪ Prod.snd ⁻¹' leftBand) +
            π (Prod.snd ⁻¹' (leftBand ∪ rightBand)ᶜ) := measure_union_le _ _
      _ ≤ π (leftBand ×ˢ rightBand) + π (Prod.snd ⁻¹' leftBand) + 0 := by
            rw [hOt]; gcongr; exact measure_union_le _ _
      _ = π (leftBand ×ˢ rightBand) + ENNReal.ofReal (bandWeight t) := by rw [hLt, add_zero]
  have cost : π (leftBand ×ˢ rightBand) ≤ ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
    rw [← lintegral_indicator_one (mL.prod mR)]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ leftBand ×ˢ rightBand
    · rw [indicator_of_mem hz]
      simp only [leftBand, rightBand, mem_prod, mem_Icc] at hz
      simp only [Pi.one_apply]
      rw [ENNReal.one_le_ofReal]
      nlinarith [hz.1.2, hz.2.1]
    · rw [indicator_of_notMem hz]
      exact bot_le
  rw [ENNReal.ofReal_sub _ (bw_pos t).le]
  exact (tsub_le_iff_right.2 key).trans cost

theorem bw_gap (s t : ℝ) (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    (t - s) / 16 ≤ bandWeight s - bandWeight t := by
  have key : bandWeight s - bandWeight t =
      (Real.exp t - Real.exp s) / ((1 + Real.exp s) * (1 + Real.exp t)) := by
    unfold bandWeight
    have h1 : (1 + Real.exp s) ≠ 0 := by positivity
    have h2 : (1 + Real.exp t) ≠ 0 := by positivity
    field_simp
    ring
  rw [key, le_div_iff₀ (by positivity)]
  have e1 : Real.exp s * (t - s + 1) ≤ Real.exp t := by
    have := Real.add_one_le_exp (t - s)
    have h3 : Real.exp t = Real.exp s * Real.exp (t - s) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos s).le
  have e2 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
  have e3 : Real.exp t < 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp t < Real.exp 1 := Real.exp_lt_exp.2 ht
    linarith
  have e4 : Real.exp s < Real.exp t := Real.exp_lt_exp.2 hst
  nlinarith

theorem part4 : ¬ ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 1 ∧
    ∀ s t, 0 < s → s < t → t < 1 →
      0 ≤ (∫ u in s..t, m u) ∧
      transportSq (interpolant s) (interpolant t) ≤
        ENNReal.ofReal ((∫ u in s..t, m u) ^ 2) := by
  rintro ⟨m, hm, H⟩
  have lb : ∀ s t, 0 < s → s < t → t < 1 →
      Real.sqrt ((t - s) / 16) ≤ ∫ u in s..t, m u := by
    intro s t hs hst ht
    obtain ⟨h0, h1⟩ := H s t hs hst ht
    have h2 := (part3 s t).trans h1
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
    calc Real.sqrt ((t - s) / 16) ≤ Real.sqrt ((∫ u in s..t, m u) ^ 2) :=
          Real.sqrt_le_sqrt ((bw_gap s t hs hst ht).trans h2)
      _ = ∫ u in s..t, m u := Real.sqrt_sq h0
  set I := ∫ u in (1/4 : ℝ)..(3/4), m u
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * I ^ 2 + 1)
  have hN1 : (1 : ℝ) ≤ N := by nlinarith [sq_nonneg I]
  have hNpos : (0 : ℝ) < N := by linarith
  set h : ℝ := 1 / (2 * N) with hh
  have hpos : 0 < h := by positivity
  let p : ℕ → ℝ := fun i => 1 / 4 + i * h
  have hp : ∀ i, i ≤ N → 1 / 4 ≤ p i ∧ p i ≤ 3 / 4 := by
    intro i hi
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    have : (i : ℝ) * h ≤ 1 / 2 := by
      rw [hh]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    constructor
    · simp only [p]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    · simp only [p]; linarith
  have hsum : ∑ i ∈ Finset.range N, (∫ u in p i..p (i + 1), m u) = ∫ u in p 0..p N, m u := by
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k hk
    apply hm.mono_set
    have a := hp k (by omega)
    have b := hp (k + 1) (by omega)
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    intro x hx
    rcases Set.mem_uIcc.1 hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
  have hp0 : p 0 = 1 / 4 := by simp [p]
  have hpN : p N = 3 / 4 := by
    simp only [p, hh]; field_simp; ring
  rw [hp0, hpN] at hsum
  have each : ∀ i ∈ Finset.range N, Real.sqrt (h / 16) ≤ ∫ u in p i..p (i + 1), m u := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have a := hp i (by omega)
    have b := hp (i + 1) (by omega)
    have e : p (i + 1) - p i = h := by simp only [p]; push_cast; ring
    have := lb (p i) (p (i + 1)) (by linarith [a.1]) (by linarith) (by linarith [b.2])
    rwa [e] at this
  have hge := Finset.card_nsmul_le_sum _ _ _ each
  rw [Finset.card_range, hsum, nsmul_eq_mul] at hge
  have r0 : 0 ≤ Real.sqrt (h / 16) := Real.sqrt_nonneg _
  have hsq : (N * Real.sqrt (h / 16)) ^ 2 ≤ I ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) hge
  rw [mul_pow, Real.sq_sqrt (by positivity), hh] at hsq
  have : (N : ℝ) ^ 2 * (1 / (2 * N) / 16) = N / 32 := by field_simp; ring
  rw [this] at hsq
  nlinarith

end OMA.W469748


open OMA.W469748 in
theorem OMA.solution : type_of% @OMA.S_mo_469748.main :=
  ⟨part1, part2, fun s t _ => part3 s t, part4⟩

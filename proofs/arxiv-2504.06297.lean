import OMAStatements.S_arxiv_2504_06297

open OMA.S_arxiv_2504_06297
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_06297.main := by
  intro ι l _ ε α N d m c hd hm hc hε hN hRatio
  let φ := fun i => (N i : ℝ) * ε i ^ d
  let a := fun i => α i / ε i ^ (-m)
  let meanFreePath := fun i => (α i)⁻¹
  have hε₀ : Tendsto ε l (𝓝 0) := (tendsto_nhdsWithin_iff.mp hε).1
  have hεpos : ∀ᶠ i in l, 0 < ε i := (tendsto_nhdsWithin_iff.mp hε).2
  have hVolume : ∀ᶠ i in l, φ i = α i * ε i := by
    have hd' : d = (d - 1) + 1 := by omega
    filter_upwards [hN] with i hi
    calc
      φ i = (N i : ℝ) * (ε i ^ (d - 1) * ε i) := by
        change (N i : ℝ) * ε i ^ d = _
        rw [← pow_succ, ← hd']
      _ = α i * ε i := by rw [← mul_assoc, hi]
  have hFactor : (fun i => a i * ε i ^ (1 - m)) =ᶠ[l] φ := by
    filter_upwards [hVolume, hεpos] with i hv hpos
    dsimp [a]
    rw [Real.rpow_neg hpos.le, div_eq_mul_inv, inv_inv, mul_assoc,
      ← Real.rpow_add hpos, show m + (1 - m) = 1 by ring, Real.rpow_one, hv]
  have hScaled : Tendsto (fun i => φ i / ε i ^ (1 - m)) l (𝓝 c) := by
    refine hRatio.congr' ?_
    filter_upwards [hFactor, hεpos] with i hf hpos
    change a i = φ i / ε i ^ (1 - m)
    rw [← hf, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos _).ne']
  have hMean : Tendsto (fun i => meanFreePath i / ε i ^ m) l (𝓝 c⁻¹) := by
    refine (hRatio.inv₀ hc.ne').congr' ?_
    filter_upwards [hεpos] with i hpos
    change (α i / ε i ^ (-m))⁻¹ = (α i)⁻¹ / ε i ^ m
    rw [inv_div, Real.rpow_neg hpos.le]
    simp only [div_eq_mul_inv, mul_comm]
  have hMeanZero : Tendsto meanFreePath l (𝓝 0) := by
    have hProduct := hMean.mul (hε₀.rpow_const_nhds_zero hm)
    rw [mul_zero] at hProduct
    refine hProduct.congr' ?_
    filter_upwards [hεpos] with i hpos
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne'
  refine ⟨hVolume, hScaled, hMean, hMeanZero, ?_, ?_, ?_, ?_⟩
  · intro h
    have hProduct := hRatio.mul (hε₀.rpow_const_nhds_zero (sub_pos.mpr h))
    rw [mul_zero] at hProduct
    exact hProduct.congr' hFactor
  · intro h
    exact (Filter.Tendsto.pos_mul_atTop hc hRatio
      ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h)).comp hε)).congr' hFactor
  · intro h
    simpa only [h, sub_self, Real.rpow_zero, div_one] using hScaled
  · intro h
    filter_upwards [hVolume, hεpos, h] with i hv hpos hi
    change φ i = c
    rw [hv, hi, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

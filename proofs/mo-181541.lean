import OMAStatements.S_mo_181541

open Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups
open OMA.S_mo_181541

private lemma abs_le_of_sub_mul {a b x K C R : ℝ}
    (h : |a - b * x| ≤ K) (hb : |b| ≤ C) (hx : |x| ≤ R) :
    |a| ≤ K + C * R := by
  calc
    |a| = |(a - b * x) + b * x| := by rw [sub_add_cancel]
    _ ≤ |a - b * x| + |b * x| := abs_add_le _ _
    _ ≤ K + C * R := by
      rw [abs_mul]
      exact add_le_add h (mul_le_mul hb hx (abs_nonneg x) ((abs_nonneg b).trans hb))

private lemma entries_of_high_point (g : SL(2, ℤ)) (w : UpperHalfPlane)
    (hw : w ∈ ModularGroup.fd) {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hheight : δ < (g • w).im) (hwidth : |(g • w).re| ≤ R) :
    ∀ i j, |(g i j : ℝ)| ≤ 2 / δ * R + 2 := by
  let a : ℝ := g 0 0
  let b : ℝ := g 0 1
  let c : ℝ := g 1 0
  let d : ℝ := g 1 1
  let x := w.re
  let y := w.im
  let z := g • w
  let u := z.re
  let v := z.im
  -- The real and imaginary parts of the Möbius denominator.
  let t := c * x + d
  let q := c * y
  have hx : |x| ≤ 1 / 2 := hw.2
  have hy : 0 < y := w.im_pos
  have hy₁ : 1 / 2 ≤ y := by
    by_contra! h
    have hs := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw
    change 3 ≤ 4 * y ^ 2 at hs
    nlinarith [mul_pos (sub_pos.mpr h) hy]
  have hu : |u| ≤ R := hwidth
  have hv : 0 < v := z.im_pos
  have hδv : δ ≤ v := hheight.le
  have hden :
      UpperHalfPlane.denom (g : GL (Fin 2) ℝ) w =
        (c : ℂ) * (w : ℂ) + (d : ℂ) := by
    rw [ModularGroup.denom_apply]
    simp [c, d]
  have hden₀ : (c : ℂ) * (w : ℂ) + (d : ℂ) ≠ 0 := by
    rw [← hden]
    exact UpperHalfPlane.denom_ne_zero _ w
  have hnorm : Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) w) =
      t ^ 2 + q ^ 2 := by
    rw [hden]
    simp [t, q, x, y, Complex.normSq_apply, pow_two]
  have hheight_eq : v * (t ^ 2 + q ^ 2) = y := by
    have h := ModularGroup.im_smul_eq_div_normSq g w
    rw [hnorm] at h
    exact (eq_div_iff (hnorm ▸ (UpperHalfPlane.normSq_denom_pos
      (g : GL (Fin 2) ℝ) w.im_ne_zero).ne')).mp h
  have hcomplex :
      (z : ℂ) * ((c : ℂ) * (w : ℂ) + (d : ℂ)) =
        (a : ℂ) * (w : ℂ) + (b : ℂ) := by
    apply (eq_div_iff hden₀).mp
    change ((g • w : UpperHalfPlane) : ℂ) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [a, b, c, d]
  have hre : u * t - v * q = a * x + b := by
    simpa [t, q, u, v, x, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      using congrArg Complex.re hcomplex
  have him : (a - c * u) * y = v * t := by
    have h := congrArg Complex.im hcomplex
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    change u * (c * y) + v * (c * x + d) = a * y at h
    dsimp [t]
    linarith
  have hb_eq : b - d * u = -((a - c * u) * x) - v * q := by
    dsimp [t] at hre
    linarith
  have hC : 0 < 2 / δ := by positivity
  have hc₁ : 1 ≤ 2 / δ := by
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hCR : 2 / δ ≤ 2 / δ * R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hC.le
  suffices h : |a| ≤ 2 / δ * R + 2 ∧ |b| ≤ 2 / δ * R + 2 ∧
      |c| ≤ 2 / δ ∧ |d| ≤ 2 / δ by
    obtain ⟨ha, hb, hc, hd⟩ := h
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc.trans (hCR.trans (le_add_of_nonneg_right (by norm_num)))
    · exact hd.trans (hCR.trans (le_add_of_nonneg_right (by norm_num)))
  by_cases hc : g 1 0 = 0
  · have hc₀ : c = 0 := by simp [c, hc]
    have hdet : g 0 0 * g 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using g.det_coe
    obtain ⟨ha₁, hd₁⟩ : |a| = 1 ∧ |d| = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with (⟨ha', hd'⟩ | ⟨ha', hd'⟩)
      all_goals simp [a, d, ha', hd']
    have hb' : |b - d * u| ≤ 2 := by
      rw [hb_eq, show q = 0 by simp [q, hc₀]]
      simp only [hc₀, zero_mul, mul_zero, sub_zero, abs_neg, abs_mul, ha₁, one_mul]
      linarith
    refine ⟨?_, ?_, by simpa [hc₀] using hC.le, hd₁.le.trans hc₁⟩
    · rw [ha₁]
      linarith
    · linarith [abs_le_of_sub_mul hb' (hd₁.le.trans hc₁) hu]
  · have hc_abs : 1 ≤ |c| := by
      dsimp [c]
      exact_mod_cast Int.one_le_abs hc
    have hq_abs : y ≤ |q| := by
      rw [show |q| = |c| * y by rw [show q = c * y by rfl, abs_mul, abs_of_pos hy]]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc_abs hy.le
    have hq_sq : y ^ 2 ≤ q ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq_abs) (add_nonneg hy.le (abs_nonneg q)),
        sq_abs q]
    have hvy : v * y ≤ 1 := by
      have hle : v * y ^ 2 ≤ y := calc
        _ ≤ v * (t ^ 2 + q ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg t]) hv.le
        _ = y := hheight_eq
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) hy]
    have hparts : (v * t) ^ 2 + (v * q) ^ 2 = v * y := by
      calc
        (v * t) ^ 2 + (v * q) ^ 2 = v * (v * (t ^ 2 + q ^ 2)) := by ring
        _ = v * y := by rw [hheight_eq]
    have ht' : |v * t| ≤ 1 :=
      (sq_le_one_iff₀ (abs_nonneg (v * t))).mp (by
        rw [sq_abs]
        linarith [sq_nonneg (v * q)])
    have hq' : |v * q| ≤ 1 :=
      (sq_le_one_iff₀ (abs_nonneg (v * q))).mp (by
        rw [sq_abs]
        linarith [sq_nonneg (v * t)])
    have hc' : |c| ≤ 2 / δ := by
      apply (le_div_iff₀ hδ).mpr
      calc
        |c| * δ ≤ |c| * v := mul_le_mul_of_nonneg_left hδv (abs_nonneg c)
        _ ≤ 2 * |v * q| := by
          rw [show q = c * y by rfl, abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hy]
          nlinarith [mul_nonneg (mul_nonneg hv.le (abs_nonneg c)) (sub_nonneg.mpr hy₁)]
        _ ≤ 2 := by linarith
    have htδ : |t| ≤ 1 / δ := by
      rw [abs_mul, abs_of_pos hv] at ht'
      apply (le_div_iff₀ hδ).mpr
      calc
        |t| * δ ≤ |t| * v := mul_le_mul_of_nonneg_left hδv (abs_nonneg t)
        _ ≤ 1 := by rwa [mul_comm]
    have hd' : |d| ≤ 2 / δ := by
      have hd_eq : d - (-c) * x = t := by dsimp [t]; ring
      have hb₀ : |-c| ≤ 2 / δ := by rwa [abs_neg]
      have hl := abs_le_of_sub_mul (hd_eq ▸ htδ) hb₀ hx
      convert hl using 1
      ring
    have ha' : |a - c * u| ≤ 2 := by
      have heq : |a - c * u| * y = |v * t| := by
        simpa [abs_mul, abs_of_pos hy] using congrArg abs him
      nlinarith [mul_nonneg (abs_nonneg (a - c * u)) (sub_nonneg.mpr hy₁)]
    have hb' : |b - d * u| ≤ 2 := by
      rw [hb_eq]
      calc
        |-((a - c * u) * x) - v * q| ≤ |(a - c * u) * x| + |v * q| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-((a - c * u) * x)) (-(v * q))
        _ ≤ 2 * (1 / 2) + 1 := by
          rw [abs_mul]
          gcongr
        _ = 2 := by norm_num
    exact ⟨by linarith [abs_le_of_sub_mul ha' hc' hu],
      by linarith [abs_le_of_sub_mul hb' hd' hu], hc', hd'⟩

private lemma exists_high_point {S : Set (ℝ × ℝ)} {g : SL(2, ℤ)} {R ε : ℝ}
    (hS : ∀ z ∈ S, 0 ≤ z.2) (hR : 1 ≤ R) (hwidth : ∀ z ∈ S, |z.1| ≤ R)
    (hε : 0 < ε) (harea : ENNReal.ofReal ε ≤ overlapArea g S) :
    ∃ w ∈ ModularGroup.fd, ((g • w).re, (g • w).im) ∈ S ∧ cutoff R ε < (g • w).im := by
  let δ := cutoff R ε
  have hR₀ : 0 < R := by linarith
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ' : δ ≤ ε / (4 * R) := min_le_right _ _
  have hstrip : (R - -R) * (δ - 0) < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * R)).mp hδ'
    nlinarith
  by_contra! hn
  -- An overlap confined to this strip has less than the required area.
  have hsub : tile g ∩ S ⊆ Icc (-R) R ×ˢ Icc 0 δ := by
    rintro z ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨abs_le.mp (hwidth _ hz), hS _ hz, hn w hw hz⟩
  have hsmall : overlapArea g S < ENNReal.ofReal ε := calc
    _ ≤ (volume.prod volume) (Icc (-R) R ×ˢ Icc 0 δ) := measure_mono hsub
    _ = ENNReal.ofReal ((R - -R) * (δ - 0)) := by
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_mul (by linarith)]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hstrip
  exact (not_lt_of_ge harea) hsmall

theorem OMA.solution : type_of% @OMA.S_mo_181541.main := by
  intro S hcompact hS ε hε
  constructor
  · obtain ⟨M, hM⟩ := hcompact.bddAbove_image (continuous_fst.abs.continuousOn :
      ContinuousOn (fun z : ℝ × ℝ => |z.1|) S)
    exact ⟨max 1 M, le_max_left _ _, fun z hz => (hM ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩
  · intro R hR hwidth g
    have hbound (harea : ENNReal.ofReal ε ≤ overlapArea g S) :
        ∀ i j, |(g i j : ℝ)| ≤ entryBound R ε := by
      obtain ⟨w, hw, hz, hdepth⟩ := exists_high_point hS hR hwidth hε harea
      have hR₀ : 0 < R := by linarith
      have hδ : 0 < cutoff R ε := lt_min zero_lt_one (by positivity)
      exact entries_of_high_point g w hw hR hδ (min_le_left _ _) hdepth (hwidth _ hz)
    refine ⟨?_, hbound⟩
    classical
    rw [qualifyingMatrices, Finset.mem_filter]
    constructor
    · rintro ⟨_, hdet, harea⟩
      exact harea
    · intro harea
      refine ⟨?_, g.det_coe, harea⟩
      let N : ℤ := ⌈entryBound R ε⌉
      change (fun i j : Fin 2 => g i j) ∈
        Fintype.piFinset (fun _ : Fin 2 =>
          Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-N) N))
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      intro i j
      have hj := (hbound harea i j).trans (Int.le_ceil (entryBound R ε))
      have hij : |g i j| ≤ N := by exact_mod_cast hj
      exact abs_le.mp hij

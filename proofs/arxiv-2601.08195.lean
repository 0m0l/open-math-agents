import OMAStatements.S_arxiv_2601_08195

open Filter Topology OMA.S_arxiv_2601_08195

private theorem weight_tendsto_one (c : ℝ) :
    Tendsto (fun n : ℕ => Real.sqrt (1 + c * ((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h : Tendsto (fun n : ℕ => 1 + c * ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using ((hinv.pow 2).const_mul c).const_add 1
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h

private theorem firstWeight_tendsto_one :
    Tendsto (fun n => firstWeight n) atTop (𝓝 1) := by
  simpa only [firstWeight, one_mul] using weight_tendsto_one 1

private theorem secondWeight_tendsto_one :
    Tendsto (fun n => secondWeight n) atTop (𝓝 1) :=
  weight_tendsto_one 5

private theorem geometricWeight_tendsto_one :
    Tendsto (fun n => geometricWeight n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => firstWeight n * secondWeight n) atTop (𝓝 1) := by
    simpa only [one_mul] using firstWeight_tendsto_one.mul secondWeight_tendsto_one
  have hpow := Real.continuousAt_rpow_const 1 (1 / 3) (Or.inl one_ne_zero)
  simpa only [geometricWeight, Function.comp_def, Real.one_rpow] using hpow.tendsto.comp h

private theorem diagonal_tendsto_one (i : Fin 3) :
    Tendsto (fun n => diagonal n i) atTop (𝓝 1) := by
  have hg := geometricWeight_tendsto_one
  fin_cases i
  · exact tendsto_const_nhds
  · simpa [diagonal, Pi.div_def] using firstWeight_tendsto_one.div hg one_ne_zero
  · simpa [diagonal, Pi.div_def] using
      (firstWeight_tendsto_one.mul secondWeight_tendsto_one).div (hg.pow 2) (by norm_num)

private theorem rate_tendsto_atTop : Tendsto rate atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hn.atTop_mul_pos (by norm_num) (geometricWeight_tendsto_one.div_const 2)

-- adapted from `second_fourier` in Erdos955.erdos_955.variants.positive_density.lean
private theorem exp_tendsto_zero_of_re_neg (z : ℂ) (hz : z.re < 0) :
    Tendsto (fun n => Complex.exp (z * (rate n : ℂ))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (rate_tendsto_atTop.const_mul_atTop_of_neg hz)

private theorem conjugator_tendsto_one (i j : Fin 3) :
    Tendsto (fun n => normalizedConjugator n i j) atTop (𝓝 1) := by
  have h₁ := exp_tendsto_zero_of_re_neg (ω - 1) (by
    norm_num [ω, Complex.sub_re])
  have h₂ := exp_tendsto_zero_of_re_neg (ω ^ 2 - 1) (by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re, ω]
    nlinarith)
  have hratio : Tendsto (fun n => ((diagonal n i / diagonal n j : ℝ) : ℂ))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((diagonal_tendsto_one i).div (diagonal_tendsto_one j) one_ne_zero)
  have hsum := ((h₁.mul_const (ω ^ ((3 + j.val - i.val) % 3))).const_add 1).add
    (h₂.mul_const (ω ^ (2 * ((3 + j.val - i.val) % 3))))
  simpa [normalizedConjugator] using hratio.mul hsum

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_08195.main) := by
  rintro ⟨scale, A, hlim, hA, -, χ, -, hχ, hshift⟩
  -- Cross-multiplication eliminates the shared scale in each column.
  have hrows (i k j : Fin 3) : A i j = A k j := by
    have hi := (conjugator_tendsto_one k j).mul (hlim i j)
    have hk := (conjugator_tendsto_one i j).mul (hlim k j)
    have heq (n : ℕ) :
        normalizedConjugator n k j * (normalizedConjugator n i j * scale n j) =
          normalizedConjugator n i j * (normalizedConjugator n k j * scale n j) := by
      rw [mul_left_comm]
    simpa only [one_mul] using tendsto_nhds_unique (hi.congr heq) hk
  apply hA
  ext i j
  have hfixed : χ * A i j = 1 * A i j := by
    rw [← hshift i j, hrows (i + 1) i j, one_mul]
  by_contra hne
  exact hχ (mul_right_cancel₀ hne hfixed)

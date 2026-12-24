import OMAStatements.S_mo_244263

theorem OMA.solution : type_of% @OMA.S_mo_244263.main := by
  intro ω N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  -- Map each pair (a, b) ∈ Fin (N + 1) × Fin (N + 1) to the grid cell in Fin N × Fin N
  -- containing the fractional part of ((a + b * I) * ω).
  let f : Fin (N + 1) × Fin (N + 1) → Fin N × Fin N := fun ab =>
    let z : ℂ := ((ab.1.val : ℂ) + (ab.2.val : ℂ) * Complex.I) * ω
    let rx : ℝ := Int.fract z.re
    let ry : ℝ := Int.fract z.im
    let ix : ℕ := Nat.floor (rx * (N : ℝ))
    let iy : ℕ := Nat.floor (ry * (N : ℝ))
    have hix : ix < N := by
      have h1 : rx * (N : ℝ) < (N : ℝ) := by
        have hlt : rx < 1 := Int.fract_lt_one z.re
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg z.re) (le_of_lt hNpos))).2 h1
    have hiy : iy < N := by
      have h1 : ry * (N : ℝ) < (N : ℝ) := by
        have hlt : ry < 1 := Int.fract_lt_one z.im
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg z.im) (le_of_lt hNpos))).2 h1
    (⟨ix, hix⟩, ⟨iy, hiy⟩)
  have hcard : Fintype.card (Fin N × Fin N) < Fintype.card (Fin (N + 1) × Fin (N + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨ab₁, ab₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let z₁ : ℂ := ((ab₁.1.val : ℂ) + (ab₁.2.val : ℂ) * Complex.I) * ω
  let z₂ : ℂ := ((ab₂.1.val : ℂ) + (ab₂.2.val : ℂ) * Complex.I) * ω
  refine ⟨⌊z₁.re⌋ - ⌊z₂.re⌋, ⌊z₁.im⌋ - ⌊z₂.im⌋,
          (ab₁.1.val : ℤ) - (ab₂.1.val : ℤ), (ab₁.2.val : ℤ) - (ab₂.2.val : ℤ), ?_⟩
  dsimp only
  set p : ℂ := ((⌊z₁.re⌋ - ⌊z₂.re⌋ : ℤ) : ℂ) + ((⌊z₁.im⌋ - ⌊z₂.im⌋ : ℤ) : ℂ) * Complex.I
  set q : ℂ := (((ab₁.1.val : ℤ) - (ab₂.1.val : ℤ) : ℤ) : ℂ) +
               (((ab₁.2.val : ℤ) - (ab₂.2.val : ℤ) : ℤ) : ℂ) * Complex.I
  have hq_re : q.re = (ab₁.1.val : ℝ) - (ab₂.1.val : ℝ) := by
    simp [q]
  have hq_im : q.im = (ab₁.2.val : ℝ) - (ab₂.2.val : ℝ) := by
    simp [q]
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hne
    have h1 : q.re = 0 := by simp [h0]
    have h2 : q.im = 0 := by simp [h0]
    rw [hq_re] at h1
    rw [hq_im] at h2
    have h1' : ab₁.1.val = ab₂.1.val := by
      have : (ab₁.1.val : ℝ) = (ab₂.1.val : ℝ) := sub_eq_zero.mp h1
      exact_mod_cast this
    have h2' : ab₁.2.val = ab₂.2.val := by
      have : (ab₁.2.val : ℝ) = (ab₂.2.val : ℝ) := sub_eq_zero.mp h2
      exact_mod_cast this
    exact Prod.ext (Fin.ext h1') (Fin.ext h2')
  have hq_norm_sq : ‖q‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hq_re, hq_im]
    have h1 : (ab₁.1.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp ab₁.1.isLt
    have h2 : (ab₂.1.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp ab₂.1.isLt
    have h3 : (ab₁.2.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp ab₁.2.isLt
    have h4 : (ab₂.2.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp ab₂.2.isLt
    have h10 : (0 : ℝ) ≤ ab₁.1.val := Nat.cast_nonneg _
    have h20 : (0 : ℝ) ≤ ab₂.1.val := Nat.cast_nonneg _
    have h30 : (0 : ℝ) ≤ ab₁.2.val := Nat.cast_nonneg _
    have h40 : (0 : ℝ) ≤ ab₂.2.val := Nat.cast_nonneg _
    nlinarith
  have hq_norm : ‖q‖ ≤ Real.sqrt 2 * (N : ℝ) := by
    have hsq : ‖q‖ ^ 2 ≤ (Real.sqrt 2 * (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hq_norm_sq
    nlinarith [norm_nonneg q, mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt hNpos)]
  have hdiff_eq : q * ω - p = (z₁ - z₂) - p := by
    have : q * ω = z₁ - z₂ := by
      simp only [q, z₁, z₂]
      push_cast
      ring
    rw [this]
  have hre_diff : (q * ω - p).re = Int.fract z₁.re - Int.fract z₂.re := by
    rw [hdiff_eq]
    simp only [Complex.sub_re, p, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.intCast_im, sub_zero, add_zero,
      Int.fract]
    push_cast
    ring
  have him_diff : (q * ω - p).im = Int.fract z₁.im - Int.fract z₂.im := by
    rw [hdiff_eq]
    simp only [Complex.sub_im, p, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.intCast_re, add_zero, zero_add,
      Int.fract]
    push_cast
    ring
  have hfx : Nat.floor (Int.fract z₁.re * (N : ℝ)) = Nat.floor (Int.fract z₂.re * (N : ℝ)) := by
    have := congrArg (fun x => x.1.val) heq
    simpa [f, z₁, z₂] using this
  have hfy : Nat.floor (Int.fract z₁.im * (N : ℝ)) = Nat.floor (Int.fract z₂.im * (N : ℝ)) := by
    have := congrArg (fun x => x.2.val) heq
    simpa [f, z₁, z₂] using this
  have hre_lt : |Int.fract z₁.re - Int.fract z₂.re| < 1 / (N : ℝ) := by
    have h1a : (Nat.floor (Int.fract z₁.re * (N : ℝ)) : ℝ) ≤ Int.fract z₁.re * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have h1b : Int.fract z₁.re * (N : ℝ) < (Nat.floor (Int.fract z₁.re * (N : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2a : (Nat.floor (Int.fract z₂.re * (N : ℝ)) : ℝ) ≤ Int.fract z₂.re * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have h2b : Int.fract z₂.re * (N : ℝ) < (Nat.floor (Int.fract z₂.re * (N : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfx] at h1a h1b
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hNpos]; nlinarith
    · rw [lt_div_iff₀ hNpos]; nlinarith
  have him_lt : |Int.fract z₁.im - Int.fract z₂.im| < 1 / (N : ℝ) := by
    have h1a : (Nat.floor (Int.fract z₁.im * (N : ℝ)) : ℝ) ≤ Int.fract z₁.im * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have h1b : Int.fract z₁.im * (N : ℝ) < (Nat.floor (Int.fract z₁.im * (N : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2a : (Nat.floor (Int.fract z₂.im * (N : ℝ)) : ℝ) ≤ Int.fract z₂.im * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have h2b : Int.fract z₂.im * (N : ℝ) < (Nat.floor (Int.fract z₂.im * (N : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfy] at h1a h1b
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hNpos]; nlinarith
    · rw [lt_div_iff₀ hNpos]; nlinarith
  have herr_sq : ‖q * ω - p‖ ^ 2 < 2 / (N : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre_diff, him_diff]
    have h1 : (Int.fract z₁.re - Int.fract z₂.re) ^ 2 < (1 / (N : ℝ)) ^ 2 := by
      have ⟨hl, hr⟩ := abs_lt.mp hre_lt
      nlinarith
    have h2 : (Int.fract z₁.im - Int.fract z₂.im) ^ 2 < (1 / (N : ℝ)) ^ 2 := by
      have ⟨hl, hr⟩ := abs_lt.mp him_lt
      nlinarith
    have hring : (1 / (N : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 = 2 / (N : ℝ) ^ 2 := by ring
    nlinarith
  have herr : ‖q * ω - p‖ < Real.sqrt 2 / (N : ℝ) := by
    have hsq : ‖q * ω - p‖ ^ 2 < (Real.sqrt 2 / (N : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact herr_sq
    have hpos : 0 < Real.sqrt 2 / (N : ℝ) := div_pos (Real.sqrt_pos.mpr (by norm_num)) hNpos
    nlinarith [norm_nonneg (q * ω - p)]
  have hdiv : ‖ω - p / q‖ < 2 / ‖q‖ ^ 2 := by
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have h1 : ω - p / q = (q * ω - p) / q := by
      field_simp [hq_ne]
    rw [h1, norm_div]
    have h2 : ‖q * ω - p‖ * ‖q‖ < 2 := by
      calc ‖q * ω - p‖ * ‖q‖
          < (Real.sqrt 2 / (N : ℝ)) * (Real.sqrt 2 * (N : ℝ)) := by
            have hlt : ‖q * ω - p‖ * ‖q‖ < (Real.sqrt 2 / (N : ℝ)) * ‖q‖ :=
              mul_lt_mul_of_pos_right herr hq_pos
            have hle : (Real.sqrt 2 / (N : ℝ)) * ‖q‖ ≤ (Real.sqrt 2 / (N : ℝ)) * (Real.sqrt 2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_norm (le_of_lt (div_pos (Real.sqrt_pos.mpr (by norm_num)) hNpos))
            linarith
        _ = 2 := by
            field_simp [hNne]
            exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [div_lt_div_iff₀ hq_pos (sq_pos_of_pos hq_pos)]
    nlinarith
  exact ⟨hq_ne, hq_norm, herr, hdiv⟩

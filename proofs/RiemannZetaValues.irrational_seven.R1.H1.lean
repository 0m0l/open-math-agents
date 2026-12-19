import OMAReductions.R_RiemannZetaValues_irrational_seven_R1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R1.H1 := by
  intro h
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 7
  set L : ℝ := ∑' n : ℕ, f (2 * n + 1)
  set Z : ℝ := ∑' n : ℕ, f n
  have hsum : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum_even : Summable (fun n : ℕ => f (2 * n)) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hsum_odd : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hsplit : (∑' n : ℕ, f (2 * n)) + L = Z :=
    tsum_even_add_odd (f := f) hsum_even hsum_odd
  have heven : (∑' n : ℕ, f (2 * n)) = (1 / 128 : ℝ) * Z := by
    have hterm : ∀ n : ℕ, f (2 * n) = (1 / 128 : ℝ) * f n := by
      intro n
      dsimp only [f]
      push_cast
      rw [mul_pow]
      ring
    simp_rw [hterm, tsum_mul_left]
    rfl
  have hLZ : L = (127 / 128 : ℝ) * Z := by linarith
  have hL_irr : Irrational L := by
    rintro ⟨r, hr⟩
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    obtain ⟨p, q, hpos, hlt⟩ := h ((2 * (r.den : ℝ))⁻¹) (inv_pos.mpr (by linarith))
    have hL_eq : L = (r.num : ℝ) / (r.den : ℝ) := by rw [← hr, Rat.cast_def]
    rw [hL_eq] at hpos hlt
    have hmul : (q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (p : ℝ) =
        (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
      push_cast; field_simp [hden_pos.ne']
    rw [hmul, abs_div, abs_of_pos hden_pos] at hpos hlt
    have hz_ne : (q : ℤ) * r.num - p * (r.den : ℤ) ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, abs_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hz_ge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hz_ne
    have hge : (1 : ℝ) / (r.den : ℝ) ≤
        |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| / (r.den : ℝ) :=
      div_le_div_of_nonneg_right hz_ge1 hden_pos.le
    have hcontra : (1 : ℝ) / (r.den : ℝ) < (2 * (r.den : ℝ))⁻¹ := lt_of_le_of_lt hge hlt
    rw [one_div, inv_lt_inv₀ hden_pos (by linarith)] at hcontra
    linarith
  have hZ_irr : Irrational Z := by
    rintro ⟨r, hr⟩
    apply hL_irr
    refine ⟨(127 / 128 : ℚ) * r, ?_⟩
    rw [hLZ, ← hr]
    push_cast
    ring
  refine ⟨Z, hZ_irr, ?_⟩
  rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num : 1 < (7 : ℂ).re)]
  dsimp only [Z, f]
  rw [Complex.ofReal_tsum]
  congr 1
  ext n
  have h7 : (7 : ℂ) = ((7 : ℕ) : ℂ) := by norm_num
  rw [h7, Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]

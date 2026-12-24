import OMAStatements.S_oeis_a379151

-- Reduction oeis-a379151.R2 of A379151: The binary weights of the Catalan numbers (A000108).
-- Credit: @wwise657
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a379151_R2

open Finset Filter Asymptotics

private lemma digits_sum_eq_sum_bits (w x : ℕ) (hx : x < 2 ^ w) :
    (Nat.digits 2 x).sum = ∑ j ∈ range w, (x / 2 ^ j) % 2 := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ w ih =>
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hdiv : x / 2 < 2 ^ w := by
      rw [pow_succ'] at hx
      omega
    have hsum : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
      by_cases h0 : x = 0
      · simp [h0]
      · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h0, List.sum_cons]
    rw [hsum, ih (x / 2) hdiv, add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul, ← pow_succ']

private lemma catalan_lt_two_pow (k : ℕ) (hk : 1 ≤ k) :
    Nat.centralBinom k / (k + 1) < 2 ^ (2 * k) := by
  calc
    Nat.centralBinom k / (k + 1) ≤ Nat.centralBinom k := Nat.div_le_self _ _
    _ < 4 ^ k := Nat.centralBinom_lt_four_pow (by omega)
    _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num

private lemma sum_Icc_range_const (n : ℕ) (c : ℝ) :
    (∑ k ∈ Icc 1 n, ∑ _j ∈ range (2 * k), c) = c * ((n : ℝ) * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    ring

private lemma two_mul_sum_a_sub (n : ℕ) :
    (2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) * ((n : ℝ) + 1) =
      ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1) := by
  have hlen : (∑ k ∈ Icc 1 n, ∑ _j ∈ range (2 * k), (1 : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
    simpa using sum_Icc_range_const n 1
  have ha : ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) := by
    push_cast
    apply sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    unfold OMA.S_oeis_a379151.a
    rw [digits_sum_eq_sum_bits (2 * k) _ (catalan_lt_two_pow k hk1)]
    push_cast
    rfl
  rw [ha, ← hlen, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_sum, ← sum_sub_distrib]

private lemma sin_sign_of_bit (x j : ℕ) :
    (if (x / 2 ^ j) % 2 = 0 then
      0 ≤ Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1))
    else
      Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1)) ≤ 0) := by
  set q := x / 2 ^ j
  set r := x % 2 ^ j
  have hx : x = 2 ^ j * q + r := (Nat.div_add_mod x (2 ^ j)).symm
  have hr_lt : r < 2 ^ j := Nat.mod_lt x (Nat.pow_pos (by decide))
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
  have harg : 2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1) =
      Real.pi * (q : ℝ) + Real.pi * (r : ℝ) / (2 : ℝ) ^ j := by
    rw [hx, h2j1]
    push_cast
    field_simp
  have hfrac_nonneg : 0 ≤ Real.pi * (r : ℝ) / (2 : ℝ) ^ j := by positivity
  have hfrac_le : Real.pi * (r : ℝ) / (2 : ℝ) ^ j ≤ Real.pi := by
    rw [div_le_iff₀ h2j_pos]
    have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast le_of_lt hr_lt
    nlinarith [Real.pi_pos]
  have hsin_frac : 0 ≤ Real.sin (Real.pi * (r : ℝ) / (2 : ℝ) ^ j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hfrac_nonneg hfrac_le
  rw [harg]
  split_ifs with hq
  · have hq2 : q = 2 * (q / 2) := by omega
    rw [hq2]
    push_cast
    have hper : Real.pi * (2 * ((q / 2 : ℕ) : ℝ)) + Real.pi * (r : ℝ) / (2 : ℝ) ^ j =
        Real.pi * (r : ℝ) / (2 : ℝ) ^ j + ((q / 2 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [hper, Real.sin_add_nat_mul_two_pi]
    exact hsin_frac
  · have hq2 : q = 2 * (q / 2) + 1 := by omega
    rw [hq2]
    push_cast
    have hper : Real.pi * (2 * ((q / 2 : ℕ) : ℝ) + 1) + Real.pi * (r : ℝ) / (2 : ℝ) ^ j =
        (Real.pi * (r : ℝ) / (2 : ℝ) ^ j + Real.pi) + ((q / 2 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [hper, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    linarith

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => x - Real.arctan x) (1 - 1 / (1 + t ^ 2)) t := by
    intro t _
    exact (hasDerivAt_id t).fun_sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn (fun x => x - Real.arctan x) (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
      have hinv : 1 / (1 + t ^ 2) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ h1
      linarith
  have h0u := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  simp only [Real.arctan_zero, sub_zero] at h0u
  linarith

private lemma pi_div_two_sub_arctan_le {u : ℝ} (hu : 0 < u) :
    Real.pi / 2 - Real.arctan u ≤ 1 / u := by
  have h := Real.arctan_inv_of_pos hu
  have hle := arctan_le_self_of_nonneg (inv_nonneg.mpr (le_of_lt hu))
  rw [one_div]
  linarith

private lemma poisson_arctan_approx (M : ℕ) (r θ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |(∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
      Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)) / 2| ≤ r ^ (2 * M + 1) / (1 - r ^ 2) := by
  let f : ℝ → ℝ := fun t =>
    (∑ m ∈ range M, t ^ (2 * m + 1) / (2 * m + 1 : ℝ) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
      Real.arctan (2 * t * Real.sin θ / (1 - t ^ 2)) / 2
  have hf0 : f 0 = 0 := by
    simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt f
        ((∑ m ∈ range M, t ^ (2 * m) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
          (1 + t ^ 2) * Real.sin θ / ((1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr1
    have ht0 : 0 ≤ t := ht.1
    have hden_ne : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hsum_d : HasDerivAt
        (fun x => ∑ m ∈ range M, x ^ (2 * m + 1) / (2 * m + 1 : ℝ) * Real.sin ((2 * m + 1 : ℝ) * θ))
        (∑ m ∈ range M, t ^ (2 * m) * Real.sin ((2 * m + 1 : ℝ) * θ)) t := by
      apply HasDerivAt.fun_sum
      intro m _
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * m + 1)) ((2 * m + 1 : ℝ) * t ^ (2 * m)) t := by
        simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * m + 1) t
      have hm_ne : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      have hq := (hp.div_const (2 * m + 1 : ℝ)).mul_const (Real.sin ((2 * m + 1 : ℝ) * θ))
      exact hq.congr_deriv (by field_simp)
    have hnum_d : HasDerivAt (fun x : ℝ => 2 * x * Real.sin θ) (2 * Real.sin θ) t := by
      have := ((hasDerivAt_id t).const_mul 2).mul_const (Real.sin θ)
      simpa using this
    have hden_d : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      exact this.congr_deriv (by ring)
    have hfrac_d : HasDerivAt (fun x : ℝ => 2 * x * Real.sin θ / (1 - x ^ 2))
        (2 * (1 + t ^ 2) * Real.sin θ / (1 - t ^ 2) ^ 2) t := by
      exact (hnum_d.fun_div hden_d hden_ne).congr_deriv (by field_simp; ring)
    have harc_d : HasDerivAt (fun x : ℝ => Real.arctan (2 * x * Real.sin θ / (1 - x ^ 2)) / 2)
        ((1 + t ^ 2) * Real.sin θ / ((1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2)) t := by
      have hraw := ((Real.hasDerivAt_arctan _).comp t hfrac_d).div_const 2
      apply hraw.congr_deriv
      have hpos : (1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2 ≠ 0 := by
        have : 0 < (1 - t ^ 2) ^ 2 := sq_pos_of_ne_zero hden_ne
        positivity
      field_simp
      ring
    exact hsum_d.fun_sub harc_d
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) r,
      |(∑ m ∈ range M, t ^ (2 * m) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
        (1 + t ^ 2) * Real.sin θ / ((1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2)| ≤
        r ^ (2 * M) / (1 - r ^ 2) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr1
    set z : ℂ := ((t ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
    set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm_z : ‖z‖ = t ^ 2 := by
      simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ne : z ≠ 1 := by
      intro h
      have h1 : ‖z‖ = 1 := by rw [h]; simp
      rw [hnorm_z] at h1
      nlinarith
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
    have hgeom : (∑ m ∈ range M, z ^ m) * (1 - z) = 1 - z ^ M := by
      have := geom_sum_mul z M
      linear_combination -this
    have hsum_c : (∑ m ∈ range M, t ^ (2 * m) * Real.sin ((2 * m + 1 : ℝ) * θ)) =
        (w * ∑ m ∈ range M, z ^ m).im := by
      rw [Finset.mul_sum, Complex.im_sum]
      apply sum_congr rfl
      intro m _
      have hexp : w * z ^ m = ((t ^ (2 * m) : ℝ) : ℂ) * Complex.exp (((2 * m + 1 : ℝ) * θ : ℝ) * Complex.I) := by
        simp only [w, z, mul_pow, ← Complex.exp_nat_mul]
        have hpow : (((t ^ 2 : ℝ) : ℂ)) ^ m = ((t ^ (2 * m) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← pow_mul]
        rw [hpow, mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    have hrat_c : (1 + t ^ 2) * Real.sin θ / ((1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2) =
        (w / (1 - z)).im := by
      have hnorm_sq : Complex.normSq (1 - z) = (1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin θ ^ 2 := by
        rw [Complex.normSq_apply]
        simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_sub]
        have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
          linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
        have hsin2 : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * θ)
        linear_combination t ^ 4 * hsin2 - 2 * t ^ 2 * hcos2
      rw [Complex.div_im, hnorm_sq, ← sub_div]
      simp only [w, z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_sub]
      have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
      have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      congr 1
      rw [hcos2, hsin2]
      linear_combination -2 * t ^ 2 * Real.sin θ * hsc
    have hdiff_c : w * (∑ m ∈ range M, z ^ m) - w / (1 - z) = -(w * z ^ M / (1 - z)) := by
      apply mul_right_cancel₀ h1z_ne
      calc
        (w * (∑ m ∈ range M, z ^ m) - w / (1 - z)) * (1 - z)
            = w * ((∑ m ∈ range M, z ^ m) * (1 - z)) - w / (1 - z) * (1 - z) := by ring
        _ = w * (1 - z ^ M) - w := by rw [hgeom, div_mul_cancel₀ _ h1z_ne]
        _ = -(w * z ^ M) := by ring
        _ = -(w * z ^ M / (1 - z)) * (1 - z) := by rw [neg_mul, div_mul_cancel₀ _ h1z_ne]
    rw [hsum_c, hrat_c, ← Complex.sub_im, hdiff_c, Complex.neg_im, abs_neg]
    have habs_im : |(w * z ^ M / (1 - z)).im| ≤ ‖w * z ^ M / (1 - z)‖ := Complex.abs_im_le_norm _
    have hnorm_w : ‖w‖ = 1 := by simp [w]
    have hnorm_den : 1 - t ^ 2 ≤ ‖1 - z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, hnorm_z] at htri
      exact htri
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hnorm_val : ‖w * z ^ M / (1 - z)‖ ≤ t ^ (2 * M) / (1 - t ^ 2) := by
      rw [norm_div, norm_mul, norm_pow, hnorm_w, hnorm_z, one_mul, ← pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hnorm_den
    have hmono_t : t ^ (2 * M) / (1 - t ^ 2) ≤ r ^ (2 * M) / (1 - r ^ 2) := by
      have h1 : t ^ (2 * M) ≤ r ^ (2 * M) := pow_le_pow_left₀ ht0 ht.2 (2 * M)
      have h2 : 0 < 1 - r ^ 2 := by nlinarith
      have h3 : 1 - r ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_le_div₀ (by positivity) h1 h2 h3
    exact habs_im.trans (hnorm_val.trans hmono_t)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (C := r ^ (2 * M) / (1 - r ^ 2)) (s := Set.Icc 0 r)
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hbound t ht)
    (convex_Icc 0 r) (Set.left_mem_Icc.mpr hr0) (Set.right_mem_Icc.mpr hr0)
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr0] at hmvt
  calc
    |f r| ≤ r ^ (2 * M) / (1 - r ^ 2) * r := hmvt
    _ = r ^ (2 * M + 1) / (1 - r ^ 2) := by rw [pow_succ]; ring

private lemma term_approx_good (M : ℕ) (r δ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    (x j : ℕ)
    (hgood : δ ≤ |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1))|) :
    |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) -
      (-(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
        Real.sin ((2 * m + 1 : ℝ) * (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1))))| ≤
      (1 - r ^ 2) / (Real.pi * r * δ) + (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) := by
  set θ := 2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1)
  set g := -(2 / Real.pi) * Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2))
  set P := -(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
    Real.sin ((2 * m + 1 : ℝ) * θ)
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hP_g : |g - P| ≤ (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) := by
    have hrew : g - P = (4 / Real.pi) *
        ((∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
          Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)) / 2) := by
      simp only [g, P]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
    exact mul_le_mul_of_nonneg_left (poisson_arctan_approx M r θ (le_of_lt hr0) hr1) (by positivity)
  have hb_g : |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g| ≤ (1 - r ^ 2) / (Real.pi * r * δ) := by
    have hsign := sin_sign_of_bit x j
    by_cases hb : (x / 2 ^ j) % 2 = 0
    · rw [if_pos hb] at hsign
      have hsin_ge : δ ≤ Real.sin θ := by
        simpa [θ, abs_of_nonneg hsign] using hgood
      have hu_pos : 0 < 2 * r * Real.sin θ / (1 - r ^ 2) := by
        have : 0 < Real.sin θ := lt_of_lt_of_le hδ hsin_ge
        positivity
      have hsub : ((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g =
          -(2 / Real.pi * (Real.pi / 2 - Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)))) := by
        rw [hb]; simp only [Nat.cast_zero, g]; field_simp; ring
      rw [hsub, abs_neg, abs_of_pos]
      · have hle := pi_div_two_sub_arctan_le hu_pos
        calc
          2 / Real.pi * (Real.pi / 2 - Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)))
              ≤ 2 / Real.pi * (1 / (2 * r * Real.sin θ / (1 - r ^ 2))) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 - r ^ 2) / (Real.pi * r * Real.sin θ) := by field_simp
          _ ≤ (1 - r ^ 2) / (Real.pi * r * δ) := by
                apply div_le_div_of_nonneg_left (le_of_lt h1r) (by positivity)
                exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)
      · have := Real.arctan_lt_pi_div_two (2 * r * Real.sin θ / (1 - r ^ 2))
        have : 0 < Real.pi / 2 - Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)) := by linarith
        positivity
    · rw [if_neg hb] at hsign
      have hb1 : (x / 2 ^ j) % 2 = 1 := by omega
      have hsin_le : δ ≤ -Real.sin θ := by
        simpa [θ, abs_of_nonpos hsign] using hgood
      have hu_pos : 0 < 2 * r * (-Real.sin θ) / (1 - r ^ 2) := by
        have : 0 < -Real.sin θ := lt_of_lt_of_le hδ hsin_le
        positivity
      have harc_neg : Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)) =
          -Real.arctan (2 * r * (-Real.sin θ) / (1 - r ^ 2)) := by
        rw [← Real.arctan_neg]
        congr 1; ring
      have hsub : ((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g =
          2 / Real.pi * (Real.pi / 2 - Real.arctan (2 * r * (-Real.sin θ) / (1 - r ^ 2))) := by
        rw [hb1]; simp only [Nat.cast_one, g, harc_neg]; field_simp; ring
      rw [hsub, abs_of_pos]
      · have hle := pi_div_two_sub_arctan_le hu_pos
        calc
          2 / Real.pi * (Real.pi / 2 - Real.arctan (2 * r * (-Real.sin θ) / (1 - r ^ 2)))
              ≤ 2 / Real.pi * (1 / (2 * r * (-Real.sin θ) / (1 - r ^ 2))) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 - r ^ 2) / (Real.pi * r * (-Real.sin θ)) := by field_simp
          _ ≤ (1 - r ^ 2) / (Real.pi * r * δ) := by
                apply div_le_div_of_nonneg_left (le_of_lt h1r) (by positivity)
                exact mul_le_mul_of_nonneg_left hsin_le (by positivity)
      · have := Real.arctan_lt_pi_div_two (2 * r * (-Real.sin θ) / (1 - r ^ 2))
        have : 0 < Real.pi / 2 - Real.arctan (2 * r * (-Real.sin θ) / (1 - r ^ 2)) := by linarith
        positivity
  calc
    |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - P|
        = |(((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g) + (g - P)| := by ring_nf
    _ ≤ |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g| + |g - P| := abs_add_le _ _
    _ ≤ (1 - r ^ 2) / (Real.pi * r * δ) + (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) :=
        add_le_add hb_g hP_g

private lemma term_approx_any (M : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (x j : ℕ) :
    |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) -
      (-(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
        Real.sin ((2 * m + 1 : ℝ) * (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1))))| ≤
      2 + (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) := by
  set θ := 2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j + 1)
  set g := -(2 / Real.pi) * Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2))
  set P := -(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
    Real.sin ((2 * m + 1 : ℝ) * θ)
  have hP_g : |g - P| ≤ (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) := by
    have hrew : g - P = (4 / Real.pi) *
        ((∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) * Real.sin ((2 * m + 1 : ℝ) * θ)) -
          Real.arctan (2 * r * Real.sin θ / (1 - r ^ 2)) / 2) := by
      simp only [g, P]; ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
    exact mul_le_mul_of_nonneg_left (poisson_arctan_approx M r θ hr0 hr1) (by positivity)
  have hg_le : |g| ≤ 1 := by
    simp only [g, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have harc := abs_lt.mpr
      ⟨Real.neg_pi_div_two_lt_arctan (2 * r * Real.sin θ / (1 - r ^ 2)),
       Real.arctan_lt_pi_div_two (2 * r * Real.sin θ / (1 - r ^ 2))⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_one hpi]
    linarith
  have hb_le : |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1)| ≤ 1 := by
    have hmod : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
    rcases hmod with h | h <;> (simp [h]; try norm_num)
  calc
    |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - P|
        = |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g + (g - P)| := by ring_nf
    _ ≤ |((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - g| + |g - P| := abs_add_le _ _
    _ ≤ (|((2 : ℝ) * (((x / 2 ^ j) % 2 : ℕ) : ℝ) - 1)| + |g|) + |g - P| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ 2 + (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) := by linarith

/-- Odd-harmonic Weyl cancellation for the dyadic fractional parts of the Catalan numbers. -/
def H1 : Prop :=
  ∀ m : ℕ,
    Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

/-- Non-concentration of the dyadic fractional parts of the Catalan numbers near 0 and 1/2. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
        then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379151.main := by
  intro h1 h2
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, hbad⟩ := h2 (ε / 16) (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Choose r in [1/2, 1) so that (1 - r^2) / (pi * r * delta) <= eps / 16
  set η : ℝ := min (1 / 2) (Real.pi * δ * ε / 64)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  set r : ℝ := 1 - η
  have hr_ge : (1 : ℝ) / 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hgood_r : (1 - r ^ 2) / (Real.pi * r * δ) ≤ ε / 16 := by
    have h1r_le : 1 - r ^ 2 ≤ 2 * η := by nlinarith
    have hη_le2 : η ≤ Real.pi * δ * ε / 64 := min_le_right _ _
    rw [div_le_iff₀ (by positivity : 0 < Real.pi * r * δ)]
    calc
      1 - r ^ 2 ≤ 2 * η := h1r_le
      _ ≤ 2 * (Real.pi * δ * ε / 64) := by linarith
      _ = (ε / 16) * (Real.pi * (1 / 2) * δ) := by ring
      _ ≤ (ε / 16) * (Real.pi * r * δ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
  -- Choose M so that (4 / pi) * (r^(2M+1) / (1 - r^2)) <= min (eps / 16) 1
  have htend_r : Tendsto (fun M : ℕ => (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2))) atTop (nhds 0) := by
    have h0 : Tendsto (fun M : ℕ => r ^ (2 * M + 1)) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr0) hr1
      exact hpow.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    simpa using (h0.div_const (1 - r ^ 2)).const_mul (4 / Real.pi)
  have hM_ev : ∀ᶠ M : ℕ in atTop, (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) < min (ε / 16) 1 := by
    have hpos_m : 0 < min (ε / 16) 1 := lt_min (by positivity) (by norm_num)
    exact (tendsto_order.mp htend_r).2 _ hpos_m
  obtain ⟨M, hM⟩ := hM_ev.exists
  have hM_eps : (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) ≤ ε / 16 :=
    le_of_lt (lt_of_lt_of_le hM (min_le_left _ _))
  have hM_one : (4 / Real.pi) * (r ^ (2 * M + 1) / (1 - r ^ 2)) ≤ 1 :=
    le_of_lt (lt_of_lt_of_le hM (min_le_right _ _))
  -- Combine H1 over m in range M
  have hP_tendsto : Tendsto
      (fun n : ℕ =>
        (-(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
            Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
              ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)))
      atTop (nhds 0) := by
    have hsum_t : Tendsto
        (fun n : ℕ => ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
            Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
              ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2))
        atTop (nhds 0) := by
      simpa using tendsto_finsetSum (range M) fun m _ =>
        (h1 m).const_mul (r ^ (2 * m + 1) / (2 * m + 1 : ℝ))
    simpa using hsum_t.const_mul (-(4 / Real.pi))
  have hP_ev : ∀ᶠ n : ℕ in atTop,
      |-(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
        ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)| ≤ ε / 8 := by
    have h := (Metric.tendsto_atTop.mp hP_tendsto) (ε / 8) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact le_of_lt hn
  have hN_large : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ∧ 8 / ε ≤ (n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) (eventually_ge_atTop 1),
      tendsto_natCast_atTop_atTop (R := ℝ) (eventually_ge_atTop (8 / ε))] with n h1n h2n
    exact ⟨h1n, h2n⟩
  filter_upwards [hbad, hP_ev, hN_large] with n hbad_n hP_n ⟨hn1, hnε⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  -- Rewrite the double sum of P_{r,M}
  let P_term : ℕ → ℕ → ℝ := fun k j =>
    -(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
      Real.sin ((2 * m + 1 : ℝ) *
        (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)))
  have hP_sum_eq : (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j) =
      (-(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
        ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)) *
        (n : ℝ) ^ 2 := by
    simp only [P_term]
    have hswap : (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          Real.sin ((2 * m + 1 : ℝ) *
            (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)))) =
        ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
            Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
              ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) := by
      trans (∑ k ∈ Icc 1 n, ∑ m ∈ range M, ∑ j ∈ range (2 * k),
        r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          Real.sin ((2 * m + 1 : ℝ) *
            (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))))
      · exact sum_congr rfl fun k _ => sum_comm
      · rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        congr 2
        ring
    have hmul_sum : (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        -(4 / Real.pi) * ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          Real.sin ((2 * m + 1 : ℝ) *
            (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)))) =
        -(4 / Real.pi) * ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
            Real.sin ((2 * m + 1 : ℝ) *
              (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [mul_sum]
    rw [hmul_sum, hswap]
    have hdiv_cancel : (∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
        ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)) *
        (n : ℝ) ^ 2 =
        ∑ m ∈ range M, r ^ (2 * m + 1) / (2 * m + 1 : ℝ) *
          (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
            Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
              ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro m _
      field_simp
    rw [mul_assoc, hdiv_cancel]
  have hP_abs : |∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j| ≤ ε / 8 * (n : ℝ) ^ 2 := by
    rw [hP_sum_eq, abs_mul, abs_of_pos hn2_pos]
    exact mul_le_mul_of_nonneg_right hP_n (le_of_lt hn2_pos)
  -- Bound the difference between the bit sum and P_term sum
  have hdiff_sum :
      |((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1)) -
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j))| ≤
      ε / 8 * ((n : ℝ) * ((n : ℝ) + 1)) + 3 * (ε / 16 * (n : ℝ) ^ 2) := by
    rw [← sum_sub_distrib]
    have htri1 : |∑ k ∈ Icc 1 n, ((∑ j ∈ range (2 * k),
          ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1)) -
        (∑ j ∈ range (2 * k), P_term k j))| ≤
        ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          |((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - P_term k j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro k _
      rw [← sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hpt : ∀ k ∈ Icc 1 n, ∀ j ∈ range (2 * k),
        |((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - P_term k j| ≤
        ε / 8 + 3 * ((if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
          then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      intro k _ j _
      by_cases hg : |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
      · rw [if_pos hg]
        simp only [Nat.cast_one, mul_one]
        have hany := term_approx_any M r (le_of_lt hr0) hr1 (Nat.centralBinom k / (k + 1)) j
        linarith
      · rw [if_neg hg]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        have hgood := term_approx_good M r δ hr0 hr1 hδ (Nat.centralBinom k / (k + 1)) j (not_lt.mp hg)
        linarith
    have hlen : (∑ k ∈ Icc 1 n, ∑ _j ∈ range (2 * k), (ε / 8 : ℝ)) = ε / 8 * ((n : ℝ) * ((n : ℝ) + 1)) :=
      sum_Icc_range_const n (ε / 8)
    refine htri1.trans ?_
    calc
      ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          |((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1) - P_term k j|
          ≤ ∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
              (ε / 8 + 3 * ((if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
                then (1 : ℕ) else 0 : ℕ) : ℝ)) :=
            sum_le_sum fun k hk => sum_le_sum fun j hj => hpt k hk j hj
      _ = (∑ k ∈ Icc 1 n, ∑ _j ∈ range (2 * k), (ε / 8 : ℝ)) +
          3 * ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
            if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
            then (1 : ℕ) else 0 : ℕ) : ℝ) := by
            simp only [sum_add_distrib, ← mul_sum]
            push_cast
            rfl
      _ ≤ ε / 8 * ((n : ℝ) * ((n : ℝ) + 1)) + 3 * (ε / 16 * (n : ℝ) ^ 2) := by
            rw [hlen]
            linarith
  have hbit_abs :
      |(2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) * ((n : ℝ) + 1)| ≤
      ε / 8 * ((n : ℝ) * ((n : ℝ) + 1)) + 3 * (ε / 16 * (n : ℝ) ^ 2) + ε / 8 * (n : ℝ) ^ 2 := by
    rw [two_mul_sum_a_sub]
    calc
      |∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1)|
          = |((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
              ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1)) -
            (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j)) +
            (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j)| := by ring_nf
      _ ≤ |((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
              ((2 : ℝ) * (((Nat.centralBinom k / (k + 1) / 2 ^ j) % 2 : ℕ) : ℝ) - 1)) -
            (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j))| +
          |∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k), P_term k j| := abs_add_le _ _
      _ ≤ _ := add_le_add hdiff_sum hP_abs
  -- Finish: relate 2*sum - n(n+1) to sum - n^2/2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2)]
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_le_eps : (n : ℝ) ≤ ε / 8 * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hnε (le_of_lt hn_pos)
    have h' : 8 / ε * (n : ℝ) ≤ (n : ℝ) ^ 2 := by simpa [sq] using h
    have := (div_le_iff₀ hε).mp hnε
    nlinarith
  have h2sum : |(2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) ^ 2| ≤
      ε * (n : ℝ) ^ 2 := by
    have hsplit : (2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) ^ 2 =
        ((2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) * ((n : ℝ) + 1)) +
        (n : ℝ) := by ring
    rw [hsplit]
    calc
      |((2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) * ((n : ℝ) + 1)) + (n : ℝ)|
          ≤ |(2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) * ((n : ℝ) + 1)| + |(n : ℝ)| :=
            abs_add_le _ _
      _ ≤ (ε / 8 * ((n : ℝ) * ((n : ℝ) + 1)) + 3 * (ε / 16 * (n : ℝ) ^ 2) + ε / 8 * (n : ℝ) ^ 2) + (n : ℝ) := by
            rw [abs_of_pos hn_pos]
            linarith
      _ ≤ ε * (n : ℝ) ^ 2 := by nlinarith
  have hhalf : ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) ^ 2 / 2 =
      ((2 : ℝ) * ((∑ k ∈ Icc 1 n, OMA.S_oeis_a379151.a k : ℕ) : ℝ) - (n : ℝ) ^ 2) / 2 := by ring
  simp only [Pi.sub_apply]
  rw [hhalf, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end OMA.R_oeis_a379151_R2

import OMAStatements.S_mo_359147

open OMA.S_mo_359147

namespace OMA.P_mo_359147

noncomputable def κ (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))

lemma κ_pos (n : ℕ) : 0 < κ n := by unfold κ; positivity

def AA (n : ℕ) (x y s : ℝ) : ℝ := s * ((x + y ^ (n + 3)) ^ 2 + 1) - 1

noncomputable def XX (n : ℕ) (x y : ℝ) : ℝ := x * y ^ (n + 1) + κ n

noncomputable def BB (n : ℕ) (x y s : ℝ) : ℝ :=
  s * (XX n x y ^ 2 + (y ^ (n + 1)) ^ 2) + 2 * XX n x y ^ 2 + (y ^ (n + 1)) ^ 2

noncomputable def PP (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 2 * ((MvPolynomial.X 0 + MvPolynomial.X 1 ^ (n + 3)) ^ 2 + 1) - 1) *
  (MvPolynomial.X 2 * ((MvPolynomial.X 0 * MvPolynomial.X 1 ^ (n + 1) + MvPolynomial.C (κ n)) ^ 2
      + (MvPolynomial.X 1 ^ (n + 1)) ^ 2)
    + 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (n + 1) + MvPolynomial.C (κ n)) ^ 2
    + (MvPolynomial.X 1 ^ (n + 1)) ^ 2)

lemma evalPP (n : ℕ) (x y s : ℝ) :
    MvPolynomial.eval ![x, y, s] (PP n) = AA n x y s * BB n x y s := by
  simp [PP, AA, BB, XX]

lemma XY_pos (n : ℕ) (x y : ℝ) : 0 < XX n x y ^ 2 + (y ^ (n + 1)) ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have := κ_pos n
    simp [XX]
    positivity
  · have h1 : y ^ (n + 1) ≠ 0 := pow_ne_zero _ hy
    have h2 : 0 < (y ^ (n + 1)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
    nlinarith [sq_nonneg (XX n x y)]

lemma B_pos (n : ℕ) (x y s : ℝ) (hs : 0 ≤ s) : 0 < BB n x y s := by
  have h := XY_pos n x y
  unfold BB
  nlinarith [mul_nonneg hs h.le, sq_nonneg (XX n x y)]

lemma A_neg (n : ℕ) (x y s : ℝ) (hs : s ≤ 0) : AA n x y s < 0 := by
  unfold AA
  nlinarith [mul_nonneg (neg_nonneg.2 hs) (add_nonneg (sq_nonneg (x + y ^ (n + 3))) zero_le_one)]

lemma sq_iff (a b : ℝ) (h : 0 ≤ a * b) : a ^ 2 = b ^ 2 ↔ a = b := by
  constructor
  · intro h2
    have h3 : (a - b) * (a + b) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have hb : b = -a := by linarith
      subst hb
      have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
      have : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 ha
      subst this
      simp
  · rintro rfl
    rfl

lemma ev_nonneg (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (p : ℝ × ℝ) :
    ∀ᶠ q in nhds p, 0 ≤ φ q * φ p := by
  rcases eq_or_ne (φ p) 0 with h | h
  · exact Filter.Eventually.of_forall (fun q => by simp [h])
  · have hc : Continuous (fun q => φ q * φ p) := hφ.mul continuous_const
    have h0 : 0 < φ p * φ p := mul_self_pos.2 h
    filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds h0)] with q hq using hq.le

end OMA.P_mo_359147

open OMA.P_mo_359147 in
theorem OMA.solution : type_of% @OMA.S_mo_359147.main := by
  intro n
  refine ⟨PP n, ?_, ?_, ?_⟩
  · intro p
    constructor
    · refine ⟨1 / ((p.1 + p.2 ^ (n + 3)) ^ 2 + 1), ⟨by positivity, ?_⟩, ?_⟩
      · rw [evalPP]
        have : AA n p.1 p.2 (1 / ((p.1 + p.2 ^ (n + 3)) ^ 2 + 1)) = 0 := by
          unfold AA
          field_simp
          ring
        rw [this, zero_mul]
      · rintro s ⟨hs, h⟩
        rw [evalPP] at h
        rcases mul_eq_zero.1 h with h | h
        · unfold AA at h
          rw [eq_div_iff (by positivity)]
          linarith
        · exact absurd h (B_pos n _ _ s hs.le).ne'
    · have hpos := XY_pos n p.1 p.2
      refine ⟨-(2 * XX n p.1 p.2 ^ 2 + (p.2 ^ (n + 1)) ^ 2) / (XX n p.1 p.2 ^ 2 + (p.2 ^ (n + 1)) ^ 2),
        ⟨?_, ?_⟩, ?_⟩
      · apply div_neg_of_neg_of_pos _ hpos
        have := sq_nonneg (XX n p.1 p.2)
        linarith
      · rw [evalPP]
        have : BB n p.1 p.2 (-(2 * XX n p.1 p.2 ^ 2 + (p.2 ^ (n + 1)) ^ 2) /
            (XX n p.1 p.2 ^ 2 + (p.2 ^ (n + 1)) ^ 2)) = 0 := by
          unfold BB
          field_simp
          ring
        rw [this, mul_zero]
      · rintro t ⟨ht, h⟩
        rw [evalPP] at h
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h (A_neg n _ _ t ht.le).ne
        · unfold BB at h
          rw [eq_div_iff hpos.ne']
          linarith
  swap
  · intro y x
    rw [evalPP, mul_eq_zero, or_iff_left (B_pos n _ _ 1 zero_le_one).ne']
    unfold AA
    constructor
    · intro h
      have h2 : (x + y ^ (n + 3)) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff two_ne_zero |>.1 h2
      linarith
    · intro h
      rw [h]
      ring
  · rintro ⟨x0, y0⟩ s t hs ht hPs hPt
    rw [evalPP] at hPs hPt
    dsimp only at hPs hPt ⊢
    have hA : AA n x0 y0 s = 0 := (mul_eq_zero.1 hPs).resolve_right (B_pos n _ _ s hs.le).ne'
    have hB : BB n x0 y0 t = 0 := (mul_eq_zero.1 hPt).resolve_left (A_neg n _ _ t ht.le).ne
    have hfc : ContDiff ℝ ⊤ (fun q : ℝ × ℝ => q.1 + q.2 ^ (n + 3)) := by fun_prop
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2 ^ (n + 3))
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (((n : ℝ) + 3) * y0 ^ (n + 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x0, y0) := by
      have h := (hasFDerivAt_fst (p := (x0, y0)) (𝕜 := ℝ)).add
        ((hasFDerivAt_snd (p := (x0, y0)) (𝕜 := ℝ)).pow (n + 3))
      refine h.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [show n + 3 - 1 = n + 2 by omega]
    have hfev : ∀ᶠ q in nhds (x0, y0),
        (MvPolynomial.eval ![q.1, q.2, s] (PP n) = 0 ↔
          q.1 + q.2 ^ (n + 3) = x0 + y0 ^ (n + 3)) := by
      filter_upwards [ev_nonneg (fun q : ℝ × ℝ => q.1 + q.2 ^ (n + 3)) (by fun_prop) (x0, y0)]
        with q hq
      rw [evalPP, mul_eq_zero, or_iff_left (B_pos n _ _ s hs.le).ne', ← sq_iff _ _ hq]
      unfold AA at hA ⊢
      constructor
      · intro h
        have h2 : s * ((q.1 + q.2 ^ (n + 3)) ^ 2 - (x0 + y0 ^ (n + 3)) ^ 2) = 0 := by
          linear_combination h - hA
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hs.ne')
      · intro h
        rw [h]
        exact hA
    rcases eq_or_ne y0 0 with hy | hy
    · subst hy
      have hk := κ_pos n
      have ht2 : t = -2 := by
        unfold BB XX at hB
        simp at hB
        have : (t + 2) * κ n ^ 2 = 0 := by linear_combination hB
        have := (mul_eq_zero.1 this).resolve_right (by positivity)
        linarith
      subst ht2
      refine ⟨fun q => q.1 + q.2 ^ (n + 3), fun q => q.2, 1, ((n : ℝ) + 3) * 0 ^ (n + 2), 0, 1,
        hfc, contDiff_snd, ?_, hfd, ?_, ?_, ?_, ?_⟩
      · filter_upwards [hfev] with q hq
        refine ⟨hq, ?_⟩
        rw [evalPP, mul_eq_zero, or_iff_right (A_neg n _ _ (-2) (by norm_num)).ne]
        have : BB n q.1 q.2 (-2) = -(q.2 ^ (n + 1)) ^ 2 := by unfold BB; ring
        rw [this, neg_eq_zero]
        simp
      · simpa using (hasFDerivAt_snd (p := ((x0 : ℝ), (0 : ℝ))) (𝕜 := ℝ))
      · positivity
      · norm_num
      · simp
    · have hy1 : y0 ^ (n + 1) ≠ 0 := pow_ne_zero _ hy
      have ht2 : t + 2 ≠ 0 := by
        intro h0
        have : t = -2 := by linarith
        subst this
        unfold BB at hB
        have : (y0 ^ (n + 1)) ^ 2 = 0 := by linarith
        exact hy1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      refine ⟨fun q => q.1 + q.2 ^ (n + 3),
        fun q => XX n q.1 q.2 * y0 ^ (n + 1) - q.2 ^ (n + 1) * XX n x0 y0,
        1, ((n : ℝ) + 3) * y0 ^ (n + 2),
        y0 ^ (n + 1) * y0 ^ (n + 1), -(((n : ℝ) + 1) * κ n * y0 ^ n),
        hfc, ?_, ?_, hfd, ?_, ?_, ?_, ?_⟩
      · unfold XX
        fun_prop
      · filter_upwards [hfev, ev_nonneg (fun q : ℝ × ℝ => XX n q.1 q.2 * q.2 ^ (n + 1))
          (by unfold XX; fun_prop) (x0, y0)] with q hq hq2
        refine ⟨hq, ?_⟩
        rw [evalPP, mul_eq_zero, or_iff_right (A_neg n _ _ t ht.le).ne]
        have key : BB n q.1 q.2 t = 0 ↔
            (XX n q.1 q.2 * y0 ^ (n + 1)) ^ 2 = (q.2 ^ (n + 1) * XX n x0 y0) ^ 2 := by
          unfold BB at hB ⊢
          constructor
          · intro h
            have h3 : (t + 2) * ((XX n q.1 q.2 * y0 ^ (n + 1)) ^ 2
                - (q.2 ^ (n + 1) * XX n x0 y0) ^ 2) = 0 := by
              linear_combination ((y0 ^ (n + 1)) ^ 2) * h - ((q.2 ^ (n + 1)) ^ 2) * hB
            exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left ht2)
          · intro h
            have h3 : ((y0 ^ (n + 1)) ^ 2) * (t * (XX n q.1 q.2 ^ 2 + (q.2 ^ (n + 1)) ^ 2)
                + 2 * XX n q.1 q.2 ^ 2 + (q.2 ^ (n + 1)) ^ 2) = 0 := by
              linear_combination (t + 2) * h + ((q.2 ^ (n + 1)) ^ 2) * hB
            exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hy1)
        rw [key, sq_iff _ _ (by nlinarith [hq2])]
        constructor
        · intro h
          rw [h]
          ring
        · intro h
          linarith
      · have h1 := ((((hasFDerivAt_fst (p := (x0, y0)) (𝕜 := ℝ)).mul
          ((hasFDerivAt_snd (p := (x0, y0)) (𝕜 := ℝ)).pow (n + 1))).add_const (κ n)).mul_const
            (y0 ^ (n + 1))).sub
          (((hasFDerivAt_snd (p := (x0, y0)) (𝕜 := ℝ)).pow (n + 1)).mul_const (XX n x0 y0))
        refine h1.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp [XX]
        ring
      · positivity
      · have h2 : y0 ^ (n + 1) * y0 ^ (n + 1) ≠ 0 := mul_ne_zero hy1 hy1
        have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h2))
        nlinarith [sq_nonneg (((n : ℝ) + 1) * κ n * y0 ^ n)]
      · unfold κ
        field_simp
        ring

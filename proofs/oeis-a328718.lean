import OMAStatements.S_oeis_a328718

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators Topology
open Real Finset MeasureTheory Filter

namespace OMA_A328718_Proof

open OMA.S_oeis_a328718

private noncomputable def Φ (r : ℕ) (θ : Fin r → ℝ) : ℝ :=
  (1 + 2 * ∑ j : Fin r, cos (θ j)) / (2 * (r : ℝ) + 1)

private def cube (r : ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi (fun _ : Fin r => Set.Ioc (-Real.pi) Real.pi)

/-- 1D Fourier orthogonality on `(-π, π]`. -/
private lemma fourier_1d (m : ℤ) :
    ∫ t in Set.Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [pi_pos]
  rw [← intervalIntegral.integral_of_le hle]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    have hne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi := by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hsub : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self]

/-- Algebraic expansion of `1 + 2 ∑ cos θ_j` as sum over steps. -/
private lemma step_sum_eq (r : ℕ) (θ : Fin r → ℝ) :
    ((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) : ℂ) =
      ∑ s : Option (Fin r × Bool),
        Complex.exp (Complex.I * ∑ j : Fin r, ((stepVec r s j : ℤ) : ℂ) * (θ j : ℂ)) := by
  rw [Fintype.sum_option]
  simp only [stepVec, Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero,
    Complex.exp_zero]
  rw [Fintype.sum_prod_type]
  push_cast
  congr 1
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool]
  have htrue : ∑ k : Fin r, (((Pi.single j (1 : ℤ) : Fin r → ℤ) k : ℤ) : ℂ) * (θ k : ℂ) = (θ j : ℂ) := by
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (mem_univ j) h
  have hfalse : ∑ k : Fin r, (((Pi.single j (-1 : ℤ) : Fin r → ℤ) k : ℤ) : ℂ) * (θ k : ℂ) = -(θ j : ℂ) := by
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (mem_univ j) h
  rw [htrue, hfalse]
  have h1 : Complex.I * (θ j : ℂ) = (θ j : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * -(θ j : ℂ) = (-(θ j : ℂ)) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Product integral on `cube r` for `ℂ`-valued product functions. -/
private lemma integral_cube_prod_complex (r : ℕ) (f : Fin r → ℝ → ℂ) :
    ∫ θ in cube r, ∏ j : Fin r, f j (θ j) =
      ∏ j : Fin r, ∫ t in Set.Ioc (-Real.pi) Real.pi, f j t := by
  have hvol : (volume : Measure (Fin r → ℝ)).restrict (cube r) =
      Measure.pi (fun _ : Fin r => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [cube, ← Measure.restrict_pi_pi]
    rfl
  rw [hvol]
  exact integral_fintype_prod_eq_prod f

/-- Exact `r`-dimensional Fourier integral representation of `T r n / (2 r + 1)^n`. -/
private lemma fourier_rep (r n : ℕ) :
    (T r n : ℝ) / (2 * (r : ℝ) + 1) ^ n =
      (1 / (2 * Real.pi) ^ r) * ∫ θ in cube r, (Φ r θ) ^ n := by
  have hpos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hC : ∫ θ in cube r, (((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) ^ n : ℝ) : ℂ) =
      (T r n : ℂ) * (2 * Real.pi : ℂ) ^ r := by
    have hpow : ∀ θ : Fin r → ℝ,
        (((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) ^ n : ℝ) : ℂ) =
          ∑ w : Fin n → Option (Fin r × Bool),
            ∏ j : Fin r, Complex.exp (Complex.I * ((∑ i : Fin n, stepVec r (w i) j : ℤ) : ℂ) * (θ j : ℂ)) := by
      intro θ
      rw [Complex.ofReal_pow, step_sum_eq, Fintype.sum_pow]
      refine sum_congr rfl (fun w _ => ?_)
      rw [← Complex.exp_sum, ← Complex.exp_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [Int.cast_sum, mul_sum, sum_mul]
      refine sum_congr rfl (fun i _ => by ring)
    simp_rw [hpow]
    have hcube_compact : IsCompact (Set.univ.pi (fun _ : Fin r => Set.Icc (-Real.pi) Real.pi)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hcube_sub : cube r ⊆ Set.univ.pi (fun _ : Fin r => Set.Icc (-Real.pi) Real.pi) :=
      Set.pi_mono (fun _ _ => Set.Ioc_subset_Icc_self)
    have hint_w : ∀ w ∈ (univ : Finset (Fin n → Option (Fin r × Bool))),
        IntegrableOn (fun θ : Fin r → ℝ =>
          ∏ j : Fin r, Complex.exp (Complex.I * ((∑ i : Fin n, stepVec r (w i) j : ℤ) : ℂ) * (θ j : ℂ)))
          (cube r) volume := by
      intro w _
      have hc : Continuous (fun θ : Fin r → ℝ =>
          ∏ j : Fin r, Complex.exp (Complex.I * ((∑ i : Fin n, stepVec r (w i) j : ℤ) : ℂ) * (θ j : ℂ))) := by
        fun_prop
      exact (hc.continuousOn.integrableOn_compact hcube_compact).mono_set hcube_sub
    rw [integral_finsetSum _ hint_w]
    have hterm : ∀ w : Fin n → Option (Fin r × Bool),
        ∫ θ in cube r, ∏ j : Fin r,
          Complex.exp (Complex.I * ((∑ i : Fin n, stepVec r (w i) j : ℤ) : ℂ) * (θ j : ℂ)) =
        ∏ j : Fin r, if ∑ i : Fin n, stepVec r (w i) j = 0 then (2 * Real.pi : ℂ) else 0 := by
      intro w
      rw [integral_cube_prod_complex r (fun j t =>
        Complex.exp (Complex.I * ((∑ i : Fin n, stepVec r (w i) j : ℤ) : ℂ) * (t : ℂ)))]
      refine prod_congr rfl (fun j _ => fourier_1d _)
    simp_rw [hterm]
    have hprod_ite : ∀ w : Fin n → Option (Fin r × Bool),
        (∏ j : Fin r, if ∑ i : Fin n, stepVec r (w i) j = 0 then (2 * Real.pi : ℂ) else 0) =
          if ∑ i : Fin n, stepVec r (w i) = 0 then (2 * Real.pi : ℂ) ^ r else 0 := by
      intro w
      by_cases hw : ∑ i : Fin n, stepVec r (w i) = 0
      · rw [if_pos hw]
        have hcoord : ∀ j : Fin r, ∑ i : Fin n, stepVec r (w i) j = 0 := by
          intro j
          have := congr_fun hw j
          simpa [Finset.sum_apply] using this
        simp [hcoord]
      · rw [if_neg hw]
        have hex : ∃ j : Fin r, ∑ i : Fin n, stepVec r (w i) j ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hw
          funext j
          simpa [Finset.sum_apply] using hall j
        rcases hex with ⟨j, hj⟩
        exact prod_eq_zero (mem_univ j) (if_neg hj)
    simp_rw [hprod_ite]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    congr 1
    simp only [T, Fintype.card_subtype]
  have hR : ∫ θ in cube r, (1 + 2 * ∑ j : Fin r, cos (θ j)) ^ n =
      (T r n : ℝ) * (2 * Real.pi) ^ r := by
    have hcube_compact : IsCompact (Set.univ.pi (fun _ : Fin r => Set.Icc (-Real.pi) Real.pi)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hcube_sub : cube r ⊆ Set.univ.pi (fun _ : Fin r => Set.Icc (-Real.pi) Real.pi) :=
      Set.pi_mono (fun _ _ => Set.Ioc_subset_Icc_self)
    have hint_C : IntegrableOn
        (fun θ : Fin r → ℝ => (((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) ^ n : ℝ) : ℂ))
        (cube r) volume := by
      have hc : Continuous
          (fun θ : Fin r → ℝ => (((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) ^ n : ℝ) : ℂ)) := by
        fun_prop
      exact (hc.continuousOn.integrableOn_compact hcube_compact).mono_set hcube_sub
    have hre := Complex.reCLM.integral_comp_comm hint_C
    have hC_re := congr_arg Complex.re hC
    have h1 : (∫ θ in cube r, (((1 + 2 * ∑ j : Fin r, cos (θ j) : ℝ) ^ n : ℝ) : ℂ)).re =
        ∫ θ in cube r, (1 + 2 * ∑ j : Fin r, cos (θ j)) ^ n := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre.symm
    rw [h1] at hC_re
    have hrhs : ((T r n : ℂ) * (2 * Real.pi : ℂ) ^ r).re = (T r n : ℝ) * (2 * Real.pi) ^ r := by
      have : (T r n : ℂ) * (2 * Real.pi : ℂ) ^ r = (((T r n : ℝ) * (2 * Real.pi) ^ r : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hrhs] at hC_re
    exact hC_re
  have hΦ : ∫ θ in cube r, (Φ r θ) ^ n =
      (1 / (2 * (r : ℝ) + 1) ^ n) * ∫ θ in cube r, (1 + 2 * ∑ j : Fin r, cos (θ j)) ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)) ?_
    intro θ _
    simp only [Φ, div_pow, one_div, inv_mul_eq_div]
  rw [hΦ, hR]
  field_simp

/-- Elementary lower bound `1 - cos t ≥ (2 / π^2) * t^2` on `[-π, π]`. -/
private lemma one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - cos t := by
  have hpi : 0 < Real.pi := pi_pos
  have hcos : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    have h1 := cos_two_mul (t / 2)
    have h2 := sin_sq_add_cos_sq (t / 2)
    have h3 : 2 * (t / 2) = t := by ring
    rw [h3] at h1
    linarith
  rw [hcos]
  have habs : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : 2 / Real.pi * |t / 2| ≤ |sin (t / 2)| := by
    have := mul_le_sin (abs_nonneg (t / 2)) habs
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h] at this ⊢
      exact le_trans this (le_abs_self _)
    · rw [abs_of_nonpos h] at this ⊢
      rw [sin_neg] at this
      exact le_trans this (neg_le_abs _)
  have hsq : (2 / Real.pi * |t / 2|) ^ 2 ≤ |sin (t / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [sq_abs] at hsq
  have hsimp : (2 / Real.pi * |t / 2|) ^ 2 = (1 / Real.pi ^ 2) * t ^ 2 := by
    rw [mul_pow, sq_abs]
    field_simp
  rw [hsimp] at hsq
  have h2 : (2 / Real.pi ^ 2) * t ^ 2 = 2 * ((1 / Real.pi ^ 2) * t ^ 2) := by ring
  linarith

/-- Uniform Gaussian envelope constant `c₀(r) > 0` for `|Φ r θ|` on `[-π, π]^r`. -/
private noncomputable def c0 (r : ℕ) : ℝ :=
  min (4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2))
    (-log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) / ((r : ℝ) * Real.pi ^ 2))

private lemma c0_pos {r : ℕ} (hr : 1 ≤ r) : 0 < c0 r := by
  unfold c0
  refine lt_min (by positivity) ?_
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hnum_pos : 0 < (2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1) := by
    exact div_pos (by linarith) (by linarith)
  have hnum_lt : (2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlog_neg : log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) < 0 :=
    log_neg hnum_pos hnum_lt
  exact div_pos (by linarith) (by positivity)

/-- Uniform Gaussian envelope `|Φ r θ| ≤ exp(-c₀(r) * ∑ (θ j)^2)` on `[-π, π]^r`. -/
private lemma abs_Phi_le_exp {r : ℕ} (hr : 1 ≤ r) (θ : Fin r → ℝ)
    (hθ : ∀ j : Fin r, |θ j| ≤ Real.pi) :
    |Φ r θ| ≤ exp (-c0 r * ∑ j : Fin r, (θ j) ^ 2) := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by linarith
  have hsum_nn : 0 ≤ ∑ j : Fin r, (θ j) ^ 2 :=
    sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hsign : 0 ≤ Φ r θ
  · rw [abs_of_nonneg hsign]
    have hΦ_eq : Φ r θ = 1 - (2 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (1 - cos (θ j)) := by
      unfold Φ
      have hcard : (∑ _j : Fin r, (1 : ℝ)) = (r : ℝ) := by simp
      have hsum : ∑ j : Fin r, (1 - cos (θ j)) = (r : ℝ) - ∑ j : Fin r, cos (θ j) := by
        rw [sum_sub_distrib, hcard]
      rw [hsum]
      field_simp
      ring
    have hsum_ge : (2 / Real.pi ^ 2) * ∑ j : Fin r, (θ j) ^ 2 ≤
        ∑ j : Fin r, (1 - cos (θ j)) := by
      rw [mul_sum]
      exact sum_le_sum (fun j _ => one_sub_cos_ge (θ j) (hθ j))
    have hupper : Φ r θ ≤ 1 - (4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2 := by
      rw [hΦ_eq]
      have hmul : (2 / (2 * (r : ℝ) + 1)) * ((2 / Real.pi ^ 2) * ∑ j : Fin r, (θ j) ^ 2) ≤
          (2 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (1 - cos (θ j)) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hconst : (2 / (2 * (r : ℝ) + 1)) * ((2 / Real.pi ^ 2) * ∑ j : Fin r, (θ j) ^ 2) =
          (4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2 := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt pi_pos
        field_simp [ne_of_gt hden, hpi_ne]
        ring
      linarith
    have hexp1 : 1 - (4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2 ≤
        exp (-(4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2) := by
      have := add_one_le_exp (-(4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2)
      linarith
    have hc0_le : c0 r ≤ 4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2) := min_le_left _ _
    have hexp2 : exp (-(4 / ((2 * (r : ℝ) + 1) * Real.pi ^ 2)) * ∑ j : Fin r, (θ j) ^ 2) ≤
        exp (-c0 r * ∑ j : Fin r, (θ j) ^ 2) := by
      apply exp_le_exp.mpr
      nlinarith
    exact le_trans hupper (le_trans hexp1 hexp2)
  · push Not at hsign
    rw [abs_of_neg hsign]
    have hcos_ge : -(r : ℝ) ≤ ∑ j : Fin r, cos (θ j) := by
      have h1 : (∑ _j : Fin r, (-1 : ℝ)) = -(r : ℝ) := by simp
      rw [← h1]
      exact sum_le_sum (fun j _ => neg_one_le_cos (θ j))
    have hlower : -Φ r θ ≤ (2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1) := by
      unfold Φ
      rw [← neg_div, div_le_div_iff_of_pos_right hden]
      linarith
    have hsum_le : ∑ j : Fin r, (θ j) ^ 2 ≤ (r : ℝ) * Real.pi ^ 2 := by
      have h1 : (∑ _j : Fin r, Real.pi ^ 2) = (r : ℝ) * Real.pi ^ 2 := by simp
      rw [← h1]
      refine sum_le_sum (fun j _ => ?_)
      have := pow_le_pow_left₀ (abs_nonneg (θ j)) (hθ j) 2
      rwa [sq_abs] at this
    have hc0_le : c0 r ≤ -log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) / ((r : ℝ) * Real.pi ^ 2) :=
      min_le_right _ _
    have hc0_p : 0 ≤ c0 r := le_of_lt (c0_pos hr)
    have hlog_bound : c0 r * ∑ j : Fin r, (θ j) ^ 2 ≤
        -log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) := by
      have h1 : c0 r * ∑ j : Fin r, (θ j) ^ 2 ≤ c0 r * ((r : ℝ) * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hc0_p
      have h2 : c0 r * ((r : ℝ) * Real.pi ^ 2) ≤
          (-log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) / ((r : ℝ) * Real.pi ^ 2)) *
            ((r : ℝ) * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_right hc0_le (by positivity)
      have h3 : (-log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) / ((r : ℝ) * Real.pi ^ 2)) *
          ((r : ℝ) * Real.pi ^ 2) = -log ((2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1)) := by
        field_simp
      linarith
    have hnum_pos : 0 < (2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1) :=
      div_pos (by linarith) hden
    have hexp_ge : (2 * (r : ℝ) - 1) / (2 * (r : ℝ) + 1) ≤
        exp (-c0 r * ∑ j : Fin r, (θ j) ^ 2) := by
      rw [← exp_log hnum_pos]
      apply exp_le_exp.mpr
      linarith
    exact le_trans hlower hexp_ge

/-- Product of integrable 1D functions is integrable on `Fin r → ℝ`. -/
private lemma integrable_pi_prod_real (r : ℕ) (f : Fin r → ℝ → ℝ)
    (hf : ∀ j : Fin r, Integrable (f j) volume) :
    Integrable (fun u : Fin r → ℝ => ∏ j : Fin r, f j (u j)) volume := by
  have hvol : (volume : Measure (Fin r → ℝ)) = Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) := rfl
  rw [hvol]
  exact Integrable.fintype_prod hf

/-- `r`-dimensional Gaussian integral. -/
private lemma integral_gaussian_pi (r : ℕ) (a : ℝ) :
    ∫ u : Fin r → ℝ, exp (-a * ∑ j : Fin r, (u j) ^ 2) =
      (sqrt (Real.pi / a)) ^ r := by
  have hprod : (fun u : Fin r → ℝ => exp (-a * ∑ j : Fin r, (u j) ^ 2)) =
      (fun u : Fin r → ℝ => ∏ j : Fin r, exp (-a * (u j) ^ 2)) := by
    funext u
    rw [mul_sum, exp_sum]
  rw [hprod]
  have hvol : (volume : Measure (Fin r → ℝ)) = Measure.pi (fun _ : Fin r => (volume : Measure ℝ)) := rfl
  rw [hvol, integral_fintype_prod_eq_prod (fun _ : Fin r => fun x : ℝ => exp (-a * x ^ 2))]
  simp only [prod_const, card_univ, Fintype.card_fin, integral_gaussian]

/-- Helper: `q(y) = (if y = 0 then 1 else log(1 + y) / y) → 1` as `y → 0`. -/
private lemma tendsto_log_one_add_div :
    Tendsto (fun y : ℝ => if y = 0 then (1 : ℝ) else log (1 + y) / y) (𝓝 0) (𝓝 1) := by
  have hd : HasDerivAt (fun y : ℝ => log (1 + y)) 1 0 := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt log (1 : ℝ)⁻¹ (1 + 0) := by
      simpa using hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    have hcomp := h2.comp 0 h1
    simpa [Function.comp_def] using hcomp
  rw [hasDerivAt_iff_tendsto_slope] at hd
  rw [Metric.tendsto_nhdsWithin_nhds] at hd
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases hd ε hε with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [hε]
  · simp only [hy0, ↓reduceIte]
    have hmem : y ∈ ({0}ᶜ : Set ℝ) := hy0
    have := h hmem hy
    simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using this

/-- Helper: `n * (1 - cos (x / √n)) → x^2 / 2` as `n → ∞`. -/
private lemma tendsto_mul_one_sub_cos (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - cos ((sqrt n)⁻¹ * x))) atTop (𝓝 (x ^ 2 / 2)) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hsin_deriv : HasDerivAt sin 1 0 := by
      simpa using hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope] at hsin_deriv
    have harg : Tendsto (fun n : ℕ => (sqrt n)⁻¹ * (x / 2)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hsq : Tendsto (fun n : ℕ => (sqrt n)⁻¹) atTop (𝓝 0) :=
          Tendsto.inv_tendsto_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using hsq.mul_const (x / 2)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < sqrt n := sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        exact mul_ne_zero (inv_ne_zero (ne_of_gt hn')) (div_ne_zero hx two_ne_zero)
    have hlim1 : Tendsto (fun n : ℕ => sin ((sqrt n)⁻¹ * (x / 2)) /
        ((sqrt n)⁻¹ * (x / 2))) atTop (𝓝 1) := by
      simpa [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hsin_deriv.comp harg
    have hlim2 : Tendsto (fun n : ℕ => 2 * ((x / 2) * (sin ((sqrt n)⁻¹ * (x / 2)) /
        ((sqrt n)⁻¹ * (x / 2)))) ^ 2) atTop (𝓝 (x ^ 2 / 2)) := by
      have := ((hlim1.const_mul (x / 2)).pow 2).const_mul 2
      convert this using 1
      ring
    refine hlim2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : 1 - cos ((sqrt n)⁻¹ * x) =
        2 * sin ((sqrt n)⁻¹ * (x / 2)) ^ 2 := by
      have h1 := cos_two_mul ((sqrt n)⁻¹ * (x / 2))
      have h2 := sin_sq_add_cos_sq ((sqrt n)⁻¹ * (x / 2))
      have h3 : 2 * ((sqrt n)⁻¹ * (x / 2)) = (sqrt n)⁻¹ * x := by ring
      rw [h3] at h1
      linarith
    rw [hcos]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_ne : sqrt n ≠ 0 := ne_of_gt (sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    have hx2_ne : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    have hsq_sq : sqrt n ^ 2 = (n : ℝ) := sq_sqrt hn_nn
    field_simp [hsq_ne, hx2_ne]
    rw [hsq_sq]
    ring

/-- Rescaled integrand for Dominated Convergence. -/
private noncomputable def rescaledIntegrand (r n : ℕ) (u : Fin r → ℝ) : ℝ :=
  if n = 0 then 0
  else (cube r).indicator (fun θ => (Φ r θ) ^ n) ((sqrt n)⁻¹ • u)

/-- Pointwise convergence of `rescaledIntegrand r n u` to the Gaussian. -/
private lemma tendsto_rescaledIntegrand {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℝ) :
    Tendsto (fun n : ℕ => rescaledIntegrand r n u) atTop
      (𝓝 (exp (-(1 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (u j) ^ 2))) := by
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  let y : ℕ → ℝ := fun n => Φ r ((sqrt n)⁻¹ • u) - 1
  have hy_eq : ∀ n : ℕ,
      y n = -(2 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (1 - cos ((sqrt n)⁻¹ * u j)) := by
    intro n
    simp only [y, Φ, Pi.smul_apply, smul_eq_mul]
    have hcard : (∑ _j : Fin r, (1 : ℝ)) = (r : ℝ) := by simp
    have hsum : ∑ j : Fin r, (1 - cos ((sqrt n)⁻¹ * u j)) =
        (r : ℝ) - ∑ j : Fin r, cos ((sqrt n)⁻¹ * u j) := by
      rw [sum_sub_distrib, hcard]
    rw [hsum]
    field_simp
    ring
  have hny : Tendsto (fun n : ℕ => (n : ℝ) * y n) atTop
      (𝓝 (-(1 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (u j) ^ 2)) := by
    have hsum_lim : Tendsto (fun n : ℕ => ∑ j : Fin r, (n : ℝ) * (1 - cos ((sqrt n)⁻¹ * u j)))
        atTop (𝓝 (∑ j : Fin r, (u j) ^ 2 / 2)) :=
      tendsto_finsetSum univ (fun j _ => tendsto_mul_one_sub_cos (u j))
    have hmul_lim := hsum_lim.const_mul (-(2 / (2 * (r : ℝ) + 1)))
    have hrew : (fun n : ℕ => (n : ℝ) * y n) =
        (fun n : ℕ => -(2 / (2 * (r : ℝ) + 1)) *
          ∑ j : Fin r, (n : ℝ) * (1 - cos ((sqrt n)⁻¹ * u j))) := by
      funext n
      rw [hy_eq n, ← mul_assoc, mul_comm (n : ℝ), mul_assoc, mul_sum]
    rw [hrew]
    convert hmul_lim using 1
    rw [← sum_div]
    ring
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop tendsto_natCast_atTop_atTop
    have hmul := hinv.mul hny
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn']
  let q : ℝ → ℝ := fun t => if t = 0 then 1 else log (1 + t) / t
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * log (1 + y n)) atTop
      (𝓝 (-(1 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (u j) ^ 2)) := by
    have hq : Tendsto (fun n : ℕ => q (y n)) atTop (𝓝 1) :=
      tendsto_log_one_add_div.comp hy0
    have hmul := hny.mul hq
    rw [mul_one] at hmul
    refine hmul.congr (fun n => ?_)
    by_cases hyn : y n = 0
    · simp [q, hyn]
    · simp only [q, hyn, ↓reduceIte]
      field_simp [hyn]
  have hexp : Tendsto (fun n : ℕ => exp ((n : ℝ) * log (1 + y n))) atTop
      (𝓝 (exp (-(1 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (u j) ^ 2))) :=
    (continuous_exp.tendsto _).comp hlog
  refine hexp.congr' ?_
  have hpos_y : ∀ᶠ (n : ℕ) in atTop, 0 < 1 + y n := by
    have hlim : Tendsto (fun n : ℕ => 1 + y n) atTop (𝓝 1) := by
      simpa using hy0.const_add 1
    exact hlim.eventually (Ioi_mem_nhds zero_lt_one)
  have hmem_cube : ∀ᶠ (n : ℕ) in atTop, ((sqrt n)⁻¹ • u) ∈ cube r := by
    have hcoord : ∀ j : Fin r, ∀ᶠ (n : ℕ) in atTop, (sqrt n)⁻¹ * u j ∈ Set.Ioc (-Real.pi) Real.pi := by
      intro j
      have hlim : Tendsto (fun n : ℕ => (sqrt n)⁻¹ * u j) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ => (sqrt n)⁻¹) atTop (𝓝 0) :=
          Tendsto.inv_tendsto_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using hsq.mul_const (u j)
      have hopen : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by linarith [pi_pos]) pi_pos
      exact (hlim.eventually hopen).mono (fun n hn => Set.Ioo_subset_Ioc_self hn)
    have hall : ∀ᶠ (n : ℕ) in atTop, ∀ j : Fin r, (sqrt n)⁻¹ * u j ∈ Set.Ioc (-Real.pi) Real.pi :=
      eventually_all.mpr hcoord
    exact hall.mono (fun n hn j _ => by simpa [Pi.smul_apply, smul_eq_mul] using hn j)
  filter_upwards [eventually_ge_atTop 1, hpos_y, hmem_cube] with n hn hpy hmc
  have hn0 : n ≠ 0 := by omega
  simp only [rescaledIntegrand, hn0, ↓reduceIte, Set.indicator_of_mem hmc]
  have h1y : 1 + y n = Φ r ((sqrt n)⁻¹ • u) := by simp [y]
  rw [h1y] at hpy ⊢
  rw [← rpow_natCast, rpow_def_of_pos hpy, mul_comm]

/-- Rescaling identity: `∫ u, rescaledIntegrand r n u = (√n)^r * ∫ θ in cube r, (Φ r θ)^n` for `n ≥ 1`. -/
private lemma integral_rescaledIntegrand (r n : ℕ) (hn : 1 ≤ n) :
    ∫ u : Fin r → ℝ, rescaledIntegrand r n u =
      (sqrt n) ^ r * ∫ θ in cube r, (Φ r θ) ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hsq_pos : 0 < sqrt n := sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hcube_meas : MeasurableSet (cube r) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  simp only [rescaledIntegrand, hn0, ↓reduceIte]
  rw [Measure.integral_comp_smul]
  rw [Module.finrank_fin_fun]
  have hscale : |(((sqrt n)⁻¹ : ℝ) ^ r)⁻¹| = (sqrt n) ^ r := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [hscale, smul_eq_mul, integral_indicator hcube_meas]

/-- Limit of `(√n)^r * (T r n / (2 r + 1)^n)` via Dominated Convergence. -/
private lemma tendsto_normalized_T {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => (sqrt n) ^ r * ((T r n : ℝ) / (2 * (r : ℝ) + 1) ^ n)) atTop
      (𝓝 ((sqrt ((2 * (r : ℝ) + 1) * Real.pi)) ^ r / (2 * Real.pi) ^ r)) := by
  have hc0 : 0 < c0 r := c0_pos hr
  have hbound_int : Integrable (fun u : Fin r → ℝ => exp (-c0 r * ∑ j : Fin r, (u j) ^ 2)) volume := by
    have hprod : (fun u : Fin r → ℝ => exp (-c0 r * ∑ j : Fin r, (u j) ^ 2)) =
        (fun u : Fin r → ℝ => ∏ j : Fin r, exp (-c0 r * (u j) ^ 2)) := by
      funext u
      rw [mul_sum, exp_sum]
    rw [hprod]
    exact integrable_pi_prod_real r _ (fun _ => integrable_exp_neg_mul_sq hc0)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (rescaledIntegrand r n) volume := by
    intro n
    unfold rescaledIntegrand
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]
      exact aestronglyMeasurable_const
    · simp only [hn0, ↓reduceIte]
      have h1 : Measurable (fun θ : Fin r → ℝ => (cube r).indicator (fun θ => (Φ r θ) ^ n) θ) := by
        refine Measurable.indicator ?_ (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))
        have hc : Continuous (fun θ : Fin r → ℝ => (Φ r θ) ^ n) := by
          unfold Φ; fun_prop
        exact hc.measurable
      have h2 : Measurable (fun u : Fin r → ℝ => (sqrt n)⁻¹ • u) :=
        (continuous_const_smul _).measurable
      exact (h1.comp h2).aestronglyMeasurable
  have hdom : ∀ n : ℕ, ∀ᵐ u ∂volume,
      ‖rescaledIntegrand r n u‖ ≤ exp (-c0 r * ∑ j : Fin r, (u j) ^ 2) := by
    intro n
    refine ae_of_all _ (fun u => ?_)
    by_cases hn0 : n = 0
    · simp only [rescaledIntegrand, hn0, ↓reduceIte, norm_zero]
      exact le_of_lt (exp_pos _)
    · simp only [rescaledIntegrand, hn0, ↓reduceIte]
      by_cases hmem : ((sqrt n)⁻¹ • u) ∈ cube r
      · rw [Set.indicator_of_mem hmem, norm_eq_abs, abs_pow]
        have hθ : ∀ j : Fin r, |((sqrt n)⁻¹ • u) j| ≤ Real.pi := by
          intro j
          have hj := hmem j (Set.mem_univ j)
          rw [abs_le]
          exact ⟨le_of_lt hj.1, hj.2⟩
        have hstep := abs_Phi_le_exp hr ((sqrt n)⁻¹ • u) hθ
        calc |Φ r ((sqrt n)⁻¹ • u)| ^ n
            ≤ (exp (-c0 r * ∑ j : Fin r, (((sqrt n)⁻¹ • u) j) ^ 2)) ^ n :=
              pow_le_pow_left₀ (abs_nonneg _) hstep n
          _ = exp ((n : ℝ) * (-c0 r * ∑ j : Fin r, (((sqrt n)⁻¹ • u) j) ^ 2)) := by
              rw [← exp_nat_mul]
          _ = exp (-c0 r * ∑ j : Fin r, (u j) ^ 2) := by
              congr 1
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
              have hsq : ((sqrt n)⁻¹) ^ 2 = ((n : ℝ))⁻¹ := by
                rw [inv_pow, sq_sqrt (le_of_lt hn_pos)]
              have hsum : ∑ j : Fin r, (((sqrt n)⁻¹ • u) j) ^ 2 =
                  ((n : ℝ))⁻¹ * ∑ j : Fin r, (u j) ^ 2 := by
                simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hsq, ← mul_sum]
              rw [hsum]
              have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              field_simp [hn_ne]
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact le_of_lt (exp_pos _)
  have hpt : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ => rescaledIntegrand r n u) atTop
      (𝓝 (exp (-(1 / (2 * (r : ℝ) + 1)) * ∑ j : Fin r, (u j) ^ 2))) :=
    ae_of_all _ (tendsto_rescaledIntegrand hr)
  have hdct := tendsto_integral_of_dominated_convergence
    (fun u : Fin r → ℝ => exp (-c0 r * ∑ j : Fin r, (u j) ^ 2))
    hmeas hbound_int hdom hpt
  rw [integral_gaussian_pi r (1 / (2 * (r : ℝ) + 1))] at hdct
  have hgauss_eq : Real.pi / (1 / (2 * (r : ℝ) + 1)) = (2 * (r : ℝ) + 1) * Real.pi := by
    field_simp
  rw [hgauss_eq] at hdct
  have hmul := hdct.const_mul (1 / (2 * Real.pi) ^ r)
  have hlim_eq : (1 / (2 * Real.pi) ^ r) * (sqrt ((2 * (r : ℝ) + 1) * Real.pi)) ^ r =
      (sqrt ((2 * (r : ℝ) + 1) * Real.pi)) ^ r / (2 * Real.pi) ^ r := by ring
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_rescaledIntegrand r n hn, fourier_rep r n]
  ring

end OMA_A328718_Proof

open OMA.S_oeis_a328718 OMA_A328718_Proof Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a328718.main := by
  intro r hr
  have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < Real.pi := pi_pos
  have hC_pos : 0 < (sqrt ((2 * (r : ℝ) + 1) * Real.pi)) ^ r / (2 * Real.pi) ^ r := by
    positivity
  have hlim := tendsto_normalized_T hr
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := hlim.div_const ((sqrt ((2 * (r : ℝ) + 1) * Real.pi)) ^ r / (2 * Real.pi) ^ r)
    rw [div_self (ne_of_gt hC_pos)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow1 : (2 * (r : ℝ) + 1) ^ ((n : ℝ) + (r : ℝ) / 2) =
        (2 * (r : ℝ) + 1) ^ n * (sqrt (2 * (r : ℝ) + 1)) ^ r := by
      rw [rpow_add hden, rpow_natCast]
      congr 1
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (le_of_lt hden)]
      congr 1
      ring
    have hpow2 : (Real.pi * (n : ℝ)) ^ ((r : ℝ) / 2) =
        (sqrt Real.pi) ^ r * (sqrt n) ^ r := by
      rw [mul_rpow (le_of_lt hpi) (le_of_lt hn_pos)]
      congr 1 <;> (
        rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]
        congr 1; ring)
    have hsqrt_mul : sqrt ((2 * (r : ℝ) + 1) * Real.pi) =
        sqrt (2 * (r : ℝ) + 1) * sqrt Real.pi :=
      sqrt_mul (le_of_lt hden) Real.pi
    have hpi_sq : (2 * Real.pi) ^ r = (2 : ℝ) ^ r * ((sqrt Real.pi) ^ r) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, sq_sqrt (le_of_lt hpi)]
    simp only [Pi.div_apply]
    rw [hpow1, hpow2, hsqrt_mul, mul_pow, hpi_sq]
    have h1 : (sqrt Real.pi) ^ r ≠ 0 := by positivity
    have h2 : (sqrt (2 * (r : ℝ) + 1)) ^ r ≠ 0 := by positivity
    have h3 : (sqrt n) ^ r ≠ 0 := by positivity
    have h4 : (2 * (r : ℝ) + 1) ^ n ≠ 0 := by positivity
    have h5 : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnum_pos : 0 < (2 * (r : ℝ) + 1) ^ ((n : ℝ) + (r : ℝ) / 2) :=
      rpow_pos_of_pos hden _
    have hden_pos : 0 < (2 : ℝ) ^ r * (Real.pi * (n : ℝ)) ^ ((r : ℝ) / 2) :=
      mul_pos (by positivity) (rpow_pos_of_pos (mul_pos hpi hn_pos) _)
    exact ne_of_gt (div_pos hnum_pos hden_pos)

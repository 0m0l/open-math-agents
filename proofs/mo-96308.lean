import OMAStatements.S_mo_96308

open scoped BigOperators ContDiff Topology

namespace OMA.S_mo_96308

/-- Polynomial recurrence step for the `sin(1/t)` coefficient of `d/dt [exp(-c/t) (...)]`. -/
noncomputable def stepP (c : ℝ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (Polynomial.C c * P - P.derivative + Q)

/-- Polynomial recurrence step for the `cos(1/t)` coefficient of `d/dt [exp(-c/t) (...)]`. -/
noncomputable def stepQ (c : ℝ) (P Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (Polynomial.C c * Q - Q.derivative - P)

/-- Polynomial recurrence step for the constant term of `d/dt [exp(-c/t) (...)]`. -/
noncomputable def stepR (c : ℝ) (R : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (Polynomial.C c * R - R.derivative)

/-- Flat function family `exp(-c/t) * (P(1/t) sin(1/t) + Q(1/t) cos(1/t) + R(1/t))` for `t > 0`,
extended by `0` on `t ≤ 0`. -/
noncomputable def G (c : ℝ) (P Q R : Polynomial ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else Real.exp (-c * t⁻¹) *
    (P.eval t⁻¹ * Real.sin t⁻¹ + Q.eval t⁻¹ * Real.cos t⁻¹ + R.eval t⁻¹)

private lemma polynomial_abs_bound (S : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → |S.eval u| ≤ C * u ^ S.natDegree := by
  refine ⟨∑ i ∈ Finset.range (S.natDegree + 1), |S.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u hu => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (S.natDegree + 1), S.coeff i * u ^ i|
      ≤ ∑ i ∈ Finset.range (S.natDegree + 1), |S.coeff i * u ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (S.natDegree + 1), |S.coeff i| * u ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hu)]
    _ ≤ ∑ i ∈ Finset.range (S.natDegree + 1), |S.coeff i| * u ^ S.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_right₀ hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range (S.natDegree + 1), |S.coeff i|) * u ^ S.natDegree := by
        rw [← Finset.sum_mul]

private lemma hasDerivAt_eval_inv (S : Polynomial ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => S.eval x⁻¹) (-(t⁻¹ ^ 2) * S.derivative.eval t⁻¹) t :=
  ((S.hasDerivAt t⁻¹).comp t (hasDerivAt_inv ht)).congr_deriv (by rw [inv_pow]; ring)

private lemma hasDerivAt_G {c : ℝ} (hc : 0 < c) (P Q R : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (G c P Q R) (G c (stepP c P Q) (stepQ c P Q) (stepR c R) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : G c P Q R =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun x hx => by
        simp [G, le_of_lt (Set.mem_Iio.mp hx)]
    rw [show G c (stepP c P Q) (stepQ c P Q) (stepR c R) t = 0 by simp [G, le_of_lt ht]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have h0 : G c P Q R 0 = 0 := by simp [G]
    have hstep0 : G c (stepP c P Q) (stepQ c P Q) (stepR c R) 0 = 0 := by simp [G]
    rw [hstep0]
    have hIic : HasDerivWithinAt (G c P Q R) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq ?_ h0
      exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by
        simp [G, Set.mem_Iic.mp hx]
    have h_tend_slope : Filter.Tendsto (slope (G c P Q R) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      obtain ⟨CP, hCP0, hCP⟩ := polynomial_abs_bound P
      obtain ⟨CQ, hCQ0, hCQ⟩ := polynomial_abs_bound Q
      obtain ⟨CR, hCR0, hCR⟩ := polynomial_abs_bound R
      let N : ℕ := max P.natDegree (max Q.natDegree R.natDegree) + 1
      let M : ℝ := (CP + CQ + CR) / c ^ N
      have h_upper : ∀ᶠ x in 𝓝[>] (0 : ℝ),
          ‖slope (G c P Q R) 0 x‖ ≤ M * ((c * x⁻¹) ^ N * Real.exp (-(c * x⁻¹))) := by
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
          Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr one_pos)))
        refine Filter.eventually_of_mem hIoo fun x hx => ?_
        have hx0 : 0 < x := hx.1
        have hu : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx.2.le
        have hu0 : 0 ≤ x⁻¹ := zero_le_one.trans hu
        rw [slope_def_field, sub_zero, h0, sub_zero, Real.norm_eq_abs, abs_div,
          abs_of_pos hx0, div_eq_inv_mul]
        simp only [G, if_neg (not_le.mpr hx0)]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have htri : |P.eval x⁻¹ * Real.sin x⁻¹ + Q.eval x⁻¹ * Real.cos x⁻¹ + R.eval x⁻¹| ≤
            (CP + CQ + CR) * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by
          have hP' : |P.eval x⁻¹ * Real.sin x⁻¹| ≤
              CP * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by
            rw [abs_mul]
            calc |P.eval x⁻¹| * |Real.sin x⁻¹|
                ≤ (CP * x⁻¹ ^ P.natDegree) * 1 :=
                  mul_le_mul (hCP x⁻¹ hu) (Real.abs_sin_le_one _) (abs_nonneg _)
                    (mul_nonneg hCP0 (pow_nonneg hu0 _))
              _ ≤ CP * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hu (le_max_left _ _)) hCP0
          have hQ' : |Q.eval x⁻¹ * Real.cos x⁻¹| ≤
              CQ * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by
            rw [abs_mul]
            calc |Q.eval x⁻¹| * |Real.cos x⁻¹|
                ≤ (CQ * x⁻¹ ^ Q.natDegree) * 1 :=
                  mul_le_mul (hCQ x⁻¹ hu) (Real.abs_cos_le_one _) (abs_nonneg _)
                    (mul_nonneg hCQ0 (pow_nonneg hu0 _))
              _ ≤ CQ * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hu (le_trans (le_max_left _ _) (le_max_right _ _))) hCQ0
          have hR' : |R.eval x⁻¹| ≤
              CR * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) :=
            (hCR x⁻¹ hu).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hu (le_trans (le_max_right _ _) (le_max_right _ _))) hCR0)
          calc |P.eval x⁻¹ * Real.sin x⁻¹ + Q.eval x⁻¹ * Real.cos x⁻¹ + R.eval x⁻¹|
              ≤ |P.eval x⁻¹ * Real.sin x⁻¹ + Q.eval x⁻¹ * Real.cos x⁻¹| + |R.eval x⁻¹| :=
                abs_add_le _ _
            _ ≤ (|P.eval x⁻¹ * Real.sin x⁻¹| + |Q.eval x⁻¹ * Real.cos x⁻¹|) + |R.eval x⁻¹| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ ≤ (CP * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) +
                  CQ * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree)) +
                  CR * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by gcongr
            _ = (CP + CQ + CR) * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree) := by ring
        calc x⁻¹ * (Real.exp (-c * x⁻¹) *
              |P.eval x⁻¹ * Real.sin x⁻¹ + Q.eval x⁻¹ * Real.cos x⁻¹ + R.eval x⁻¹|)
            ≤ x⁻¹ * (Real.exp (-c * x⁻¹) *
                ((CP + CQ + CR) * x⁻¹ ^ max P.natDegree (max Q.natDegree R.natDegree))) := by
              gcongr
          _ = M * ((c * x⁻¹) ^ N * Real.exp (-(c * x⁻¹))) := by
              simp only [M, N, pow_succ, mul_pow, neg_mul]
              field_simp [hc.ne']
      have h_tend : Filter.Tendsto (fun x : ℝ => M * ((c * x⁻¹) ^ N * Real.exp (-(c * x⁻¹))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have harg : Filter.Tendsto (fun x : ℝ => c * x⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
        have hmain := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp harg
        simpa using (tendsto_const_nhds.mul hmain :
          Filter.Tendsto (fun x : ℝ => M * ((c * x⁻¹) ^ N * Real.exp (-(c * x⁻¹))))
            (𝓝[>] 0) (𝓝 (M * 0)))
      exact squeeze_zero_norm' h_upper h_tend
    have hIci : HasDerivWithinAt (G c P Q R) 0 (Set.Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hdiff_set : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
        ext x; simp [lt_iff_le_and_ne, ne_comm]
      rw [hdiff_set]
      exact h_tend_slope
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have ht0 : t ≠ 0 := ht.ne'
    have he : HasDerivAt (fun x : ℝ => Real.exp (-c * x⁻¹))
        (c * t⁻¹ ^ 2 * Real.exp (-c * t⁻¹)) t :=
      (((hasDerivAt_inv ht0).const_mul (-c)).exp).congr_deriv (by field_simp [ht0])
    have hP := hasDerivAt_eval_inv P ht0
    have hQ := hasDerivAt_eval_inv Q ht0
    have hR := hasDerivAt_eval_inv R ht0
    have hsin : HasDerivAt (fun x : ℝ => Real.sin x⁻¹) (-(t⁻¹ ^ 2) * Real.cos t⁻¹) t :=
      ((Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht0)).congr_deriv (by rw [inv_pow]; ring)
    have hcos : HasDerivAt (fun x : ℝ => Real.cos x⁻¹) (t⁻¹ ^ 2 * Real.sin t⁻¹) t :=
      ((Real.hasDerivAt_cos t⁻¹).comp t (hasDerivAt_inv ht0)).congr_deriv (by rw [inv_pow]; ring)
    have hprod := he.mul (((hP.mul hsin).add (hQ.mul hcos)).add hR)
    have h_ev : G c P Q R =ᶠ[𝓝 t] fun x =>
        Real.exp (-c * x⁻¹) * (P.eval x⁻¹ * Real.sin x⁻¹ + Q.eval x⁻¹ * Real.cos x⁻¹ + R.eval x⁻¹) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun x hx => by
        simp [G, not_le.mpr (Set.mem_Ioi.mp hx)]
    refine (hprod.congr_of_eventuallyEq h_ev).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    simp only [G, if_neg (not_le.mpr ht), stepP, stepQ, stepR, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C]
    ring

private lemma contDiff_G {c : ℝ} (hc : 0 < c) (P Q R : Polynomial ℝ) :
    ContDiff ℝ ∞ (G c P Q R) := by
  have hdiff : ∀ P' Q' R' : Polynomial ℝ, Differentiable ℝ (G c P' Q' R') :=
    fun P' Q' R' t => (hasDerivAt_G hc P' Q' R' t).differentiableAt
  have hderiv : ∀ P' Q' R' : Polynomial ℝ,
      deriv (G c P' Q' R') = G c (stepP c P' Q') (stepQ c P' Q') (stepR c R') :=
    fun P' Q' R' => funext fun t => (hasDerivAt_G hc P' Q' R' t).deriv
  have hnat : ∀ (n : ℕ) (P' Q' R' : Polynomial ℝ), ContDiff ℝ n (G c P' Q' R') := by
    intro n
    induction n with
    | zero =>
      intro P' Q' R'
      exact contDiff_zero.mpr (hdiff P' Q' R').continuous
    | succ n ih =>
      intro P' Q' R'
      exact (contDiff_succ_iff_deriv (n := (n : WithTop ℕ∞))).mpr
        ⟨hdiff P' Q' R', by simp, by rw [hderiv]; exact ih _ _ _⟩
  rw [contDiff_infty]
  exact fun n => hnat n P Q R

/-- Real oscillatory flat function `a(t) = exp(-1/t) * sin(1/t)` for `t > 0`, `0` for `t ≤ 0`. -/
noncomputable def aFn : ℝ → ℝ := G 1 1 0 0

/-- Positive flat function `b(t) = exp(-2/t)` for `t > 0`, `0` for `t ≤ 0`. -/
noncomputable def bFn : ℝ → ℝ := G 2 0 0 1

private lemma contDiff_aFn : ContDiff ℝ ∞ aFn := contDiff_G zero_lt_one 1 0 0
private lemma contDiff_bFn : ContDiff ℝ ∞ bFn := contDiff_G two_pos 0 0 1

private lemma bFn_eq {t : ℝ} (ht : 0 < t) : bFn t = Real.exp (-2 * t⁻¹) := by
  simp [bFn, G, not_le.mpr ht]

private lemma bFn_pos {t : ℝ} (ht : 0 < t) : 0 < bFn t := by
  rw [bFn_eq ht]
  exact Real.exp_pos _

private lemma aFn_tk (k : ℕ) (_hk : 1 ≤ k) : aFn (((k : ℝ) * Real.pi)⁻¹) = 0 := by
  simp [aFn, G, Real.sin_nat_mul_pi]

private lemma deriv_aFn_tk (k : ℕ) (hk : 1 ≤ k) :
    deriv aFn (((k : ℝ) * Real.pi)⁻¹) =
      -((k : ℝ) * Real.pi) ^ 2 * (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * Real.pi)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have htk_pos : 0 < ((k : ℝ) * Real.pi)⁻¹ := inv_pos.mpr hk_pos
  have hd := (hasDerivAt_G zero_lt_one (1 : Polynomial ℝ) 0 0 (((k : ℝ) * Real.pi)⁻¹)).deriv
  change deriv (G 1 1 0 0) (((k : ℝ) * Real.pi)⁻¹) = _
  rw [hd]
  simp only [G, if_neg (not_le.mpr htk_pos), stepP, stepQ, stepR, inv_inv,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero,
    Polynomial.derivative_one, Polynomial.derivative_zero]
  rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  ring

noncomputable def sFn (t : ℝ) : ℝ := (aFn t) ^ 2 + (bFn t) ^ 2
noncomputable def rFn (t : ℝ) : ℝ := Real.sqrt (sFn t)
noncomputable def dFn (t : ℝ) : ℝ := 1 + sFn t

private lemma contDiff_sFn : ContDiff ℝ ∞ sFn :=
  (contDiff_aFn.pow 2).add (contDiff_bFn.pow 2)

private lemma contDiff_dFn : ContDiff ℝ ∞ dFn :=
  contDiff_const.add contDiff_sFn

private lemma sFn_pos {t : ℝ} (ht : 0 < t) : 0 < sFn t :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (bFn_pos ht))

private lemma rFn_pos {t : ℝ} (ht : 0 < t) : 0 < rFn t :=
  Real.sqrt_pos.mpr (sFn_pos ht)

private lemma rFn_sq (t : ℝ) : (rFn t) ^ 2 = sFn t :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma one_le_dFn (t : ℝ) : 1 ≤ dFn t := by
  unfold dFn sFn
  linarith [sq_nonneg (aFn t), sq_nonneg (bFn t)]

private lemma dFn_pos (t : ℝ) : 0 < dFn t := by linarith [one_le_dFn t]

/-- Explicit `C^∞` `2 × 2` unitary matrix family `U(t) = (I + i H(t)) (I - i H(t))⁻¹`. -/
noncomputable def counterU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(((1 - sFn t) / dFn t : ℝ) : ℂ) + (((2 * aFn t) / dFn t : ℝ) : ℂ) * Complex.I,
      (((2 * bFn t) / dFn t : ℝ) : ℂ) * Complex.I],
    ![(((2 * bFn t) / dFn t : ℝ) : ℂ) * Complex.I,
      (((1 - sFn t) / dFn t : ℝ) : ℂ) - (((2 * aFn t) / dFn t : ℝ) : ℂ) * Complex.I]]

private lemma counterU_unitary (t : ℝ) : counterU t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hd : (dFn t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dFn_pos t).ne'
  have hd' : (dFn t : ℂ) = 1 + (sFn t : ℂ) := by simp [dFn]
  have hs' : (sFn t : ℂ) = (aFn t : ℂ) ^ 2 + (bFn t : ℂ) ^ 2 := by simp [sFn]
  have h00 : counterU t 0 0 =
      (((1 - sFn t) / dFn t : ℝ) : ℂ) + (((2 * aFn t) / dFn t : ℝ) : ℂ) * Complex.I := rfl
  have h01 : counterU t 0 1 = (((2 * bFn t) / dFn t : ℝ) : ℂ) * Complex.I := rfl
  have h10 : counterU t 1 0 = (((2 * bFn t) / dFn t : ℝ) : ℂ) * Complex.I := rfl
  have h11 : counterU t 1 1 =
      (((1 - sFn t) / dFn t : ℝ) : ℂ) - (((2 * aFn t) / dFn t : ℝ) : ℂ) * Complex.I := rfl
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.star_apply, Matrix.one_apply]
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
  · simp only [h00, h01, h10, Complex.star_def, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, if_true]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hd]
    rw [hd', hs']
    linear_combination -4 * (aFn t : ℂ) ^ 2 * Complex.I_sq - 4 * (bFn t : ℂ) ^ 2 * Complex.I_sq
  · simp only [h00, h01, h10, h11, Complex.star_def, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    simp only [if_neg (show (0 : Fin 2) ≠ 1 by decide)]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hd]
    ring
  · simp only [h00, h01, h10, h11, Complex.star_def, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hd]
    ring
  · simp only [h01, h10, h11, Complex.star_def, map_sub, map_mul, Complex.conj_I,
      Complex.conj_ofReal, if_true]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hd]
    rw [hd', hs']
    linear_combination -4 * (aFn t : ℂ) ^ 2 * Complex.I_sq - 4 * (bFn t : ℂ) ^ 2 * Complex.I_sq

private lemma counterU_smooth (i j : Fin 2) : ContDiff ℝ ∞ (fun t : ℝ => counterU t i j) := by
  have hd : ∀ t : ℝ, dFn t ≠ 0 := fun t => (dFn_pos t).ne'
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (((1 - sFn t) / dFn t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_sFn).div contDiff_dFn hd)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (((2 * aFn t) / dFn t : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_aFn).div contDiff_dFn hd)).mul
      contDiff_const
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (((2 * bFn t) / dFn t : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_bFn).div contDiff_dFn hd)).mul
      contDiff_const
  fin_cases i <;> fin_cases j <;>
  · simp only [counterU]
    first | exact h1.add h2 | exact h1.sub h2 | exact h3

noncomputable def μPlus (t : ℝ) : ℂ :=
  (((1 - sFn t) / dFn t : ℝ) : ℂ) + (((2 * rFn t) / dFn t : ℝ) : ℂ) * Complex.I

noncomputable def μMinus (t : ℝ) : ℂ :=
  (((1 - sFn t) / dFn t : ℝ) : ℂ) - (((2 * rFn t) / dFn t : ℝ) : ℂ) * Complex.I

private lemma counterU_charpoly (t : ℝ) :
    (counterU t).charpoly =
      (Polynomial.X - Polynomial.C (μPlus t)) * (Polynomial.X - Polynomial.C (μMinus t)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, ite_true, ite_false,
    Fin.isValue, zero_ne_one, one_ne_zero]
  have hd : (dFn t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dFn_pos t).ne'
  have hr2 : (rFn t : ℂ) ^ 2 = (aFn t : ℂ) ^ 2 + (bFn t : ℂ) ^ 2 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (rFn_sq t)
    simpa [sFn] using h
  have hquad : ∀ A B : ℂ, (Polynomial.X - Polynomial.C A) * (Polynomial.X - Polynomial.C B) =
      Polynomial.X ^ 2 - Polynomial.C (A + B) * Polynomial.X + Polynomial.C (A * B) := by
    intro A B; simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  have hleft :
      ((Polynomial.X - Polynomial.C (counterU t 0 0)) *
          (Polynomial.X - Polynomial.C (counterU t 1 1)) -
        (0 - Polynomial.C (counterU t 0 1)) * (0 - Polynomial.C (counterU t 1 0))) =
      Polynomial.X ^ 2 - Polynomial.C (counterU t 0 0 + counterU t 1 1) * Polynomial.X +
        Polynomial.C (counterU t 0 0 * counterU t 1 1 - counterU t 0 1 * counterU t 1 0) := by
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]; ring
  change (Polynomial.X - Polynomial.C (counterU t 0 0)) *
      (Polynomial.X - Polynomial.C (counterU t 1 1)) -
    (0 - Polynomial.C (counterU t 0 1)) * (0 - Polynomial.C (counterU t 1 0)) = _
  rw [hleft, hquad]
  have htr : counterU t 0 0 + counterU t 1 1 = μPlus t + μMinus t := by
    simp only [counterU, μPlus, μMinus, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet : counterU t 0 0 * counterU t 1 1 - counterU t 0 1 * counterU t 1 0 =
      μPlus t * μMinus t := by
    simp only [counterU, μPlus, μMinus, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hd]
    linear_combination 4 * Complex.I ^ 2 * hr2
  rw [htr, hdet]

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma contDiffAt_two_continuousAt_second_deriv {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {t : ℝ} (ht : t ∈ U) :
    ContinuousAt (deriv (deriv h)) t := by
  have hat : ContDiffAt ℝ 2 h t := (hh.contDiffAt (hU.mem_nhds ht)).of_le two_le_infty
  have hf1 : ContDiffAt ℝ 1 (fun x => fderiv ℝ h x) t :=
    hat.fderiv_right (m := 1) (by norm_num)
  have hd1 : ContDiffAt ℝ 1 (deriv h) t := by
    have hfun : deriv h = fun x => (fderiv ℝ h x) (1 : ℝ) := by
      ext x; exact (fderiv_apply_one_eq_deriv).symm
    rw [hfun]
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).contDiffAt).comp t hf1
  have hf2 : ContDiffAt ℝ 0 (fun x => fderiv ℝ (deriv h) x) t :=
    hd1.fderiv_right (m := 0) (by norm_num)
  have hfun2 : deriv (deriv h) = fun x => (fderiv ℝ (deriv h) x) (1 : ℝ) := by
    ext x; exact (fderiv_apply_one_eq_deriv).symm
  rw [hfun2]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp hf2.continuousAt

private lemma second_deriv_rFn_tk (k : ℕ) (hk : 1 ≤ k) :
    deriv (deriv rFn) (((k : ℝ) * Real.pi)⁻¹) =
      ((k : ℝ) * Real.pi) ^ 4 + deriv (deriv bFn) (((k : ℝ) * Real.pi)⁻¹) := by
  let tk : ℝ := ((k : ℝ) * Real.pi)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have htk_pos : 0 < tk := inv_pos.mpr hk_pos
  have hr_on : ContDiffOn ℝ ∞ rFn (Set.Ioi 0) :=
    (contDiff_sFn.contDiffOn (s := Set.Ioi (0 : ℝ))).sqrt fun t ht => (sFn_pos ht).ne'
  have hr_smooth : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ ∞ rFn t := fun t ht =>
    hr_on.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hr_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ rFn t := fun t ht =>
    ((hr_smooth t ht).of_le one_le_infty).differentiableAt (by norm_num)
  have hdr_contDiff : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 1 (deriv rFn) t := by
    intro t ht
    have h2 : ContDiffAt ℝ 2 rFn t := (hr_smooth t ht).of_le two_le_infty
    have hf1 := h2.fderiv_right (m := 1) (by norm_num)
    have hfun : deriv rFn = fun x => (fderiv ℝ rFn x) (1 : ℝ) := by
      ext x; exact (fderiv_apply_one_eq_deriv).symm
    rw [hfun]
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).contDiffAt).comp t hf1
  have hdr_diff : DifferentiableAt ℝ (deriv rFn) tk :=
    (hdr_contDiff tk htk_pos).differentiableAt (by norm_num)
  have ha_diff : ∀ t : ℝ, DifferentiableAt ℝ aFn t :=
    (contDiff_infty_iff_deriv.mp contDiff_aFn).1
  have hb_diff : ∀ t : ℝ, DifferentiableAt ℝ bFn t :=
    (contDiff_infty_iff_deriv.mp contDiff_bFn).1
  have hda_diff : DifferentiableAt ℝ (deriv aFn) tk :=
    ((contDiff_infty_iff_deriv.mp contDiff_aFn).2.differentiable (by simp)) tk
  have hdb_diff : DifferentiableAt ℝ (deriv bFn) tk :=
    ((contDiff_infty_iff_deriv.mp contDiff_bFn).2.differentiable (by simp)) tk
  have hprod_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      rFn t * deriv rFn t = aFn t * deriv aFn t + bFn t * deriv bFn t := by
    intro t ht
    have hlhs : HasDerivAt (fun x => rFn x * rFn x) (2 * rFn t * deriv rFn t) t :=
      ((hr_diff t ht).hasDerivAt.mul (hr_diff t ht).hasDerivAt).congr_deriv (by ring)
    have hrhs : HasDerivAt (fun x => aFn x * aFn x + bFn x * bFn x)
        (2 * aFn t * deriv aFn t + 2 * bFn t * deriv bFn t) t :=
      (((ha_diff t).hasDerivAt.mul (ha_diff t).hasDerivAt).add
        ((hb_diff t).hasDerivAt.mul (hb_diff t).hasDerivAt)).congr_deriv (by ring)
    have heq : (fun x => rFn x * rFn x) = fun x => aFn x * aFn x + bFn x * bFn x := by
      ext x; simp_rw [← sq]; exact rFn_sq x
    rw [heq] at hlhs
    have h2 : 2 * rFn t * deriv rFn t = 2 * aFn t * deriv aFn t + 2 * bFn t * deriv bFn t :=
      hlhs.unique hrhs
    linarith
  have hev : (fun t => rFn t * deriv rFn t) =ᶠ[𝓝 tk] fun t => aFn t * deriv aFn t + bFn t * deriv bFn t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds htk_pos) hprod_eq
  have hl1 : HasDerivAt (fun t => rFn t * deriv rFn t)
      (deriv rFn tk * deriv rFn tk + rFn tk * deriv (deriv rFn) tk) tk :=
    (hr_diff tk htk_pos).hasDerivAt.mul hdr_diff.hasDerivAt
  have hr1 : HasDerivAt (fun t => aFn t * deriv aFn t + bFn t * deriv bFn t)
      ((deriv aFn tk * deriv aFn tk + aFn tk * deriv (deriv aFn) tk) +
        (deriv bFn tk * deriv bFn tk + bFn tk * deriv (deriv bFn) tk)) tk :=
    ((ha_diff tk).hasDerivAt.mul hda_diff.hasDerivAt).add
      ((hb_diff tk).hasDerivAt.mul hdb_diff.hasDerivAt)
  have h2eq : deriv rFn tk * deriv rFn tk + rFn tk * deriv (deriv rFn) tk =
      (deriv aFn tk * deriv aFn tk + aFn tk * deriv (deriv aFn) tk) +
        (deriv bFn tk * deriv bFn tk + bFn tk * deriv (deriv bFn) tk) :=
    (hl1.congr_of_eventuallyEq hev.symm).unique hr1
  have ha0 : aFn tk = 0 := aFn_tk k hk
  have hr_eq_b : rFn tk = bFn tk := by
    dsimp only [rFn, sFn]
    rw [ha0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (bFn_pos htk_pos).le]
  have hdr_eq_db : deriv rFn tk = deriv bFn tk := by
    have h := hprod_eq tk htk_pos
    rw [ha0, zero_mul, zero_add, hr_eq_b] at h
    exact mul_left_cancel₀ (bFn_pos htk_pos).ne' h
  rw [ha0, zero_mul, add_zero, hr_eq_b, hdr_eq_db] at h2eq
  have hmul_b : bFn tk * deriv (deriv rFn) tk =
      (deriv aFn tk) ^ 2 + bFn tk * deriv (deriv bFn) tk := by
    linarith [show deriv aFn tk * deriv aFn tk = (deriv aFn tk) ^ 2 by ring]
  have hratio : (deriv aFn tk) ^ 2 / bFn tk = ((k : ℝ) * Real.pi) ^ 4 := by
    rw [deriv_aFn_tk k hk, bFn_eq htk_pos]
    change ((-((k : ℝ) * Real.pi) ^ 2 * (-1 : ℝ) ^ k * Real.exp (-((k : ℝ) * Real.pi))) ^ 2) /
      Real.exp (-2 * tk⁻¹) = _
    have htk_inv : tk⁻¹ = (k : ℝ) * Real.pi := inv_inv _
    rw [htk_inv, mul_pow, mul_pow, neg_sq, show ((-1 : ℝ) ^ k) ^ 2 = 1 by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]]
    rw [show (Real.exp (-((k : ℝ) * Real.pi))) ^ 2 = Real.exp (-2 * ((k : ℝ) * Real.pi)) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    field_simp [(Real.exp_pos _).ne']
  have hfin : deriv (deriv rFn) tk = (deriv aFn tk) ^ 2 / bFn tk + deriv (deriv bFn) tk := by
    field_simp [(bFn_pos htk_pos).ne']
    linarith
  rw [hfin, hratio]

private lemma no_local_smooth_at_zero (U₀ : Set ℝ) (hU₀ : U₀ ∈ 𝓝 (0 : ℝ))
    (θ : Fin 2 → ℝ → ℝ)
    (hcont : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (θ k t : ℂ))) U₀)
    (hpoly : ∀ t ∈ U₀, (counterU t).charpoly =
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (θ k t : ℂ))))) :
    False := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU₀
  let μ : ℝ → ℂ := fun t => Complex.exp (Complex.I * (θ 0 t : ℂ))
  let g : ℝ → ℝ := fun t => (μ t).im
  have hg_contDiff : ContDiffOn ℝ ∞ g (Metric.ball 0 ε) :=
    Complex.imCLM.contDiff.comp_contDiffOn ((hcont 0).mono hball)
  have hg_cont : ContinuousOn g (Set.Ioo 0 ε) :=
    hg_contDiff.continuousOn.mono fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
  have hg_eq_or : ∀ t ∈ Set.Ioo 0 ε,
      g t = 2 * rFn t / dFn t ∨ g t = -(2 * rFn t / dFn t) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    have hpt := hpoly t (hball ht_ball)
    rw [counterU_charpoly t, Fin.prod_univ_two] at hpt
    have hev := congrArg (Polynomial.eval (μ t)) hpt
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have h0 : μ t - Complex.exp (Complex.I * (θ 0 t : ℂ)) = 0 := sub_self _
    rw [h0, zero_mul] at hev
    rcases mul_eq_zero.mp hev with h | h
    · left
      have hμ : μ t = μPlus t := sub_eq_zero.mp h
      have him := congrArg Complex.im hμ
      simpa [g, μPlus] using him
    · right
      have hμ : μ t = μMinus t := sub_eq_zero.mp h
      have him := congrArg Complex.im hμ
      simpa [g, μMinus] using him
  have hg_ne : ∀ t ∈ Set.Ioo 0 ε, g t ≠ 0 := by
    intro t ht
    have hpos : 0 < 2 * rFn t / dFn t := div_pos (mul_pos two_pos (rFn_pos ht.1)) (dFn_pos t)
    rcases hg_eq_or t ht with h | h <;> rw [h] <;> linarith
  let t₁ : ℝ := min (ε / 2) 1
  have ht₁_mem : t₁ ∈ Set.Ioo 0 ε := by
    refine ⟨lt_min (by positivity) one_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hconst_sign : (∀ t ∈ Set.Ioo 0 ε, 0 < g t) ∨ (∀ t ∈ Set.Ioo 0 ε, g t < 0) := by
    rcases lt_or_gt_of_ne (hg_ne t₁ ht₁_mem) with hneg | hpos
    · right
      intro t ht
      by_contra hle
      have hgt : 0 < g t := lt_of_le_of_ne (not_lt.mp hle) (hg_ne t ht).symm
      rcases le_total t₁ t with hle_t | hge_t
      · have him := intermediate_value_Icc hle_t
          (hg_cont.mono fun x hx => ⟨lt_of_lt_of_le ht₁_mem.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩)
        obtain ⟨c, hc_mem, hc0⟩ := him ⟨hneg.le, hgt.le⟩
        exact hg_ne c ⟨lt_of_lt_of_le ht₁_mem.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht.2⟩ hc0
      · have him := intermediate_value_Icc' hge_t
          (hg_cont.mono fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht₁_mem.2⟩)
        obtain ⟨c, hc_mem, hc0⟩ := him ⟨hneg.le, hgt.le⟩
        exact hg_ne c ⟨lt_of_lt_of_le ht.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht₁_mem.2⟩ hc0
    · left
      intro t ht
      by_contra hle
      have hlt : g t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hg_ne t ht)
      rcases le_total t₁ t with hle_t | hge_t
      · have him := intermediate_value_Icc' hle_t
          (hg_cont.mono fun x hx => ⟨lt_of_lt_of_le ht₁_mem.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩)
        obtain ⟨c, hc_mem, hc0⟩ := him ⟨hlt.le, hpos.le⟩
        exact hg_ne c ⟨lt_of_lt_of_le ht₁_mem.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht.2⟩ hc0
      · have him := intermediate_value_Icc hge_t
          (hg_cont.mono fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht₁_mem.2⟩)
        obtain ⟨c, hc_mem, hc0⟩ := him ⟨hlt.le, hpos.le⟩
        exact hg_ne c ⟨lt_of_lt_of_le ht.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 ht₁_mem.2⟩ hc0
  let sgn : ℝ := if 0 < g t₁ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let h : ℝ → ℝ := fun t => sgn * g t * dFn t
  have hh_smooth : ContDiffOn ℝ ∞ h (Metric.ball 0 ε) :=
    ((contDiffOn_const.mul hg_contDiff).mul contDiff_dFn.contDiffOn)
  have hh_eq_r : ∀ t ∈ Set.Ioo 0 ε, h t = rFn t := by
    intro t ht
    have hd_ne : dFn t ≠ 0 := (dFn_pos t).ne'
    have hpos_r : 0 < 2 * rFn t / dFn t := div_pos (mul_pos two_pos (rFn_pos ht.1)) (dFn_pos t)
    rcases hconst_sign with hpos_g | hneg_g
    · have hgt : 0 < g t := hpos_g t ht
      have hsgn : sgn = 1 / 2 := if_pos (hpos_g t₁ ht₁_mem)
      rcases hg_eq_or t ht with heq | heq
      · dsimp only [h]; rw [hsgn, heq]; field_simp [hd_ne]
      · exfalso; linarith
    · have hlt : g t < 0 := hneg_g t ht
      have hsgn : sgn = -(1 / 2) := if_neg (not_lt.mpr (hneg_g t₁ ht₁_mem).le)
      rcases hg_eq_or t ht with heq | heq
      · exfalso; linarith
      · dsimp only [h]; rw [hsgn, heq]; field_simp [hd_ne]
  have hh_dd_cont : ContinuousOn (deriv (deriv h)) (Set.Icc 0 (ε / 2)) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    exact (contDiffAt_two_continuousAt_second_deriv Metric.isOpen_ball hh_smooth ht_ball).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hh_dd_cont
  have hb_dd_cont : ContinuousOn (deriv (deriv bFn)) (Set.Icc (0 : ℝ) 1) :=
    ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp contDiff_bFn).2).2).continuous.continuousOn
  obtain ⟨mb, hmb⟩ := isCompact_Icc.bddBelow_image hb_dd_cont
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (max 1 (2 / (ε * Real.pi))) ((max 0 (M - mb) + 1) / Real.pi ^ 4))
  have hk_ge1 : 1 ≤ k := by
    have : (1 : ℝ) < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk_gt
    exact_mod_cast this.le
  let tk : ℝ := ((k : ℝ) * Real.pi)⁻¹
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk_ge1) Real.pi_pos
  have htk_pos : 0 < tk := inv_pos.mpr hk_pos
  have htk_lt_eps : tk < ε / 2 := by
    have hk_gt2 : 2 / (ε * Real.pi) < k :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk_gt
    have hk_mul : 2 < (k : ℝ) * Real.pi * ε := by
      have := (div_lt_iff₀ (mul_pos hε Real.pi_pos)).mp hk_gt2
      linarith
    rw [show tk = 1 / ((k : ℝ) * Real.pi) from inv_eq_one_div _, div_lt_div_iff₀ hk_pos two_pos]
    linarith
  have htk_le_one : tk ≤ 1 := by
    have hpi_gt : 1 < (k : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
      nlinarith [Real.pi_gt_three]
    exact (inv_le_one_of_one_le₀ hpi_gt.le)
  have htk_Ioo : tk ∈ Set.Ioo 0 ε := ⟨htk_pos, by linarith⟩
  have htk_Icc_h : tk ∈ Set.Icc 0 (ε / 2) := ⟨htk_pos.le, htk_lt_eps.le⟩
  have htk_Icc_b : tk ∈ Set.Icc (0 : ℝ) 1 := ⟨htk_pos.le, htk_le_one⟩
  have hM_tk : deriv (deriv h) tk ≤ M := hM ⟨tk, htk_Icc_h, rfl⟩
  have hmb_tk : mb ≤ deriv (deriv bFn) tk := hmb ⟨tk, htk_Icc_b, rfl⟩
  have hev_h : h =ᶠ[𝓝 tk] rFn :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htk_Ioo) hh_eq_r
  have hdd_eq : deriv (deriv h) tk = deriv (deriv rFn) tk :=
    hev_h.deriv.deriv_eq
  rw [hdd_eq, second_deriv_rFn_tk k hk_ge1] at hM_tk
  have hk4_gt : M - mb < ((k : ℝ) * Real.pi) ^ 4 := by
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hlin : (max 0 (M - mb) + 1) / Real.pi ^ 4 < k :=
      lt_of_le_of_lt (le_max_right _ _) hk_gt
    have hk_real : (max 0 (M - mb) + 1) < (k : ℝ) * Real.pi ^ 4 := by
      rwa [div_lt_iff₀ (pow_pos Real.pi_pos 4)] at hlin
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
    have : (k : ℝ) * Real.pi ^ 4 ≤ ((k : ℝ) * Real.pi) ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpow (pow_nonneg Real.pi_pos.le 4)
    linarith [le_max_right (0 : ℝ) (M - mb)]
  linarith

end OMA.S_mo_96308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96308.main) := by
  intro hmain
  have h := hmain 2 (by norm_num) OMA.S_mo_96308.counterU
    OMA.S_mo_96308.counterU_unitary OMA.S_mo_96308.counterU_smooth
  rcases h with ⟨θ, hcont, hpoly⟩ | hloc
  · exact OMA.S_mo_96308.no_local_smooth_at_zero Set.univ Filter.univ_mem θ
      (fun k => (hcont k).contDiffOn) (fun t _ => hpoly t)
  · obtain ⟨U₀, hU₀, θ, hcont, hpoly⟩ := hloc 0
    exact OMA.S_mo_96308.no_local_smooth_at_zero U₀ hU₀ θ hcont hpoly

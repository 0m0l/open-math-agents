import OMAStatements.S_mo_473027

-- Problem: Upper bound of $-r’’_\nu(x)/r’_\nu(x)$ where $r_\nu(x)=I_{\nu+1}(x)/I_\nu(x)$
-- Upstream: formal-conjectures statements/mo-473027.lean:0 (declaration OMA.S_mo_473027.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P473027

open Filter Topology OMA.S_mo_473027

/-! ### Part 1: Properties of the modified Bessel power series -/

noncomputable def besselTerm (ν x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

noncomputable def besselSeries (ν x : ℝ) : ℝ :=
  ∑' k : ℕ, besselTerm ν x k

noncomputable def besselTermDeriv (ν x : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (x / 2) * besselTerm (ν + 1) x m

lemma gamma_pos_of_nat_add {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < Real.Gamma ((k : ℝ) + ν + 1) := by
  apply Real.Gamma_pos_of_pos
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma gamma_lower_bound {ν : ℝ} (hν : -1 < ν) :
    ∃ c > 0, ∀ k : ℕ, c ≤ Real.Gamma ((k : ℝ) + ν + 1) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hG0 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos hν1
  refine ⟨min (Real.Gamma (ν + 1)) ((ν + 1) * Real.Gamma (ν + 1)), ?_, ?_⟩
  · exact lt_min hG0 (mul_pos hν1 hG0)
  · intro k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      exact min_le_left _ _
    | succ m =>
      refine le_trans (min_le_right _ _) ?_
      induction m with
      | zero =>
        have h : (((0 + 1 : ℕ) : ℝ) + ν + 1) = (ν + 1) + 1 := by push_cast; ring
        rw [h, Real.Gamma_add_one hν1.ne']
      | succ m ih =>
        have hge : 1 ≤ ((m + 1 : ℕ) : ℝ) + ν + 1 := by
          push_cast
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have h : (((m + 1 + 1 : ℕ) : ℝ) + ν + 1) = (((m + 1 : ℕ) : ℝ) + ν + 1) + 1 := by
          push_cast; ring
        have hGstep : Real.Gamma ((((m + 1 : ℕ) : ℝ) + ν + 1) + 1) =
            (((m + 1 : ℕ) : ℝ) + ν + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) :=
          Real.Gamma_add_one (by linarith)
        rw [h, hGstep]
        have hpos : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) := gamma_pos_of_nat_add hν (m + 1)
        exact le_trans ih (le_mul_of_one_le_left hpos.le hge)

lemma besselTerm_nonneg {ν : ℝ} (hν : -1 < ν) (x : ℝ) (k : ℕ) :
    0 ≤ besselTerm ν x k := by
  unfold besselTerm
  have hpow : 0 ≤ (x / 2) ^ (2 * k) := by
    rw [pow_mul]
    positivity
  have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hG : 0 < Real.Gamma ((k : ℝ) + ν + 1) := gamma_pos_of_nat_add hν k
  exact div_nonneg hpow (mul_pos hfac hG).le

lemma besselTerm_norm_le {ν : ℝ} (hν : -1 < ν) {c : ℝ} (hc : 0 < c)
    (hG : ∀ k : ℕ, c ≤ Real.Gamma ((k : ℝ) + ν + 1)) {x R : ℝ} (hx : |x| ≤ R) (k : ℕ) :
    ‖besselTerm ν x k‖ ≤ (1 / c) * (((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  rw [Real.norm_of_nonneg (besselTerm_nonneg hν x k)]
  unfold besselTerm
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hGk : c ≤ Real.Gamma ((k : ℝ) + ν + 1) := hG k
  have hpow : (x / 2) ^ (2 * k) ≤ ((R / 2) ^ 2) ^ k := by
    rw [pow_mul]
    have hsq : (x / 2) ^ 2 ≤ (R / 2) ^ 2 := by
      rw [div_pow, div_pow, ← sq_abs x]
      gcongr
    exact pow_le_pow_left₀ (sq_nonneg _) hsq k
  calc
    (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))
        ≤ ((R / 2) ^ 2) ^ k / ((Nat.factorial k : ℝ) * c) := by
          gcongr
    _ = (1 / c) * (((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
          ring

lemma summable_besselTerm {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    Summable (besselTerm ν x) := by
  obtain ⟨c, hc, hG⟩ := gamma_lower_bound hν
  refine Summable.of_norm_bounded (g := fun k => (1 / c) * (((|x| / 2) ^ 2) ^ k / (Nat.factorial k : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left (1 / c)
  · intro k
    exact besselTerm_norm_le hν hc hG le_rfl k

lemma besselSeries_pos {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    0 < besselSeries ν x := by
  have h0 : 0 < besselTerm ν x 0 := by
    unfold besselTerm
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    exact one_div_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have hle : besselTerm ν x 0 ≤ besselSeries ν x :=
    (summable_besselTerm hν x).le_tsum 0 (fun k _ => besselTerm_nonneg hν x k)
  exact lt_of_lt_of_le h0 hle

lemma besselSeries_zero (ν : ℝ) :
    besselSeries ν 0 = 1 / Real.Gamma (ν + 1) := by
  unfold besselSeries
  rw [tsum_eq_single 0]
  · unfold besselTerm
    simp
  · intro k hk
    unfold besselTerm
    have h2k : 2 * k ≠ 0 := by omega
    simp [zero_pow h2k]

lemma hasDerivAt_besselTerm (ν x : ℝ) (k : ℕ) :
    HasDerivAt (fun t => besselTerm ν t k) (besselTermDeriv ν x k) x := by
  cases k with
  | zero =>
    unfold besselTerm besselTermDeriv
    simp only [mul_zero, pow_zero]
    exact hasDerivAt_const x _
  | succ m =>
    unfold besselTerm besselTermDeriv
    have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => (t / 2) ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) : ℝ) * (x / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow (2 * (m + 1)) (x / 2)).comp x hdiv
    have h2 := h1.div_const ((Nat.factorial (m + 1) : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1))
    refine h2.congr_deriv ?_
    unfold besselTerm
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hgamma : ((m + 1 : ℕ) : ℝ) + ν + 1 = (m : ℝ) + (ν + 1) + 1 := by
      push_cast; ring
    have hpow : (x / 2) ^ (2 * (m + 1) - 1) = (x / 2) * (x / 2) ^ (2 * m) := by
      have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hexp, pow_succ']
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac, hgamma, hpow]
    push_cast
    field_simp [hm1]

lemma hasDerivAt_besselSeries {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    HasDerivAt (besselSeries ν) ((x / 2) * besselSeries (ν + 1) x) x := by
  have hν1 : -1 < ν + 1 := by linarith
  obtain ⟨c, hc, hG⟩ := gamma_lower_bound hν1
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let u : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | m + 1 => (R / 2) * ((1 / c) * (((R / 2) ^ 2) ^ m / (Nat.factorial m : ℝ)))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hsum : Summable (fun m : ℕ => ((R / 2) ^ 2) ^ m / (Nat.factorial m : ℝ)) :=
      Real.summable_pow_div_factorial ((R / 2) ^ 2)
    simpa [u] using (hsum.mul_left (1 / c)).mul_left (R / 2)
  have hderiv_tsum : HasDerivAt (fun y => ∑' k, besselTerm ν y k)
      (∑' k, besselTermDeriv ν x k) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k y => besselTerm ν y k)
      (g' := fun k y => besselTermDeriv ν y k)
      (t := Set.Ioo (x - 1) (x + 1)) (y₀ := x) (y := x)
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ (summable_besselTerm hν x) ?_
    · intro k y _
      exact hasDerivAt_besselTerm ν y k
    · intro k y hy
      cases k with
      | zero =>
        simp [besselTermDeriv, u]
      | succ m =>
        have hyR : |y| ≤ R := by
          rw [Set.mem_Ioo] at hy
          rw [abs_le]
          have hx1 : -|x| ≤ x := neg_abs_le x
          have hx2 : x ≤ |x| := le_abs_self x
          constructor <;> linarith
        simp only [besselTermDeriv, u, norm_mul]
        have h1 : ‖y / 2‖ ≤ R / 2 := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h2 : ‖besselTerm (ν + 1) y m‖ ≤ (1 / c) * (((R / 2) ^ 2) ^ m / (Nat.factorial m : ℝ)) :=
          besselTerm_norm_le hν1 hc hG hyR m
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hsum_deriv : Summable (besselTermDeriv ν x) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_besselTerm hν1 x).mul_left (x / 2)
  have htsum_eq : (∑' k, besselTermDeriv ν x k) = (x / 2) * besselSeries (ν + 1) x := by
    rw [hsum_deriv.tsum_eq_zero_add]
    simp only [besselTermDeriv, zero_add, tsum_mul_left]
    rfl
  exact hderiv_tsum.congr_deriv htsum_eq

lemma besselSeries_recurrence {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    (x / 2) ^ 2 * besselSeries (ν + 2) x + (ν + 1) * besselSeries (ν + 1) x =
      besselSeries ν x := by
  have hsum0 := summable_besselTerm hν x
  have hsum1 := summable_besselTerm (by linarith : -1 < ν + 1) x
  have hsum2 := summable_besselTerm (by linarith : -1 < ν + 2) x
  have hsum1_shift : Summable (fun m => besselTerm (ν + 1) x (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum1
  unfold besselSeries
  rw [hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
  have hterm0 : (ν + 1) * besselTerm (ν + 1) x 0 = besselTerm ν x 0 := by
    unfold besselTerm
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    have hν1 : ν + 1 ≠ 0 := by linarith
    have hG : Real.Gamma (ν + 1 + 1) = (ν + 1) * Real.Gamma (ν + 1) :=
      Real.Gamma_add_one hν1
    have hGpos : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hG]
    field_simp [hν1, hGpos]
  have hadd_tsum :
      (∑' m, (x / 2) ^ 2 * besselTerm (ν + 2) x m) +
        (∑' m, (ν + 1) * besselTerm (ν + 1) x (m + 1)) =
      ∑' m, ((x / 2) ^ 2 * besselTerm (ν + 2) x m + (ν + 1) * besselTerm (ν + 1) x (m + 1)) :=
    ((hsum2.mul_left ((x / 2) ^ 2)).tsum_add (hsum1_shift.mul_left (ν + 1))).symm
  have hterm_succ : ∀ m : ℕ,
      (x / 2) ^ 2 * besselTerm (ν + 2) x m + (ν + 1) * besselTerm (ν + 1) x (m + 1) =
        besselTerm ν x (m + 1) := by
    intro m
    unfold besselTerm
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : (x / 2) ^ (2 * (m + 1)) = (x / 2) ^ 2 * (x / 2) ^ (2 * m) := by
      have : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [this, pow_add]
    have harg1 : (m : ℝ) + (ν + 2) + 1 = ((m : ℝ) + ν + 2) + 1 := by ring
    have harg2 : ((m + 1 : ℕ) : ℝ) + (ν + 1) + 1 = ((m : ℝ) + ν + 2) + 1 := by push_cast; ring
    have harg3 : ((m + 1 : ℕ) : ℝ) + ν + 1 = (m : ℝ) + ν + 2 := by push_cast; ring
    have hpos_arg : 0 < (m : ℝ) + ν + 2 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hG : Real.Gamma (((m : ℝ) + ν + 2) + 1) = ((m : ℝ) + ν + 2) * Real.Gamma ((m : ℝ) + ν + 2) :=
      Real.Gamma_add_one hpos_arg.ne'
    have hGpos : Real.Gamma ((m : ℝ) + ν + 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos_arg).ne'
    have hfacm : (Nat.factorial m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [harg1, harg2, harg3, hG, hfac, hpow]
    field_simp [hpos_arg.ne', hGpos, hfacm, hm1]
    ring
  calc
    (∑' m, (x / 2) ^ 2 * besselTerm (ν + 2) x m) +
        ((ν + 1) * besselTerm (ν + 1) x 0 + ∑' m, (ν + 1) * besselTerm (ν + 1) x (m + 1))
        = (ν + 1) * besselTerm (ν + 1) x 0 +
          ((∑' m, (x / 2) ^ 2 * besselTerm (ν + 2) x m) +
            ∑' m, (ν + 1) * besselTerm (ν + 1) x (m + 1)) := by ring
    _ = besselTerm ν x 0 + ∑' m, besselTerm ν x (m + 1) := by
          rw [hterm0, hadd_tsum]
          congr 1
          exact tsum_congr hterm_succ

/-! ### Part 2: Smooth extension of `ratio` and the Riccati ODE -/

noncomputable def ratioSmooth (ν x : ℝ) : ℝ :=
  (x / 2) * (besselSeries (ν + 1) x / besselSeries ν x)

lemma ratio_eq_ratioSmooth {ν x : ℝ} (hx : 0 < x) :
    ratio ν x = ratioSmooth ν x := by
  unfold ratio besselI ratioSmooth besselSeries besselTerm
  have hx2 : 0 < x / 2 := by linarith
  have hrpow : (x / 2) ^ (ν + 1) = (x / 2) ^ ν * (x / 2) := by
    rw [Real.rpow_add hx2, Real.rpow_one]
  have hpos : (x / 2) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx2 ν).ne'
  rw [hrpow]
  field_simp [hpos]

lemma ratio_eventuallyEq_ratioSmooth {ν x : ℝ} (hx : 0 < x) :
    ratio ν =ᶠ[𝓝 x] ratioSmooth ν := by
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ratio_eq_ratioSmooth ht

lemma ratio_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    0 < ratio ν x := by
  rw [ratio_eq_ratioSmooth hx]
  unfold ratioSmooth
  have h1 := besselSeries_pos hν x
  have h2 := besselSeries_pos (by linarith : -1 < ν + 1) x
  positivity

lemma hasDerivAt_ratioSmooth {ν x : ℝ} (hν : -1 < ν) (hx : x ≠ 0) :
    HasDerivAt (ratioSmooth ν)
      (1 - (2 * ν + 1) / x * ratioSmooth ν x - (ratioSmooth ν x) ^ 2) x := by
  have hν1 : -1 < ν + 1 := by linarith
  have hA : HasDerivAt (besselSeries ν) ((x / 2) * besselSeries (ν + 1) x) x :=
    hasDerivAt_besselSeries hν x
  have hB : HasDerivAt (besselSeries (ν + 1)) ((x / 2) * besselSeries (ν + 2) x) x := by
    have h := hasDerivAt_besselSeries hν1 x
    have h2 : ν + 1 + 1 = ν + 2 := by ring
    rwa [h2] at h
  have hApos : besselSeries ν x ≠ 0 := (besselSeries_pos hν x).ne'
  have hdiv := hB.div hA hApos
  have hx2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hprod : HasDerivAt (ratioSmooth ν)
      ((1 / 2) * (besselSeries (ν + 1) x / besselSeries ν x) +
        (x / 2) * (((x / 2) * besselSeries (ν + 2) x * besselSeries ν x -
          besselSeries (ν + 1) x * ((x / 2) * besselSeries (ν + 1) x)) /
            (besselSeries ν x) ^ 2)) x :=
    hx2.mul hdiv
  refine hprod.congr_deriv ?_
  have hrec := besselSeries_recurrence hν x
  unfold ratioSmooth
  field_simp [hApos, hx]
  linear_combination 4 * besselSeries ν x * hrec

lemma hasDerivAt_ratio {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (ratio ν)
      (1 - (2 * ν + 1) / x * ratio ν x - (ratio ν x) ^ 2) x := by
  have h := (hasDerivAt_ratioSmooth hν hx.ne').congr_of_eventuallyEq
    (ratio_eventuallyEq_ratioSmooth hx)
  simpa [ratio_eq_ratioSmooth hx] using h

lemma deriv_ratio_eq {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    deriv (ratio ν) x = 1 - (2 * ν + 1) / x * ratio ν x - (ratio ν x) ^ 2 :=
  (hasDerivAt_ratio hν hx).deriv

lemma hasDerivAt_deriv_ratio {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (deriv (ratio ν))
      ((2 * ν + 1) / x * (ratio ν x / x - deriv (ratio ν) x) -
        2 * ratio ν x * deriv (ratio ν) x) x := by
  set α : ℝ := 2 * ν + 1
  have hr : HasDerivAt (ratio ν) (deriv (ratio ν) x) x := by
    rw [deriv_ratio_eq hν hx]
    exact hasDerivAt_ratio hν hx
  have hinv : HasDerivAt (fun t : ℝ => α / t) (-(α / x ^ 2)) x := by
    refine ((hasDerivAt_const x α).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    simp only [id_eq]
    field_simp [hx.ne']
    ring
  have h1 : HasDerivAt (fun t : ℝ => α / t * ratio ν t)
      (-(α / x ^ 2) * ratio ν x + α / x * deriv (ratio ν) x) x :=
    hinv.mul hr
  have h2 : HasDerivAt (fun t : ℝ => (ratio ν t) ^ 2)
      (2 * ratio ν x * deriv (ratio ν) x) x := by
    refine ((hasDerivAt_pow 2 (ratio ν x)).comp x hr).congr_deriv ?_
    simp [pow_one]
  have h3 : HasDerivAt (fun t : ℝ => 1 - α / t * ratio ν t - (ratio ν t) ^ 2)
      (0 - (-(α / x ^ 2) * ratio ν x + α / x * deriv (ratio ν) x) -
        2 * ratio ν x * deriv (ratio ν) x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub h1).sub h2
  have heq : deriv (ratio ν) =ᶠ[𝓝 x]
      (fun t => 1 - α / t * ratio ν t - (ratio ν t) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact deriv_ratio_eq hν ht
  have h4 := h3.congr_of_eventuallyEq heq
  refine h4.congr_deriv ?_
  field_simp [hx.ne']
  ring

lemma newtonCurvature_eq {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x)
    (hr' : deriv (ratio ν) x ≠ 0) :
    newtonCurvature ν x =
      2 * ratio ν x + (2 * ν + 1) / x -
        (2 * ν + 1) * ratio ν x / (x ^ 2 * deriv (ratio ν) x) := by
  unfold newtonCurvature
  rw [(hasDerivAt_deriv_ratio hν hx).deriv]
  field_simp [hx.ne', hr']
  ring

lemma continuous_besselSeries {ν : ℝ} (hν : -1 < ν) :
    Continuous (besselSeries ν) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselSeries hν x).continuousAt

lemma continuous_ratioSmooth {ν : ℝ} (hν : -1 < ν) :
    Continuous (ratioSmooth ν) := by
  unfold ratioSmooth
  exact (continuous_id.div_const 2).mul
    ((continuous_besselSeries (by linarith)).div (continuous_besselSeries hν)
      (fun x => (besselSeries_pos hν x).ne'))

lemma tendsto_ratio_div_x {ν : ℝ} (hν : -1 < ν) :
    Tendsto (fun x => ratio ν x / x) (𝓝[>] 0) (𝓝 (1 / (2 * ν + 2))) := by
  have hcont : ContinuousAt (fun x => (1 / 2 : ℝ) * (besselSeries (ν + 1) x / besselSeries ν x)) 0 := by
    refine continuousAt_const.mul ?_
    exact (continuous_besselSeries (by linarith)).continuousAt.div
      (continuous_besselSeries hν).continuousAt (besselSeries_pos hν 0).ne'
  have hval : (1 / 2 : ℝ) * (besselSeries (ν + 1) 0 / besselSeries ν 0) = 1 / (2 * ν + 2) := by
    rw [besselSeries_zero (ν + 1), besselSeries_zero ν]
    have hν1 : ν + 1 ≠ 0 := by linarith
    have hG : Real.Gamma (ν + 1 + 1) = (ν + 1) * Real.Gamma (ν + 1) :=
      Real.Gamma_add_one hν1
    have hGpos : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hG]
    field_simp [hν1, hGpos]
  have ht : Tendsto (fun x => (1 / 2 : ℝ) * (besselSeries (ν + 1) x / besselSeries ν x))
      (𝓝[>] 0) (𝓝 (1 / (2 * ν + 2))) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [ratio_eq_ratioSmooth hx]
  unfold ratioSmooth
  field_simp [hx.ne']

/-! ### Part 3: Universal bound `ratio ν x < 1` -/

lemma ratio_lt_one {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    ratio ν x < 1 := by
  have hν' : -1 < ν := by linarith
  let q : ℝ → ℝ := fun t => (1 - ratioSmooth ν t) * Real.exp (2 * t)
  have hcont : ContinuousOn q (Set.Icc 0 x) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.sub (continuous_ratioSmooth hν')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hderiv : ∀ t ∈ interior (Set.Icc 0 x),
      HasDerivAt q
        (((1 - ratioSmooth ν t) ^ 2 + (2 * ν + 1) / t * ratioSmooth ν t) * Real.exp (2 * t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have htpos : 0 < t := ht.1
    have hr := hasDerivAt_ratioSmooth hν' htpos.ne'
    have hexp : HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa [mul_comm] using h2t.exp
    have hq := ((hasDerivAt_const t (1 : ℝ)).sub hr).mul hexp
    refine hq.congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hmono : MonotoneOn q (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont ?_ ?_
    · intro t ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t ht).deriv]
      rw [interior_Icc] at ht
      have htpos : 0 < t := ht.1
      have hrpos : 0 < ratioSmooth ν t := by
        rw [← ratio_eq_ratioSmooth htpos]
        exact ratio_pos hν' htpos
      have hα : 0 ≤ 2 * ν + 1 := by linarith
      positivity
  have h0x : q 0 ≤ q x := hmono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx.le
  have hq0 : q 0 = 1 := by
    simp [q, ratioSmooth]
  have hqx : q x = (1 - ratio ν x) * Real.exp (2 * x) := by
    simp [q, ratio_eq_ratioSmooth hx]
  rw [hq0, hqx] at h0x
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h1 : 0 < 1 - ratio ν x := by
    by_contra h
    push Not at h
    have : (1 - ratio ν x) * Real.exp (2 * x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hexp_pos.le
    linarith
  linarith

/-! ### Part 4: First-crossing comparison lemma -/

lemma pos_of_first_crossing {d d' : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt d (d' x) x)
    (hnear : ∃ δ > 0, ∀ x, 0 < x → x < δ → 0 < d x)
    (hcross : ∀ x > 0, d x = 0 → 0 < d' x) :
    ∀ x > 0, 0 < d x := by
  intro x₀ hx₀
  by_contra hle
  push Not at hle
  obtain ⟨δ, hδ, hnear⟩ := hnear
  have hδx₀ : δ ≤ x₀ := by
    by_contra hlt
    push Not at hlt
    linarith [hnear x₀ hx₀ hlt]
  let S : Set ℝ := {x ∈ Set.Icc δ x₀ | d x ≤ 0}
  have hS_ne : S.Nonempty := ⟨x₀, ⟨hδx₀, le_rfl⟩, hle⟩
  have hS_bdd : BddBelow S := ⟨δ, fun x hx => hx.1.1⟩
  have hcont : ContinuousOn d (Set.Icc δ x₀) := by
    intro x hx
    exact (hderiv x (lt_of_lt_of_le hδ hx.1)).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have : S = Set.Icc δ x₀ ∩ d ⁻¹' Set.Iic 0 := rfl
    rw [this]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set a : ℝ := sInf S
  have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hδa : δ ≤ a := ha_mem.1.1
  have hax₀ : a ≤ x₀ := ha_mem.1.2
  have ha_pos : 0 < a := lt_of_lt_of_le hδ hδa
  have hda_le : d a ≤ 0 := ha_mem.2
  have hlt_pos : ∀ x, 0 < x → x < a → 0 < d x := by
    intro x hx hxa
    by_cases hxδ : x < δ
    · exact hnear x hx hxδ
    · push Not at hxδ
      by_contra hdx
      push Not at hdx
      have hxS : x ∈ S := ⟨⟨hxδ, le_trans hxa.le hax₀⟩, hdx⟩
      have : a ≤ x := csInf_le hS_bdd hxS
      linarith
  have hda_ge : 0 ≤ d a := by
    have ht : Tendsto d (𝓝[<] a) (𝓝 (d a)) :=
      (hderiv a ha_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT ha_pos] with x hx
    exact (hlt_pos x hx.1 hx.2).le
  have hda_eq : d a = 0 := le_antisymm hda_le hda_ge
  have hslope : Tendsto (slope d a) (𝓝[<] a) (𝓝 (d' a)) := by
    have h1 := (hderiv a ha_pos).tendsto_slope
    exact h1.mono_left (nhdsWithin_mono a (fun x (hx : x < a) => ne_of_lt hx))
  have hd'_le : d' a ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT ha_pos] with x hx
    rw [slope_def_field, hda_eq, sub_zero]
    have hnum : 0 < d x := hlt_pos x hx.1 hx.2
    have hden : x - a < 0 := sub_neg.mpr hx.2
    exact div_nonpos_of_nonneg_of_nonpos hnum.le hden.le
  linarith [hcross a ha_pos hda_eq]

lemma exists_pos_lt_of_tendsto_lt {f g : ℝ → ℝ} {L₁ L₂ : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L₁)) (hg : Tendsto g (𝓝[>] 0) (𝓝 L₂))
    (hL : L₁ < L₂) :
    ∃ δ > 0, ∀ x, 0 < x → x < δ → f x < g x := by
  have hev : {x | f x < g x} ∈ 𝓝[>] (0 : ℝ) :=
    ((hg.sub hf).eventually (Ioi_mem_nhds (sub_pos.mpr hL))).mono fun x hx => sub_pos.mp hx
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  exact ⟨δ, hδ, fun x hx hxδ => h ⟨hx, hxδ⟩⟩

/-! ### Part 5: Comparison functions `sFun` and `hFun` -/

noncomputable def sFun (β x : ℝ) : ℝ := Real.sqrt (4 * x ^ 2 + β ^ 2)

noncomputable def hFun (β x : ℝ) : ℝ := 2 * x / (sFun β x + β)

lemma sFun_sq (β x : ℝ) : (sFun β x) ^ 2 = 4 * x ^ 2 + β ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma sFun_pos {β : ℝ} (hβ : 0 < β) (x : ℝ) : 0 < sFun β x :=
  Real.sqrt_pos.mpr (by positivity)

lemma sFun_gt_beta {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) : β < sFun β x := by
  have h1 : β ^ 2 < 4 * x ^ 2 + β ^ 2 := by nlinarith
  have h2 := Real.sqrt_lt_sqrt (by positivity) h1
  rwa [Real.sqrt_sq hβ.le] at h2

lemma hFun_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) : 0 < hFun β x := by
  unfold hFun
  have hs := sFun_pos hβ x
  positivity

lemma hFun_eq_sub {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    hFun β x = (sFun β x - β) / (2 * x) := by
  unfold hFun
  have hs : 0 < sFun β x + β := add_pos (sFun_pos hβ x) hβ
  field_simp [hs.ne', hx.ne']
  nlinarith [sFun_sq β x]

lemma hFun_riccati {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    1 - β / x * hFun β x - (hFun β x) ^ 2 = 0 := by
  have h1 := hFun_eq_sub hβ hx
  have hs : 0 < sFun β x + β := add_pos (sFun_pos hβ x) hβ
  have h2 : β / x + hFun β x = (sFun β x + β) / (2 * x) := by
    rw [h1]
    field_simp [hx.ne']
    ring
  have h3 : (β / x + hFun β x) * hFun β x = 1 := by
    rw [h2]
    unfold hFun
    field_simp [hx.ne', hs.ne']
  linarith

lemma two_mul_hFun_add {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    2 * hFun β x + β / x = sFun β x / x := by
  rw [hFun_eq_sub hβ hx]
  field_simp [hx.ne']
  ring

lemma hFun_lt_div {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    hFun β x < x / β := by
  unfold hFun
  have hs := sFun_gt_beta hβ hx
  have hden : 2 * β < sFun β x + β := by linarith
  have hpos1 : 0 < sFun β x + β := by linarith
  rw [div_lt_div_iff₀ hpos1 hβ]
  nlinarith

lemma hasDerivAt_sFun {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (sFun β) (4 * x / sFun β x) x := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + β ^ 2) (8 * x) x := by
    refine (((hasDerivAt_pow 2 x).const_mul 4).add_const (β ^ 2)).congr_deriv ?_
    simp [pow_one]
    ring
  have hpos : 4 * x ^ 2 + β ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (sFun β) (8 * x / (2 * Real.sqrt (4 * x ^ 2 + β ^ 2))) x :=
    h1.sqrt hpos
  refine h2.congr_deriv ?_
  unfold sFun
  have hs : Real.sqrt (4 * x ^ 2 + β ^ 2) ≠ 0 := (sFun_pos hβ x).ne'
  field_simp [hs]
  ring

lemma hasDerivAt_hFun {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (hFun β) (β * hFun β x / (x * sFun β x)) x := by
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => sFun β t + β) (4 * x / sFun β x) x :=
    (hasDerivAt_sFun hβ x).add_const β
  have hden_pos : sFun β x + β ≠ 0 := (add_pos (sFun_pos hβ x) hβ).ne'
  have hdiv : HasDerivAt (hFun β)
      ((2 * (sFun β x + β) - 2 * x * (4 * x / sFun β x)) / (sFun β x + β) ^ 2) x :=
    hnum.div hden hden_pos
  refine hdiv.congr_deriv ?_
  unfold hFun
  have hs_pos : sFun β x ≠ 0 := (sFun_pos hβ x).ne'
  field_simp [hden_pos, hs_pos, hx.ne']
  nlinarith [sFun_sq β x]

lemma tendsto_hFun_div_x {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x => hFun β x / x) (𝓝[>] 0) (𝓝 (1 / β)) := by
  have hcont : ContinuousAt (fun x => 2 / (sFun β x + β)) 0 := by
    have hs_cont : Continuous (sFun β) := by
      unfold sFun
      exact Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).add continuous_const)
    exact continuousAt_const.div (hs_cont.continuousAt.add continuousAt_const)
      (add_pos (sFun_pos hβ 0) hβ).ne'
  have hval : 2 / (sFun β 0 + β) = 1 / β := by
    have hs0 : sFun β 0 = β := by
      unfold sFun
      simp [Real.sqrt_sq hβ.le]
    rw [hs0]
    field_simp [hβ.ne']
    ring
  have ht : Tendsto (fun x => 2 / (sFun β x + β)) (𝓝[>] 0) (𝓝 (1 / β)) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  unfold hFun
  field_simp [hx.ne']

/-! ### Part 6: Riccati comparison bounds on `ratio` and `newtonCurvature` -/

lemma ratio_lt_hFun {ν x : ℝ} (hα : 0 < 2 * ν + 1) (hx : 0 < x) :
    ratio ν x < hFun (2 * ν + 1) x := by
  set α : ℝ := 2 * ν + 1
  have hν : -1 < ν := by linarith
  have hpos : ∀ t > 0, 0 < hFun α t - ratio ν t := by
    refine pos_of_first_crossing
      (d := fun t => hFun α t - ratio ν t)
      (d' := fun t => α * hFun α t / (t * sFun α t) -
        (1 - α / t * ratio ν t - (ratio ν t) ^ 2)) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_hFun hα ht).sub (hasDerivAt_ratio hν ht)
    · have hL : 1 / (2 * ν + 2) < 1 / α := by
        rw [div_lt_div_iff₀ (by linarith) hα]
        linarith
      obtain ⟨δ, hδ, hlt⟩ := exists_pos_lt_of_tendsto_lt
        (tendsto_ratio_div_x hν) (tendsto_hFun_div_x hα) hL
      refine ⟨δ, hδ, fun t ht htδ => ?_⟩
      have h1 := hlt t ht htδ
      have h2 : ratio ν t < hFun α t := by
        rwa [div_lt_div_iff_of_pos_right ht] at h1
      linarith
    · intro t ht hzero
      have heq : ratio ν t = hFun α t := by linarith
      rw [heq, hFun_riccati hα ht, sub_zero]
      have hh := hFun_pos hα ht
      have hs := sFun_pos hα t
      positivity
  linarith [hpos x hx]

lemma deriv_ratio_pos {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    0 < deriv (ratio ν) x := by
  have hν' : -1 < ν := by linarith
  rw [deriv_ratio_eq hν' hx]
  by_cases hα : 2 * ν + 1 = 0
  · rw [hα, zero_div, zero_mul, sub_zero]
    have hr0 := ratio_pos hν' hx
    have hr1 := ratio_lt_one hν hx
    nlinarith
  · have hα_pos : 0 < 2 * ν + 1 := lt_of_le_of_ne (by linarith) (Ne.symm hα)
    have hr0 := ratio_pos hν' hx
    have hrh := ratio_lt_hFun hα_pos hx
    have hric := hFun_riccati hα_pos hx
    have h1 : (2 * ν + 1) / x * ratio ν x < (2 * ν + 1) / x * hFun (2 * ν + 1) x := by
      have : 0 < (2 * ν + 1) / x := div_pos hα_pos hx
      nlinarith
    have h2 : (ratio ν x) ^ 2 < (hFun (2 * ν + 1) x) ^ 2 := by nlinarith
    linarith

lemma hFun_add_one_add_eps_lt_ratio {ν ε x : ℝ}
    (hν : -(1 : ℝ) / 2 ≤ ν) (hε : 0 < ε) (hx : 0 < x) :
    hFun (2 * ν + 2 + ε) x < ratio ν x := by
  set α : ℝ := 2 * ν + 1
  set β : ℝ := 2 * ν + 2 + ε
  have hν' : -1 < ν := by linarith
  have hβ : 0 < β := by linarith
  have hpos : ∀ t > 0, 0 < ratio ν t - hFun β t := by
    refine pos_of_first_crossing
      (d := fun t => ratio ν t - hFun β t)
      (d' := fun t => (1 - α / t * ratio ν t - (ratio ν t) ^ 2) -
        β * hFun β t / (t * sFun β t)) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_ratio hν' ht).sub (hasDerivAt_hFun hβ ht)
    · have hL : 1 / β < 1 / (2 * ν + 2) := by
        rw [div_lt_div_iff₀ hβ (by linarith)]
        linarith
      obtain ⟨δ, hδ, hlt⟩ := exists_pos_lt_of_tendsto_lt
        (tendsto_hFun_div_x hβ) (tendsto_ratio_div_x hν') hL
      refine ⟨δ, hδ, fun t ht htδ => ?_⟩
      have h1 := hlt t ht htδ
      have h2 : hFun β t < ratio ν t := by
        rwa [div_lt_div_iff_of_pos_right ht] at h1
      linarith
    · intro t ht hzero
      have heq : ratio ν t = hFun β t := by linarith
      rw [heq]
      have hric := hFun_riccati hβ ht
      have hF : 1 - α / t * hFun β t - (hFun β t) ^ 2 = (1 + ε) * hFun β t / t := by
        have hβα : β - α = 1 + ε := by ring
        have hdiff : (1 - α / t * hFun β t - (hFun β t) ^ 2) -
            (1 - β / t * hFun β t - (hFun β t) ^ 2) = (β - α) * hFun β t / t := by
          field_simp [ht.ne']
          ring
        rw [hβα] at hdiff
        linarith [hric, hdiff]
      rw [hF]
      have hh := hFun_pos hβ ht
      have hs := sFun_gt_beta hβ ht
      have h1 : β * hFun β t / (t * sFun β t) < hFun β t / t := by
        rw [div_lt_div_iff₀ (mul_pos ht (sFun_pos hβ t)) ht]
        have hth : 0 < hFun β t * t := mul_pos hh ht
        nlinarith
      have h2 : hFun β t / t < (1 + ε) * hFun β t / t := by
        rw [div_lt_div_iff_of_pos_right ht]
        nlinarith
      linarith
  linarith [hpos x hx]

lemma hFun_add_one_le_ratio {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    hFun (2 * ν + 2) x ≤ ratio ν x := by
  have hβ0 : 0 < 2 * ν + 2 := by linarith
  have hcont : ContinuousAt (fun ε : ℝ => hFun (2 * ν + 2 + ε) x) 0 := by
    unfold hFun sFun
    have h1 : Continuous (fun ε : ℝ => Real.sqrt (4 * x ^ 2 + (2 * ν + 2 + ε) ^ 2) + (2 * ν + 2 + ε)) :=
      (Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.add continuous_id).pow 2))).add
        (continuous_const.add continuous_id)
    refine continuousAt_const.div h1.continuousAt ?_
    have : 0 < Real.sqrt (4 * x ^ 2 + (2 * ν + 2 + 0) ^ 2) + (2 * ν + 2 + 0) := by
      have : 0 < Real.sqrt (4 * x ^ 2 + (2 * ν + 2 + 0) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    exact this.ne'
  have ht : Tendsto (fun ε : ℝ => hFun (2 * ν + 2 + ε) x) (𝓝[>] 0) (𝓝 (hFun (2 * ν + 2) x)) := by
    simpa [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hFun_add_one_add_eps_lt_ratio hν hε hx).le

lemma deriv_ratio_le_ratio_div_x {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    deriv (ratio ν) x ≤ ratio ν x / x := by
  have hν' : -1 < ν := by linarith
  have hα : 0 ≤ 2 * ν + 1 := by linarith
  have hβ : 0 < 2 * ν + 2 := by linarith
  set h₁ := hFun (2 * ν + 2) x
  have hh₁_pos : 0 < h₁ := hFun_pos hβ hx
  have hh₁_le : h₁ ≤ ratio ν x := hFun_add_one_le_ratio hν hx
  rw [deriv_ratio_eq hν' hx]
  have hric := hFun_riccati hβ hx
  have h1 : (2 * ν + 1) / x * h₁ ≤ (2 * ν + 1) / x * ratio ν x :=
    mul_le_mul_of_nonneg_left hh₁_le (div_nonneg hα hx.le)
  have h2 : h₁ ^ 2 ≤ (ratio ν x) ^ 2 := by nlinarith
  have h3 : 1 - (2 * ν + 1) / x * h₁ - h₁ ^ 2 = h₁ / x := by
    have : (1 - (2 * ν + 1) / x * h₁ - h₁ ^ 2) -
        (1 - (2 * ν + 2) / x * h₁ - h₁ ^ 2) = h₁ / x := by
      field_simp [hx.ne']
      ring
    linarith [hric, this]
  have h4 : h₁ / x ≤ ratio ν x / x := div_le_div_of_nonneg_right hh₁_le hx.le
  linarith

lemma newtonCurvature_le_two_mul_ratio {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    newtonCurvature ν x ≤ 2 * ratio ν x := by
  have hν' : -1 < ν := by linarith
  have hα : 0 ≤ 2 * ν + 1 := by linarith
  have hr' : 0 < deriv (ratio ν) x := deriv_ratio_pos hν hx
  rw [newtonCurvature_eq hν' hx hr'.ne']
  have hle : deriv (ratio ν) x ≤ ratio ν x / x := deriv_ratio_le_ratio_div_x hν hx
  have hmul : x * deriv (ratio ν) x ≤ ratio ν x := by
    rwa [le_div_iff₀ hx, mul_comm] at hle
  have hdiv : (2 * ν + 1) / x ≤ (2 * ν + 1) * ratio ν x / (x ^ 2 * deriv (ratio ν) x) := by
    rw [div_le_div_iff₀ hx (mul_pos (pow_pos hx 2) hr')]
    have hαx : 0 ≤ (2 * ν + 1) * x := mul_nonneg hα hx.le
    have h1 : (2 * ν + 1) * x * (x * deriv (ratio ν) x) ≤ (2 * ν + 1) * x * ratio ν x :=
      mul_le_mul_of_nonneg_left hmul hαx
    linarith
  linarith

lemma newtonCurvature_le_two {ν x : ℝ} (hν : -(1 : ℝ) / 2 ≤ ν) (hx : 0 < x) :
    newtonCurvature ν x ≤ 2 := by
  linarith [newtonCurvature_le_two_mul_ratio hν hx, ratio_lt_one hν hx]

lemma newtonCurvature_le_two_mul_x_div {ν x : ℝ} (hα : 0 < 2 * ν + 1) (hx : 0 < x) :
    newtonCurvature ν x ≤ 2 * x / (2 * ν + 1) := by
  have hν : -(1 : ℝ) / 2 ≤ ν := by linarith
  have h1 := newtonCurvature_le_two_mul_ratio hν hx
  have h2 := ratio_lt_hFun hα hx
  have h3 := hFun_lt_div hα hx
  have h4 : 2 * (x / (2 * ν + 1)) = 2 * x / (2 * ν + 1) := by ring
  linarith

/-! ### Part 7: Refined subsolution for `2 * ν + 1 ≥ 8` -/

noncomputable def uFun (α x : ℝ) : ℝ := (α + 4) / (4 * x ^ 2 + α ^ 2)

noncomputable def gFun (α x : ℝ) : ℝ := hFun α x * (1 - uFun α x)

lemma uFun_eq_div_sFun_sq (α x : ℝ) : uFun α x = (α + 4) / (sFun α x) ^ 2 := by
  unfold uFun
  rw [sFun_sq]

lemma uFun_lt_one {α x : ℝ} (hα : 8 ≤ α) : uFun α x < 1 := by
  unfold uFun
  have hden : 0 < 4 * x ^ 2 + α ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith

lemma hasDerivAt_uFun {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasDerivAt (uFun α) (-8 * (α + 4) * x / (sFun α x) ^ 4) x := by
  have hden : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + α ^ 2) (8 * x) x := by
    refine (((hasDerivAt_pow 2 x).const_mul 4).add_const (α ^ 2)).congr_deriv ?_
    simp [pow_one]
    ring
  have hpos : 4 * x ^ 2 + α ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt (uFun α)
      ((0 * (4 * x ^ 2 + α ^ 2) - (α + 4) * (8 * x)) / (4 * x ^ 2 + α ^ 2) ^ 2) x :=
    (hasDerivAt_const x (α + 4)).div hden hpos
  refine hdiv.congr_deriv ?_
  have hsq : (sFun α x) ^ 4 = (4 * x ^ 2 + α ^ 2) ^ 2 := by
    have : (sFun α x) ^ 4 = ((sFun α x) ^ 2) ^ 2 := by ring
    rw [this, sFun_sq]
  rw [hsq]
  field_simp [hpos]
  ring

lemma hasDerivAt_gFun {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (gFun α)
      (α * hFun α x / (x * sFun α x) * (1 - uFun α x) +
        hFun α x * (8 * (α + 4) * x / (sFun α x) ^ 4)) x := by
  have h1 := hasDerivAt_hFun hα hx
  have h2 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_uFun hα x)
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  dsimp only [Pi.sub_apply]
  ring

lemma tendsto_gFun_div_x {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => gFun α x / x) (𝓝[>] 0) (𝓝 ((1 / α) * (1 - (α + 4) / α ^ 2))) := by
  have hu : Tendsto (uFun α) (𝓝[>] 0) (𝓝 ((α + 4) / α ^ 2)) := by
    have hcont : ContinuousAt (uFun α) 0 := by
      unfold uFun
      exact continuousAt_const.div
        (((continuous_const.mul (continuous_pow 2)).add continuous_const).continuousAt)
        (by positivity)
    have hval : uFun α 0 = (α + 4) / α ^ 2 := by
      unfold uFun; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun x => (1 : ℝ) - uFun α x) (𝓝[>] 0) (𝓝 (1 - (α + 4) / α ^ 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hprod := (tendsto_hFun_div_x hα).mul hsub
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (_ : 0 < x)
  unfold gFun
  ring

lemma gFun_riccati_eq {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    1 - α / x * gFun α x - (gFun α x) ^ 2 =
      (α + 4) * hFun α x / (x * sFun α x) - (uFun α x * hFun α x) ^ 2 := by
  unfold gFun
  have hric := hFun_riccati hα hx
  have h2h := two_mul_hFun_add hα hx
  have hu := uFun_eq_div_sFun_sq α x
  have hs : sFun α x ≠ 0 := (sFun_pos hα x).ne'
  have hstep : 1 - α / x * (hFun α x * (1 - uFun α x)) - (hFun α x * (1 - uFun α x)) ^ 2 =
      uFun α x * hFun α x * (2 * hFun α x + α / x) - (uFun α x * hFun α x) ^ 2 := by
    have hsum : α / x * hFun α x + (hFun α x) ^ 2 = 1 := by linarith
    calc
      1 - α / x * (hFun α x * (1 - uFun α x)) - (hFun α x * (1 - uFun α x)) ^ 2
          = (α / x * hFun α x + (hFun α x) ^ 2) -
            α / x * (hFun α x * (1 - uFun α x)) - (hFun α x * (1 - uFun α x)) ^ 2 := by rw [hsum]
      _ = uFun α x * hFun α x * (2 * hFun α x + α / x) - (uFun α x * hFun α x) ^ 2 := by ring
  rw [hstep, h2h, hu]
  field_simp [hs, hx.ne']

lemma gFun_lt_ratio {ν x : ℝ} (hα : 8 ≤ 2 * ν + 1) (hx : 0 < x) :
    gFun (2 * ν + 1) x < ratio ν x := by
  set α : ℝ := 2 * ν + 1
  have hα_pos : 0 < α := by linarith
  have hν : -1 < ν := by linarith
  have hpos : ∀ t > 0, 0 < ratio ν t - gFun α t := by
    refine pos_of_first_crossing
      (d := fun t => ratio ν t - gFun α t)
      (d' := fun t => (1 - α / t * ratio ν t - (ratio ν t) ^ 2) -
        (α * hFun α t / (t * sFun α t) * (1 - uFun α t) +
          hFun α t * (8 * (α + 4) * t / (sFun α t) ^ 4))) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_ratio hν ht).sub (hasDerivAt_gFun hα_pos ht)
    · have hL : (1 / α) * (1 - (α + 4) / α ^ 2) < 1 / (2 * ν + 2) := by
        have h2ν2 : 2 * ν + 2 = α + 1 := by ring
        rw [h2ν2]
        have hα1 : 0 < α + 1 := by linarith
        have h1 : (1 / α) * (1 - (α + 4) / α ^ 2) = (α ^ 2 - α - 4) / α ^ 3 := by
          field_simp [hα_pos.ne']; ring
        rw [h1, div_lt_div_iff₀ (pow_pos hα_pos 3) hα1]
        nlinarith
      obtain ⟨δ, hδ, hlt⟩ := exists_pos_lt_of_tendsto_lt
        (tendsto_gFun_div_x hα_pos) (tendsto_ratio_div_x hν) hL
      refine ⟨δ, hδ, fun t ht htδ => ?_⟩
      have h1 := hlt t ht htδ
      have h2 : gFun α t < ratio ν t := by
        rwa [div_lt_div_iff_of_pos_right ht] at h1
      linarith
    · intro t ht hzero
      have heq : ratio ν t = gFun α t := by linarith
      rw [heq, gFun_riccati_eq hα_pos ht]
      set s := sFun α t
      set h := hFun α t
      have hs_pos : 0 < s := sFun_pos hα_pos t
      have hs_gt : α < s := sFun_gt_beta hα_pos ht
      have hh_pos : 0 < h := hFun_pos hα_pos ht
      have hsq : s ^ 2 = 4 * t ^ 2 + α ^ 2 := sFun_sq α t
      have h2th : 2 * t * h = s - α := by
        have hsub : h = (s - α) / (2 * t) := hFun_eq_sub hα_pos ht
        rw [hsub]
        field_simp [ht.ne']
      have hu : uFun α t = (α + 4) / s ^ 2 := uFun_eq_div_sFun_sq α t
      have hscale :
          ((α + 4) * h / (t * s) - (uFun α t * h) ^ 2) -
            (α * h / (t * s) * (1 - uFun α t) + h * (8 * (α + 4) * t / s ^ 4)) =
          h / (2 * t * s ^ 4) *
            (4 * s ^ 2 * (2 * s - α - 4) + 4 * (α + 4) * α ^ 2 +
              (α + 4) * ((α - 4) * s + α * (α + 4))) := by
        rw [hu]
        field_simp [ht.ne', hs_pos.ne']
        have h4t2 : 4 * t ^ 2 = s ^ 2 - α ^ 2 := by linarith
        nlinarith [h4t2, h2th]
      rw [hscale]
      have hfac1 : 0 < h / (2 * t * s ^ 4) := by positivity
      have hfac2 : 0 < 4 * s ^ 2 * (2 * s - α - 4) + 4 * (α + 4) * α ^ 2 +
          (α + 4) * ((α - 4) * s + α * (α + 4)) := by
        nlinarith
      exact mul_pos hfac1 hfac2
  linarith [hpos x hx]

lemma newtonCurvature_le_ten_div_sqrt {ν x : ℝ} (hα : 8 ≤ 2 * ν + 1) (hx : 0 < x) :
    newtonCurvature ν x ≤ 10 / Real.sqrt (2 * ν + 1) := by
  set α : ℝ := 2 * ν + 1
  have hα_pos : 0 < α := by linarith
  have hν : -(1 : ℝ) / 2 ≤ ν := by linarith
  have hν' : -1 < ν := by linarith
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  by_cases hxs : x ≤ Real.sqrt α
  · have h1 := newtonCurvature_le_two_mul_x_div hα_pos hx
    have h2 : 2 * x / α ≤ 2 * Real.sqrt α / α := by
      gcongr
    have h3 : 2 * Real.sqrt α / α = 2 / Real.sqrt α := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
      field_simp [hsqrt_pos.ne', hα_pos.ne']
      linarith
    have h4 : 2 / Real.sqrt α ≤ 10 / Real.sqrt α := by gcongr; norm_num
    linarith
  · push Not at hxs
    set s := sFun α x
    set h := hFun α x
    set u := uFun α x
    have hs_pos : 0 < s := sFun_pos hα_pos x
    have hh_pos : 0 < h := hFun_pos hα_pos hx
    have hu_lt1 : u < 1 := uFun_lt_one hα
    have hg_pos : 0 < gFun α x := mul_pos hh_pos (by linarith)
    have hg_lt_r : gFun α x < ratio ν x := gFun_lt_ratio hα hx
    have hr_lt_h : ratio ν x < h := ratio_lt_hFun hα_pos hx
    have hr'_pos : 0 < deriv (ratio ν) x := deriv_ratio_pos hν hx
    have hr'_lt : deriv (ratio ν) x < (α + 4) * h / (x * s) := by
      rw [deriv_ratio_eq hν' hx]
      have h1 : 1 - α / x * ratio ν x - (ratio ν x) ^ 2 <
          1 - α / x * gFun α x - (gFun α x) ^ 2 := by
        have hαx : 0 < α / x := div_pos hα_pos hx
        nlinarith
      rw [gFun_riccati_eq hα_pos hx] at h1
      have hsq_nonneg : 0 ≤ (u * h) ^ 2 := sq_nonneg _
      linarith
    rw [newtonCurvature_eq hν' hx hr'_pos.ne']
    have hterm1 : 2 * ratio ν x + α / x < s / x := by
      have h2h := two_mul_hFun_add hα_pos hx
      linarith
    have hterm2 : s / x * (α * (1 - u) / (α + 4)) <
        α * ratio ν x / (x ^ 2 * deriv (ratio ν) x) := by
      have hden_pos : 0 < (α + 4) * h / (x * s) := by positivity
      have hratio_gt : gFun α x / ((α + 4) * h / (x * s)) < ratio ν x / deriv (ratio ν) x := by
        rw [div_lt_div_iff₀ hden_pos hr'_pos]
        have h1 : gFun α x * deriv (ratio ν) x < ratio ν x * deriv (ratio ν) x :=
          mul_lt_mul_of_pos_right hg_lt_r hr'_pos
        have h2 : ratio ν x * deriv (ratio ν) x < ratio ν x * ((α + 4) * h / (x * s)) :=
          mul_lt_mul_of_pos_left hr'_lt (ratio_pos hν' hx)
        linarith
      have hsimp : α / x ^ 2 * (gFun α x / ((α + 4) * h / (x * s))) =
          s / x * (α * (1 - u) / (α + 4)) := by
        have hg_def : gFun α x = h * (1 - u) := rfl
        rw [hg_def]
        field_simp [hx.ne', hh_pos.ne', hs_pos.ne', (by linarith : α + 4 ≠ 0)]
      have hmul := mul_lt_mul_of_pos_left hratio_gt (div_pos hα_pos (pow_pos hx 2))
      have hrhs : α / x ^ 2 * (ratio ν x / deriv (ratio ν) x) =
          α * ratio ν x / (x ^ 2 * deriv (ratio ν) x) := by ring
      linarith
    have hcurv : 2 * ratio ν x + α / x - α * ratio ν x / (x ^ 2 * deriv (ratio ν) x) <
        s / x * (4 / (α + 4) + α / s ^ 2) := by
      have halg : s / x - s / x * (α * (1 - u) / (α + 4)) =
          s / x * (4 / (α + 4) + α / s ^ 2) := by
        have hu_eq : u = (α + 4) / s ^ 2 := uFun_eq_div_sFun_sq α x
        rw [hu_eq]
        field_simp [hx.ne', hs_pos.ne', (by linarith : α + 4 ≠ 0)]
        ring
      linarith
    have hsx_lt : s / x < 2 * Real.sqrt α := by
      rw [div_lt_iff₀ hx]
      have hx2 : α < x ^ 2 := by
        have h := mul_self_lt_mul_self hsqrt_pos.le hxs
        rwa [Real.mul_self_sqrt hα_pos.le, ← sq] at h
      have hsq_lt : s ^ 2 < (2 * Real.sqrt α * x) ^ 2 := by
        rw [sFun_sq, mul_pow, mul_pow, Real.sq_sqrt hα_pos.le]
        nlinarith
      have h2sx_pos : 0 < 2 * Real.sqrt α * x := by positivity
      nlinarith
    have hfrac_lt : 4 / (α + 4) + α / s ^ 2 < 5 / α := by
      have h1 : 4 / (α + 4) < 4 / α := by
        rw [div_lt_div_iff₀ (by linarith) hα_pos]
        linarith
      have h2 : α / s ^ 2 < 1 / α := by
        rw [div_lt_div_iff₀ (pow_pos hs_pos 2) hα_pos, sFun_sq]
        nlinarith
      have h3 : 4 / α + 1 / α = 5 / α := by ring
      linarith
    have hprod : s / x * (4 / (α + 4) + α / s ^ 2) < (2 * Real.sqrt α) * (5 / α) := by
      have hpos1 : 0 < s / x := div_pos hs_pos hx
      have hpos2 : 0 < 4 / (α + 4) + α / s ^ 2 := by positivity
      exact mul_lt_mul'' hsx_lt hfrac_lt hpos1.le hpos2.le
    have hfinal : (2 * Real.sqrt α) * (5 / α) = 10 / Real.sqrt α := by
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
      field_simp [hsqrt_pos.ne', hα_pos.ne']
      linarith
    linarith

lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨(max M 0) ^ 2, fun x hx => ?_⟩
  have h0 : 0 ≤ max M 0 := le_max_right M 0
  have h1 : Real.sqrt ((max M 0) ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq h0] at h1
  exact le_trans (le_max_left M 0) h1

end OMA.P473027

theorem OMA.solution : type_of% @OMA.S_mo_473027.main := by
  open Filter Topology OMA.P473027 in
  refine ⟨fun ν => if 2 * ν + 1 < 8 then 2 else 10 / Real.sqrt (2 * ν + 1), ?_, ?_⟩
  · intro ν hν x hx
    by_cases h : 2 * ν + 1 < 8
    · simp only [if_pos h]
      exact newtonCurvature_le_two hν hx
    · simp only [if_neg h]
      push Not at h
      exact newtonCurvature_le_ten_div_sqrt h hx
  · have hlin : Tendsto (fun ν : ℝ => 2 * ν + 1) atTop atTop :=
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have hsqrt : Tendsto (fun ν : ℝ => Real.sqrt (2 * ν + 1)) atTop atTop :=
      tendsto_sqrt_atTop.comp hlin
    have hdiv : Tendsto (fun ν : ℝ => (10 : ℝ) / Real.sqrt (2 * ν + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    refine hdiv.congr' ?_
    filter_upwards [hlin.eventually (Ici_mem_atTop (8 : ℝ))] with ν (hν : 8 ≤ 2 * ν + 1)
    simp [not_lt.mpr hν]

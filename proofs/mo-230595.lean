import OMAStatements.S_mo_230595
-- Credit: @pankajarm

namespace OMA.Q

open OMA.S_mo_230595 Finset Filter Complex
open scoped MvPowerSeries.WithPiTopology

section U
open PowerSeries

noncomputable def sh : PowerSeries ℂ := mk fun k => if Even k then 1 / (k + 1).factorial else 0

lemma sh0 : constantCoeff sh = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sh, coeff_mk]; simp

lemma F1 : exp ℂ - rescale (-1 : ℂ) (exp ℂ) = C (2 : ℂ) * (X * sh) := by
  ext (_ | j)
  · rw [map_sub, coeff_rescale]; simp
  · rw [map_sub, coeff_rescale, coeff_C_mul, coeff_succ_X_mul, coeff_exp, sh, coeff_mk]
    rcases Nat.even_or_odd j with h | h
    · rw [if_pos h, (Even.add_one h).neg_one_pow]; simp; ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), (Odd.add_one h).neg_one_pow]; simp

lemma F4 : rescale (2 : ℂ) (mk fun k => (-1 : ℂ) ^ k / (k + 1).factorial) *
    rescale (-2 : ℂ) (mk fun k => (-1 : ℂ) ^ k / (k + 1).factorial) = sh ^ 2 := by
  set j : PowerSeries ℂ := mk fun k => (-1 : ℂ) ^ k / (k + 1).factorial
  let E (c : ℂ) := rescale c (exp ℂ)
  have Fj : X * j = 1 - E (-1) := by
    ext (_ | m)
    · rw [map_sub, coeff_rescale]; simp
    · simp [j, E, coeff_rescale, coeff_succ_X_mul, coeff_exp, pow_succ]; ring
  have hr (c : ℂ) : C c * X * rescale c j = 1 - E (-c) := by
    have := congrArg (rescale c) Fj
    simp [E, rescale_X, rescale_rescale, mul_comm] at this ⊢; exact this
  have em := exp_mul_exp_eq_exp_add (A := ℂ)
  have e0 : E 2 * E (-2) = 1 := by simpa [E] using em 2 (-2)
  have e1 : E 1 * E 1 = E 2 := by convert em 1 1 using 2; norm_num
  have e2 : E (-1) * E (-1) = E (-2) := by convert em (-1) (-1) using 2; norm_num
  have e3 : E 1 * E (-1) = 1 := by simpa [E] using em 1 (-1)
  have hF1 : E 1 - E (-1) = C 2 * (X * sh) := by simpa [E] using F1
  have key : (C (2 : ℂ) * X) ^ 2 * (rescale 2 j * rescale (-2) j - sh ^ 2) = 0 := by
    have h1 := hr 2; have h2 := hr (-2); rw [map_neg, neg_neg] at h2
    linear_combination (C 2 * X * rescale (-2) j) * h1 - (1 - E (-2)) * h2 +
      (E 1 - E (-1) + C 2 * (X * sh)) * hF1 - e0 - e1 - e2 + 2 * e3
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 (mul_ne_zero (by simp) X_ne_zero)))

noncomputable def tps (f : ℂ → ℂ) : PowerSeries ℂ := mk fun k => iteratedDeriv k f 0 / k.factorial

lemma tps_congr {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) : tps f = tps g := by
  ext k; simp [tps, h.iteratedDeriv_eq k]

lemma tps_mul {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    tps (fun z => f z * g z) = tps f * tps g := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, tps, coeff_mk,
    show iteratedDeriv n (fun z => f z * g z) 0 = iteratedDeriv n (f * g) 0 from rfl,
    iteratedDeriv_mul (hf.of_le le_top) (hg.of_le le_top), sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi; simp only [tps, coeff_mk]
  have hc : (n.factorial : ℂ) = (n.choose i : ℂ) * i.factorial * (n - i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
  have : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - i)).ne'
  rw [hc]; field_simp

lemma id_cm {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (a : ℂ) :
    ∀ k, (∀ x, a * x ∈ s → iteratedDeriv k (fun z => f (a * z)) x = a ^ k * iteratedDeriv k f (a * x)) ∧
      DifferentiableOn ℂ (iteratedDeriv k f) s
  | 0 => ⟨fun _ _ => by simp, by simpa using hf⟩
  | k + 1 =>
    let ⟨ih, hd⟩ := id_cm hs hf a k
    ⟨fun x hx => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, pow_succ',
        Filter.EventuallyEq.deriv_eq (by
          filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (hs.mem_nhds hx)]
            with z hz using ih z hz)]
      have hc : HasDerivAt (fun z => a ^ k * iteratedDeriv k f (a * z))
          (a ^ k * (deriv (iteratedDeriv k f) (a * x) * a)) x := by
        simpa [Function.comp_def] using
          ((hd.differentiableAt (hs.mem_nhds hx)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).const_mul (a ^ k)
      rw [hc.deriv]; ring,
     by rw [iteratedDeriv_succ]; exact hd.deriv hs⟩

lemma tps_id : tps id = X := by
  ext (_ | _ | k)
  · simp [tps]
  · simp [tps, iteratedDeriv_succ]
  · simp [tps, iteratedDeriv_succ', coeff_X]

lemma tps_sinh : tps sinh = X * sh := by
  have hs : ∀ k, iteratedDeriv k sinh 0 = (if Even k then 0 else 1) ∧
      iteratedDeriv k cosh 0 = (if Even k then 1 else 0) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', Complex.deriv_sinh, Complex.deriv_cosh]
      rcases Nat.even_or_odd k with h | h <;> simp [ih, h, Nat.not_even_iff_odd.mpr]
  ext (_ | j)
  · simp [tps, hs]
  · rcases Nat.even_or_odd j with h | h <;>
      simp [tps, sh, coeff_succ_X_mul, hs, h, Nat.not_even_iff_odd.mpr]

lemma U4 :
    let g : PowerSeries ℂ := mk fun k => iteratedDeriv k Gamma 1 / k.factorial
    let c : ℂ := 1 / (2 * Real.pi * I)
    rescale (2 * c) g * rescale (2 * (-c)) g = sh⁻¹ := by
  intro g c
  have gdo : DifferentiableOn ℂ (fun z => Gamma (1 + z)) (Metric.ball 0 1) := fun z hz => by
    refine ((differentiableAt_Gamma (1 + z) fun m hm => ?_).comp z
      ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).differentiableWithinAt
    rw [Metric.mem_ball, dist_zero_right] at hz
    have := congrArg (fun u : ℂ => u.re) hm; simp at this
    have := (abs_re_le_norm z).trans_lt hz; have := neg_le_abs z.re
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hev : (fun z => Gamma (1 + 2 * c * z) * Gamma (1 + 2 * (-c) * z) * sinh z) =ᶠ[nhds 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    set w := 2 * c * z
    have hw : w ≠ 0 := by simp [w, c, hpi, I_ne_zero, hz0]
    have hsh : sinh z ≠ 0 := fun hs => by
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp (by rw [sin_mul_I, hs, zero_mul])
      rw [Metric.mem_ball, dist_zero_right] at hz
      by_cases hk0 : k = 0
      · simp [hk0] at hk; exact hz0 hk
      · have hn := congrArg norm hk; simp [norm_I, abs_of_pos Real.pi_pos] at hn
        have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
        nlinarith [Real.pi_gt_three]
    rw [show 1 + 2 * (-c) * z = 1 - w by ring, add_comm 1 w, Gamma_add_one w hw, mul_assoc w,
      Gamma_mul_Gamma_one_sub,
      show (Real.pi : ℂ) * w = -(z * I) by simp only [w, c]; field_simp; ring_nf; rw [I_sq]; ring,
      sin_neg, sin_mul_I]
    simp only [w, c, id]; field_simp; ring_nf; rw [I_sq]
  have hc (a : ℂ) : ContDiffAt ℂ ⊤ (fun z => Gamma (1 + a * z)) 0 := by
    have h1 : ContDiffAt ℂ ⊤ (fun z => Gamma (1 + z)) (a * 0) := by
      simpa using (gdo.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds (0 : ℂ) one_pos)
    simpa [Function.comp_def] using h1.comp (0 : ℂ) (contDiffAt_const.mul contDiffAt_id)
  have hcm (a : ℂ) : tps (fun z => Gamma (1 + a * z)) = rescale a g := by
    ext k; simp [tps, g, coeff_rescale, (id_cm Metric.isOpen_ball gdo a k).1 0 (by simp),
      iteratedDeriv_comp_const_add, mul_div_assoc]
  have h1 := tps_congr hev
  rw [tps_mul ((hc _).mul (hc _)) contDiff_sinh.contDiffAt, tps_mul (hc _) (hc _),
    tps_sinh, tps_id, hcm, hcm] at h1
  have h2 : rescale (2 * c) g * rescale (2 * (-c)) g * sh = 1 :=
    mul_left_cancel₀ X_ne_zero (by linear_combination h1)
  rw [← mul_one (rescale (2 * c) g * rescale (2 * (-c)) g),
    ← PowerSeries.mul_inv_cancel sh (by rw [sh0]; exact one_ne_zero), ← mul_assoc, h2, one_mul]

lemma G1 {R : Type*} [CommSemiring R] (b : ℕ → R) (y : R) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + b k * y) = ∑ t ∈ s.powerset, (∏ k ∈ t, b k) * y ^ t.card := by
  have h := prod_add (fun k => b k * y) (fun _ => (1 : R)) s
  simp only [prod_const_one, mul_one] at h
  rw [prod_congr rfl (fun _ _ => add_comm _ _), h]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib, prod_const]

noncomputable def bb (k : ℕ) : ℝ := (Real.pi ^ 2)⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹
noncomputable def eps (s : Finset ℕ) (m : ℕ) : ℝ := ∑ t ∈ s.powerset with 2 * t.card = m, ∏ k ∈ t, bb k
noncomputable def fac (k : ℕ) : PowerSeries ℂ := 1 + C (bb k : ℂ) * X ^ 2
noncomputable def qq (m : ℕ) : ℝ := ⨆ N : ℕ, eps (range N) m

lemma hasProd_fac : HasProd fac sh := by
  have b0 (k) : 0 ≤ bb k := by unfold bb; positivity
  have bsum : Summable bb :=
    (show Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ by
      simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).mul_left _
  have p0 (t : Finset ℕ) : 0 ≤ ∏ k ∈ t, bb k := prod_nonneg fun k _ => b0 k
  have enn (s m) : 0 ≤ eps s m := sum_nonneg fun t _ => p0 t
  have emono {s s'} (h : s ⊆ s') (m) : eps s m ≤ eps s' m :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr h)) fun t _ _ => p0 t
  set Eb := Real.exp (∑' k, bb k)
  have ele (s m) : eps s m ≤ Eb :=
    calc eps s m ≤ ∑ t ∈ s.powerset, ∏ k ∈ t, bb k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => p0 t
      _ = ∏ k ∈ s, (1 + bb k * 1) := by rw [G1]; simp
      _ ≤ ∏ k ∈ s, Real.exp (bb k) :=
          prod_le_prod (fun k _ => by linarith [b0 k]) fun k _ => by rw [mul_one, add_comm]; exact Real.add_one_le_exp _
      _ ≤ Eb := by rw [← Real.exp_sum, Real.exp_le_exp]; exact bsum.sum_le_tsum s fun k _ => b0 k
  have qbdd (m) : BddAbove (Set.range fun N : ℕ => eps (range N) m) := ⟨Eb, by rintro _ ⟨N, rfl⟩; exact ele _ _⟩
  have heq : mk (fun m => (qq m : ℂ)) = sh := by
    have qnn (m) : 0 ≤ qq m := le_trans (enn ∅ m) (le_trans (emono (empty_subset _) m) (le_ciSup (qbdd m) 0))
    have qle (m) : qq m ≤ Eb := ciSup_le fun N => ele _ _
    set q := FormalMultilinearSeries.ofScalars ℂ (fun m => (qq m : ℂ))
    have hsumb : Summable (fun m : ℕ => Eb * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ q.radius := q.le_radius_of_summable_norm <|
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => by
        rw [FormalMultilinearSeries.ofScalars_norm, norm_real, Real.norm_eq_abs, abs_of_nonneg (qnn m)]
        exact mul_le_mul_of_nonneg_right (qle m) (by positivity)) hsumb
    have H := (q.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).hasFPowerSeriesAt
    have ht : tps q.sum = mk (fun m => (qq m : ℂ)) := by
      have h' := H.eq_formalMultilinearSeries H.analyticAt.hasFPowerSeriesAt
      ext m; simpa [q, tps, FormalMultilinearSeries.ofScalars_apply_eq] using
        (congrArg (fun p => p m fun _ => (1 : ℂ)) h').symm
    have hev : (fun z => z * q.sum z) =ᶠ[nhds 0] sinh := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have T := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun N m => (eps (range N) m : ℂ) * z ^ m) (g := fun m => (qq m : ℂ) * z ^ m) hsumb
        (fun m => ((continuous_ofReal.tendsto _).comp
          (tendsto_atTop_ciSup (fun _ _ h => emono (range_mono h) m) (qbdd m))).mul_const _)
        (Eventually.of_forall fun N m => by
          rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg (enn _ _)]
          exact mul_le_mul (ele _ _) (pow_le_pow_left₀ (norm_nonneg _) hz.le m) (by positivity) (Real.exp_nonneg _))
      have heval (s : Finset ℕ) : ∑' m, (eps s m : ℂ) * z ^ m = ∏ k ∈ s, (1 + (bb k : ℂ) * z ^ 2) := by
        rw [G1, tsum_eq_sum (s := range (2 * s.card + 1))]
        · rw [← sum_fiberwise_of_maps_to (show ∀ t ∈ s.powerset, 2 * t.card ∈ range (2 * s.card + 1) from
            fun t ht => mem_range.mpr (by have := card_le_card (mem_powerset.mp ht); omega))]
          refine sum_congr rfl fun m _ => ?_
          rw [eps, ofReal_sum, sum_mul]
          exact sum_congr rfl fun t ht => by rw [mem_filter] at ht; rw [ofReal_prod, ← pow_mul, ht.2]
        · intro m hm; rw [mem_range] at hm; rw [eps, sum_eq_zero, ofReal_zero, zero_mul]
          intro t ht; have := card_le_card (mem_powerset.mp (mem_filter.mp ht).1); have := (mem_filter.mp ht).2; omega
      simp_rw [heval] at T
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      have H1 := (tendsto_euler_sin_prod (z * I / Real.pi)).div_const I
      rw [show (Real.pi : ℂ) * (z * I / Real.pi) = z * I by field_simp, sin_mul_I,
        mul_div_cancel_right₀ _ I_ne_zero] at H1
      rw [show q.sum z = ∑' m, (qq m : ℂ) * z ^ m by
        rw [show q.sum z = ∑' m, (qq m : ℂ) • z ^ m from FormalMultilinearSeries.ofScalars_sum_eq _ z]; simp]
      refine tendsto_nhds_unique (T.const_mul z) (H1.congr fun N => ?_)
      rw [mul_assoc, mul_comm I, ← mul_assoc, mul_div_cancel_right₀ _ I_ne_zero]
      congr 1; refine prod_congr rfl fun k _ => ?_
      simp only [bb]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    have hmul := (tps_mul (f := id) contDiffAt_id H.analyticAt.contDiffAt).symm.trans (tps_congr hev)
    rw [tps_id, tps_sinh, ht] at hmul
    exact mul_left_cancel₀ X_ne_zero hmul
  show Tendsto _ atTop _
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro m
  have hcf (s : Finset ℕ) : coeff m (∏ k ∈ s, fac k) = (eps s m : ℂ) := by
    simp only [fac, G1 (fun k => C (bb k : ℂ)) (X ^ 2 : PowerSeries ℂ) s, map_sum, eps, sum_filter, ofReal_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← map_prod, ← pow_mul, coeff_C_mul_X_pow]
    split_ifs <;> first | exact (ofReal_prod _ _).symm | omega | simp
  simp_rw [hcf]; rw [← heq, coeff_mk]
  refine (continuous_ofReal.tendsto _).comp (tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩)
  · obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [eventually_ge_atTop (range N)] with s hs using lt_of_lt_of_le hN (emono hs m)
  · exact Eventually.of_forall fun s =>
      let ⟨N, hN⟩ := exists_nat_subset_range s
      lt_of_le_of_lt (le_trans (emono hN m) (le_ciSup (qbdd m) N)) hb

end U

open MvPowerSeries hiding subst
open PowerSeries (subst HasSubst)

noncomputable def P (n : ℕ) : Series n := ∏ i : Fin n, subst (X i : Series n) sh

lemma sr {n : ℕ} (i : Fin n) (c : ℂ) (f : PowerSeries ℂ) :
    subst (X i : Series n) (PowerSeries.rescale c f) = subst (C c * X i : Series n) f := by
  have hX : HasSubst (X i : Series n) := HasSubst.X i
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply (HasSubst.smul_X' c) hX,
    PowerSeries.subst_smul hX, PowerSeries.subst_X hX, smul_eq_C_mul]

lemma aHat_P (n : ℕ) : aHat n * P n = 1 := by
  rw [aHat, P, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have hX : HasSubst (X i : Series n) := HasSubst.X i
  rw [← PowerSeries.subst_mul hX]
  change subst (X i) (sh⁻¹ * sh) = 1
  rw [PowerSeries.inv_mul_cancel sh (by rw [sh0]; exact one_ne_zero), ← PowerSeries.coe_substAlgHom hX, map_one]

lemma mulP {n : ℕ} (A : Series n) : A * P n = 1 ↔ A = aHat n :=
  ⟨fun h => by rw [← one_mul (aHat n), ← h, mul_assoc, mul_comm (P n), aHat_P, mul_one], (· ▸ aHat_P n)⟩

lemma exp_add {n : ℕ} {a b : Series n} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    subst (a + b) (PowerSeries.exp ℂ) = subst a (PowerSeries.exp ℂ) * subst b (PowerSeries.exp ℂ) := by
  have cz {x y : Series n} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
      {e : Fin n →₀ ℕ} {k l} (h : e.degree < k + l) : coeff e (x ^ k * y ^ l) = 0 :=
    coeff_of_lt_order <| calc ((e.degree : ℕ) : ℕ∞) < ((k + l : ℕ) : ℕ∞) := by exact_mod_cast h
      _ = (k : ℕ∞) + (l : ℕ∞) := by push_cast; rfl
      _ ≤ _ := add_le_add (le_order_pow_of_constantCoeff_eq_zero k hx) (le_order_pow_of_constantCoeff_eq_zero l hy)
      _ ≤ _ := le_order_mul
  let T (N : ℕ) (x : Series n) := ∑ d ∈ range N, C ((1 : ℂ) / d.factorial) * x ^ d
  have ce {x : Series n} (hx : constantCoeff x = 0) {e : Fin n →₀ ℕ} {N} (hN : e.degree < N) :
      coeff e (subst x (PowerSeries.exp ℂ)) = coeff e (T N x) := by
    rw [PowerSeries.coeff_subst (HasSubst.of_constantCoeff_zero hx), finsum_eq_sum_of_support_subset (s := range N)]
    · simp [T, PowerSeries.coeff_exp, smul_eq_mul]
    · intro d hd; simp only [coe_range, Set.mem_Iio]; by_contra h
      have h0 := cz hx hx (e := e) (k := d) (l := 0) (by omega)
      simp only [pow_zero, mul_one] at h0; exact hd (by simp [h0])
  ext e; set N := e.degree + 1
  rw [ce (by rw [map_add, ha, hb, add_zero]) (Nat.lt_succ_self _), coeff_mul]
  have hr : ∑ p ∈ HasAntidiagonal.antidiagonal e, coeff p.1 (subst a (PowerSeries.exp ℂ)) *
      coeff p.2 (subst b (PowerSeries.exp ℂ)) = coeff e (T N a * T N b) := by
    rw [coeff_mul]; refine sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp]
    rw [ce ha (N := N) (by omega), ce hb (N := N) (by omega)]
  rw [hr]
  have hq (k : ℕ) : (algebraMap ℚ (Series n)) (1 / (k.factorial : ℚ)) = C ((1 : ℂ) / k.factorial) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (Series n)]; simp; rfl
  have L : T N (a + b) = ∑ k ∈ range N, ∑ l ∈ range (N - k),
      C (((1 : ℂ) / k.factorial) * ((1 : ℂ) / l.factorial)) * (a ^ k * b ^ l) := by
    rw [← sum_range_diag_flip N]
    refine sum_congr rfl fun d _ => ?_
    have h := congrArg (PowerSeries.coeff d) (PowerSeries.exp_mul_exp_eq_exp_add a b)
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, hq, mul_comm] at h
    rw [← h]; refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp, hq, hq, map_mul]; ring
  have R : T N a * T N b = ∑ k ∈ range N, ∑ l ∈ range N,
      C (((1 : ℂ) / k.factorial) * ((1 : ℂ) / l.factorial)) * (a ^ k * b ^ l) := by
    simp_rw [T, sum_mul, mul_sum]; refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  rw [L, R, map_sum, map_sum]; refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk; rw [map_sum, map_sum]
  exact sum_subset (fun l hl => mem_range.mpr (by rw [mem_range] at hl; omega)) fun l hl hnl => by
    rw [mem_range] at hl hnl; rw [coeff_C_mul, cz ha hb (by omega), mul_zero]

noncomputable def chH (n : ℕ) : Rep n →ₐ[ℤ] Series n :=
  AddMonoidAlgebra.lift ℤ (Series n) (Fin n → ℤ)
    ⟨⟨fun w => subst (∑ i, C (w.toAdd i : ℂ) * X i) (PowerSeries.exp ℂ), by
      have : (∑ i : Fin n, C (((1 : Multiplicative (Fin n → ℤ)).toAdd i : ℤ) : ℂ) * X i) = 0 := by simp
      rw [this, PowerSeries.subst_zero_eq_C_constantCoeff]; simp⟩,
     fun a b => by
      simp only [toAdd_mul, Pi.add_apply, Int.cast_add, map_add, add_mul, sum_add_distrib]
      exact exp_add (by simp) (by simp)⟩

lemma part1 {n : ℕ} (A : Series n) : CorrectsThom A ↔ A = aHat n := by
  have hch (V : Rep n) : ch V = chH n V := by
    rw [chH, AddMonoidAlgebra.lift_apply', ch]
    refine Finsupp.sum_congr fun w _ => ?_
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, eq_intCast]
    rw [← map_intCast (C (σ := Fin n) (R := ℂ))]
  have hspin : ch (spinDifference n) = (∏ i : Fin n, root i) * P n := by
    rw [spinDifference, hch, map_prod, P, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hX : HasSubst (X i : Series n) := HasSubst.X i
    have hs (c : ℤ) : chH n (AddMonoidAlgebra.single (Pi.single i c) 1) =
        subst (X i : Series n) (PowerSeries.rescale (c : ℂ) (PowerSeries.exp ℂ)) := by
      rw [chH, AddMonoidAlgebra.lift_single, sr]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Algebra.smul_def, map_one, one_mul]; congr 1
      rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [map_sub, hs 1, hs (-1), ← PowerSeries.subst_sub hX]; push_cast
    rw [PowerSeries.rescale_one, RingHom.id_apply, F1, PowerSeries.subst_mul hX,
      PowerSeries.subst_mul hX, PowerSeries.subst_X hX, PowerSeries.subst_C, map_ofNat, root]; ring
  rw [← mulP]
  refine ⟨fun h => ?_, fun h V => by
    rw [hch (V * spinDifference n), map_mul, ← hch, ← hch, hspin]
    linear_combination ch V * (∏ i : Fin n, root i) * h⟩
  have h1 := h 1; rw [one_mul, hch 1, map_one, one_mul, hspin] at h1
  refine sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ i : Fin n, root i) * (A * P n - 1) = 0 by
    linear_combination h1)).resolve_left (prod_ne_zero_iff.mpr fun i _ hr => ?_))
  have := congrArg (coeff (Finsupp.single i 1)) hr
  rw [root, ← map_ofNat (C (σ := Fin n) (R := ℂ)) 2, coeff_C_mul, coeff_X] at this; simp at this

lemma part2 {n : ℕ} (A : Series n) :
    (∃ E : Series n, HasProd (modeEuler n) E ∧ A * E = 1) ↔ A = aHat n := by
  have hm : HasProd (modeEuler n) (P n) := by
    have hme : modeEuler n = fun k => ∏ i : Fin n, subst (X i : Series n) (fac k) := by
      funext k; refine prod_congr rfl fun i _ => ?_
      have hX : HasSubst (X i : Series n) := HasSubst.X i
      rw [fac, PowerSeries.subst_add hX, PowerSeries.subst_mul hX, PowerSeries.subst_pow hX,
        PowerSeries.subst_X hX, PowerSeries.subst_C, ← PowerSeries.coe_substAlgHom hX, map_one,
        mul_pow, ← map_pow]
      congr 3; simp only [bb]; push_cast; field_simp
    rw [hme, P]; refine hasProd_prod (s := univ) fun i _ => ?_
    have hX : HasSubst (X i : Series n) := HasSubst.X i
    have U := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).mp hasProd_fac
    show Tendsto _ atTop _; rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro e
    simp_rw [show ∀ s : Finset ℕ, (∏ k ∈ s, subst (X i : Series n) (fac k)) =
      subst (X i : Series n) (∏ k ∈ s, fac k) from fun s => by rw [← PowerSeries.coe_substAlgHom hX, map_prod],
      PowerSeries.coeff_subst_single]
    split_ifs; · exact U (e i)
    · exact tendsto_const_nhds
  rw [← mulP]; exact ⟨fun ⟨E, hE, hAE⟩ => hE.unique hm ▸ hAE, fun h => ⟨P n, hm, h⟩⟩

lemma part3 {n : ℕ} (A : Series n) :
    (constantCoeff A = 1 ∧ A ^ 2 * expJacobian n = 1) ↔ A = aHat n := by
  have hP0 : constantCoeff (P n) = 1 := by
    rw [P, map_prod]; refine prod_eq_one fun i _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst_single]; simp [sh0]
  have hej : expJacobian n = P n ^ 2 := by
    rw [expJacobian, P, ← prod_pow]; refine prod_congr rfl fun i _ => ?_
    have hX : HasSubst (X i : Series n) := HasSubst.X i
    rw [show -root i = C (-2 : ℂ) * X i by rw [root, map_neg, map_ofNat]; ring,
      show root i = C (2 : ℂ) * X i by rw [root, map_ofNat],
      ← sr, ← sr, ← PowerSeries.subst_mul hX, ← PowerSeries.subst_pow hX, F4]
  rw [hej, ← mulP]
  refine ⟨fun ⟨hc, h⟩ => ?_, fun h => ⟨by simpa [hP0] using congrArg constantCoeff h,
    by linear_combination (A * P n + 1) * h⟩⟩
  rcases mul_eq_zero.mp (show (A * P n - 1) * (A * P n + 1) = 0 by linear_combination h) with h3 | h3
  · exact sub_eq_zero.mp h3
  · have := congrArg constantCoeff h3
    rw [map_add, map_mul, hc, hP0, map_one, map_zero] at this; norm_num at this

lemma part4 (n : ℕ) : gammaClass n = aHat n := by
  rw [gammaClass, aHat]; refine prod_congr rfl fun i _ => ?_
  set c : ℂ := 1 / (2 * Real.pi * I)
  have hX : HasSubst (X i : Series n) := HasSubst.X i
  rw [show (C c * root i : Series n) = C (2 * c) * X i by rw [root, map_mul, map_ofNat]; ring,
    show (C (-c) * root i : Series n) = C (2 * (-c)) * X i by rw [root, map_mul, map_ofNat]; ring,
    ← sr, ← sr, ← PowerSeries.subst_mul hX, U4]; rfl

end OMA.Q

theorem OMA.solution : type_of% @OMA.S_mo_230595.main :=
  fun n A => ⟨OMA.Q.part1 A, OMA.Q.part2 A, OMA.Q.part3 A, OMA.Q.part4 n⟩

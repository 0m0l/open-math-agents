import OMAStatements.S_mo_320492

namespace OMA.S_mo_320492

open MeasureTheory Set Filter Topology ProbabilityTheory

private theorem combination_energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {r : ℕ} {μ : Measure X}
    (φ : Fin r → X → F) (hp : ∀ i, MemLp (φ i) 2 μ) (c : Fin r → ℝ) :
    (∫ x, ‖∑ i, c i • φ i x‖^2 ∂μ) =
      ‖Fintype.linearCombination ℝ (fun i => (hp i).toLp (φ i)) c‖^2 := by
  let v := fun i => (hp i).toLp (φ i)
  let f := ∑ i, c i • v i
  have hterm (i : Fin r) : ⇑(c i • v i) =ᵐ[μ] (fun x => c i • φ i x) := by
    filter_upwards [Lp.coeFn_smul (c i) (v i), (hp i).coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (fun y : F => c i • y) hy)
  have hsum : ⇑f =ᵐ[μ] (fun x => ∑ i, c i • φ i x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • v i), ae_all_iff.2 hterm] with x hx hy
    exact hx.trans (Finset.sum_congr rfl (fun i _ => hy i))
  change _ = ‖f‖^2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hsum] with x hx
  simp only [real_inner_self_eq_norm_sq, hx]

theorem dictionary_energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {r : ℕ} {μ : Measure X}
    (φ : Fin r → X → ℝ) (ψ : Fin r → X → F)
    (hp : ∀ i, MemLp (φ i) 2 μ) (hq : ∀ i, MemLp (ψ i) 2 μ)
    (hi : LinearIndependent ℝ (fun i => (hp i).toLp (φ i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Fin r → ℝ,
      (∫ x, ‖∑ i, c i • ψ i x‖^2 ∂μ) ≤ K * (∫ x, (∑ i, c i * φ i x)^2 ∂μ) := by
  let A := Fintype.linearCombination ℝ (fun i => (hp i).toLp (φ i))
  let B := (Fintype.linearCombination ℝ (fun i => (hq i).toLp (ψ i))).toContinuousLinearMap
  obtain ⟨D, _, hD⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  refine ⟨(‖B‖ * (D:ℝ))^2, sq_nonneg _, fun c => ?_⟩
  have hlow : ‖c‖ ≤ (D : ℝ) * ‖A c‖ := by
    simpa [dist_zero_right] using hD.le_mul_dist c 0
  have hbound : ‖B c‖ ≤ (‖B‖ * (D:ℝ)) * ‖A c‖ := by
    calc
      _ ≤ ‖B‖ * ‖c‖ := B.le_opNorm c
      _ ≤ ‖B‖ * ((D:ℝ) * ‖A c‖) := mul_le_mul_of_nonneg_left hlow B.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  rw [combination_energy ψ hq c]
  have hφ := combination_energy φ hp c
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hφ
  rw [hφ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

private noncomputable def hinge (a b x : ℝ) : ℝ := if 0 < x then a*x else b*x

private theorem hinge_deriv_pos (a b x : ℝ) (hx : 0 < x) : deriv (hinge a b) x = a := by
  have he : hinge a b =ᶠ[𝓝 x] (fun y => a * y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [hinge, hy]
  rw [he.deriv_eq]
  simp

private theorem hinge_deriv_neg (a b x : ℝ) (hx : x < 0) : deriv (hinge a b) x = b := by
  have he : hinge a b =ᶠ[𝓝 x] (fun y => b * y) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [hinge, not_lt.mpr hy.le]
  rw [he.deriv_eq]
  simp

private theorem split_energy (μ : Measure ℝ) (hzero : μ {0} = 0) (f g h : ℝ → ℝ)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ x, 0 < x → f x = g x) (hn : ∀ x, x < 0 → f x = h x) :
    ∫ x, f x ∂μ = (∫ x in Ioi 0, g x ∂μ) + ∫ x in Iio 0, h x ∂μ := by
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by simpa [ae_iff] using hzero
  calc
    _ = ∫ x, (Ioi 0).indicator g x + (Iio 0).indicator h x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with hn' | hp'
      · simp [hn _ hn', indicator_of_mem, indicator_of_notMem, hn', not_lt.mpr hn'.le]
      · simp [hp _ hp', indicator_of_mem, indicator_of_notMem, hp', not_lt.mpr hp'.le]
    _ = _ := by rw [integral_add (hg.indicator measurableSet_Ioi) (hh.indicator measurableSet_Iio),
                      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio]

theorem hinge_energies (μ : Measure ℝ) [IsFiniteMeasure μ] (hzero : μ {0} = 0)
    (h2 : Integrable (fun x : ℝ => x^2) μ) (a b c d : ℝ) :
    (∫ x, (deriv (hinge a b) x - deriv (hinge c d) x)^2 ∂μ) =
      (a-c)^2 * plusMass μ + (b-d)^2 * minusMass μ ∧
    (∫ x, (hinge a b x - hinge c d x)^2 ∂μ) =
      (a-c)^2 * plusMoment μ + (b-d)^2 * minusMoment μ := by
  constructor
  · rw [split_energy μ hzero _ (fun _ => (a-c)^2) (fun _ => (b-d)^2)
          (integrable_const _) (integrable_const _)
          (fun x hx => by simp [hinge_deriv_pos _ _ x hx])
          (fun x hx => by simp [hinge_deriv_neg _ _ x hx])]
    simp [plusMass, minusMass, smul_eq_mul, mul_comm]
  · rw [split_energy μ hzero _ (fun x => (a-c)^2 * x^2) (fun x => (b-d)^2 * x^2)
          (h2.const_mul _) (h2.const_mul _)
          (fun x hx => by simp [hinge, hx, ← sub_mul, mul_pow])
          (fun x hx => by simp [hinge, not_lt.mpr hx.le, ← sub_mul, mul_pow])]
    simp only [integral_const_mul, plusMoment, minusMoment]

private theorem gaussian_cos_nonneg (u : ℝ) :
    0 ≤ ∫ x : ℝ, Real.cos (u*x) ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  have he : Integrable (fun x : ℝ => Complex.exp ((u*x : ℝ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    exact (Complex.norm_exp_ofReal_mul_I (u*x)).le
  have h := integral_re he
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h
  have hc : (∫ x : ℝ, Complex.exp ((u*x : ℝ) * Complex.I) ∂μ) =
      ((Real.exp (-(u^2)/2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_gaussianReal]
    push_cast
    simp [neg_div]
  rw [h, hc]
  exact (Real.exp_pos _).le

theorem sine_obstruction (K : ℝ) : ∃ w : ℝ,
    K * (∫ x, (Real.sin (w*x))^2 ∂gaussianReal 0 1) <
      ∫ x, (deriv (fun y : ℝ => Real.sin (w*y)) x)^2 ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  let w := |K| + 2
  refine ⟨w, ?_⟩
  have hcos_int : Integrable (fun x : ℝ => (Real.cos (w*x))^2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.cos (w*x)))]
    nlinarith [Real.sin_sq_add_cos_sq (w*x), sq_nonneg (Real.sin (w*x))]
  have hsin_nonneg : 0 ≤ ∫ x : ℝ, (Real.sin (w*x))^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hsin : (∫ x : ℝ, (Real.sin (w*x))^2 ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const 1)
        filter_upwards with x
        nlinarith [Real.sin_sq_add_cos_sq (w*x), sq_nonneg (Real.cos (w*x))]
      _ = _ := by simp [μ]
  have hdouble : (∫ x : ℝ, Real.cos ((2*w)*x) ∂μ) =
      2 * (∫ x : ℝ, (Real.cos (w*x))^2 ∂μ) - 1 := by
    simp_rw [mul_assoc 2 w, Real.cos_two_mul]
    rw [integral_sub (hcos_int.const_mul 2) (integrable_const 1), integral_const_mul]
    simp [μ]
  have hc := gaussian_cos_nonneg (2*w)
  change 0 ≤ ∫ x : ℝ, Real.cos ((2*w)*x) ∂μ at hc
  rw [hdouble] at hc
  have hder (x : ℝ) : deriv (fun y : ℝ => Real.sin (w*y)) x = w * Real.cos (w*x) := by
    simp [mul_comm]
  change K * _ < ∫ x : ℝ, (deriv _ x)^2 ∂μ
  simp_rw [hder, mul_pow]
  rw [integral_const_mul]
  calc
    _ ≤ |K| * (∫ x : ℝ, (Real.sin (w*x))^2 ∂μ) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hsin_nonneg
    _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left hsin (abs_nonneg K)
    _ < w^2 * (1/2) := by dsimp [w]; nlinarith [sq_nonneg |K|, abs_nonneg K]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)

private theorem readout_gradient {n r : ℕ} (φ : Fin r → Input n → ℝ)
    (v : Fin r → ℝ) (x : Input n) (hd : ∀ i, DifferentiableAt ℝ (φ i) x) :
    gradient (readout φ v) x = ∑ i, v i • gradient (φ i) x := by
  unfold readout gradient
  change (InnerProductSpace.toDual ℝ (Input n)).symm
    (fderiv ℝ (fun y => ∑ i, v i • φ i y) x) = _
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun i y => v i • φ i y)
    (fun i _ => (hd i).const_smul (v i))]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_const_smul (hd i) (v i)]
  simp

private theorem readout_bound {n r : ℕ} (μ : Measure (Input n)) (φ : Fin r → Input n → ℝ)
    (hd : ∀ i, ∀ᵐ x ∂μ, DifferentiableAt ℝ (φ i) x)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hg : ∀ i, MemLp (gradient (φ i)) 2 μ)
    (hi : LinearIndependent ℝ (fun i => (hφ i).toLp (φ i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v z : Fin r → ℝ,
      (∫ x, ‖gradient (readout φ v) x - gradient (readout φ z) x‖^2 ∂μ) ≤
        K * ∫ x, (readout φ v x - readout φ z x)^2 ∂μ := by
  obtain ⟨K,hK,h⟩ := dictionary_energy φ (fun i => gradient (φ i)) hφ hg hi
  refine ⟨K,hK,fun v z => ?_⟩
  calc
    _ = ∫ x, ‖∑ i, (v i - z i) • gradient (φ i) x‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hd] with x hx
      simp only [readout_gradient φ _ x hx, sub_smul, Finset.sum_sub_distrib]
    _ ≤ _ := by simpa only [readout, sub_mul, Finset.sum_sub_distrib] using h (fun i => v i - z i)

private theorem relu_iff (f : ℝ → ℝ) : ScalarReLU f ↔ ∃ a b : ℝ, f = hinge a b := by
  constructor
  · rintro ⟨r,v,w,rfl⟩
    refine ⟨∑ i, v i * max (w i) 0, ∑ i, v i * min (w i) 0, ?_⟩
    funext x
    by_cases hx : 0 < x
    · simp [hinge, hx, Finset.sum_mul, mul_assoc, max_mul_of_nonneg _ _ hx.le]
    · have hp (u : ℝ) : min u 0 * x = max (u*x) 0 := by
        by_cases hu : 0 ≤ u
        · rw [min_eq_right hu, zero_mul, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_gt hx))]
        · rw [min_eq_left (le_of_not_ge hu), max_eq_left (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hu) (le_of_not_gt hx))]
      simp [hinge, hx, Finset.sum_mul, mul_assoc, hp]
  · rintro ⟨a,b,rfl⟩
    refine ⟨2, ![a, -b], ![1, -1], ?_⟩
    funext x
    by_cases hx : 0 < x
    · simp [hinge, hx, Fin.sum_univ_two, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
    · have hx' := le_of_not_gt hx
      simp [hinge, hx, Fin.sum_univ_two, max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]

private theorem moments_pos (μ : Measure ℝ) [Measure.IsOpenPosMeasure μ]
    (hm : Integrable (fun x : ℝ => x^2) μ) : 0 < plusMoment μ ∧ 0 < minusMoment μ := by
  have pos (s : Set ℝ) (ho : IsOpen s) (hn : s.Nonempty) (hz : ∀ x ∈ s, x ≠ 0) :
      0 < ∫ x in s, x^2 ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x : ℝ => sq_nonneg x) hm.integrableOn).mpr
    exact (ho.measure_pos μ hn).trans_le (measure_mono (fun x hx => ⟨pow_ne_zero _ (hz x hx),hx⟩))
  exact ⟨pos _ isOpen_Ioi Set.nonempty_Ioi (fun _ hx => ne_of_gt hx),
    pos _ isOpen_Iio Set.nonempty_Iio (fun _ hx => ne_of_lt hx)⟩

private theorem relu_sharp (μ : Measure ℝ) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hz : μ {0} = 0) (hm : Integrable (fun x : ℝ => x^2) μ) (K : ℝ) :
    ScalarBound μ K ↔ max (plusMass μ / plusMoment μ) (minusMass μ / minusMoment μ) ≤ K := by
  obtain ⟨hp, hn⟩ := moments_pos μ hm
  have hhinge (a b : ℝ) := (relu_iff (hinge a b)).mpr ⟨a,b,rfl⟩
  constructor
  · intro h
    have oneSide (a b : ℝ) := h _ _ (hhinge a b) (hhinge 0 0)
    have energy (a b : ℝ) := hinge_energies μ hz hm a b 0 0
    have hpos := oneSide 1 0
    have hneg := oneSide 0 1
    rw [(energy 1 0).1, (energy 1 0).2] at hpos
    rw [(energy 0 1).1, (energy 0 1).2] at hneg
    exact max_le ((div_le_iff₀ hp).mpr (by simpa using hpos))
      ((div_le_iff₀ hn).mpr (by simpa using hneg))
  · intro h f g hf hg
    obtain ⟨a,b,rfl⟩ := (relu_iff f).mp hf
    obtain ⟨c,d,rfl⟩ := (relu_iff g).mp hg
    obtain ⟨hl,hr⟩ := hinge_energies μ hz hm a b c d
    rw [hl, hr]
    obtain ⟨h1,h2⟩ := max_le_iff.mp h
    have t1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h1) (sq_nonneg (a-c))
    have t2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp h2) (sq_nonneg (b-d))
    linarith only [t1,t2]

end OMA.S_mo_320492

open OMA.S_mo_320492

theorem OMA.solution : type_of% @OMA.S_mo_320492.main := by
  refine ⟨?_, fun μ _ _ hz hm K => relu_sharp μ hz hm K, sine_obstruction⟩
  intro n r μ _ σ w
  exact readout_bound μ (fun i => ridge σ (w i))

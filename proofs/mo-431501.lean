import OMAStatements.S_mo_431501

open OMA.S_mo_431501 MeasureTheory

lemma cont_int {N : ℕ} {Ω : Set (Fin N → ℝ)} (hb : Bornology.IsBounded Ω)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma meas_mul {N : ℕ} {Ω : Set (Fin N → ℝ)} (hb : Bornology.IsBounded Ω)
    {q c : (Fin N → ℝ) → ℝ} (hq : Measurable q) (M : ℝ) (hM : ∀ x, |q x| ≤ M)
    (hc : Continuous c) : IntegrableOn (fun x => q x * c x) Ω :=
  (cont_int hb hc).bdd_mul (c := M) hq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hM x)

lemma line {N : ℕ} (f : (Fin N → ℝ) → ℝ) (x w : Fin N → ℝ) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • w) := by simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0:ℝ) h1

lemma dphi1 {N : ℕ} (u v : (Fin N → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu0 : ∀ x, u x ≠ 0) (x w : Fin N → ℝ) :
    fderiv ℝ (fun y => u y - v y ^ 2 / u y) x w
      = fderiv ℝ u x w * (1 + (v x / u x) ^ 2) - 2 * (v x / u x) * fderiv ℝ v x w := by
  have hφ : ContDiff ℝ 1 (fun y => u y - v y ^ 2 / u y) := hu.sub ((hv.pow 2).div hu hu0)
  have h1 := line _ x w (hφ.differentiable one_ne_zero x)
  have lu := line u x w (hu.differentiable one_ne_zero x)
  have lv := line v x w (hv.differentiable one_ne_zero x)
  have h2 := lu.sub ((lv.pow 2).div lu (by simpa using hu0 x))
  have := h1.unique h2
  rw [this]
  have := hu0 x
  simp only [zero_smul, add_zero, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma dphi2 {N : ℕ} (u v : (Fin N → ℝ) → ℝ) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hv0 : ∀ x, v x ≠ 0) (x w : Fin N → ℝ) :
    fderiv ℝ (fun y => u y ^ 2 / v y - v y) x w
      = 2 * (u x / v x) * fderiv ℝ u x w - (1 + (u x / v x) ^ 2) * fderiv ℝ v x w := by
  have hφ : ContDiff ℝ 1 (fun y => u y ^ 2 / v y - v y) := ((hu.pow 2).div hv hv0).sub hv
  have h1 := line _ x w (hφ.differentiable one_ne_zero x)
  have lu := line u x w (hu.differentiable one_ne_zero x)
  have lv := line v x w (hv.differentiable one_ne_zero x)
  have h2 := ((lu.pow 2).div lv (by simpa using hv0 x)).sub lv
  have := h1.unique h2
  rw [this]
  have := hv0 x
  simp only [zero_smul, add_zero, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma pt_alg {N : ℕ} (u v : ℝ) (a b : Fin N → ℝ) :
    ∑ i, a i * (a i * (1 + (v / u) ^ 2) - 2 * (v / u) * b i)
      - ∑ i, b i * (2 * (u / v) * a i - (1 + (u / v) ^ 2) * b i)
      = ∑ i, ((a i - (u / v) * b i) ^ 2 + (b i - (v / u) * a i) ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma pt_res (r K u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hK : K ≠ 0) :
    r * u * (1 - u / K) * (u - v ^ 2 / u) - r * v * (1 - v / K) * (u ^ 2 / v - v)
      = -(r / K) * (u - v) ^ 2 * (u + v) := by
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_431501.main := by
  intro N Ω hΩ hb d hd r K hr hK hMr _ r₀ k₀ hr₀ hk₀ hrr hKk u v hu0 hv0 hsu hsv
  obtain ⟨Mr, hMr⟩ := hMr
  obtain ⟨hu, hui⟩ := hsu
  obtain ⟨hv, hvi⟩ := hsv
  have hu0' : ∀ x, u x ≠ 0 := fun x => (hu0 x).ne'
  have hv0' : ∀ x, v x ≠ 0 := fun x => (hv0 x).ne'
  have hK0 : ∀ x, 0 < K x := fun x => hk₀.trans (hKk x)
  have hr0 : ∀ x, 0 < r x := fun x => hr₀.trans (hrr x)
  have hφ1 : ContDiff ℝ 1 (fun y => u y - v y ^ 2 / u y) := hu.sub ((hv.pow 2).div hu hu0')
  have hφ2 : ContDiff ℝ 1 (fun y => u y ^ 2 / v y - v y) := ((hu.pow 2).div hv hv0').sub hv
  have e1 := hui _ hφ1
  have e2 := hvi _ hφ2
  have cf : ∀ (f : (Fin N → ℝ) → ℝ), ContDiff ℝ 1 f → ∀ i : Fin N,
      Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) := fun f hf i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cu := hu.continuous
  have cv := hv.continuous
  have cφ1 := hφ1.continuous
  have cφ2 := hφ2.continuous
  have hF1 : IntegrableOn (fun x => d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
      fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)) Ω :=
    cont_int hb (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (cf u hu i).mul (cf _ hφ1 i)))
  have hF2 : IntegrableOn (fun x => d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
      fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1)) Ω :=
    cont_int hb (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (cf v hv i).mul (cf _ hφ2 i)))
  have hq : ∀ x, |r x / K x| ≤ Mr / k₀ := by
    intro x
    rw [abs_div]
    have : k₀ ≤ |K x| := le_trans (hKk x).le (le_abs_self _)
    exact div_le_div₀ ((abs_nonneg _).trans (hMr x)) (hMr x) hk₀ this
  have hqm : Measurable (fun x => r x / K x) := hr.div hK
  have hR : ∀ (w : (Fin N → ℝ) → ℝ), Continuous w →
      IntegrableOn (fun x => r x * u x * (1 - u x / K x) * w x) Ω := by
    intro w cw
    have h := (meas_mul hb hr (Mr) hMr (cu.mul cw)).sub
      (meas_mul hb hqm (Mr / k₀) hq ((cu.pow 2).mul cw))
    refine h.congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have hR1 := hR _ cφ1
  have hR2 := hR _ cφ2
  have hR2' : IntegrableOn (fun x => r x * v x * (1 - v x / K x) *
      (u x ^ 2 / v x - v x)) Ω := by
    have h := (meas_mul hb hr (Mr) hMr (cv.mul cφ2)).sub
      (meas_mul hb hqm (Mr / k₀) hq ((cv.pow 2).mul cφ2))
    refine h.congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have hGint : Integrable (fun x => (d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
      fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
      - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
      fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1))
      - r x * u x * (1 - u x / K x) * (u x - v x ^ 2 / u x)
      + r x * v x * (1 - v x / K x) * (u x ^ 2 / v x - v x))
      (volume.restrict Ω) := ((hF1.sub hF2).sub hR1).add hR2'
  have hzero : ∫ x in Ω, ((d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
      fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
      - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
      fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1))
      - r x * u x * (1 - u x / K x) * (u x - v x ^ 2 / u x)
      + r x * v x * (1 - v x / K x) * (u x ^ 2 / v x - v x)) = 0 := by
    have i1 : IntegrableOn (fun x => d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
        fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
        - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
        fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1)) Ω := hF1.sub hF2
    have i2 : IntegrableOn (fun x => (d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
        fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
        - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
        fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1))
        - r x * u x * (1 - u x / K x) * (u x - v x ^ 2 / u x)) Ω := i1.sub hR1
    rw [integral_add i2 hR2', integral_sub i1 hR1, integral_sub hF1 hF2, e1, e2]
    ring
  have hG : ∀ x, ((d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
      fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
      - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
      fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1))
      - r x * u x * (1 - u x / K x) * (u x - v x ^ 2 / u x)
      + r x * v x * (1 - v x / K x) * (u x ^ 2 / v x - v x))
      = d * ∑ i, ((fderiv ℝ u x (Pi.single i 1) - (u x / v x) * fderiv ℝ v x (Pi.single i 1)) ^ 2
          + (fderiv ℝ v x (Pi.single i 1) - (v x / u x) * fderiv ℝ u x (Pi.single i 1)) ^ 2)
        + (r x / K x) * (u x - v x) ^ 2 * (u x + v x) := by
    intro x
    have s1 : ∑ i, fderiv ℝ u x (Pi.single i 1) *
        fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
        = ∑ i, fderiv ℝ u x (Pi.single i 1) * (fderiv ℝ u x (Pi.single i 1) *
          (1 + (v x / u x) ^ 2) - 2 * (v x / u x) * fderiv ℝ v x (Pi.single i 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [dphi1 u v hu hv hu0' x]
    have s2 : ∑ i, fderiv ℝ v x (Pi.single i 1) *
        fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1)
        = ∑ i, fderiv ℝ v x (Pi.single i 1) * (2 * (u x / v x) * fderiv ℝ u x (Pi.single i 1)
          - (1 + (u x / v x) ^ 2) * fderiv ℝ v x (Pi.single i 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [dphi2 u v hu hv hv0' x]
    have h3 := pt_alg (N := N) (u x) (v x)
      (fun i => fderiv ℝ u x (Pi.single i 1)) (fun i => fderiv ℝ v x (Pi.single i 1))
    have h4 : d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
        fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
        - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
        fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1)
        = d * ∑ i, ((fderiv ℝ u x (Pi.single i 1) - (u x / v x) * fderiv ℝ v x (Pi.single i 1)) ^ 2
          + (fderiv ℝ v x (Pi.single i 1) - (v x / u x) * fderiv ℝ u x (Pi.single i 1)) ^ 2) := by
      rw [← mul_sub, s1, s2, h3]
    have h5 := pt_res (r x) (K x) (u x) (v x) (hu0' x) (hv0' x) (hK0 x).ne'
    rw [h4]
    linarith
  have hnn : ∀ x, 0 ≤ ((d * ∑ i, fderiv ℝ u x (Pi.single i 1) *
      fderiv ℝ (fun y => u y - v y ^ 2 / u y) x (Pi.single i 1)
      - d * ∑ i, fderiv ℝ v x (Pi.single i 1) *
      fderiv ℝ (fun y => u y ^ 2 / v y - v y) x (Pi.single i 1))
      - r x * u x * (1 - u x / K x) * (u x - v x ^ 2 / u x)
      + r x * v x * (1 - v x / K x) * (u x ^ 2 / v x - v x)) := by
    intro x
    rw [hG x]
    have : 0 < r x / K x := div_pos (hr0 x) (hK0 x)
    have : 0 < u x + v x := add_pos (hu0 x) (hv0 x)
    positivity
  have key : ∀ (G : (Fin N → ℝ) → ℝ), (∀ x, 0 ≤ G x) → Integrable G (volume.restrict Ω) →
      ∫ x in Ω, G x = 0 → ∀ᵐ x ∂(volume.restrict Ω), G x = 0 := by
    intro G h0 hi hz
    exact (integral_eq_zero_iff_of_nonneg h0 hi).mp hz
  have hae := key _ hnn hGint hzero
  have hae' : u =ᵐ[volume.restrict Ω] v := by
    filter_upwards [hae] with x hx
    rw [hG x] at hx
    have t1 : 0 ≤ d * ∑ i, ((fderiv ℝ u x (Pi.single i 1) - (u x / v x) *
        fderiv ℝ v x (Pi.single i 1)) ^ 2
        + (fderiv ℝ v x (Pi.single i 1) - (v x / u x) * fderiv ℝ u x (Pi.single i 1)) ^ 2) :=
      mul_nonneg hd.le (Finset.sum_nonneg fun i _ => by positivity)
    have hpos : 0 < (r x / K x) * (u x + v x) :=
      mul_pos (div_pos (hr0 x) (hK0 x)) (add_pos (hu0 x) (hv0 x))
    have t2 : (u x - v x) ^ 2 * ((r x / K x) * (u x + v x)) = 0 := by
      have : 0 ≤ (u x - v x) ^ 2 * ((r x / K x) * (u x + v x)) :=
        mul_nonneg (sq_nonneg _) hpos.le
      nlinarith
    have t3 := (mul_eq_zero.mp t2).resolve_right hpos.ne'
    have := pow_eq_zero_iff (two_ne_zero) |>.mp t3
    linarith
  intro x hx
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae' hΩ cu.continuousOn cv.continuousOn hx

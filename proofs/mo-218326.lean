import OMAStatements.S_mo_218326

open OMA.S_mo_218326
open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators NNReal ENNReal Matrix Topology

namespace OMA.P_mo_218326

/-! ### Part A: standard Gaussian product measures, integration by parts, interpolation -/

noncomputable abbrev γ₁ : Measure ℝ := gaussianReal 0 1

noncomputable abbrev gP (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => γ₁

lemma pdf_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal_def]

lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hfun : gaussianPDFReal 0 1 =
      fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    funext t; exact pdf_std t
  have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x :=
    ((h0.fun_neg).div_const 2).congr_deriv (by ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [pdf_std, hfun]
  exact h2.congr_deriv (by ring)

lemma integrable_id_γ₁ : Integrable (fun x : ℝ => x) γ₁ :=
  IsGaussian.integrable_id

lemma integrable_sq_γ₁ : Integrable (fun x : ℝ => x ^ 2) γ₁ := by
  have h2 : MemLp (id : ℝ → ℝ) 2 γ₁ := IsGaussian.memLp_id γ₁ 2 (by norm_num)
  simpa using h2.integrable_sq

lemma integrable_abs_γ₁ : Integrable (fun x : ℝ => |x|) γ₁ :=
  integrable_id_γ₁.abs

lemma integrable_of_bound_γ₁ {f : ℝ → ℝ} (hm : AEStronglyMeasurable f γ₁) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Integrable f γ₁ :=
  Integrable.of_bound hm C (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

lemma integrable_mul_id_of_bound_γ₁ {f : ℝ → ℝ} (hm : AEStronglyMeasurable f γ₁) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : Integrable (fun x => x * f x) γ₁ := by
  refine (integrable_abs_γ₁.const_mul C).mono' (aestronglyMeasurable_id.mul hm)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm C |x|]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg x)

lemma integral_γ₁_eq_lebesgue (f : ℝ → ℝ) :
    ∫ x, f x ∂γ₁ = ∫ x, gaussianPDFReal 0 1 x * f x := by
  simpa [smul_eq_mul] using
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero (f := f)

lemma integrable_γ₁_iff_mul_pdf {f : ℝ → ℝ} :
    Integrable f γ₁ ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  have h : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [h, integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, smul_eq_mul]

/-- One-dimensional Gaussian integration by parts. -/
lemma ibp1 {u u' : ℝ → ℝ} {C₁ C₂ : ℝ} (hd : ∀ x, HasDerivAt u (u' x) x)
    (hu : ∀ x, |u x| ≤ C₁) (hu' : ∀ x, |u' x| ≤ C₂) (hcu' : Continuous u') :
    ∫ x, x * u x ∂γ₁ = ∫ x, u' x ∂γ₁ := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have iu : Integrable u γ₁ := integrable_of_bound_γ₁ hcu.aestronglyMeasurable hu
  have iu' : Integrable u' γ₁ := integrable_of_bound_γ₁ hcu'.aestronglyMeasurable hu'
  have ixu : Integrable (fun x => x * u x) γ₁ :=
    integrable_mul_id_of_bound_γ₁ hcu.aestronglyMeasurable hu
  rw [integral_γ₁_eq_lebesgue, integral_γ₁_eq_lebesgue]
  have h1 : Integrable (u * fun x => -x * gaussianPDFReal 0 1 x) := by
    refine ((integrable_γ₁_iff_mul_pdf.mp ixu).neg).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, Pi.mul_apply]; ring
  have h2 : Integrable (u' * gaussianPDFReal 0 1) := by
    refine (integrable_γ₁_iff_mul_pdf.mp iu').congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have h3 : Integrable (u * gaussianPDFReal 0 1) := by
    refine (integrable_γ₁_iff_mul_pdf.mp iu).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hd x) (fun x _ => hasDerivAt_pdf x) h1 h2 h3
  have hL : ∫ x, u x * (-x * gaussianPDFReal 0 1 x) =
      - ∫ x, gaussianPDFReal 0 1 x * (x * u x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  have hR : ∫ x, u' x * gaussianPDFReal 0 1 x = ∫ x, gaussianPDFReal 0 1 x * u' x := by
    congr 1; ext x; ring
  rw [hL, hR] at hibp
  linarith

/-- Resampling one coordinate of a product of identical probability measures. -/
lemma mp_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (p : ι) :
    MeasurePreserving (fun q : (ι → α) × α => Function.update q.1 p q.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun q : (ι → α) × α => Function.update q.1 p q.2) := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = p
    · subst hj; simpa using measurable_snd
    · have hmj : Measurable fun x : (ι → α) × α => x.1 j :=
        (measurable_pi_apply j).comp measurable_fst
      simpa [Function.update_of_ne hj] using hmj
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hset : (fun q : (ι → α) × α => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s p Set.univ)) ×ˢ (s p) := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = p
        · subst hj; simp
        · have := h j; simpa [Function.update_of_ne hj] using this
      · simpa using h p
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = p
      · subst hj; simpa using h2
      · have := h1 j; simpa [Function.update_of_ne hj] using this
  rw [hset, Measure.prod_prod, Measure.pi_pi]
  have hpt : ∀ j, μ (Function.update s p Set.univ j) =
      Function.update (fun j => μ (s j)) p 1 j := by
    intro j
    by_cases hj : j = p
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp_rw [hpt]
  rw [Finset.prod_update_of_mem (Finset.mem_univ p), one_mul, Finset.sdiff_singleton_eq_erase,
    mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => μ (s j)) (Finset.mem_univ p)

lemma integral_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (p : ι) (f : (ι → α) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : ι => μ)) :
    ∫ x, f x ∂(Measure.pi fun _ : ι => μ) =
      ∫ z, ∫ t, f (Function.update z p t) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  have mp := mp_update μ p
  have hf' : Integrable f (Measure.map (fun q : (ι → α) × α => Function.update q.1 p q.2)
      ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [mp.map_eq]; exact hf
  have hcomp : Integrable (fun q : (ι → α) × α => f (Function.update q.1 p q.2))
      ((Measure.pi fun _ : ι => μ).prod μ) :=
    (integrable_map_measure hf'.aestronglyMeasurable mp.measurable.aemeasurable).mp hf'
  calc ∫ x, f x ∂(Measure.pi fun _ : ι => μ)
      = ∫ x, f x ∂(Measure.map (fun q : (ι → α) × α => Function.update q.1 p q.2)
          ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [mp.map_eq]
    _ = ∫ q, f (Function.update q.1 p q.2) ∂((Measure.pi fun _ : ι => μ).prod μ) :=
        integral_map mp.measurable.aemeasurable hf'.aestronglyMeasurable
    _ = ∫ z, ∫ t, f (Function.update z p t) ∂μ ∂(Measure.pi fun _ : ι => μ) :=
        integral_prod _ hcomp

lemma integrable_abs_coord {ι : Type*} [Fintype ι] (p : ι) :
    Integrable (fun x : ι → ℝ => |x p|) (gP ι) :=
  integrable_comp_eval (μ := fun _ : ι => γ₁) (i := p) integrable_abs_γ₁

lemma cont_dot {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Continuous fun ζ : ι → ℝ => c ⬝ᵥ ζ := by
  unfold dotProduct
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)

lemma abs_dot_le {ι : Type*} [Fintype ι] (c ζ : ι → ℝ) {L : ℝ} (hc : ∀ p, |c p| ≤ L) :
    |c ⬝ᵥ ζ| ≤ ∑ p, L * |ζ p| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc p) (abs_nonneg _)

lemma dot_update {ι : Type*} [Fintype ι] [DecidableEq ι] (c ζ : ι → ℝ) (p : ι) (t : ℝ) :
    c ⬝ᵥ Function.update ζ p t = c ⬝ᵥ ζ + c p * (t - ζ p) := by
  have h : Function.update ζ p t = ζ + Pi.single p (t - ζ p) := by
    funext q
    by_cases hq : q = p
    · subst hq; simp
    · simp [Function.update_of_ne hq, Pi.single_eq_of_ne hq]
  rw [h, dotProduct_add, dotProduct_single]

/-- Gaussian integration by parts in one coordinate of a standard Gaussian vector. -/
lemma ibp {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) {u u' : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hcu : Continuous u) (hcu' : Continuous u')
    (hu : ∀ x, |u x| ≤ C₁) (hu' : ∀ x, |u' x| ≤ C₂)
    (hd : ∀ x, HasDerivAt (fun t => u (Function.update x p t)) (u' x) (x p)) :
    ∫ x, x p * u x ∂gP ι = ∫ x, u' x ∂gP ι := by
  have i1 : Integrable (fun x : ι → ℝ => x p * u x) (gP ι) := by
    refine ((integrable_abs_coord p).const_mul C₁).mono'
      (((continuous_apply p).mul hcu).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
    exact mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)
  have i2 : Integrable u' (gP ι) :=
    Integrable.of_bound hcu'.aestronglyMeasurable C₂
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hu' x)
  rw [integral_update γ₁ p _ i1, integral_update γ₁ p _ i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.update_self]
  refine ibp1 (C₁ := C₁) (C₂ := C₂) (fun t => ?_) (fun t => hu _) (fun t => hu' _)
    (hcu'.comp (continuous_const.update p continuous_id))
  have := hd (Function.update z p t)
  simpa [Function.update_idem, Function.update_self] using this

/-- A `C²` function with bounded first and second derivatives, in coordinates. -/
structure Nice {K : Type*} [Fintype K] (Φ : (K → ℝ) → ℝ) (g : K → (K → ℝ) → ℝ)
    (h : K → K → (K → ℝ) → ℝ) (M : ℝ) : Prop where
  diff : Differentiable ℝ Φ
  line : ∀ z w, HasDerivAt (fun t : ℝ => Φ (z + t • w)) (∑ a, g a z * w a) 0
  line2 : ∀ a z w, HasDerivAt (fun t : ℝ => g a (z + t • w)) (∑ b, h a b z * w b) 0
  gcont : ∀ a, Continuous (g a)
  hcont : ∀ a b, Continuous (h a b)
  gbd : ∀ a z, |g a z| ≤ M
  hbd : ∀ a b z, |h a b z| ≤ M

section NiceLemmas

variable {K : Type*} [Fintype K] {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ}
  {h : K → K → (K → ℝ) → ℝ} {M : ℝ}

lemma shift_line {f : (K → ℝ) → ℝ} {d : (K → ℝ) → ℝ} (z w : K → ℝ)
    (h0 : ∀ z, HasDerivAt (fun t : ℝ => f (z + t • w)) (d z) 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • w)) (d (z + t • w)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have h2 := HasDerivAt.comp_of_eq t (h0 (z + t • w)) h1 (by simp)
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp]
  congr 1
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Nice.fderiv_apply (hN : Nice Φ g h M) (z w : K → ℝ) :
    fderiv ℝ Φ z w = ∑ a, g a z * w a := by
  have hz : z + (0 : ℝ) • w = z := by simp
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • w) := by
    rw [hz]; exact (hN.diff z).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => Φ (z + t • w)) (fderiv ℝ Φ z w) 0 :=
    h1.comp_hasDerivAt 0 hline
  exact h2.unique (hN.line z w)

lemma Nice.growth (hN : Nice Φ g h M) (z : K → ℝ) :
    |Φ z| ≤ |Φ 0| + ∑ a, M * |z a| := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => Φ ((0 : K → ℝ) + s • z))
      (∑ a, g a ((0 : K → ℝ) + t • z) * z a) (Set.Icc 0 1) t := fun t _ =>
    (shift_line (f := Φ) (d := fun y => ∑ a, g a y * z a) 0 z
      (fun y => hN.line y z) t).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖∑ a, g a ((0 : K → ℝ) + t • z) * z a‖ ≤ ∑ a, M * |z a| := by
    intro t _
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hN.gbd a _) (abs_nonneg _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [zero_add, one_smul, zero_smul, Real.norm_eq_abs] at key
  have := abs_sub_abs_le_abs_sub (Φ z) (Φ 0)
  linarith

end NiceLemmas

/-- Gaussian interpolation: derivative of the expectation of a nice function of a Gaussian
family whose coefficient vectors move differentiably. -/
theorem GI {K ι : Type*} [Fintype K] [Fintype ι] [DecidableEq ι]
    {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ} {h : K → K → (K → ℝ) → ℝ} {M : ℝ}
    (hN : Nice Φ g h M) (C C' : ℝ → K → ι → ℝ) (L : ℝ)
    (hC : ∀ θ a p, HasDerivAt (fun t => C t a p) (C' θ a p) θ)
    (hCb : ∀ θ a p, |C θ a p| ≤ L) (hC'b : ∀ θ a p, |C' θ a p| ≤ L) (θ : ℝ) :
    HasDerivAt (fun t => ∫ ζ, Φ (fun a => C t a ⬝ᵥ ζ) ∂gP ι)
      (∑ a, ∑ b, (C' θ a ⬝ᵥ C θ b) * ∫ ζ, h a b (fun a => C θ a ⬝ᵥ ζ) ∂gP ι) θ := by
  have hZc : ∀ t, Continuous fun ζ : ι → ℝ => (fun a => C t a ⬝ᵥ ζ) := fun t =>
    continuous_pi fun a => cont_dot (C t a)
  have hΦc : Continuous Φ := hN.diff.continuous
  set bound : (ι → ℝ) → ℝ := fun ζ => ∑ _a : K, M * ∑ p, L * |ζ p| with hbound
  have hbound_int : Integrable bound (gP ι) :=
    integrable_finsetSum _ fun a _ =>
      (integrable_finsetSum _ fun p _ => (integrable_abs_coord p).const_mul L).const_mul M
  have hF_int : Integrable (fun ζ : ι → ℝ => Φ (fun a => C θ a ⬝ᵥ ζ)) (gP ι) := by
    have hdom : Integrable (fun ζ : ι → ℝ => |Φ 0| + bound ζ) (gP ι) :=
      (integrable_const _).add hbound_int
    refine hdom.mono' (hΦc.comp (hZc θ)).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs]
    refine (hN.growth _).trans ?_
    have : ∑ a, M * |C θ a ⬝ᵥ ζ| ≤ bound ζ := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hM : 0 ≤ M
      · exact mul_le_mul_of_nonneg_left (abs_dot_le _ _ (hCb θ a)) hM
      · exact absurd (le_trans (abs_nonneg _) (hN.gbd a 0)) hM
    linarith
  have hderiv : ∀ (ζ : ι → ℝ) (t : ℝ), HasDerivAt (fun s => Φ (fun a => C s a ⬝ᵥ ζ))
      (∑ a, g a (fun a => C t a ⬝ᵥ ζ) * (C' t a ⬝ᵥ ζ)) t := by
    intro ζ t
    have hZ : HasDerivAt (fun s => (fun a => C s a ⬝ᵥ ζ)) (fun a => C' t a ⬝ᵥ ζ) t := by
      refine hasDerivAt_pi.mpr fun a => ?_
      unfold dotProduct
      exact HasDerivAt.fun_sum fun p _ => (hC t a p).mul_const (ζ p)
    have := (hN.diff (fun a => C t a ⬝ᵥ ζ)).hasFDerivAt.comp_hasDerivAt t hZ
    rw [hN.fderiv_apply] at this
    exact this
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gP ι) (s := Set.univ) (x₀ := θ) (bound := bound)
    (F := fun t ζ => Φ (fun a => C t a ⬝ᵥ ζ))
    (F' := fun t ζ => ∑ a, g a (fun a => C t a ⬝ᵥ ζ) * (C' t a ⬝ᵥ ζ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hΦc.comp (hZc t)).aestronglyMeasurable)
    hF_int
    (Continuous.aestronglyMeasurable (continuous_finsetSum _ fun a _ =>
      ((hN.gcont a).comp (hZc θ)).mul (cont_dot _)))
    (ae_of_all _ fun ζ t _ => by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hN.gbd a _) (abs_dot_le _ _ (hC'b t a)) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hN.gbd a 0)))
    hbound_int
    (ae_of_all _ fun ζ t _ => hderiv ζ t)
  refine hmain.2.congr_deriv ?_
  -- compute the integral of the derivative by Gaussian integration by parts
  have hterm : ∀ a p, ∫ ζ : ι → ℝ, ζ p * g a (fun a => C θ a ⬝ᵥ ζ) ∂gP ι =
      ∑ b, C θ b p * ∫ ζ : ι → ℝ, h a b (fun a => C θ a ⬝ᵥ ζ) ∂gP ι := by
    intro a p
    have hint : ∀ b, Integrable (fun ζ : ι → ℝ => h a b (fun a => C θ a ⬝ᵥ ζ)) (gP ι) :=
      fun b => Integrable.of_bound ((hN.hcont a b).comp (hZc θ)).aestronglyMeasurable M
        (ae_of_all _ fun ζ => by simpa [Real.norm_eq_abs] using hN.hbd a b _)
    have h1 := ibp (ι := ι) p
      (u := fun ζ => g a (fun a => C θ a ⬝ᵥ ζ))
      (u' := fun ζ => ∑ b, h a b (fun a => C θ a ⬝ᵥ ζ) * C θ b p)
      (C₁ := M) (C₂ := ∑ _b : K, M * L)
      ((hN.gcont a).comp (hZc θ))
      (continuous_finsetSum _ fun b _ => ((hN.hcont a b).comp (hZc θ)).mul continuous_const)
      (fun ζ => hN.gbd a _)
      (fun ζ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hN.hbd a b _) (hCb θ b p) (abs_nonneg _)
          (le_trans (abs_nonneg _) (hN.hbd a b 0)))
      (fun ζ => by
        have h0 := shift_line (f := g a)
          (d := fun y => ∑ b, h a b y * C θ b p)
          (fun a => C θ a ⬝ᵥ ζ) (fun b => C θ b p) (fun y => hN.line2 a y _) 0
        have hs : HasDerivAt (fun t : ℝ => t - ζ p) 1 (ζ p) := by
          simpa using (hasDerivAt_id (ζ p)).sub_const (ζ p)
        have h2 := HasDerivAt.comp_of_eq (ζ p) h0 hs (by simp)
        refine (h2.congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)
        · simp
        · simp only [Function.comp]
          congr 1
          ext b
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_update]
          ring)
    rw [h1, integral_finsetSum _ fun b _ => (hint b).mul_const _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, mul_comm]
  have hint_g : ∀ a p, Integrable (fun ζ : ι → ℝ => ζ p * g a (fun a => C θ a ⬝ᵥ ζ)) (gP ι) := by
    intro a p
    refine ((integrable_abs_coord p).const_mul M).mono'
      (((continuous_apply p).mul ((hN.gcont a).comp (hZc θ))).aestronglyMeasurable)
      (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hN.gbd a _) (abs_nonneg _)
  have hexp : ∀ ζ : ι → ℝ, (∑ a, g a (fun a => C θ a ⬝ᵥ ζ) * (C' θ a ⬝ᵥ ζ)) =
      ∑ a, ∑ p, C' θ a p * (ζ p * g a (fun a => C θ a ⬝ᵥ ζ)) := by
    intro ζ
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun p _ => (hint_g a p).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun p _ => (hint_g a p).const_mul _]
  simp_rw [integral_const_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring


/-! ### Part B: block marginals, rotation invariance, the comparison inequality -/

lemma integral_comp_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (f : (ι₁ → ℝ) → ℝ) :
    ∫ ζ, f (fun p => ζ (Sum.inl p)) ∂gP (ι₁ ⊕ ι₂) = ∫ ξ, f ξ ∂gP ι₁ := by
  have mp := measurePreserving_sumPiEquivProdPi (X := fun _ : ι₁ ⊕ ι₂ => ℝ) (fun _ => γ₁)
  have h1 := mp.integral_comp' (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) => f q.1)
  have h2 := integral_fun_fst (μ := gP ι₁) (ν := gP ι₂) f
  exact h1.trans (h2.trans (by simp))

lemma integral_comp_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (f : (ι₂ → ℝ) → ℝ) :
    ∫ ζ, f (fun p => ζ (Sum.inr p)) ∂gP (ι₁ ⊕ ι₂) = ∫ ξ, f ξ ∂gP ι₂ := by
  have mp := measurePreserving_sumPiEquivProdPi (X := fun _ : ι₁ ⊕ ι₂ => ℝ) (fun _ => γ₁)
  have h1 := mp.integral_comp' (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) => f q.2)
  have h2 := integral_fun_snd (μ := gP ι₁) (ν := gP ι₂) f
  exact h1.trans (h2.trans (by simp))

lemma integral_inl_mul_inr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : (ι₁ → ℝ) → ℝ) (g : (ι₂ → ℝ) → ℝ) :
    ∫ ζ, f (fun p => ζ (Sum.inl p)) * g (fun p => ζ (Sum.inr p)) ∂gP (ι₁ ⊕ ι₂) =
      (∫ ξ, f ξ ∂gP ι₁) * ∫ η, g η ∂gP ι₂ := by
  have mp := measurePreserving_sumPiEquivProdPi (X := fun _ : ι₁ ⊕ ι₂ => ℝ) (fun _ => γ₁)
  have h1 := mp.integral_comp' (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) => f q.1 * g q.2)
  have h2 := integral_prod_mul (μ := gP ι₁) (ν := gP ι₂) f g
  exact h1.trans h2

lemma rot1 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (γ₁.prod γ₁).map (fun q : ℝ × ℝ => c * q.1 + s * q.2) = γ₁ := by
  have h1 : (γ₁.map (c * ·)).prod (γ₁.map (s * ·)) =
      (γ₁.prod γ₁).map (Prod.map (c * ·) (s * ·)) :=
    Measure.map_prod_map _ _ (measurable_const_mul c) (measurable_const_mul s)
  have h2 : ((γ₁.prod γ₁).map (Prod.map (c * ·) (s * ·))).map (fun q : ℝ × ℝ => q.1 + q.2) =
      (γ₁.prod γ₁).map (fun q : ℝ × ℝ => c * q.1 + s * q.2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← h2, ← h1, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  have h3 := gaussianReal_conv_gaussianReal (m₁ := c * 0) (m₂ := s * 0)
    (v₁ := (.mk (c ^ 2) (sq_nonneg _) * 1)) (v₂ := (.mk (s ^ 2) (sq_nonneg _) * 1))
  have h4 : ((.mk (c ^ 2) (sq_nonneg _) * 1 : ℝ≥0) + (.mk (s ^ 2) (sq_nonneg _) * 1)) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
    exact hcs
  have e0 : c * 0 + s * 0 = (0 : ℝ) := by ring
  rw [h4, e0] at h3
  exact h3

/-- Rotation invariance: `c ξ + s η` is standard Gaussian when `ξ, η` are independent standard
Gaussian vectors and `c² + s² = 1`. -/
lemma rot_map {ι : Type*} [Fintype ι] {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (gP (ι ⊕ ι)).map (fun ζ : ι ⊕ ι → ℝ => fun p => c * ζ (Sum.inl p) + s * ζ (Sum.inr p)) =
      gP ι := by
  have mp1 := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ ι => ℝ) (fun _ => γ₁)
  have mp2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => γ₁) (fun _ => γ₁)).symm
  have mp3 := mp2.comp mp1
  have h5 : (Measure.pi fun _ : ι => γ₁.prod γ₁).map
      (fun (w : ι → ℝ × ℝ) (p : ι) => c * (w p).1 + s * (w p).2) = gP ι := by
    have := Measure.pi_map_pi (ι := ι) (μ := fun _ : ι => γ₁.prod γ₁)
      (f := fun _ (q : ℝ × ℝ) => c * q.1 + s * q.2)
      (hμ := fun _ => by rw [rot1 hcs]; infer_instance)
      (fun _ => by fun_prop)
    rw [this]
    simp_rw [rot1 hcs]
  rw [← h5, ← mp3.map_eq, Measure.map_map (by fun_prop) mp3.measurable]
  rfl

lemma integral_rot {ι : Type*} [Fintype ι] {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {G : (ι → ℝ) → ℝ} (hG : Continuous G) :
    ∫ ζ, G (fun p => c * ζ (Sum.inl p) + s * ζ (Sum.inr p)) ∂gP (ι ⊕ ι) = ∫ x, G x ∂gP ι := by
  have hm : Measurable (fun ζ : ι ⊕ ι → ℝ => fun p => c * ζ (Sum.inl p) + s * ζ (Sum.inr p)) := by
    fun_prop
  rw [← rot_map (ι := ι) hcs, integral_map hm.aemeasurable hG.aestronglyMeasurable]

lemma dot_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (a₁ b₁ : ι₁ → ℝ) (a₂ b₂ : ι₂ → ℝ) :
    Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma dot_elim_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (a₁ : ι₁ → ℝ) (a₂ : ι₂ → ℝ)
    (ζ : ι₁ ⊕ ι₂ → ℝ) :
    Sum.elim a₁ a₂ ⬝ᵥ ζ = a₁ ⬝ᵥ (fun p => ζ (Sum.inl p)) + a₂ ⬝ᵥ (fun p => ζ (Sum.inr p)) := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma abs_le_sum_abs {K ι : Type*} [Fintype K] [Fintype ι] (A : K → ι → ℝ) (a : K) (p : ι) :
    |A a p| ≤ ∑ a, ∑ p, |A a p| := by
  have h1 : |A a p| ≤ ∑ p, |A a p| :=
    Finset.single_le_sum (f := fun p => |A a p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  have h2 : (∑ p, |A a p|) ≤ ∑ a, ∑ p, |A a p| :=
    Finset.single_le_sum (f := fun a => ∑ p, |A a p|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  exact h1.trans h2

/-- Comparison inequality (Slepian / Gordon type) for a nice function. -/
theorem gordon {K ι₁ ι₂ : Type*} [Fintype K] [Fintype ι₁] [Fintype ι₂]
    {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ} {h : K → K → (K → ℝ) → ℝ} {M : ℝ}
    (hN : Nice Φ g h M) (A : K → ι₁ → ℝ) (B : K → ι₂ → ℝ)
    (hsign : ∀ z, 0 ≤ ∑ a, ∑ b, (B a ⬝ᵥ B b - A a ⬝ᵥ A b) * h a b z) :
    ∫ ξ, Φ (fun a => A a ⬝ᵥ ξ) ∂gP ι₁ ≤ ∫ η, Φ (fun a => B a ⬝ᵥ η) ∂gP ι₂ := by
  classical
  set C : ℝ → K → ι₁ ⊕ ι₂ → ℝ := fun t a =>
    Sum.elim (fun p => Real.cos t * A a p) (fun p => Real.sin t * B a p) with hCdef
  set C' : ℝ → K → ι₁ ⊕ ι₂ → ℝ := fun t a =>
    Sum.elim (fun p => -Real.sin t * A a p) (fun p => Real.cos t * B a p) with hC'def
  set L : ℝ := (∑ a, ∑ p, |A a p|) + ∑ a, ∑ p, |B a p| with hL
  have hA_le : ∀ a p, |A a p| ≤ L := fun a p =>
    (abs_le_sum_abs A a p).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hB_le : ∀ a p, |B a p| ≤ L := fun a p =>
    (abs_le_sum_abs B a p).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hC : ∀ θ a p, HasDerivAt (fun t => C t a p) (C' θ a p) θ := by
    intro θ a p
    cases p with
    | inl p => simpa [C, C'] using (Real.hasDerivAt_cos θ).mul_const (A a p)
    | inr p => simpa [C, C'] using (Real.hasDerivAt_sin θ).mul_const (B a p)
  have hCb : ∀ θ a p, |C θ a p| ≤ L := by
    intro θ a p
    cases p with
    | inl p =>
      simp only [C, Sum.elim_inl]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hA_le a p)
    | inr p =>
      simp only [C, Sum.elim_inr]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hB_le a p)
  have hC'b : ∀ θ a p, |C' θ a p| ≤ L := by
    intro θ a p
    cases p with
    | inl p =>
      simp only [C', Sum.elim_inl]
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hA_le a p)
    | inr p =>
      simp only [C', Sum.elim_inr]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hB_le a p)
  set φ : ℝ → ℝ := fun t => ∫ ζ, Φ (fun a => C t a ⬝ᵥ ζ) ∂gP (ι₁ ⊕ ι₂) with hφdef
  have hZc : ∀ t, Continuous fun ζ : ι₁ ⊕ ι₂ → ℝ => (fun a => C t a ⬝ᵥ ζ) := fun t =>
    continuous_pi fun a => cont_dot (C t a)
  have hφ : ∀ θ, HasDerivAt φ (Real.sin θ * Real.cos θ *
      ∫ ζ, ∑ a, ∑ b, (B a ⬝ᵥ B b - A a ⬝ᵥ A b) * h a b (fun a => C θ a ⬝ᵥ ζ)
        ∂gP (ι₁ ⊕ ι₂)) θ := by
    intro θ
    refine (GI hN C C' L hC hCb hC'b θ).congr_deriv ?_
    have hdot : ∀ a b, C' θ a ⬝ᵥ C θ b =
        Real.sin θ * Real.cos θ * (B a ⬝ᵥ B b - A a ⬝ᵥ A b) := by
      intro a b
      simp only [C, C', dot_elim]
      simp only [dotProduct, mul_sub, Finset.mul_sum]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun p _ => by ring
    have hint : ∀ a b, Integrable (fun ζ : ι₁ ⊕ ι₂ → ℝ => h a b (fun a => C θ a ⬝ᵥ ζ))
        (gP (ι₁ ⊕ ι₂)) := fun a b =>
      Integrable.of_bound ((hN.hcont a b).comp (hZc θ)).aestronglyMeasurable M
        (ae_of_all _ fun ζ => by simpa [Real.norm_eq_abs] using hN.hbd a b _)
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, hdot]
    ring
  have hmono : MonotoneOn φ (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hφ x).continuousAt.continuousWithinAt
    · exact fun x _ => (hφ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφ x).deriv]
      have hs : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])
      have hc : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
      exact mul_nonneg (mul_nonneg hs hc) (integral_nonneg fun ζ => hsign _)
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have h01 := hmono (Set.left_mem_Icc.mpr hpi) (Set.right_mem_Icc.mpr hpi) hpi
  have e0 : φ 0 = ∫ ξ, Φ (fun a => A a ⬝ᵥ ξ) ∂gP ι₁ := by
    rw [← integral_comp_inl (ι₂ := ι₂) (fun ξ => Φ (fun a => A a ⬝ᵥ ξ))]
    simp only [hφdef, C, dot_elim_right, Real.cos_zero, Real.sin_zero, one_mul, zero_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    beta_reduce
    congr 1
    funext a
    simp [dotProduct]
  have e1 : φ (π / 2) = ∫ η, Φ (fun a => B a ⬝ᵥ η) ∂gP ι₂ := by
    rw [← integral_comp_inr (ι₁ := ι₁) (fun η => Φ (fun a => B a ⬝ᵥ η))]
    simp only [hφdef, C, dot_elim_right, Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul,
      zero_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    beta_reduce
    congr 1
    funext a
    simp [dotProduct]
  rw [e0, e1] at h01
  exact h01

/-! ### Part C: the smooth min-max function -/

section SMM

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def sS (β : ℝ) (z : I × J → ℝ) (i : I) : ℝ := ∑ j, Real.exp (β * z (i, j))

noncomputable def sT (β : ℝ) (z : I × J → ℝ) : ℝ := ∑ i, (sS β z i)⁻¹

/-- Smooth version of `min_i max_j z (i, j)`. -/
noncomputable def smm (β : ℝ) (z : I × J → ℝ) : ℝ := -β⁻¹ * Real.log (sT β z)

noncomputable def sq (β : ℝ) (z : I × J → ℝ) (a : I × J) : ℝ :=
  Real.exp (β * z a) / sS β z a.1

noncomputable def sg (β : ℝ) (a : I × J) (z : I × J → ℝ) : ℝ :=
  Real.exp (β * z a) / sS β z a.1 ^ 2 / sT β z

noncomputable def sh [DecidableEq I] [DecidableEq J] (β : ℝ) (a b : I × J) (z : I × J → ℝ) : ℝ :=
  β * sg β a z * ((if a = b then 1 else 0) - 2 * ((if a.1 = b.1 then 1 else 0) * sq β z b)
    + sg β b z)

noncomputable def sQ (β : ℝ) (z w : I × J → ℝ) (i : I) : ℝ :=
  ∑ j, Real.exp (β * z (i, j)) * w (i, j)

noncomputable def sR (β : ℝ) (z w : I × J → ℝ) : ℝ := ∑ i, sQ β z w i / sS β z i ^ 2

lemma sS_pos [Nonempty J] (β : ℝ) (z : I × J → ℝ) (i : I) : 0 < sS β z i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma sT_pos [Nonempty I] [Nonempty J] (β : ℝ) (z : I × J → ℝ) : 0 < sT β z :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (sS_pos β z i)) Finset.univ_nonempty

lemma exp_le_sS (β : ℝ) (z : I × J → ℝ) (a : I × J) : Real.exp (β * z a) ≤ sS β z a.1 :=
  Finset.single_le_sum (f := fun j => Real.exp (β * z (a.1, j)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a.2)

lemma inv_sS_le_sT [Nonempty J] (β : ℝ) (z : I × J → ℝ) (i : I) : (sS β z i)⁻¹ ≤ sT β z :=
  Finset.single_le_sum (f := fun i => (sS β z i)⁻¹)
    (fun i _ => (inv_pos.mpr (sS_pos β z i)).le) (Finset.mem_univ i)

lemma sq_nonneg' [Nonempty J] (β : ℝ) (z : I × J → ℝ) (a : I × J) : 0 ≤ sq β z a :=
  div_nonneg (Real.exp_pos _).le (sS_pos β z a.1).le

lemma sq_le_one [Nonempty J] (β : ℝ) (z : I × J → ℝ) (a : I × J) : sq β z a ≤ 1 :=
  (div_le_one (sS_pos β z a.1)).mpr (exp_le_sS β z a)

lemma sg_nonneg [Nonempty I] [Nonempty J] (β : ℝ) (a : I × J) (z : I × J → ℝ) : 0 ≤ sg β a z :=
  div_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sT_pos β z).le

lemma sg_le_sq [Nonempty I] [Nonempty J] (β : ℝ) (a : I × J) (z : I × J → ℝ) :
    sg β a z ≤ sq β z a := by
  have hS := sS_pos β z a.1
  have hT := sT_pos β z
  have h1 : sg β a z = sq β z a * ((sS β z a.1)⁻¹ / sT β z) := by
    unfold sg sq
    field_simp
  rw [h1]
  refine mul_le_of_le_one_right (sq_nonneg' β z a) ?_
  exact (div_le_one hT).mpr (inv_sS_le_sT β z a.1)

lemma sum_sg_mul [Nonempty I] [Nonempty J] (β : ℝ) (z w : I × J → ℝ) :
    ∑ a, sg β a z * w a = sR β z w / sT β z := by
  rw [Fintype.sum_prod_type]
  unfold sR
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sQ
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sg
  ring

lemma sum_sg [Nonempty I] [Nonempty J] (β : ℝ) (z : I × J → ℝ) : ∑ a, sg β a z = 1 := by
  have h := sum_sg_mul β z (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have hR : sR β z (fun _ => 1) = sT β z := by
    unfold sR sT
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS := (sS_pos β z i).ne'
    have : sQ β z (fun _ => 1) i = sS β z i := by
      unfold sQ sS
      simp
    rw [this]
    field_simp
  rw [hR]
  exact div_self (sT_pos β z).ne'

lemma sg_le_one [Nonempty I] [Nonempty J] (β : ℝ) (a : I × J) (z : I × J → ℝ) : sg β a z ≤ 1 := by
  rw [← sum_sg β z]
  exact Finset.single_le_sum (f := fun a => sg β a z) (fun a _ => sg_nonneg β a z)
    (Finset.mem_univ a)

lemma hasDerivAt_expline (β : ℝ) (z w : I × J → ℝ) (a : I × J) :
    HasDerivAt (fun t : ℝ => Real.exp (β * (z + t • w) a))
      (β * (Real.exp (β * z a) * w a)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => β * (z a + t * w a)) (β * w a) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (w a)).const_add (z a)).const_mul β
    simpa using this
  have h2 := h1.exp
  simp only [zero_mul, add_zero] at h2
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma hasDerivAt_sS (β : ℝ) (z w : I × J → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => sS β (z + t • w) i) (β * sQ β z w i) 0 := by
  unfold sS sQ
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun j _ => hasDerivAt_expline β z w (i, j)

lemma hasDerivAt_sT [Nonempty J] (β : ℝ) (z w : I × J → ℝ) :
    HasDerivAt (fun t : ℝ => sT β (z + t • w)) (-(β * sR β z w)) 0 := by
  unfold sT
  have h : ∀ i ∈ (Finset.univ : Finset I), HasDerivAt (fun t : ℝ => (sS β (z + t • w) i)⁻¹)
      (-(β * sQ β z w i) / sS β z i ^ 2) 0 := by
    intro i _
    have h0 : sS β (z + (0 : ℝ) • w) i ≠ 0 := by
      rw [zero_smul, add_zero]; exact (sS_pos β z i).ne'
    have := (hasDerivAt_sS β z w i).fun_inv h0
    rw [zero_smul, add_zero] at this
    exact this
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  unfold sR
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hasDerivAt_smm [Nonempty I] [Nonempty J] {β : ℝ} (hβ : β ≠ 0) (z w : I × J → ℝ) :
    HasDerivAt (fun t : ℝ => smm β (z + t • w)) (∑ a, sg β a z * w a) 0 := by
  unfold smm
  have h0 : sT β (z + (0 : ℝ) • w) ≠ 0 := by
    rw [zero_smul, add_zero]; exact (sT_pos β z).ne'
  have h1 := ((hasDerivAt_sT β z w).log h0).const_mul (-β⁻¹)
  rw [zero_smul, add_zero] at h1
  refine h1.congr_deriv ?_
  rw [sum_sg_mul, neg_div, neg_mul_neg, mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]

lemma sum_sh_mul [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] (β : ℝ)
    (a : I × J) (z w : I × J → ℝ) :
    ∑ b, sh β a b z * w b =
      β * sg β a z * (w a - 2 * (sQ β z w a.1 / sS β z a.1) + sR β z w / sT β z) := by
  have e : ∀ b, sh β a b z * w b = β * sg β a z * ((if a = b then 1 else 0) * w b
      - 2 * ((if a.1 = b.1 then 1 else 0) * (sq β z b * w b)) + sg β b z * w b) := by
    intro b; unfold sh; ring
  have s1 : ∑ b, (if a = b then (1 : ℝ) else 0) * w b = w a := by
    simp [ite_mul]
  have s2 : ∑ b : I × J, (if a.1 = b.1 then (1 : ℝ) else 0) * (sq β z b * w b) =
      sQ β z w a.1 / sS β z a.1 := by
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a.1]
    · simp only [if_true]
      unfold sQ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold sq
      ring
    · intro i _ hi
      have : ¬ a.1 = i := fun h => hi h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    s1, s2, sum_sg_mul]

lemma hasDerivAt_sg [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] (β : ℝ)
    (a : I × J) (z w : I × J → ℝ) :
    HasDerivAt (fun t : ℝ => sg β a (z + t • w)) (∑ b, sh β a b z * w b) 0 := by
  have hS := (sS_pos β z a.1).ne'
  have hT := (sT_pos β z).ne'
  have hS0 : sS β (z + (0 : ℝ) • w) a.1 ^ 2 ≠ 0 := by
    rw [zero_smul, add_zero]; exact pow_ne_zero 2 hS
  have hT0 : sT β (z + (0 : ℝ) • w) ≠ 0 := by
    rw [zero_smul, add_zero]; exact hT
  have h1 := ((hasDerivAt_expline β z w a).fun_div ((hasDerivAt_sS β z w a.1).fun_pow 2) hS0).fun_div
    (hasDerivAt_sT β z w) hT0
  simp only [zero_smul, add_zero] at h1
  unfold sg
  refine h1.congr_deriv ?_
  rw [sum_sh_mul]
  unfold sg
  field_simp
  ring

lemma continuous_sS (β : ℝ) (i : I) : Continuous fun z : I × J → ℝ => sS β z i := by
  unfold sS
  exact continuous_finsetSum _ fun j _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))

lemma continuous_sT [Nonempty J] (β : ℝ) : Continuous fun z : I × J → ℝ => sT β z := by
  unfold sT
  exact continuous_finsetSum _ fun i _ =>
    (continuous_sS β i).inv₀ fun z => (sS_pos β z i).ne'

lemma continuous_sq [Nonempty J] (β : ℝ) (a : I × J) : Continuous fun z : I × J → ℝ => sq β z a := by
  unfold sq
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div
    (continuous_sS β a.1) fun z => (sS_pos β z a.1).ne'

lemma continuous_sg [Nonempty I] [Nonempty J] (β : ℝ) (a : I × J) :
    Continuous fun z : I × J → ℝ => sg β a z := by
  unfold sg
  exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply _))).div
    ((continuous_sS β a.1).pow 2) fun z => pow_ne_zero 2 (sS_pos β z a.1).ne').div
    (continuous_sT β) fun z => (sT_pos β z).ne'

lemma differentiable_smm [Nonempty I] [Nonempty J] (β : ℝ) :
    Differentiable ℝ (smm β : (I × J → ℝ) → ℝ) := by
  have dS : ∀ i : I, Differentiable ℝ fun z : I × J → ℝ => sS β z i := by
    intro i
    unfold sS
    exact Differentiable.fun_sum fun j _ =>
      Real.differentiable_exp.comp ((differentiable_apply (i, j)).const_mul β)
  have dT : Differentiable ℝ fun z : I × J → ℝ => sT β z := by
    unfold sT
    exact Differentiable.fun_sum fun i _ => (dS i).fun_inv fun z => (sS_pos β z i).ne'
  unfold smm
  exact (dT.log fun z => (sT_pos β z).ne').const_mul _

/-- The smooth min-max function is nice. -/
lemma nice_smm [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β) :
    Nice (smm β : (I × J → ℝ) → ℝ) (sg β) (sh β) (4 * β + 1) where
  diff := differentiable_smm β
  line := hasDerivAt_smm hβ.ne'
  line2 := hasDerivAt_sg β
  gcont := continuous_sg β
  hcont := fun a b => by
    unfold sh
    exact (continuous_const.mul (continuous_sg β a)).mul
      ((continuous_const.sub (continuous_const.mul (continuous_const.mul (continuous_sq β b)))).add
        (continuous_sg β b))
  gbd := fun a z => by
    rw [abs_of_nonneg (sg_nonneg β a z)]
    linarith [sg_le_one β a z]
  hbd := fun a b z => by
    unfold sh
    have hg0 := sg_nonneg β a z
    have hg1 := sg_le_one β a z
    have hb0 := sg_nonneg β b z
    have hb1 := sg_le_one β b z
    have hq0 := sq_nonneg' β z b
    have hq1 := sq_le_one β z b
    have hX : |(if a = b then (1 : ℝ) else 0) - 2 * ((if a.1 = b.1 then 1 else 0) * sq β z b)
        + sg β b z| ≤ 4 := by
      rw [abs_le]
      constructor <;> split_ifs <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hg0]
    have : β * sg β a z * |(if a = b then (1 : ℝ) else 0)
        - 2 * ((if a.1 = b.1 then 1 else 0) * sq β z b) + sg β b z| ≤ β * 1 * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg1 hβ.le) hX (abs_nonneg _) (by positivity)
    linarith

lemma smm_sign [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (D : I × J → I × J → ℝ) (hD0 : ∀ a, D a a = 0) (hDs : ∀ a b, a.1 = b.1 → D a b ≤ 0)
    (hDd : ∀ a b, a.1 ≠ b.1 → 0 ≤ D a b) (z : I × J → ℝ) :
    0 ≤ ∑ a, ∑ b, D a b * sh β a b z := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [hD0]
  by_cases h1 : a.1 = b.1
  · have hsh : sh β a b z ≤ 0 := by
      unfold sh
      simp only [if_neg hab, if_pos h1]
      have h2 := sg_le_sq β b z
      have hq := sq_nonneg' β z b
      have h3 : (0 : ℝ) - 2 * (1 * sq β z b) + sg β b z ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le (sg_nonneg β a z)) h3
    exact mul_nonneg_of_nonpos_of_nonpos (hDs a b h1) hsh
  · have hsh : 0 ≤ sh β a b z := by
      unfold sh
      simp only [if_neg hab, if_neg h1]
      have h3 : (0 : ℝ) ≤ 0 - 2 * (0 * sq β z b) + sg β b z := by
        have := sg_nonneg β b z
        linarith
      exact mul_nonneg (mul_nonneg hβ.le (sg_nonneg β a z)) h3
    exact mul_nonneg (hDd a b h1) hsh

lemma smm_shift [Nonempty I] [Nonempty J] {β : ℝ} (hβ : β ≠ 0) (z : I × J → ℝ) (t : ℝ) :
    smm β (fun a => z a + t) = smm β z + t := by
  have hS : ∀ i, sS β (fun a => z a + t) i = Real.exp (β * t) * sS β z i := by
    intro i
    unfold sS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hT : sT β (fun a => z a + t) = Real.exp (-(β * t)) * sT β z := by
    unfold sT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS, mul_inv, Real.exp_neg]
  unfold smm
  rw [hT, Real.log_mul (Real.exp_pos _).ne' (sT_pos β z).ne', Real.log_exp]
  field_simp
  ring

lemma smm_ge [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β) (z : I × J → ℝ) (c : ℝ)
    (hrow : ∀ i, ∃ j, c ≤ z (i, j)) :
    c - Real.log (Fintype.card I) / β ≤ smm β z := by
  have hT : sT β z ≤ Fintype.card I * Real.exp (-(β * c)) := by
    unfold sT
    have : ∀ i ∈ (Finset.univ : Finset I), (sS β z i)⁻¹ ≤ Real.exp (-(β * c)) := by
      intro i _
      obtain ⟨j, hj⟩ := hrow i
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      refine le_trans ?_ (exp_le_sS β z (i, j))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hβ.le)
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa using this
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (sT β z) ≤ Real.log (Fintype.card I) - β * c := by
    have := Real.log_le_log (sT_pos β z) hT
    rwa [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  unfold smm
  have hb : 0 < β⁻¹ := inv_pos.mpr hβ
  have : -β⁻¹ * Real.log (sT β z) ≥ -β⁻¹ * (Real.log (Fintype.card I) - β * c) := by
    have := mul_le_mul_of_nonneg_left hlog hb.le
    linarith
  have e : -β⁻¹ * (Real.log (Fintype.card I) - β * c) = c - Real.log (Fintype.card I) / β := by
    field_simp
    ring
  linarith

lemma smm_le [Nonempty I] [Nonempty J] {β : ℝ} (hβ : 0 < β) (z : I × J → ℝ) (c : ℝ)
    (hcol : ∃ i, ∀ j, z (i, j) ≤ c) :
    smm β z ≤ c + Real.log (Fintype.card J) / β := by
  obtain ⟨i, hi⟩ := hcol
  have hcard : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hS : sS β z i ≤ Fintype.card J * Real.exp (β * c) := by
    unfold sS
    have : ∀ j ∈ (Finset.univ : Finset J), Real.exp (β * z (i, j)) ≤ Real.exp (β * c) :=
      fun j _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi j) hβ.le)
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa using this
  have hT : (Fintype.card J * Real.exp (β * c))⁻¹ ≤ sT β z :=
    (inv_anti₀ (sS_pos β z i) hS).trans (inv_sS_le_sT β z i)
  have hpos : 0 < (Fintype.card J * Real.exp (β * c))⁻¹ :=
    inv_pos.mpr (mul_pos hcard (Real.exp_pos _))
  have hlog : -(Real.log (Fintype.card J) + β * c) ≤ Real.log (sT β z) := by
    have := Real.log_le_log hpos hT
    rwa [Real.log_inv, Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  unfold smm
  have hb : 0 < β⁻¹ := inv_pos.mpr hβ
  have h1 := mul_le_mul_of_nonneg_left hlog hb.le
  have e : β⁻¹ * -(Real.log (Fintype.card J) + β * c) = -(c + Real.log (Fintype.card J) / β) := by
    field_simp
    ring
  linarith

end SMM

/-! ### Part D: closure properties of nice functions and the covariance interpolation -/

section NiceClosure

variable {K : Type*} [Fintype K] {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ}
  {h : K → K → (K → ℝ) → ℝ} {M : ℝ}

lemma Nice.comp1 (hN : Nice Φ g h M) (hM : 0 ≤ M) {f f' f'' : ℝ → ℝ} {B₁ B₂ : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hf''c : Continuous f'')
    (hB₁ : ∀ z, |f' (Φ z)| ≤ B₁) (hB₂ : ∀ z, |f'' (Φ z)| ≤ B₂) :
    Nice (fun z => f (Φ z)) (fun a z => f' (Φ z) * g a z)
      (fun a b z => f'' (Φ z) * g a z * g b z + f' (Φ z) * h a b z)
      (B₁ * M + B₂ * M * M) := by
  have hΦc : Continuous Φ := hN.diff.continuous
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun y => (hf' y).continuousAt
  have hB₁0 : 0 ≤ B₁ := le_trans (abs_nonneg _) (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := le_trans (abs_nonneg _) (hB₂ 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => ((hf (Φ z)).differentiableAt).comp z (hN.diff z)
  · intro z w
    have h1 := HasDerivAt.comp_of_eq 0 (hf (Φ z)) (hN.line z w) (by simp)
    refine h1.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · intro a z w
    have h1 := HasDerivAt.comp_of_eq 0 (hf' (Φ z)) (hN.line z w) (by simp)
    have h2 := h1.mul (hN.line2 a z w)
    simp only [Function.comp, zero_smul, add_zero] at h2
    refine h2.congr_deriv ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · exact fun a => (hf'c.comp hΦc).mul (hN.gcont a)
  · exact fun a b => (((hf''c.comp hΦc).mul (hN.gcont a)).mul (hN.gcont b)).add
      ((hf'c.comp hΦc).mul (hN.hcont a b))
  · intro a z
    rw [abs_mul]
    have := mul_le_mul (hB₁ z) (hN.gbd a z) (abs_nonneg _) hB₁0
    have h3 : 0 ≤ B₂ * M * M := mul_nonneg (mul_nonneg hB₂0 hM) hM
    linarith
  · intro a b z
    have h1 : |f'' (Φ z) * g a z * g b z| ≤ B₂ * M * M := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hB₂ z) (hN.gbd a z) (abs_nonneg _) hB₂0) (hN.gbd b z)
        (abs_nonneg _) (mul_nonneg hB₂0 hM)
    have h2 : |f' (Φ z) * h a b z| ≤ B₁ * M := by
      rw [abs_mul]
      exact mul_le_mul (hB₁ z) (hN.hbd a b z) (abs_nonneg _) hB₁0
    have := abs_add_le (f'' (Φ z) * g a z * g b z) (f' (Φ z) * h a b z)
    linarith

lemma Nice.integrable_comp {ι : Type*} [Fintype ι] (hN : Nice Φ g h M) (C : K → ι → ℝ) :
    Integrable (fun x : ι → ℝ => Φ (fun a => C a ⬝ᵥ x)) (gP ι) := by
  have hZc : Continuous fun ζ : ι → ℝ => (fun a => C a ⬝ᵥ ζ) :=
    continuous_pi fun a => cont_dot (C a)
  set L : ℝ := ∑ a, ∑ p, |C a p| with hL
  set bound : (ι → ℝ) → ℝ := fun ζ => ∑ _a : K, M * ∑ p, L * |ζ p| with hbound
  have hbound_int : Integrable bound (gP ι) :=
    integrable_finsetSum _ fun a _ =>
      (integrable_finsetSum _ fun p _ => (integrable_abs_coord p).const_mul L).const_mul M
  have hdom : Integrable (fun ζ : ι → ℝ => |Φ 0| + bound ζ) (gP ι) :=
    (integrable_const _).add hbound_int
  refine hdom.mono' (hN.diff.continuous.comp hZc).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs]
  refine (hN.growth _).trans ?_
  have : ∑ a, M * |C a ⬝ᵥ ζ| ≤ bound ζ := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hM : 0 ≤ M
    · exact mul_le_mul_of_nonneg_left (abs_dot_le _ _ (fun p => abs_le_sum_abs C a p)) hM
    · exact absurd (le_trans (abs_nonneg _) (hN.gbd a 0)) hM
  linarith

end NiceClosure

section NiceProd

variable {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
  {Φ₁ : (K₁ → ℝ) → ℝ} {g₁ : K₁ → (K₁ → ℝ) → ℝ} {h₁ : K₁ → K₁ → (K₁ → ℝ) → ℝ} {M₁ : ℝ}
  {Φ₂ : (K₂ → ℝ) → ℝ} {g₂ : K₂ → (K₂ → ℝ) → ℝ} {h₂ : K₂ → K₂ → (K₂ → ℝ) → ℝ} {M₂ : ℝ}

/-- The product of two bounded nice functions of separate blocks of variables is nice. -/
lemma Nice.prod (hN₁ : Nice Φ₁ g₁ h₁ M₁) (hN₂ : Nice Φ₂ g₂ h₂ M₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {R₁ R₂ : ℝ} (hR₁ : ∀ z, |Φ₁ z| ≤ R₁) (hR₂ : ∀ z, |Φ₂ z| ≤ R₂) :
    Nice (fun z : K₁ ⊕ K₂ → ℝ => Φ₁ (fun a => z (Sum.inl a)) * Φ₂ (fun b => z (Sum.inr b)))
      (fun x z => Sum.elim
        (fun a => g₁ a (fun a => z (Sum.inl a)) * Φ₂ (fun b => z (Sum.inr b)))
        (fun b => Φ₁ (fun a => z (Sum.inl a)) * g₂ b (fun b => z (Sum.inr b))) x)
      (fun x y z => Sum.elim
        (fun a => Sum.elim
          (fun a' => h₁ a a' (fun a => z (Sum.inl a)) * Φ₂ (fun b => z (Sum.inr b)))
          (fun b => g₁ a (fun a => z (Sum.inl a)) * g₂ b (fun b => z (Sum.inr b))) y)
        (fun b => Sum.elim
          (fun a => g₁ a (fun a => z (Sum.inl a)) * g₂ b (fun b => z (Sum.inr b)))
          (fun b' => Φ₁ (fun a => z (Sum.inl a)) * h₂ b b' (fun b => z (Sum.inr b))) y) x)
      (M₁ * R₂ + R₁ * M₂ + M₁ * M₂) := by
  have hR₁0 : 0 ≤ R₁ := le_trans (abs_nonneg _) (hR₁ 0)
  have hR₂0 : 0 ≤ R₂ := le_trans (abs_nonneg _) (hR₂ 0)
  have cl : Continuous fun z : K₁ ⊕ K₂ → ℝ => (fun a => z (Sum.inl a)) :=
    continuous_pi fun a => continuous_apply (Sum.inl a)
  have cr : Continuous fun z : K₁ ⊕ K₂ → ℝ => (fun b => z (Sum.inr b)) :=
    continuous_pi fun b => continuous_apply (Sum.inr b)
  have dl : Differentiable ℝ fun z : K₁ ⊕ K₂ → ℝ => (fun a => z (Sum.inl a)) :=
    differentiable_pi.mpr fun a => differentiable_apply (Sum.inl a)
  have dr : Differentiable ℝ fun z : K₁ ⊕ K₂ → ℝ => (fun b => z (Sum.inr b)) :=
    differentiable_pi.mpr fun b => differentiable_apply (Sum.inr b)
  have c1 : Continuous fun z : K₁ ⊕ K₂ → ℝ => Φ₁ (fun a => z (Sum.inl a)) :=
    hN₁.diff.continuous.comp cl
  have c2 : Continuous fun z : K₁ ⊕ K₂ → ℝ => Φ₂ (fun b => z (Sum.inr b)) :=
    hN₂.diff.continuous.comp cr
  have p1 : 0 ≤ M₁ * R₂ := mul_nonneg hM₁ hR₂0
  have p2 : 0 ≤ R₁ * M₂ := mul_nonneg hR₁0 hM₂
  have p3 : 0 ≤ M₁ * M₂ := mul_nonneg hM₁ hM₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hN₁.diff.comp dl).mul (hN₂.diff.comp dr)
  · intro z w
    have h3 := (hN₁.line (fun a => z (Sum.inl a)) (fun a => w (Sum.inl a))).mul
      (hN₂.line (fun b => z (Sum.inr b)) (fun b => w (Sum.inr b)))
    simp only [zero_smul, add_zero] at h3
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · intro x z w
    cases x with
    | inl a =>
      have h3 := (hN₁.line2 a (fun a => z (Sum.inl a)) (fun a => w (Sum.inl a))).mul
        (hN₂.line (fun b => z (Sum.inr b)) (fun b => w (Sum.inr b)))
      simp only [zero_smul, add_zero] at h3
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    | inr b =>
      have h3 := (hN₁.line (fun a => z (Sum.inl a)) (fun a => w (Sum.inl a))).mul
        (hN₂.line2 b (fun b => z (Sum.inr b)) (fun b => w (Sum.inr b)))
      simp only [zero_smul, add_zero] at h3
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · intro x
    cases x with
    | inl a => exact ((hN₁.gcont a).comp cl).mul c2
    | inr b => exact c1.mul ((hN₂.gcont b).comp cr)
  · intro x y
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact ((hN₁.hcont a a').comp cl).mul c2
      | inr b => exact ((hN₁.gcont a).comp cl).mul ((hN₂.gcont b).comp cr)
    | inr b =>
      cases y with
      | inl a => exact ((hN₁.gcont a).comp cl).mul ((hN₂.gcont b).comp cr)
      | inr b' => exact c1.mul ((hN₂.hcont b b').comp cr)
  · intro x z
    cases x with
    | inl a =>
      simp only [Sum.elim_inl]
      rw [abs_mul]
      have := mul_le_mul (hN₁.gbd a (fun a => z (Sum.inl a))) (hR₂ (fun b => z (Sum.inr b)))
        (abs_nonneg _) hM₁
      linarith
    | inr b =>
      simp only [Sum.elim_inr]
      rw [abs_mul]
      have := mul_le_mul (hR₁ (fun a => z (Sum.inl a))) (hN₂.gbd b (fun b => z (Sum.inr b)))
        (abs_nonneg _) hR₁0
      linarith
  · intro x y z
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        simp only [Sum.elim_inl]
        rw [abs_mul]
        have := mul_le_mul (hN₁.hbd a a' (fun a => z (Sum.inl a)))
          (hR₂ (fun b => z (Sum.inr b))) (abs_nonneg _) hM₁
        linarith
      | inr b =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [abs_mul]
        have := mul_le_mul (hN₁.gbd a (fun a => z (Sum.inl a)))
          (hN₂.gbd b (fun b => z (Sum.inr b))) (abs_nonneg _) hM₁
        linarith
    | inr b =>
      cases y with
      | inl a =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [abs_mul]
        have := mul_le_mul (hN₁.gbd a (fun a => z (Sum.inl a)))
          (hN₂.gbd b (fun b => z (Sum.inr b))) (abs_nonneg _) hM₁
        linarith
      | inr b' =>
        simp only [Sum.elim_inr]
        rw [abs_mul]
        have := mul_le_mul (hR₁ (fun a => z (Sum.inl a)))
          (hN₂.hbd b b' (fun b => z (Sum.inr b))) (abs_nonneg _) hR₁0
        linarith

end NiceProd

/-- Covariance interpolation: derivative of `E[Φ₁(Cξ) Φ₂(C(cos θ ξ + sin θ η))]`. -/
theorem cov_deriv {K ι : Type*} [Fintype K] [Fintype ι]
    {Φ₁ : (K → ℝ) → ℝ} {g₁ : K → (K → ℝ) → ℝ} {h₁ : K → K → (K → ℝ) → ℝ} {M₁ : ℝ}
    {Φ₂ : (K → ℝ) → ℝ} {g₂ : K → (K → ℝ) → ℝ} {h₂ : K → K → (K → ℝ) → ℝ} {M₂ : ℝ}
    (hN₁ : Nice Φ₁ g₁ h₁ M₁) (hN₂ : Nice Φ₂ g₂ h₂ M₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {R₁ R₂ : ℝ} (hR₁ : ∀ z, |Φ₁ z| ≤ R₁) (hR₂ : ∀ z, |Φ₂ z| ≤ R₂) (C : K → ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => ∫ ζ : ι ⊕ ι → ℝ, Φ₁ (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
        Φ₂ (fun b => C b ⬝ᵥ fun p => Real.cos t * ζ (Sum.inl p) + Real.sin t * ζ (Sum.inr p))
        ∂gP (ι ⊕ ι))
      (-Real.sin θ * ∫ ζ : ι ⊕ ι → ℝ, ∑ a, ∑ b, (C a ⬝ᵥ C b) *
        (g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
          g₂ b (fun b => C b ⬝ᵥ fun p =>
            Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) ∂gP (ι ⊕ ι)) θ := by
  classical
  have hNP := hN₁.prod hN₂ hM₁ hM₂ hR₁ hR₂
  set Cc : ℝ → K ⊕ K → ι ⊕ ι → ℝ := fun t x => Sum.elim
    (fun a => Sum.elim (C a) (fun _ => 0))
    (fun b => Sum.elim (fun p => Real.cos t * C b p) (fun p => Real.sin t * C b p)) x with hCc
  set Cc' : ℝ → K ⊕ K → ι ⊕ ι → ℝ := fun t x => Sum.elim
    (fun _ => fun _ => 0)
    (fun b => Sum.elim (fun p => -Real.sin t * C b p) (fun p => Real.cos t * C b p)) x with hCc'
  set L : ℝ := ∑ a, ∑ p, |C a p| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC_le : ∀ a p, |C a p| ≤ L := fun a p => abs_le_sum_abs C a p
  have hC : ∀ θ x p, HasDerivAt (fun t => Cc t x p) (Cc' θ x p) θ := by
    intro θ x p
    cases x with
    | inl a =>
      cases p with
      | inl p => simpa [Cc, Cc'] using hasDerivAt_const θ (C a p)
      | inr p => simpa [Cc, Cc'] using hasDerivAt_const θ (0 : ℝ)
    | inr b =>
      cases p with
      | inl p => simpa [Cc, Cc'] using (Real.hasDerivAt_cos θ).mul_const (C b p)
      | inr p => simpa [Cc, Cc'] using (Real.hasDerivAt_sin θ).mul_const (C b p)
  have hCb : ∀ θ x p, |Cc θ x p| ≤ L := by
    intro θ x p
    cases x with
    | inl a =>
      cases p with
      | inl p => simpa [Cc] using hC_le a p
      | inr p => simpa [Cc] using hL0
    | inr b =>
      cases p with
      | inl p =>
        simp only [Cc, Sum.elim_inl, Sum.elim_inr]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hC_le b p)
      | inr p =>
        simp only [Cc, Sum.elim_inr]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hC_le b p)
  have hC'b : ∀ θ x p, |Cc' θ x p| ≤ L := by
    intro θ x p
    cases x with
    | inl a =>
      cases p with
      | inl p => simpa [Cc'] using hL0
      | inr p => simpa [Cc'] using hL0
    | inr b =>
      cases p with
      | inl p =>
        simp only [Cc', Sum.elim_inl, Sum.elim_inr]
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hC_le b p)
      | inr p =>
        simp only [Cc', Sum.elim_inr]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hC_le b p)
  have hGI := GI hNP Cc Cc' L hC hCb hC'b θ
  -- the two blocks of the Gaussian family
  have zl : ∀ (t : ℝ) (ζ : ι ⊕ ι → ℝ),
      (fun a => Cc t (Sum.inl a) ⬝ᵥ ζ) = fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p) := by
    intro t ζ
    funext a
    simp only [Cc, Sum.elim_inl]
    rw [dot_elim_right]
    simp [dotProduct]
  have zr : ∀ (t : ℝ) (ζ : ι ⊕ ι → ℝ),
      (fun b => Cc t (Sum.inr b) ⬝ᵥ ζ) =
        fun b => C b ⬝ᵥ fun p => Real.cos t * ζ (Sum.inl p) + Real.sin t * ζ (Sum.inr p) := by
    intro t ζ
    funext b
    simp only [Cc, Sum.elim_inr]
    rw [dot_elim_right]
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hfun : (fun t => ∫ ζ : ι ⊕ ι → ℝ, Φ₁ (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
        Φ₂ (fun b => C b ⬝ᵥ fun p => Real.cos t * ζ (Sum.inl p) + Real.sin t * ζ (Sum.inr p))
        ∂gP (ι ⊕ ι)) =
      fun t => ∫ ζ : ι ⊕ ι → ℝ, (fun z : K ⊕ K → ℝ => Φ₁ (fun a => z (Sum.inl a)) *
        Φ₂ (fun b => z (Sum.inr b))) (fun x => Cc t x ⬝ᵥ ζ) ∂gP (ι ⊕ ι) := by
    funext t
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    beta_reduce
    rw [zl t ζ, zr t ζ]
  rw [hfun]
  refine hGI.congr_deriv ?_
  -- evaluate the double sum
  have hZc : Continuous fun ζ : ι ⊕ ι → ℝ => (fun x => Cc θ x ⬝ᵥ ζ) :=
    continuous_pi fun x => cont_dot (Cc θ x)
  have hint : ∀ a b, Integrable (fun ζ : ι ⊕ ι → ℝ =>
      g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
        g₂ b (fun b => C b ⬝ᵥ fun p =>
          Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) (gP (ι ⊕ ι)) := by
    intro a b
    have hc : Continuous (fun ζ : ι ⊕ ι → ℝ =>
        g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
        g₂ b (fun b => C b ⬝ᵥ fun p =>
          Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) := by
      have e : (fun ζ : ι ⊕ ι → ℝ =>
          g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
          g₂ b (fun b => C b ⬝ᵥ fun p =>
            Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) =
          fun ζ => g₁ a (fun a => Cc θ (Sum.inl a) ⬝ᵥ ζ) *
            g₂ b (fun b => Cc θ (Sum.inr b) ⬝ᵥ ζ) := by
        funext ζ
        rw [zl θ ζ, zr θ ζ]
      rw [e]
      exact ((hN₁.gcont a).comp (continuous_pi fun a => cont_dot (Cc θ (Sum.inl a)))).mul
        ((hN₂.gcont b).comp (continuous_pi fun b => cont_dot (Cc θ (Sum.inr b))))
    refine Integrable.of_bound hc.aestronglyMeasurable (M₁ * M₂) (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hN₁.gbd a _) (hN₂.gbd b _) (abs_nonneg _) hM₁
  have hRHS : -Real.sin θ * ∫ ζ : ι ⊕ ι → ℝ, ∑ a, ∑ b, (C a ⬝ᵥ C b) *
        (g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
          g₂ b (fun b => C b ⬝ᵥ fun p =>
            Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) ∂gP (ι ⊕ ι) =
      ∑ b, ∑ a, (-Real.sin θ * (C b ⬝ᵥ C a)) * ∫ ζ : ι ⊕ ι → ℝ,
        g₁ a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
          g₂ b (fun b => C b ⬝ᵥ fun p =>
            Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p)) ∂gP (ι ⊕ ι) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).const_mul _,
      Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, dotProduct_comm]
    ring
  rw [hRHS, Fintype.sum_sum_type]
  have hzero : ∀ (a : K) (y : K ⊕ K), Cc' θ (Sum.inl a) ⬝ᵥ Cc θ y = 0 := by
    intro a y
    simp [Cc', dotProduct]
  simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_sum_type]
  have d0 : ∀ b' : K, Cc' θ (Sum.inr b) ⬝ᵥ Cc θ (Sum.inr b') = 0 := by
    intro b'
    simp only [Cc, Cc', Sum.elim_inr]
    rw [dot_elim]
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by ring
  have d1 : ∀ a : K, Cc' θ (Sum.inr b) ⬝ᵥ Cc θ (Sum.inl a) = -Real.sin θ * (C b ⬝ᵥ C a) := by
    intro a
    simp only [Cc, Cc', Sum.elim_inr, Sum.elim_inl]
    rw [dot_elim]
    simp only [dotProduct, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [d0, d1, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  beta_reduce
  rw [zl θ ζ, zr θ ζ]


/-! ### Part D2: truncation, moment generating function bound, concentration -/

noncomputable def tr (ε y : ℝ) : ℝ := y / (1 + ε * y ^ 2)

noncomputable def tr1 (ε y : ℝ) : ℝ := (1 - ε * y ^ 2) / (1 + ε * y ^ 2) ^ 2

noncomputable def tr2 (ε y : ℝ) : ℝ := -(2 * ε * y * (3 - ε * y ^ 2)) / (1 + ε * y ^ 2) ^ 3

lemma tr_den_pos {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : 0 < 1 + ε * y ^ 2 := by positivity

lemma hasDerivAt_den (ε y : ℝ) : HasDerivAt (fun y : ℝ => 1 + ε * y ^ 2) (ε * (2 * y)) y := by
  have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  exact (h0.const_mul ε).const_add 1

lemma hasDerivAt_tr {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : HasDerivAt (tr ε) (tr1 ε y) y := by
  have hD := (tr_den_pos hε y).ne'
  have h := (hasDerivAt_id y).fun_div (hasDerivAt_den ε y) hD
  unfold tr tr1
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_tr1 {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : HasDerivAt (tr1 ε) (tr2 ε y) y := by
  have hD := (tr_den_pos hε y).ne'
  have hnum : HasDerivAt (fun y : ℝ => 1 - ε * y ^ 2) (-(ε * (2 * y))) y := by
    have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact (h0.const_mul ε).const_sub 1
  have hden : HasDerivAt (fun y : ℝ => (1 + ε * y ^ 2) ^ 2)
      (2 * (1 + ε * y ^ 2) * (ε * (2 * y))) y := by
    have := (hasDerivAt_den ε y).fun_pow 2
    simpa using this
  have h := hnum.fun_div hden (pow_ne_zero 2 hD)
  unfold tr1 tr2
  refine h.congr_deriv ?_
  field_simp
  ring

lemma abs_tr_le {ε : ℝ} (hε : 0 < ε) (y : ℝ) : |tr ε y| ≤ 1 + ε⁻¹ := by
  have hD := tr_den_pos hε.le y
  unfold tr
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have h1 : |y| ≤ 1 + y ^ 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, abs_nonneg y]
  have h2 : (1 + ε⁻¹) * (1 + ε * y ^ 2) = 1 + y ^ 2 + ε * y ^ 2 + ε⁻¹ := by
    field_simp
    ring
  rw [h2]
  have h3 : 0 ≤ ε * y ^ 2 := mul_nonneg hε.le (sq_nonneg y)
  have h4 : 0 < ε⁻¹ := inv_pos.mpr hε
  linarith

lemma abs_tr_le_abs {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : |tr ε y| ≤ |y| := by
  have hD := tr_den_pos hε y
  unfold tr
  rw [abs_div, abs_of_pos hD]
  refine div_le_self (abs_nonneg y) ?_
  have h3 : 0 ≤ ε * y ^ 2 := mul_nonneg hε (sq_nonneg y)
  linarith

lemma abs_tr1_le {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : |tr1 ε y| ≤ 1 := by
  have hD := tr_den_pos hε y
  have h3 : 0 ≤ ε * y ^ 2 := mul_nonneg hε (sq_nonneg y)
  unfold tr1
  rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_one (pow_pos hD 2), abs_le]
  constructor <;> nlinarith [sq_nonneg (ε * y ^ 2)]

lemma abs_tr2_le {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) : |tr2 ε y| ≤ 3 * (ε + 1) := by
  have hD := tr_den_pos hε y
  have h3 : 0 ≤ ε * y ^ 2 := mul_nonneg hε (sq_nonneg y)
  have hD1 : 1 ≤ 1 + ε * y ^ 2 := by linarith
  unfold tr2
  rw [abs_div, abs_neg, abs_of_pos (pow_pos hD 3), div_le_iff₀ (pow_pos hD 3), abs_mul]
  have h1 : |2 * ε * y| ≤ (ε + 1) * (1 + ε * y ^ 2) := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hε (sq_nonneg (y + 1)), mul_nonneg hε h3]
    · nlinarith [mul_nonneg hε (sq_nonneg (y - 1)), mul_nonneg hε h3]
  have h2 : |3 - ε * y ^ 2| ≤ 3 * (1 + ε * y ^ 2) := by
    rw [abs_le]
    constructor <;> linarith
  have h4 : |2 * ε * y| * |3 - ε * y ^ 2| ≤
      (ε + 1) * (1 + ε * y ^ 2) * (3 * (1 + ε * y ^ 2)) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h5 : (ε + 1) * (1 + ε * y ^ 2) * (3 * (1 + ε * y ^ 2)) ≤
      3 * (ε + 1) * (1 + ε * y ^ 2) ^ 3 := by
    have h6 : (1 + ε * y ^ 2) ^ 2 ≤ (1 + ε * y ^ 2) ^ 3 :=
      pow_le_pow_right₀ hD1 (by norm_num)
    have h7 : 0 ≤ 3 * (ε + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 h7]
  linarith

lemma continuous_tr2 {ε : ℝ} (hε : 0 ≤ ε) : Continuous (tr2 ε) := by
  unfold tr2
  exact (by fun_prop : Continuous fun y : ℝ => -(2 * ε * y * (3 - ε * y ^ 2))).div
    (by fun_prop) fun y => pow_ne_zero 3 (tr_den_pos hε y).ne'

lemma continuous_tr {ε : ℝ} (hε : 0 ≤ ε) : Continuous (tr ε) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_tr hε y).continuousAt

lemma tendsto_tr (y : ℝ) :
    Filter.Tendsto (fun n : ℕ => tr (1 / ((n : ℝ) + 1)) y) Filter.atTop (𝓝 y) := by
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Filter.Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) * y ^ 2) Filter.atTop
      (𝓝 (1 + 0 * y ^ 2)) := tendsto_const_nhds.add (h0.mul_const _)
  have h2 := (tendsto_const_nhds (x := y) (f := (Filter.atTop : Filter ℕ))).div h1 (by simp)
  have h3 : Filter.Tendsto (fun n : ℕ => y / (1 + 1 / ((n : ℝ) + 1) * y ^ 2)) Filter.atTop
      (𝓝 (y / (1 + 0 * y ^ 2))) := h2
  simpa [tr] using h3

/-- The covariance inequality behind the sharp Gaussian moment generating function bound. -/
theorem cov_bound_trunc {K ι : Type*} [Fintype K] [Fintype ι]
    {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ} {h : K → K → (K → ℝ) → ℝ} {M : ℝ}
    (hN : Nice Φ g h M) (hM : 0 ≤ M) (C : K → ι → ℝ)
    (hgrad : ∀ z z' : K → ℝ, |∑ a, ∑ b, (C a ⬝ᵥ C b) * (g a z * g b z')| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, tr ε (Φ (fun a => C a ⬝ᵥ x)) * Real.exp (lam * tr ε (Φ (fun a => C a ⬝ᵥ x))) ∂gP ι ≤
      (∫ x, tr ε (Φ (fun a => C a ⬝ᵥ x)) ∂gP ι) *
        (∫ x, Real.exp (lam * tr ε (Φ (fun a => C a ⬝ᵥ x))) ∂gP ι) +
      lam * ∫ x, Real.exp (lam * tr ε (Φ (fun a => C a ⬝ᵥ x))) ∂gP ι := by
  have hR0 : (0 : ℝ) ≤ 1 + ε⁻¹ := by
    have := inv_pos.mpr hε
    linarith
  have hN₁ := hN.comp1 hM (hasDerivAt_tr hε.le) (hasDerivAt_tr1 hε.le) (continuous_tr2 hε.le)
    (fun z => abs_tr1_le hε.le _) (fun z => abs_tr2_le hε.le _)
  have hM₁ : 0 ≤ 1 * M + 3 * (ε + 1) * M * M := by positivity
  have hR₁ : ∀ z, |tr ε (Φ z)| ≤ 1 + ε⁻¹ := fun z => abs_tr_le hε _
  have hexp_le : ∀ z, Real.exp (lam * tr ε (Φ z)) ≤ Real.exp (lam * (1 + ε⁻¹)) := fun z =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hR₁ z)) hlam)
  have hd1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (lam * Real.exp (lam * y)) y := by
    intro y
    have := ((hasDerivAt_id y).const_mul lam).exp
    exact this.congr_deriv (by simp [mul_comm])
  have hd2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => lam * Real.exp (lam * y))
      (lam * (lam * Real.exp (lam * y))) y := fun y => (hd1 y).const_mul lam
  have hN₂ := hN₁.comp1 hM₁ (f := fun y : ℝ => Real.exp (lam * y))
    (f' := fun y : ℝ => lam * Real.exp (lam * y))
    (f'' := fun y : ℝ => lam * (lam * Real.exp (lam * y)))
    (B₁ := lam * Real.exp (lam * (1 + ε⁻¹))) (B₂ := lam * (lam * Real.exp (lam * (1 + ε⁻¹))))
    hd1 hd2 (by fun_prop)
    (fun z => by
      rw [abs_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (hexp_le z) hlam)
    (fun z => by
      rw [abs_of_nonneg (mul_nonneg hlam (mul_nonneg hlam (Real.exp_pos _).le))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_le z) hlam) hlam)
  have hM₂ : 0 ≤ lam * Real.exp (lam * (1 + ε⁻¹)) * (1 * M + 3 * (ε + 1) * M * M) +
      lam * (lam * Real.exp (lam * (1 + ε⁻¹))) * (1 * M + 3 * (ε + 1) * M * M) *
        (1 * M + 3 * (ε + 1) * M * M) := by positivity
  have hR₂ : ∀ z, |Real.exp (lam * tr ε (Φ z))| ≤ Real.exp (lam * (1 + ε⁻¹)) := fun z => by
    rw [abs_of_pos (Real.exp_pos _)]; exact hexp_le z
  -- notation
  set F : (ι → ℝ) → ℝ := fun x => tr ε (Φ (fun a => C a ⬝ᵥ x)) with hF
  have hZc : Continuous fun x : ι → ℝ => (fun a => C a ⬝ᵥ x) :=
    continuous_pi fun a => cont_dot (C a)
  have hFc : Continuous F := (continuous_tr hε.le).comp (hN.diff.continuous.comp hZc)
  have hEc : Continuous fun x : ι → ℝ => Real.exp (lam * F x) :=
    Real.continuous_exp.comp (continuous_const.mul hFc)
  set H : ℝ := ∫ x, Real.exp (lam * F x) ∂gP ι with hH
  set u : ℝ → ℝ := fun t => ∫ ζ : ι ⊕ ι → ℝ,
    tr ε (Φ (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p))) *
      Real.exp (lam * tr ε (Φ (fun b => C b ⬝ᵥ fun p =>
        Real.cos t * ζ (Sum.inl p) + Real.sin t * ζ (Sum.inr p)))) ∂gP (ι ⊕ ι) with hu
  set Sg : ℝ → (ι ⊕ ι → ℝ) → ℝ := fun θ ζ => ∑ a, ∑ b, (C a ⬝ᵥ C b) *
    (tr1 ε (Φ (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p))) *
        g a (fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p)) *
      (lam * Real.exp (lam * tr ε (Φ (fun b => C b ⬝ᵥ fun p =>
          Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p)))) *
        (tr1 ε (Φ (fun b => C b ⬝ᵥ fun p =>
          Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) *
        g b (fun b => C b ⬝ᵥ fun p =>
          Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))))) with hSg
  have hu' : ∀ θ, HasDerivAt u (-Real.sin θ * ∫ ζ, Sg θ ζ ∂gP (ι ⊕ ι)) θ := fun θ =>
    cov_deriv hN₁ hN₂ hM₁ hM₂ hR₁ hR₂ C θ
  have hrot : ∀ θ : ℝ, ∫ ζ : ι ⊕ ι → ℝ, Real.exp (lam * F (fun p =>
      Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) ∂gP (ι ⊕ ι) = H := fun θ =>
    integral_rot (by rw [Real.cos_sq_add_sin_sq]) hEc
  have hcl : Continuous fun ζ : ι ⊕ ι → ℝ => (fun p => ζ (Sum.inl p)) :=
    continuous_pi fun p => continuous_apply (Sum.inl p)
  have hcr : Continuous fun ζ : ι ⊕ ι → ℝ => (fun p => ζ (Sum.inr p)) :=
    continuous_pi fun p => continuous_apply (Sum.inr p)
  have hcrot : ∀ θ : ℝ, Continuous fun ζ : ι ⊕ ι → ℝ =>
      (fun p => Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p)) := fun θ =>
    continuous_pi fun p => (continuous_const.mul (continuous_apply (Sum.inl p))).add
      (continuous_const.mul (continuous_apply (Sum.inr p)))
  have hSc : ∀ θ, Continuous (Sg θ) := by
    intro θ
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact continuous_const.mul (((hN₁.gcont a).comp (hZc.comp hcl)).mul
      ((hN₂.gcont b).comp (hZc.comp (hcrot θ))))
  have hpt : ∀ θ (ζ : ι ⊕ ι → ℝ), |Sg θ ζ| ≤ lam * Real.exp (lam * (1 + ε⁻¹)) ∧
      Sg θ ζ ≤ lam * Real.exp (lam * F (fun p =>
        Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p))) := by
    intro θ ζ
    set zl : K → ℝ := fun a => C a ⬝ᵥ fun p => ζ (Sum.inl p) with hzl
    set zr : K → ℝ := fun b => C b ⬝ᵥ fun p =>
      Real.cos θ * ζ (Sum.inl p) + Real.sin θ * ζ (Sum.inr p) with hzr
    have e : Sg θ ζ = lam * Real.exp (lam * tr ε (Φ zr)) * (tr1 ε (Φ zl) * tr1 ε (Φ zr) *
          ∑ a, ∑ b, (C a ⬝ᵥ C b) * (g a zl * g b zr)) := by
      simp only [hSg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have h1 : |tr1 ε (Φ zl) * tr1 ε (Φ zr) * ∑ a, ∑ b, (C a ⬝ᵥ C b) * (g a zl * g b zr)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (mul_le_mul (abs_tr1_le hε.le (Φ zl)) (abs_tr1_le hε.le (Φ zr))
        (abs_nonneg _) zero_le_one) (hgrad zl zr) (abs_nonneg _) (by norm_num)
      simpa using this
    have h2 : 0 ≤ lam * Real.exp (lam * tr ε (Φ zr)) := mul_nonneg hlam (Real.exp_pos _).le
    rw [e]
    constructor
    · rw [abs_mul, abs_of_nonneg h2]
      calc lam * Real.exp (lam * tr ε (Φ zr)) * |tr1 ε (Φ zl) * tr1 ε (Φ zr) *
            ∑ a, ∑ b, (C a ⬝ᵥ C b) * (g a zl * g b zr)|
          ≤ lam * Real.exp (lam * tr ε (Φ zr)) * 1 := mul_le_mul_of_nonneg_left h1 h2
        _ ≤ lam * Real.exp (lam * (1 + ε⁻¹)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (hexp_le zr) hlam
    · have h3 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h1) h2
      rw [mul_one] at h3
      exact h3
  have hSbound : ∀ θ : ℝ, ∫ ζ, Sg θ ζ ∂gP (ι ⊕ ι) ≤ lam * H := by
    intro θ
    rw [← hrot θ, ← integral_const_mul]
    refine integral_mono ?_ ?_ fun ζ => (hpt θ ζ).2
    · exact Integrable.of_bound (hSc θ).aestronglyMeasurable (lam * Real.exp (lam * (1 + ε⁻¹)))
        (ae_of_all _ fun ζ => by rw [Real.norm_eq_abs]; exact (hpt θ ζ).1)
    · refine Integrable.const_mul ?_ lam
      refine Integrable.of_bound (hEc.comp (hcrot θ)).aestronglyMeasurable
        (Real.exp (lam * (1 + ε⁻¹))) (ae_of_all _ fun ζ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp_le _
  set χ : ℝ → ℝ := fun t => u t - lam * H * Real.cos t with hχ
  have hχ' : ∀ θ, HasDerivAt χ (-Real.sin θ * (∫ ζ, Sg θ ζ ∂gP (ι ⊕ ι)) -
      lam * H * (-Real.sin θ)) θ := fun θ =>
    (hu' θ).sub ((Real.hasDerivAt_cos θ).const_mul (lam * H))
  have hmono : MonotoneOn χ (Set.Icc 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    · exact fun x _ => (hχ' x).continuousAt.continuousWithinAt
    · exact fun x _ => (hχ' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hχ' x).deriv]
      have hs : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, Real.pi_pos])
      have := mul_nonneg hs (sub_nonneg.mpr (hSbound x))
      linarith
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have h01 := hmono (Set.left_mem_Icc.mpr hpi) (Set.right_mem_Icc.mpr hpi) hpi
  have e0 : u 0 = ∫ x, F x * Real.exp (lam * F x) ∂gP ι := by
    rw [← integral_comp_inl (ι₂ := ι) (fun x => F x * Real.exp (lam * F x))]
    simp only [hu, hF, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  have e1 : u (π / 2) = (∫ x, F x ∂gP ι) * H := by
    rw [hH, ← integral_inl_mul_inr (fun x => F x) (fun x => Real.exp (lam * F x))]
    simp only [hu, hF, Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, zero_mul, zero_add]
  simp only [hχ, Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero, sub_zero] at h01
  rw [e0, e1] at h01
  linarith

/-- From the covariance inequality to the moment generating function bound. -/
lemma herbst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hFm : AEStronglyMeasurable F μ) {R : ℝ} (hF : ∀ x, |F x| ≤ R)
    (hcov : ∀ lam : ℝ, 0 ≤ lam → ∫ x, F x * Real.exp (lam * F x) ∂μ ≤
      (∫ x, F x ∂μ) * (∫ x, Real.exp (lam * F x) ∂μ) + lam * ∫ x, Real.exp (lam * F x) ∂μ)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (lam * F x) ∂μ ≤ Real.exp (lam * (∫ x, F x ∂μ) + lam ^ 2 / 2) := by
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hF (Classical.choice (by
    haveI : NeZero μ := inferInstance
    exact (μ.nonempty_of_neZero))))
  set m : ℝ := ∫ x, F x ∂μ with hm
  set H : ℝ → ℝ := fun l => ∫ x, Real.exp (l * F x) ∂μ with hH
  have hexp_bd : ∀ (l : ℝ) (x : Ω), Real.exp (l * F x) ≤ Real.exp (|l| * R) := by
    intro l x
    refine Real.exp_le_exp.mpr ?_
    calc l * F x ≤ |l * F x| := le_abs_self _
      _ = |l| * |F x| := abs_mul _ _
      _ ≤ |l| * R := mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
  have hmeas : ∀ l : ℝ, AEStronglyMeasurable (fun x => Real.exp (l * F x)) μ := fun l =>
    Real.continuous_exp.comp_aestronglyMeasurable (hFm.const_mul l)
  have hint : ∀ l : ℝ, Integrable (fun x => Real.exp (l * F x)) μ := fun l =>
    Integrable.of_bound (hmeas l) (Real.exp (|l| * R)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hexp_bd l x)
  have hHd : ∀ l, HasDerivAt H (∫ x, F x * Real.exp (l * F x) ∂μ) l := by
    intro l
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (s := Set.Ioo (l - 1) (l + 1)) (x₀ := l)
      (bound := fun _ => R * Real.exp ((|l| + 1) * R))
      (F := fun t x => Real.exp (t * F x)) (F' := fun t x => F x * Real.exp (t * F x))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall hmeas) (hint l) (hFm.mul (hmeas l))
      (ae_of_all _ fun x t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have ht' : |t| ≤ |l| + 1 := by
          have h1 : |t - l| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have h2 : |t| ≤ |t - l| + |l| := by
            have := abs_add_le (t - l) l
            simpa using this
          linarith
        have h3 : Real.exp (t * F x) ≤ Real.exp ((|l| + 1) * R) :=
          (hexp_bd t x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht' hR0))
        exact mul_le_mul (hF x) h3 (Real.exp_pos _).le hR0)
      (integrable_const _)
      (ae_of_all _ fun x t _ => by
        have := ((hasDerivAt_id t).mul_const (F x)).exp
        exact this.congr_deriv (by simp [mul_comm]))
    exact this.2
  set ψ : ℝ → ℝ := fun l => H l * Real.exp (-(l * m + l ^ 2 / 2)) with hψ
  have hE : ∀ l : ℝ, HasDerivAt (fun l : ℝ => Real.exp (-(l * m + l ^ 2 / 2)))
      (Real.exp (-(l * m + l ^ 2 / 2)) * (-(m + l))) l := by
    intro l
    have h0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * l) l := by
      simpa using hasDerivAt_pow 2 l
    have h1 : HasDerivAt (fun l : ℝ => -(l * m + l ^ 2 / 2)) (-(m + l)) l := by
      have := (((hasDerivAt_id l).mul_const m).add (h0.div_const 2)).neg
      exact this.congr_deriv (by ring)
    exact h1.exp
  have hψd : ∀ l, HasDerivAt ψ ((∫ x, F x * Real.exp (l * F x) ∂μ) *
      Real.exp (-(l * m + l ^ 2 / 2)) +
      H l * (Real.exp (-(l * m + l ^ 2 / 2)) * (-(m + l)))) l := fun l => (hHd l).mul (hE l)
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hψd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hψd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hψd x).deriv]
      have h1 := hcov x (le_of_lt hx)
      have h2 : 0 < Real.exp (-(x * m + x ^ 2 / 2)) := Real.exp_pos _
      have h3 : (∫ x_1, F x_1 * Real.exp (x * F x_1) ∂μ) - (m + x) * H x ≤ 0 := by
        simp only [hH, hm]
        linarith
      have h4 := mul_nonpos_of_nonpos_of_nonneg h3 h2.le
      linarith
  have h0 : ψ 0 = 1 := by
    simp [hψ, hH]
  have h1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlam) hlam
  rw [h0] at h1
  simp only [hψ] at h1
  have h2 : 0 < Real.exp (lam * m + lam ^ 2 / 2) := Real.exp_pos _
  have h3 : H lam * Real.exp (-(lam * m + lam ^ 2 / 2)) * Real.exp (lam * m + lam ^ 2 / 2) =
      H lam := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  calc H lam = H lam * Real.exp (-(lam * m + lam ^ 2 / 2)) *
        Real.exp (lam * m + lam ^ 2 / 2) := h3.symm
    _ ≤ 1 * Real.exp (lam * m + lam ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 h2.le
    _ = Real.exp (lam * m + lam ^ 2 / 2) := one_mul _

lemma chernoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hFm : AEStronglyMeasurable F μ) {R : ℝ} (hF : ∀ x, |F x| ≤ R)
    (hmgf : ∀ lam : ℝ, 0 ≤ lam →
      ∫ x, Real.exp (lam * F x) ∂μ ≤ Real.exp (lam * (∫ x, F x ∂μ) + lam ^ 2 / 2))
    {t : ℝ} (ht : 0 ≤ t) :
    μ {x | (∫ x, F x ∂μ) + t ≤ F x} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  have hint : Integrable (fun x => Real.exp (t * F x)) μ := by
    refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hFm.const_mul t))
      (Real.exp (t * R)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hF x)) ht)
  have h1 := measure_ge_le_exp_mul_mgf (μ := μ) (X := F) ((∫ x, F x ∂μ) + t) ht hint
  have h2 : Real.exp (-t * ((∫ x, F x ∂μ) + t)) * mgf F μ t ≤ Real.exp (-(t ^ 2) / 2) := by
    have h3 : mgf F μ t ≤ Real.exp (t * (∫ x, F x ∂μ) + t ^ 2 / 2) := hmgf t ht
    calc Real.exp (-t * ((∫ x, F x ∂μ) + t)) * mgf F μ t
        ≤ Real.exp (-t * ((∫ x, F x ∂μ) + t)) * Real.exp (t * (∫ x, F x ∂μ) + t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(t ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
  have h4 : μ.real {x | (∫ x, F x ∂μ) + t ≤ F x} ≤ Real.exp (-(t ^ 2) / 2) := h1.trans h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal h4

/-- Sharp Gaussian concentration (upper tail) for a nice function of a Gaussian family. -/
theorem conc_upper {K ι : Type*} [Fintype K] [Fintype ι]
    {Φ : (K → ℝ) → ℝ} {g : K → (K → ℝ) → ℝ} {h : K → K → (K → ℝ) → ℝ} {M : ℝ}
    (hN : Nice Φ g h M) (hM : 0 ≤ M) (C : K → ι → ℝ)
    (hgrad : ∀ z z' : K → ℝ, |∑ a, ∑ b, (C a ⬝ᵥ C b) * (g a z * g b z')| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    gP ι {x | (∫ y, Φ (fun a => C a ⬝ᵥ y) ∂gP ι) + t < Φ (fun a => C a ⬝ᵥ x)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  set F : (ι → ℝ) → ℝ := fun x => Φ (fun a => C a ⬝ᵥ x) with hF
  have hZc : Continuous fun x : ι → ℝ => (fun a => C a ⬝ᵥ x) :=
    continuous_pi fun a => cont_dot (C a)
  have hFc : Continuous F := hN.diff.continuous.comp hZc
  have hFi : Integrable F (gP ι) := hN.integrable_comp C
  set εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεn
  have hεpos : ∀ n, 0 < εn n := fun n => by positivity
  set m : ℕ → ℝ := fun n => ∫ x, tr (εn n) (F x) ∂gP ι with hm
  have hmlim : Filter.Tendsto m Filter.atTop (𝓝 (∫ x, F x ∂gP ι)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|)
      (fun n => ((continuous_tr (hεpos n).le).comp hFc).aestronglyMeasurable) hFi.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => tendsto_tr (F x))
    rw [Real.norm_eq_abs]
    exact abs_tr_le_abs (hεpos n).le _
  set A : ℕ → Set (ι → ℝ) := fun n => {x | m n + t ≤ tr (εn n) (F x)} with hA
  have hAn : ∀ n, gP ι (A n) ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro n
    have hFm : AEStronglyMeasurable (fun x => tr (εn n) (F x)) (gP ι) :=
      ((continuous_tr (hεpos n).le).comp hFc).aestronglyMeasurable
    have hb : ∀ x, |tr (εn n) (F x)| ≤ 1 + (εn n)⁻¹ := fun x => abs_tr_le (hεpos n) _
    exact chernoff (gP ι) hFm hb
      (herbst (gP ι) hFm hb fun lam hlam => cov_bound_trunc hN hM C hgrad (hεpos n) hlam) ht
  set Bs : ℕ → Set (ι → ℝ) := fun N => ⋂ n ∈ Set.Ici N, A n with hBs
  have hBmono : Monotone Bs := by
    intro N₁ N₂ hN12 x hx
    simp only [hBs, Set.mem_iInter, Set.mem_Ici] at hx ⊢
    exact fun n hn => hx n (le_trans hN12 hn)
  have hsub : {x | (∫ y, F y ∂gP ι) + t < F x} ⊆ ⋃ N, Bs N := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have hlim : Filter.Tendsto (fun n => tr (εn n) (F x) - m n) Filter.atTop
        (𝓝 (F x - ∫ y, F y ∂gP ι)) := (tendsto_tr (F x)).sub hmlim
    have hev := hlim.eventually (lt_mem_nhds (show t < F x - ∫ y, F y ∂gP ι by linarith))
    obtain ⟨N, hN'⟩ := Filter.eventually_atTop.mp hev
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    simp only [hBs, Set.mem_iInter, Set.mem_Ici]
    intro n hn
    have := hN' n hn
    simp only [hA, Set.mem_setOf_eq]
    linarith
  have hB : ∀ N, gP ι (Bs N) ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := fun N =>
    (measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr le_rfl))).trans (hAn N)
  have hU : gP ι (⋃ N, Bs N) ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) :=
    le_of_tendsto' (tendsto_measure_iUnion_atTop hBmono) hB
  exact (measure_mono hsub).trans hU


/-! ### Part F: Euclidean norms, nets, and tail bounds over nets -/

noncomputable def nrm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

section Nrm

variable {ι : Type*} [Fintype ι]

lemma nrm_nonneg (x : ι → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

lemma nrm_sq (x : ι → ℝ) : nrm x ^ 2 = x ⬝ᵥ x := by
  unfold nrm dotProduct
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_self_of_nrm_one {x : ι → ℝ} (hx : nrm x = 1) : x ⬝ᵥ x = 1 := by
  rw [← nrm_sq, hx]; norm_num

lemma abs_dot_le_nrm (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ nrm x * nrm y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h1 : |x ⬝ᵥ y| ≤ Real.sqrt ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) := Real.abs_le_sqrt h
  rwa [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1

lemma dot_le_nrm (x y : ι → ℝ) : x ⬝ᵥ y ≤ nrm x * nrm y :=
  (le_abs_self _).trans (abs_dot_le_nrm x y)

lemma nrm_add_le (x y : ι → ℝ) : nrm (x + y) ≤ nrm x + nrm y := by
  have h0 : 0 ≤ nrm x + nrm y := add_nonneg (nrm_nonneg x) (nrm_nonneg y)
  have e : ∑ i, (x + y) i ^ 2 = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  show Real.sqrt (∑ i, (x + y) i ^ 2) ≤ nrm x + nrm y
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  rw [e, ← nrm_sq, ← nrm_sq]
  nlinarith [dot_le_nrm x y]

lemma nrm_smul (c : ℝ) (x : ι → ℝ) : nrm (c • x) = |c| * nrm x := by
  unfold nrm
  have : ∑ i, (c • x) i ^ 2 = c ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma nrm_le_add_sub (x y : ι → ℝ) : nrm x ≤ nrm y + nrm (x - y) := by
  have := nrm_add_le y (x - y)
  simpa using this

lemma nrm_neg (x : ι → ℝ) : nrm (-x) = nrm x := by
  have := nrm_smul (-1) x
  simpa using this

lemma nrm_sub_comm (x y : ι → ℝ) : nrm (x - y) = nrm (y - x) := by
  rw [← nrm_neg (x - y), neg_sub]

lemma nrm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < nrm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Real.sqrt_pos.mpr ?_
  have hi' : x i ≠ 0 := hi
  have h1 : 0 < x i ^ 2 := by positivity
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))

lemma nrm_normalize {x : ι → ℝ} (hx : x ≠ 0) : nrm ((nrm x)⁻¹ • x) = 1 := by
  have h := nrm_pos_of_ne_zero hx
  rw [nrm_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

lemma abs_le_nrm (x : ι → ℝ) (i : ι) : |x i| ≤ nrm x :=
  Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))

lemma nrm_le_sum_abs (x : ι → ℝ) : nrm x ≤ ∑ i, |x i| := by
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  show Real.sqrt (∑ i, x i ^ 2) ≤ ∑ i, |x i|
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  have e : (∑ i, |x i|) ^ 2 = ∑ i, |x i| * ∑ j, |x j| := by rw [pow_two, Finset.sum_mul]
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  calc x i ^ 2 = |x i| * |x i| := by rw [← sq_abs, pow_two]
    _ ≤ |x i| * ∑ j, |x j| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

lemma continuous_nrm : Continuous (nrm : (ι → ℝ) → ℝ) := by
  unfold nrm
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

lemma integrable_of_le_sum_abs {f : (ι → ℝ) → ℝ} (hf : Continuous f) (L : ℝ)
    (hb : ∀ x, |f x| ≤ ∑ p, L * |x p|) : Integrable f (gP ι) := by
  have hdom : Integrable (fun x : ι → ℝ => ∑ p, L * |x p|) (gP ι) :=
    integrable_finsetSum _ fun p _ => (integrable_abs_coord p).const_mul L
  exact hdom.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

lemma integrable_nrm : Integrable (nrm : (ι → ℝ) → ℝ) (gP ι) :=
  integrable_of_le_sum_abs continuous_nrm 1 fun x => by
    rw [abs_of_nonneg (nrm_nonneg x)]
    simpa using nrm_le_sum_abs x

end Nrm

lemma exists_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Fin d → ℝ), (∀ u ∈ U, nrm u = 1) ∧
      ∀ x : Fin d → ℝ, nrm x = 1 → ∃ u ∈ U, nrm (x - u) ≤ δ := by
  set S : Set (Fin d → ℝ) := {x | nrm x = 1} with hS
  have hclosed : IsClosed S := isClosed_eq continuous_nrm continuous_const
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_nrm x i).trans (le_of_eq hx)
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have he : 0 < δ / ((d : ℝ) + 1) := by positivity
  obtain ⟨t, hts, htfin, hcover⟩ := finite_cover_balls_of_compact hcomp he
  refine ⟨htfin.toFinset, fun u hu => hts (htfin.mem_toFinset.mp hu), fun x hx => ?_⟩
  have hxS : x ∈ S := hx
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (hcover hxS)
  refine ⟨u, htfin.mem_toFinset.mpr hu, ?_⟩
  rw [Metric.mem_ball] at hxu
  have h1 : nrm (x - u) ≤ ∑ _i : Fin d, dist x u := by
    refine (nrm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := dist_le_pi_dist x u i
    rwa [Real.dist_eq] at this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (d : ℝ) * dist x u ≤ (d : ℝ) * (δ / ((d : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hxu.le (Nat.cast_nonneg d)
  have h3 : (d : ℝ) * (δ / ((d : ℝ) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  linarith

/-- Coefficient vector of the bilinear form `(u, v) ↦ u ⬝ A v` in the entries of `A`. -/
def cUV {k n : ℕ} (u : Fin k → ℝ) (v : Fin n → ℝ) : Fin k × Fin n → ℝ := fun p => u p.1 * v p.2

lemma cUV_dot {k n : ℕ} (u u' : Fin k → ℝ) (v v' : Fin n → ℝ) :
    cUV u v ⬝ᵥ cUV u' v' = (u ⬝ᵥ u') * (v ⬝ᵥ v') := by
  simp only [cUV, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cUV_dot_eq {k n : ℕ} (u : Fin k → ℝ) (v : Fin n → ℝ) (ξ : Fin k × Fin n → ℝ) :
    cUV u v ⬝ᵥ ξ = u ⬝ᵥ (Matrix.of (fun i j => ξ (i, j))).mulVec v := by
  simp only [cUV, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section SmmApplications

variable {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι] [Nonempty I] [Nonempty J]

lemma smm_hgrad (β : ℝ) (C : I × J → ι → ℝ) (hC : ∀ a, C a ⬝ᵥ C a ≤ 1) (z z' : I × J → ℝ) :
    |∑ a, ∑ b, (C a ⬝ᵥ C b) * (sg β a z * sg β b z')| ≤ 1 := by
  have hnrm : ∀ a, nrm (C a) ≤ 1 := by
    intro a
    have h1 : nrm (C a) ^ 2 ≤ 1 := by rw [nrm_sq]; exact hC a
    nlinarith [nrm_nonneg (C a)]
  have hdot : ∀ a b, |C a ⬝ᵥ C b| ≤ 1 := by
    intro a b
    have h1 := abs_dot_le_nrm (C a) (C b)
    have h2 : nrm (C a) * nrm (C b) ≤ 1 * 1 :=
      mul_le_mul (hnrm a) (hnrm b) (nrm_nonneg _) zero_le_one
    linarith
  have hterm : ∀ a b, |(C a ⬝ᵥ C b) * (sg β a z * sg β b z')| ≤ sg β a z * sg β b z' := by
    intro a b
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sg_nonneg β a z) (sg_nonneg β b z'))]
    exact mul_le_of_le_one_left (mul_nonneg (sg_nonneg β a z) (sg_nonneg β b z')) (hdot a b)
  calc |∑ a, ∑ b, (C a ⬝ᵥ C b) * (sg β a z * sg β b z')|
      ≤ ∑ a, |∑ b, (C a ⬝ᵥ C b) * (sg β a z * sg β b z')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |(C a ⬝ᵥ C b) * (sg β a z * sg β b z')| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, sg β a z * sg β b z' :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 1 := by
        rw [← Finset.sum_mul_sum, sum_sg, sum_sg, mul_one]

lemma conc_smm_upper {β : ℝ} (hβ : 0 < β) (C : I × J → ι → ℝ) (hC : ∀ a, C a ⬝ᵥ C a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    gP ι {x | (∫ y, smm β (fun a => C a ⬝ᵥ y) ∂gP ι) + t < smm β (fun a => C a ⬝ᵥ x)} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  classical
  exact conc_upper (nice_smm hβ) (by positivity) C (smm_hgrad β C hC) ht

lemma conc_smm_lower {β : ℝ} (hβ : 0 < β) (C : I × J → ι → ℝ) (hC : ∀ a, C a ⬝ᵥ C a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    gP ι {x | smm β (fun a => C a ⬝ᵥ x) < (∫ y, smm β (fun a => C a ⬝ᵥ y) ∂gP ι) - t} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  classical
  have hN := (nice_smm (I := I) (J := J) hβ).comp1 (by positivity)
    (f := fun y : ℝ => -y) (f' := fun _ => -1) (f'' := fun _ => 0) (B₁ := 1) (B₂ := 0)
    (fun y => (hasDerivAt_id y).neg) (fun y => hasDerivAt_const y (-1 : ℝ)) continuous_const
    (fun z => by simp) (fun z => by simp)
  have hgrad : ∀ z z' : I × J → ℝ,
      |∑ a, ∑ b, (C a ⬝ᵥ C b) * ((-1 * sg β a z) * (-1 * sg β b z'))| ≤ 1 := by
    intro z z'
    have := smm_hgrad β C hC z z'
    simpa using this
  have h := conc_upper hN (by positivity) C hgrad ht
  have e : ∫ y, -smm β (fun a => C a ⬝ᵥ y) ∂gP ι = -∫ y, smm β (fun a => C a ⬝ᵥ y) ∂gP ι :=
    integral_neg _
  rw [e] at h
  refine (measure_mono fun x hx => ?_).trans h
  simp only [Set.mem_setOf_eq] at hx ⊢
  linarith

end SmmApplications

/-- Mean Euclidean norm of a standard Gaussian vector in dimension `d`. -/
noncomputable def chiMean (d : ℕ) : ℝ := ∫ x : Fin d → ℝ, nrm x ∂gP (Fin d)

lemma integral_coord_zero {ι : Type*} [Fintype ι] (p : ι) :
    ∫ x : ι → ℝ, x p ∂gP ι = 0 := by
  have h := integral_comp_eval (μ := fun _ : ι => γ₁) (i := p) (f := fun x : ℝ => x)
    aestronglyMeasurable_id
  rw [h]
  exact integral_id_gaussianReal

lemma integrable_coord {ι : Type*} [Fintype ι] (p : ι) :
    Integrable (fun x : ι → ℝ => x p) (gP ι) :=
  integrable_comp_eval (μ := fun _ : ι => γ₁) (i := p) integrable_id_γ₁

/-- Upper tail over a pair of nets for the bilinear form of a Gaussian matrix. -/
lemma op_net_tail {k n : ℕ} (U : Finset (Fin k → ℝ)) (V : Finset (Fin n → ℝ))
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hU : ∀ u ∈ U, nrm u = 1) (hV : ∀ v ∈ V, nrm v = 1)
    {t' t : ℝ} (ht' : 0 ≤ t') (htt : t' < t) :
    gP (Fin k × Fin n) {ξ | ∃ u ∈ U, ∃ v ∈ V, chiMean k + chiMean n + t < cUV u v ⬝ᵥ ξ} ≤
      ENNReal.ofReal (Real.exp (-(t' ^ 2) / 2)) := by
  classical
  haveI : Nonempty {u // u ∈ U} := hUne.to_subtype
  haveI : Nonempty {v // v ∈ V} := hVne.to_subtype
  set J := {u // u ∈ U} × {v // v ∈ V} with hJ
  have hcardJ : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hlogJ : 0 ≤ Real.log (Fintype.card J) := Real.log_nonneg hcardJ
  set β : ℝ := (Real.log (Fintype.card J) + 1) / (t - t') with hβdef
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  have hlogβ : Real.log (Fintype.card J) / β ≤ t - t' := by
    rw [hβdef, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set Cf : Unit × J → (Fin k × Fin n → ℝ) := fun a => cUV a.2.1.1 a.2.2.1 with hCf
  have hCf1 : ∀ a, Cf a ⬝ᵥ Cf a ≤ 1 := by
    intro a
    simp only [hCf, cUV_dot]
    rw [dot_self_of_nrm_one (hU _ a.2.1.2), dot_self_of_nrm_one (hV _ a.2.2.2)]
    norm_num
  set F : (Fin k × Fin n → ℝ) → ℝ := fun ξ => smm β (fun a => Cf a ⬝ᵥ ξ) with hF
  -- comparison of means
  set A : Unit × J → ((Fin k × Fin n) ⊕ Unit → ℝ) := fun a => Sum.elim (Cf a) (fun _ => 1) with hA
  set B : Unit × J → (Fin k ⊕ Fin n → ℝ) := fun a => Sum.elim a.2.1.1 a.2.2.1 with hB
  have hdotA : ∀ a b, A a ⬝ᵥ A b = (a.2.1.1 ⬝ᵥ b.2.1.1) * (a.2.2.1 ⬝ᵥ b.2.2.1) + 1 := by
    intro a b
    simp only [hA, dot_elim, hCf, cUV_dot]
    simp [dotProduct]
  have hdotB : ∀ a b, B a ⬝ᵥ B b = (a.2.1.1 ⬝ᵥ b.2.1.1) + (a.2.2.1 ⬝ᵥ b.2.2.1) := by
    intro a b
    simp only [hB, dot_elim]
  have hle1 : ∀ (x y : Fin k → ℝ), nrm x = 1 → nrm y = 1 → x ⬝ᵥ y ≤ 1 := by
    intro x y hx hy
    have := dot_le_nrm x y
    rw [hx, hy] at this
    linarith
  have hle1' : ∀ (x y : Fin n → ℝ), nrm x = 1 → nrm y = 1 → x ⬝ᵥ y ≤ 1 := by
    intro x y hx hy
    have := dot_le_nrm x y
    rw [hx, hy] at this
    linarith
  have hsign : ∀ z, 0 ≤ ∑ a, ∑ b, (B a ⬝ᵥ B b - A a ⬝ᵥ A b) * sh β a b z := by
    intro z
    refine smm_sign hβ (fun a b => B a ⬝ᵥ B b - A a ⬝ᵥ A b) ?_ ?_ ?_ z
    · intro a
      rw [hdotA, hdotB, dot_self_of_nrm_one (hU _ a.2.1.2), dot_self_of_nrm_one (hV _ a.2.2.2)]
      norm_num
    · intro a b _
      rw [hdotA, hdotB]
      have h1 := hle1 _ _ (hU _ a.2.1.2) (hU _ b.2.1.2)
      have h2 := hle1' _ _ (hV _ a.2.2.2) (hV _ b.2.2.2)
      nlinarith
    · intro a b hab
      exact absurd (Subsingleton.elim a.1 b.1) hab
  have hgord := gordon (nice_smm hβ) A B hsign
  -- left side: remove the auxiliary Gaussian variable
  have hAeq : ∀ ζ : (Fin k × Fin n) ⊕ Unit → ℝ, smm β (fun a => A a ⬝ᵥ ζ) =
      F (fun p => ζ (Sum.inl p)) + ζ (Sum.inr ()) := by
    intro ζ
    rw [← smm_shift hβ.ne']
    congr 1
    funext a
    simp only [hA, dot_elim_right]
    simp [dotProduct]
  have hIA : Integrable (fun ζ : (Fin k × Fin n) ⊕ Unit → ℝ => smm β (fun a => A a ⬝ᵥ ζ))
      (gP ((Fin k × Fin n) ⊕ Unit)) := (nice_smm hβ).integrable_comp A
  have hIc : Integrable (fun ζ : (Fin k × Fin n) ⊕ Unit → ℝ => ζ (Sum.inr ()))
      (gP ((Fin k × Fin n) ⊕ Unit)) := integrable_coord _
  have hIF : Integrable (fun ζ : (Fin k × Fin n) ⊕ Unit → ℝ => F (fun p => ζ (Sum.inl p)))
      (gP ((Fin k × Fin n) ⊕ Unit)) :=
    (hIA.sub hIc).congr (ae_of_all _ fun ζ => by
      simp only [Pi.sub_apply]
      rw [hAeq ζ]; ring)
  have hL : ∫ ζ, smm β (fun a => A a ⬝ᵥ ζ) ∂gP ((Fin k × Fin n) ⊕ Unit) =
      ∫ ξ, F ξ ∂gP (Fin k × Fin n) := by
    simp_rw [hAeq]
    rw [integral_add hIF hIc, integral_coord_zero, add_zero, integral_comp_inl]
  -- right side
  have hBle : ∀ η : Fin k ⊕ Fin n → ℝ, smm β (fun a => B a ⬝ᵥ η) ≤
      nrm (fun p => η (Sum.inl p)) + nrm (fun p => η (Sum.inr p)) +
        Real.log (Fintype.card J) / β := by
    intro η
    refine smm_le hβ _ _ ⟨(), fun j => ?_⟩
    simp only [hB, dot_elim_right]
    have h1 := dot_le_nrm j.1.1 (fun p => η (Sum.inl p))
    have h2 := dot_le_nrm j.2.1 (fun p => η (Sum.inr p))
    rw [hU _ j.1.2, one_mul] at h1
    rw [hV _ j.2.2, one_mul] at h2
    linarith
  have hIl : Integrable (fun η : Fin k ⊕ Fin n → ℝ => nrm (fun p => η (Sum.inl p)))
      (gP (Fin k ⊕ Fin n)) := by
    refine integrable_of_le_sum_abs
      (continuous_nrm.comp (continuous_pi fun p => continuous_apply (Sum.inl p))) 1 fun η => ?_
    rw [abs_of_nonneg (nrm_nonneg _)]
    refine (nrm_le_sum_abs _).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [one_mul]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hIr : Integrable (fun η : Fin k ⊕ Fin n → ℝ => nrm (fun p => η (Sum.inr p)))
      (gP (Fin k ⊕ Fin n)) := by
    refine integrable_of_le_sum_abs
      (continuous_nrm.comp (continuous_pi fun p => continuous_apply (Sum.inr p))) 1 fun η => ?_
    rw [abs_of_nonneg (nrm_nonneg _)]
    refine (nrm_le_sum_abs _).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [one_mul]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hRint : ∫ η, smm β (fun a => B a ⬝ᵥ η) ∂gP (Fin k ⊕ Fin n) ≤
      chiMean k + chiMean n + Real.log (Fintype.card J) / β := by
    have h1 : ∫ η, smm β (fun a => B a ⬝ᵥ η) ∂gP (Fin k ⊕ Fin n) ≤
        ∫ η : Fin k ⊕ Fin n → ℝ, (nrm (fun p => η (Sum.inl p)) +
        nrm (fun p => η (Sum.inr p)) + Real.log (Fintype.card J) / β) ∂gP (Fin k ⊕ Fin n) :=
      integral_mono ((nice_smm hβ).integrable_comp B)
        ((hIl.add hIr).add (integrable_const _)) hBle
    have h2 : ∫ η : Fin k ⊕ Fin n → ℝ, (nrm (fun p => η (Sum.inl p)) +
        nrm (fun p => η (Sum.inr p)) + Real.log (Fintype.card J) / β) ∂gP (Fin k ⊕ Fin n) =
        chiMean k + chiMean n + Real.log (Fintype.card J) / β := by
      rw [integral_add (f := fun η : Fin k ⊕ Fin n → ℝ => nrm (fun p => η (Sum.inl p)) +
          nrm (fun p => η (Sum.inr p))) (g := fun _ => Real.log (Fintype.card J) / β)
          (hIl.add hIr) (integrable_const _),
        integral_add (f := fun η : Fin k ⊕ Fin n → ℝ => nrm (fun p => η (Sum.inl p)))
          (g := fun η : Fin k ⊕ Fin n → ℝ => nrm (fun p => η (Sum.inr p))) hIl hIr,
        integral_comp_inl (fun x => nrm x), integral_comp_inr (fun x => nrm x)]
      simp [chiMean]
    linarith
  have hmean : ∫ ξ, F ξ ∂gP (Fin k × Fin n) ≤
      chiMean k + chiMean n + Real.log (Fintype.card J) / β := by
    rw [← hL]; exact hgord.trans hRint
  -- concentration
  have hconc := conc_smm_upper hβ Cf hCf1 ht'
  refine (measure_mono fun ξ hξ => ?_).trans hconc
  obtain ⟨u, hu, v, hv, huv⟩ := hξ
  simp only [Set.mem_setOf_eq]
  have hge : cUV u v ⬝ᵥ ξ - Real.log (Fintype.card Unit) / β ≤ F ξ :=
    smm_ge hβ _ _ fun _ => ⟨(⟨u, hu⟩, ⟨v, hv⟩), le_rfl⟩
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, zero_div, sub_zero] at hge
  linarith

lemma net_dot_ge {d : ℕ} (V : Finset (Fin d → ℝ)) (hVne : V.Nonempty) {δ : ℝ}
    (hVnet : ∀ x : Fin d → ℝ, nrm x = 1 → ∃ v ∈ V, nrm (x - v) ≤ δ) (h : Fin d → ℝ) :
    ∃ v ∈ V, (1 - δ) * nrm h ≤ v ⬝ᵥ h := by
  by_cases hh : h = 0
  · obtain ⟨v, hv⟩ := hVne
    refine ⟨v, hv, ?_⟩
    subst hh
    simp [nrm]
  · have hpos := nrm_pos_of_ne_zero hh
    obtain ⟨v, hv, hxv⟩ := hVnet _ (nrm_normalize hh)
    refine ⟨v, hv, ?_⟩
    have h1 : ((nrm h)⁻¹ • h) ⬝ᵥ h = nrm h := by
      rw [smul_dotProduct, ← nrm_sq, smul_eq_mul, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    have h2 : v ⬝ᵥ h = ((nrm h)⁻¹ • h) ⬝ᵥ h - ((nrm h)⁻¹ • h - v) ⬝ᵥ h := by
      rw [sub_dotProduct]; ring
    have h3 := dot_le_nrm ((nrm h)⁻¹ • h - v) h
    have h4 : nrm ((nrm h)⁻¹ • h - v) * nrm h ≤ δ * nrm h :=
      mul_le_mul_of_nonneg_right hxv hpos.le
    rw [h2, h1]
    linarith

/-- Lower tail over a pair of nets for the min-max of the bilinear form. -/
lemma min_net_tail {k m : ℕ} (U : Finset (Fin k → ℝ)) (V : Finset (Fin m → ℝ))
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hU : ∀ u ∈ U, nrm u = 1) (hV : ∀ v ∈ V, nrm v = 1)
    {δ : ℝ} (hVnet : ∀ x : Fin m → ℝ, nrm x = 1 → ∃ v ∈ V, nrm (x - v) ≤ δ)
    {s' s : ℝ} (hs' : 0 ≤ s') (hss : s' < s) :
    gP (Fin k × Fin m) {ξ | ∃ u ∈ U, ∀ v ∈ V,
        cUV u v ⬝ᵥ ξ < (1 - δ) * chiMean m - chiMean k - s} ≤
      ENNReal.ofReal (Real.exp (-(s' ^ 2) / 2)) := by
  classical
  haveI : Nonempty {u // u ∈ U} := hUne.to_subtype
  haveI : Nonempty {v // v ∈ V} := hVne.to_subtype
  set I := {u // u ∈ U} with hI
  set J := {v // v ∈ V} with hJ
  have hcardI : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcardJ : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hlogI : 0 ≤ Real.log (Fintype.card I) := Real.log_nonneg hcardI
  have hlogJ : 0 ≤ Real.log (Fintype.card J) := Real.log_nonneg hcardJ
  set Lg : ℝ := Real.log (Fintype.card I) + Real.log (Fintype.card J) with hLg
  set β : ℝ := (Lg + 1) / (s - s') with hβdef
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  have hlogβ : Lg / β < s - s' := by
    rw [hβdef, div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hlogsplit : Real.log (Fintype.card I) / β + Real.log (Fintype.card J) / β = Lg / β := by
    rw [hLg, add_div]
  set Cf : I × J → (Fin k × Fin m → ℝ) := fun a => cUV a.1.1 a.2.1 with hCf
  have hCf1 : ∀ a, Cf a ⬝ᵥ Cf a ≤ 1 := by
    intro a
    simp only [hCf, cUV_dot]
    rw [dot_self_of_nrm_one (hU _ a.1.2), dot_self_of_nrm_one (hV _ a.2.2)]
    norm_num
  set F : (Fin k × Fin m → ℝ) → ℝ := fun ξ => smm β (fun a => Cf a ⬝ᵥ ξ) with hF
  set A : I × J → (Fin k ⊕ Fin m → ℝ) := fun a => Sum.elim a.1.1 a.2.1 with hA
  set B : I × J → ((Fin k × Fin m) ⊕ Unit → ℝ) := fun a => Sum.elim (Cf a) (fun _ => 1) with hB
  have hdotB : ∀ a b, B a ⬝ᵥ B b = (a.1.1 ⬝ᵥ b.1.1) * (a.2.1 ⬝ᵥ b.2.1) + 1 := by
    intro a b
    simp only [hB, dot_elim, hCf, cUV_dot]
    simp [dotProduct]
  have hdotA : ∀ a b, A a ⬝ᵥ A b = (a.1.1 ⬝ᵥ b.1.1) + (a.2.1 ⬝ᵥ b.2.1) := by
    intro a b
    simp only [hA, dot_elim]
  have hle1 : ∀ (x y : Fin k → ℝ), nrm x = 1 → nrm y = 1 → x ⬝ᵥ y ≤ 1 := by
    intro x y hx hy
    have := dot_le_nrm x y
    rw [hx, hy] at this
    linarith
  have hle1' : ∀ (x y : Fin m → ℝ), nrm x = 1 → nrm y = 1 → x ⬝ᵥ y ≤ 1 := by
    intro x y hx hy
    have := dot_le_nrm x y
    rw [hx, hy] at this
    linarith
  have hsign : ∀ z, 0 ≤ ∑ a, ∑ b, (B a ⬝ᵥ B b - A a ⬝ᵥ A b) * sh β a b z := by
    intro z
    refine smm_sign hβ (fun a b => B a ⬝ᵥ B b - A a ⬝ᵥ A b) ?_ ?_ ?_ z
    · intro a
      rw [hdotA, hdotB, dot_self_of_nrm_one (hU _ a.1.2), dot_self_of_nrm_one (hV _ a.2.2)]
      norm_num
    · intro a b hab
      rw [hdotA, hdotB, ← hab, dot_self_of_nrm_one (hU _ a.1.2)]
      linarith
    · intro a b _
      rw [hdotA, hdotB]
      have h1 := hle1 _ _ (hU _ a.1.2) (hU _ b.1.2)
      have h2 := hle1' _ _ (hV _ a.2.2) (hV _ b.2.2)
      nlinarith
  have hgord := gordon (nice_smm hβ) A B hsign
  -- right side: remove the auxiliary Gaussian variable
  have hBeq : ∀ ζ : (Fin k × Fin m) ⊕ Unit → ℝ, smm β (fun a => B a ⬝ᵥ ζ) =
      F (fun p => ζ (Sum.inl p)) + ζ (Sum.inr ()) := by
    intro ζ
    rw [← smm_shift hβ.ne']
    congr 1
    funext a
    simp only [hB, dot_elim_right]
    simp [dotProduct]
  have hIB : Integrable (fun ζ : (Fin k × Fin m) ⊕ Unit → ℝ => smm β (fun a => B a ⬝ᵥ ζ))
      (gP ((Fin k × Fin m) ⊕ Unit)) := (nice_smm hβ).integrable_comp B
  have hIc : Integrable (fun ζ : (Fin k × Fin m) ⊕ Unit → ℝ => ζ (Sum.inr ()))
      (gP ((Fin k × Fin m) ⊕ Unit)) := integrable_coord _
  have hIF : Integrable (fun ζ : (Fin k × Fin m) ⊕ Unit → ℝ => F (fun p => ζ (Sum.inl p)))
      (gP ((Fin k × Fin m) ⊕ Unit)) :=
    (hIB.sub hIc).congr (ae_of_all _ fun ζ => by
      simp only [Pi.sub_apply]
      rw [hBeq ζ]; ring)
  have hR : ∫ ζ, smm β (fun a => B a ⬝ᵥ ζ) ∂gP ((Fin k × Fin m) ⊕ Unit) =
      ∫ ξ, F ξ ∂gP (Fin k × Fin m) := by
    simp_rw [hBeq]
    rw [integral_add hIF hIc, integral_coord_zero, add_zero, integral_comp_inl]
  -- left side
  have hAge : ∀ η : Fin k ⊕ Fin m → ℝ,
      (1 - δ) * nrm (fun p => η (Sum.inr p)) - nrm (fun p => η (Sum.inl p)) -
        Real.log (Fintype.card I) / β ≤ smm β (fun a => A a ⬝ᵥ η) := by
    intro η
    refine smm_ge hβ _ _ fun i => ?_
    obtain ⟨v, hv, hvh⟩ := net_dot_ge V hVne hVnet (fun p => η (Sum.inr p))
    refine ⟨⟨v, hv⟩, ?_⟩
    simp only [hA, dot_elim_right]
    have h1 := abs_dot_le_nrm i.1 (fun p => η (Sum.inl p))
    rw [hU _ i.2, one_mul] at h1
    have h2 := neg_abs_le (i.1 ⬝ᵥ fun p => η (Sum.inl p))
    linarith
  have hIl : Integrable (fun η : Fin k ⊕ Fin m → ℝ => nrm (fun p => η (Sum.inl p)))
      (gP (Fin k ⊕ Fin m)) := by
    refine integrable_of_le_sum_abs
      (continuous_nrm.comp (continuous_pi fun p => continuous_apply (Sum.inl p))) 1 fun η => ?_
    rw [abs_of_nonneg (nrm_nonneg _)]
    refine (nrm_le_sum_abs _).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [one_mul]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hIr : Integrable (fun η : Fin k ⊕ Fin m → ℝ => nrm (fun p => η (Sum.inr p)))
      (gP (Fin k ⊕ Fin m)) := by
    refine integrable_of_le_sum_abs
      (continuous_nrm.comp (continuous_pi fun p => continuous_apply (Sum.inr p))) 1 fun η => ?_
    rw [abs_of_nonneg (nrm_nonneg _)]
    refine (nrm_le_sum_abs _).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [one_mul]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hLint : (1 - δ) * chiMean m - chiMean k - Real.log (Fintype.card I) / β ≤
      ∫ η, smm β (fun a => A a ⬝ᵥ η) ∂gP (Fin k ⊕ Fin m) := by
    have h1 : ∫ η : Fin k ⊕ Fin m → ℝ, ((1 - δ) * nrm (fun p => η (Sum.inr p)) -
        nrm (fun p => η (Sum.inl p)) - Real.log (Fintype.card I) / β) ∂gP (Fin k ⊕ Fin m) ≤
        ∫ η, smm β (fun a => A a ⬝ᵥ η) ∂gP (Fin k ⊕ Fin m) :=
      integral_mono (((hIr.const_mul (1 - δ)).sub hIl).sub (integrable_const _))
        ((nice_smm hβ).integrable_comp A) hAge
    have h2 : ∫ η : Fin k ⊕ Fin m → ℝ, ((1 - δ) * nrm (fun p => η (Sum.inr p)) -
        nrm (fun p => η (Sum.inl p)) - Real.log (Fintype.card I) / β) ∂gP (Fin k ⊕ Fin m) =
        (1 - δ) * chiMean m - chiMean k - Real.log (Fintype.card I) / β := by
      rw [integral_sub (f := fun η : Fin k ⊕ Fin m → ℝ => (1 - δ) * nrm (fun p => η (Sum.inr p)) -
          nrm (fun p => η (Sum.inl p))) (g := fun _ => Real.log (Fintype.card I) / β)
          ((hIr.const_mul (1 - δ)).sub hIl) (integrable_const _),
        integral_sub (f := fun η : Fin k ⊕ Fin m → ℝ => (1 - δ) * nrm (fun p => η (Sum.inr p)))
          (g := fun η : Fin k ⊕ Fin m → ℝ => nrm (fun p => η (Sum.inl p)))
          (hIr.const_mul (1 - δ)) hIl,
        integral_const_mul,
        integral_comp_inl (fun x => nrm x), integral_comp_inr (fun x => nrm x)]
      simp [chiMean]
    linarith
  have hmean : (1 - δ) * chiMean m - chiMean k - Real.log (Fintype.card I) / β ≤
      ∫ ξ, F ξ ∂gP (Fin k × Fin m) := by
    rw [← hR]; exact hLint.trans hgord
  -- concentration
  have hconc := conc_smm_lower hβ Cf hCf1 hs'
  refine (measure_mono fun ξ hξ => ?_).trans hconc
  obtain ⟨u, hu, huv⟩ := hξ
  simp only [Set.mem_setOf_eq]
  have hle : F ξ ≤ ((1 - δ) * chiMean m - chiMean k - s) + Real.log (Fintype.card J) / β :=
    smm_le hβ _ _ ⟨⟨u, hu⟩, fun j => (huv j.1 j.2).le⟩
  linarith

/-- The Gaussian matrix measure is the image of the standard Gaussian measure on the entries. -/
lemma gm_apply (k n : ℕ) (S : Set (Mat k n)) :
    gaussianMatrix k n S = gP (Fin k × Fin n) {ξ | (Matrix.of fun i j => ξ (i, j)) ∈ S} := by
  have h := Measure.infinitePi_map_curry (ι := Fin k) (κ := Fin n) (X := ℝ) (fun _ _ => γ₁)
  simp only [Measure.infinitePi_eq_pi] at h
  have h2 : gaussianMatrix k n =
      (gP (Fin k × Fin n)).map (MeasurableEquiv.curry (Fin k) (Fin n) ℝ) := by
    unfold gaussianMatrix
    exact h.symm
  calc gaussianMatrix k n S
      = ((gP (Fin k × Fin n)).map (MeasurableEquiv.curry (Fin k) (Fin n) ℝ)) S :=
        congrArg (fun μ : Measure (Fin k → Fin n → ℝ) => μ S) h2
    _ = gP (Fin k × Fin n) ((MeasurableEquiv.curry (Fin k) (Fin n) ℝ) ⁻¹' S) :=
        MeasurableEquiv.map_apply _ _
    _ = gP (Fin k × Fin n) {ξ | (Matrix.of fun i j => ξ (i, j)) ∈ S} := rfl

lemma nrm_mulVec_le {k n : ℕ} (ξ : Fin k × Fin n → ℝ) (w : Fin n → ℝ) :
    nrm ((Matrix.of fun i j => ξ (i, j)).mulVec w) ≤ nrm ξ * nrm w := by
  have h0 : 0 ≤ nrm ξ * nrm w := mul_nonneg (nrm_nonneg _) (nrm_nonneg _)
  show Real.sqrt (∑ i, ((Matrix.of fun i j => ξ (i, j)).mulVec w) i ^ 2) ≤ nrm ξ * nrm w
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  rw [mul_pow, nrm_sq, nrm_sq]
  have h1 : ∀ i : Fin k, ((Matrix.of fun i j => ξ (i, j)).mulVec w) i ^ 2 ≤
      (∑ j, ξ (i, j) ^ 2) * ∑ j, w j ^ 2 := fun i =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ξ (i, j)) w
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  simp only [dotProduct, Fintype.sum_prod_type, pow_two]

lemma nrm_transpose_mulVec_le {k n : ℕ} (ξ : Fin k × Fin n → ℝ) (u : Fin k → ℝ) :
    nrm ((Matrix.of fun i j => ξ (i, j))ᵀ.mulVec u) ≤ nrm ξ * nrm u := by
  have h0 : 0 ≤ nrm ξ * nrm u := mul_nonneg (nrm_nonneg _) (nrm_nonneg _)
  show Real.sqrt (∑ j, ((Matrix.of fun i j => ξ (i, j))ᵀ.mulVec u) j ^ 2) ≤ nrm ξ * nrm u
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  rw [mul_pow, nrm_sq, nrm_sq]
  have h1 : ∀ j : Fin n, ((Matrix.of fun i j => ξ (i, j))ᵀ.mulVec u) j ^ 2 ≤
      (∑ i, ξ (i, j) ^ 2) * ∑ i, u i ^ 2 := fun j =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ξ (i, j)) u
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp only [dotProduct, Fintype.sum_prod_type, pow_two]

/-- Deterministic net argument for the largest singular value. -/
lemma op_net_det {k n : ℕ} (U : Finset (Fin k → ℝ)) (V : Finset (Fin n → ℝ))
    (hU : ∀ u ∈ U, nrm u = 1) {δ : ℝ}
    (hUnet : ∀ x : Fin k → ℝ, nrm x = 1 → ∃ u ∈ U, nrm (x - u) ≤ δ)
    (hVnet : ∀ x : Fin n → ℝ, nrm x = 1 → ∃ v ∈ V, nrm (x - v) ≤ δ)
    (ξ : Fin k × Fin n → ℝ) {α Lf : ℝ} (hα : 0 ≤ α) (hL : nrm ξ ≤ Lf)
    (hbad : ¬ ∀ x : Fin n → ℝ,
      nrm ((Matrix.of fun i j => ξ (i, j)).mulVec x) ≤ α * nrm x) :
    ∃ u ∈ U, ∃ v ∈ V, α - 2 * δ * Lf < cUV u v ⬝ᵥ ξ := by
  set A : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j => ξ (i, j) with hA
  push_neg at hbad
  obtain ⟨x, hx⟩ := hbad
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [nrm] at hx
  have hxpos := nrm_pos_of_ne_zero hx0
  set x₀ : Fin n → ℝ := (nrm x)⁻¹ • x with hx₀
  have hx₀1 : nrm x₀ = 1 := nrm_normalize hx0
  have hAx₀ : α < nrm (A.mulVec x₀) := by
    rw [hx₀, Matrix.mulVec_smul, nrm_smul, abs_of_pos (inv_pos.mpr hxpos)]
    rw [lt_inv_mul_iff₀ hxpos]
    linarith
  set y : Fin k → ℝ := A.mulVec x₀ with hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hAx₀
    simp [nrm] at hAx₀
    linarith
  have hypos := nrm_pos_of_ne_zero hy0
  set y₀ : Fin k → ℝ := (nrm y)⁻¹ • y with hy₀
  have hy₀1 : nrm y₀ = 1 := nrm_normalize hy0
  have hy₀y : y₀ ⬝ᵥ y = nrm y := by
    rw [hy₀, smul_dotProduct, ← nrm_sq, smul_eq_mul, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hypos.ne', one_mul]
  obtain ⟨v, hv, hxv⟩ := hVnet x₀ hx₀1
  obtain ⟨u, hu, hyu⟩ := hUnet y₀ hy₀1
  refine ⟨u, hu, v, hv, ?_⟩
  rw [cUV_dot_eq]
  have hLf0 : 0 ≤ Lf := (nrm_nonneg ξ).trans hL
  have e : u ⬝ᵥ A.mulVec v = y₀ ⬝ᵥ y - (y₀ - u) ⬝ᵥ y - u ⬝ᵥ A.mulVec (x₀ - v) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hy]
    ring
  have h1 : (y₀ - u) ⬝ᵥ y ≤ δ * Lf := by
    have h := dot_le_nrm (y₀ - u) y
    have h2 : nrm y ≤ Lf := by
      have := nrm_mulVec_le ξ x₀
      rw [hx₀1, mul_one] at this
      exact this.trans hL
    have h3 : nrm (y₀ - u) * nrm y ≤ δ * Lf :=
      mul_le_mul hyu h2 (nrm_nonneg _) ((nrm_nonneg _).trans hyu)
    linarith
  have h2 : u ⬝ᵥ A.mulVec (x₀ - v) ≤ δ * Lf := by
    have h := dot_le_nrm u (A.mulVec (x₀ - v))
    rw [hU u hu, one_mul] at h
    have h3 := nrm_mulVec_le ξ (x₀ - v)
    have h4 : nrm ξ * nrm (x₀ - v) ≤ Lf * δ :=
      mul_le_mul hL hxv (nrm_nonneg _) hLf0
    linarith
  show α - 2 * δ * Lf < u ⬝ᵥ A.mulVec v
  rw [e, hy₀y]
  linarith

/-- Deterministic net argument for the smallest singular value. -/
lemma min_net_det {k m : ℕ} (U : Finset (Fin k → ℝ)) (V : Finset (Fin m → ℝ))
    (hV : ∀ v ∈ V, nrm v = 1) {δ : ℝ}
    (hUnet : ∀ x : Fin k → ℝ, nrm x = 1 → ∃ u ∈ U, nrm (x - u) ≤ δ)
    (ξ : Fin k × Fin m → ℝ) {lam Lf : ℝ} (hL : nrm ξ ≤ Lf)
    (hbad : ¬ ∀ w : Fin k → ℝ,
      lam * nrm w ≤ nrm ((Matrix.of fun i j => ξ (i, j))ᵀ.mulVec w)) :
    ∃ u ∈ U, ∀ v ∈ V, cUV u v ⬝ᵥ ξ < lam + δ * Lf := by
  set A : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun i j => ξ (i, j) with hA
  push_neg at hbad
  obtain ⟨w, hw⟩ := hbad
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [nrm] at hw
  have hwpos := nrm_pos_of_ne_zero hw0
  set w₀ : Fin k → ℝ := (nrm w)⁻¹ • w with hw₀
  have hw₀1 : nrm w₀ = 1 := nrm_normalize hw0
  have hAw₀ : nrm (Aᵀ.mulVec w₀) < lam := by
    rw [hw₀, Matrix.mulVec_smul, nrm_smul, abs_of_pos (inv_pos.mpr hwpos)]
    rw [inv_mul_lt_iff₀ hwpos]
    linarith
  obtain ⟨u, hu, hwu⟩ := hUnet w₀ hw₀1
  refine ⟨u, hu, fun v hv => ?_⟩
  have hLf0 : 0 ≤ Lf := (nrm_nonneg ξ).trans hL
  have h1 : nrm (Aᵀ.mulVec u) ≤ nrm (Aᵀ.mulVec w₀) + nrm (Aᵀ.mulVec (u - w₀)) := by
    have := nrm_le_add_sub (Aᵀ.mulVec u) (Aᵀ.mulVec w₀)
    rwa [← Matrix.mulVec_sub] at this
  have h2 : nrm (Aᵀ.mulVec (u - w₀)) ≤ δ * Lf := by
    have h3 := nrm_transpose_mulVec_le ξ (u - w₀)
    have h4 : nrm ξ * nrm (u - w₀) ≤ Lf * δ := by
      rw [nrm_sub_comm u w₀]
      exact mul_le_mul hL hwu (nrm_nonneg _) hLf0
    linarith
  have h5 : cUV u v ⬝ᵥ ξ = Aᵀ.mulVec u ⬝ᵥ v := by
    rw [cUV_dot_eq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h6 := dot_le_nrm (Aᵀ.mulVec u) v
  rw [hV v hv, mul_one] at h6
  rw [h5]
  linarith

lemma frob_tail (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ Lf : ℝ, 0 < Lf ∧ gP ι {ξ | Lf < nrm ξ} ≤ ENNReal.ofReal ε := by
  set c : ℝ := ∫ ξ : ι → ℝ, nrm ξ ∂gP ι with hc
  have hc0 : 0 ≤ c := integral_nonneg fun ξ => nrm_nonneg ξ
  set Lf : ℝ := c / ε + 1 with hLf
  have hLfpos : 0 < Lf := by positivity
  refine ⟨Lf, hLfpos, ?_⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gP ι) (f := nrm)
    (ae_of_all _ fun ξ => nrm_nonneg ξ) integrable_nrm Lf
  have h2 : (gP ι).real {ξ | Lf ≤ nrm ξ} ≤ ε := by
    have h3 : (gP ι).real {ξ | Lf ≤ nrm ξ} ≤ c / Lf := by
      rw [le_div_iff₀ hLfpos]; linarith
    have h4 : c / Lf ≤ ε := by
      rw [div_le_iff₀ hLfpos, hLf]
      have : ε * (c / ε + 1) = c + ε := by field_simp
      linarith
    linarith
  have h5 : gP ι {ξ | Lf < nrm ξ} ≤ gP ι {ξ | Lf ≤ nrm ξ} :=
    measure_mono fun ξ hξ => by
      simp only [Set.mem_setOf_eq] at hξ ⊢
      exact le_of_lt hξ
  refine h5.trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gP ι) _)]
  exact ENNReal.ofReal_le_ofReal h2

lemma le_exp_of_forall {p t : ℝ} (ht : 0 < t)
    (h : ∀ t' ε : ℝ, 0 < t' → t' < t → 0 < ε → p ≤ Real.exp (-(t' ^ 2) / 2) + ε) :
    p ≤ Real.exp (-(t ^ 2) / 2) := by
  by_contra hcon
  push_neg at hcon
  set gap : ℝ := p - Real.exp (-(t ^ 2) / 2) with hgap
  have hgpos : 0 < gap := by linarith
  have hcont : ContinuousAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) t := by fun_prop
  obtain ⟨d, hd, hdist⟩ := Metric.continuousAt_iff.mp hcont (gap / 2) (by positivity)
  set t' : ℝ := max (t / 2) (t - d / 2) with ht'
  have h1 : 0 < t' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2 : t' < t := max_lt (by linarith) (by linarith)
  have h3 : dist t' t < d := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right (t / 2) (t - d / 2)
      linarith
    · linarith
  have h4 := hdist h3
  rw [Real.dist_eq, abs_lt] at h4
  have h5 := h t' (gap / 2) h1 h2 (by positivity)
  linarith [h4.2]

lemma exists_unit {d : ℕ} (hd : 0 < d) : ∃ x : Fin d → ℝ, nrm x = 1 := by
  refine ⟨Pi.single ⟨0, hd⟩ 1, ?_⟩
  simp [nrm, Pi.single_apply]

lemma norm₂_eq_nrm {n : ℕ} (x : Fin n → ℝ) : norm₂ x = nrm x := rfl

/-- Tail bound for the largest singular value of a Gaussian matrix. -/
theorem tail_op {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hchi : chiMean k + chiMean n ≤ Real.sqrt k + Real.sqrt n) {t : ℝ} (ht : 0 < t) :
    gaussianMatrix k n {A : Mat k n | ¬ ∀ x : Fin n → ℝ,
        norm₂ (A.mulVec x) ≤ (Real.sqrt n + Real.sqrt k + t) * norm₂ x} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  rw [gm_apply]
  set bad : Set (Fin k × Fin n → ℝ) := {ξ | (Matrix.of fun i j => ξ (i, j)) ∈
    {A : Mat k n | ¬ ∀ x : Fin n → ℝ,
      norm₂ (A.mulVec x) ≤ (Real.sqrt n + Real.sqrt k + t) * norm₂ x}} with hbad
  have hα : 0 ≤ Real.sqrt n + Real.sqrt k + t := by positivity
  have key : ∀ t' ε : ℝ, 0 < t' → t' < t → 0 < ε →
      (gP (Fin k × Fin n) bad).toReal ≤ Real.exp (-(t' ^ 2) / 2) + ε := by
    intro t' ε ht' htt hε
    obtain ⟨Lf, hLf, hfrob⟩ := frob_tail (Fin k × Fin n) hε
    set δ : ℝ := (t - t') / (4 * Lf) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
    have hδL : 2 * δ * Lf = (t - t') / 2 := by
      rw [hδ]; field_simp; ring
    obtain ⟨U, hU, hUnet⟩ := exists_net k hδpos
    obtain ⟨V, hV, hVnet⟩ := exists_net n hδpos
    have hUne : U.Nonempty := by
      obtain ⟨x, hx⟩ := exists_unit hk
      obtain ⟨u, hu, _⟩ := hUnet x hx
      exact ⟨u, hu⟩
    have hVne : V.Nonempty := by
      obtain ⟨x, hx⟩ := exists_unit hn
      obtain ⟨v, hv, _⟩ := hVnet x hx
      exact ⟨v, hv⟩
    have hnet := op_net_tail U V hUne hVne hU hV ht'.le
      (show t' < (t + t') / 2 by linarith)
    have hsub : bad ⊆ {ξ | ∃ u ∈ U, ∃ v ∈ V,
        chiMean k + chiMean n + (t + t') / 2 < cUV u v ⬝ᵥ ξ} ∪ {ξ | Lf < nrm ξ} := by
      intro ξ hξ
      by_cases hL : nrm ξ ≤ Lf
      · left
        obtain ⟨u, hu, v, hv, huv⟩ := op_net_det U V hU hUnet hVnet ξ hα hL hξ
        refine ⟨u, hu, v, hv, ?_⟩
        rw [hδL] at huv
        linarith
      · right
        exact lt_of_not_ge hL
    have hle : gP (Fin k × Fin n) bad ≤
        ENNReal.ofReal (Real.exp (-(t' ^ 2) / 2)) + ENNReal.ofReal ε :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hnet hfrob))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hε.le] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hfin := le_exp_of_forall ht key
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gP (Fin k × Fin n)) bad)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- Tail bound for the smallest singular value of a Gaussian matrix. -/
theorem tail_min {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hchi : Real.sqrt m - Real.sqrt k ≤ chiMean m - chiMean k) {s : ℝ} (hs : 0 < s) :
    gaussianMatrix k m {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
        (Real.sqrt m - Real.sqrt k - s) * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  rw [gm_apply]
  set bad : Set (Fin k × Fin m → ℝ) := {ξ | (Matrix.of fun i j => ξ (i, j)) ∈
    {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
      (Real.sqrt m - Real.sqrt k - s) * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)}} with hbad
  have hcm0 : 0 ≤ chiMean m := integral_nonneg fun ξ => nrm_nonneg ξ
  have key : ∀ s' ε : ℝ, 0 < s' → s' < s → 0 < ε →
      (gP (Fin k × Fin m) bad).toReal ≤ Real.exp (-(s' ^ 2) / 2) + ε := by
    intro s' ε hs' hss hε
    obtain ⟨Lf, hLf, hfrob⟩ := frob_tail (Fin k × Fin m) hε
    set δ : ℝ := (s - s') / (2 * (Lf + chiMean m + 1)) with hδ
    have hden : 0 < Lf + chiMean m + 1 := by linarith
    have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
    have hδL : δ * (Lf + chiMean m) ≤ (s - s') / 2 := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨U, hU, hUnet⟩ := exists_net k hδpos
    obtain ⟨V, hV, hVnet⟩ := exists_net m hδpos
    have hUne : U.Nonempty := by
      obtain ⟨x, hx⟩ := exists_unit hk
      obtain ⟨u, hu, _⟩ := hUnet x hx
      exact ⟨u, hu⟩
    have hVne : V.Nonempty := by
      obtain ⟨x, hx⟩ := exists_unit hm
      obtain ⟨v, hv, _⟩ := hVnet x hx
      exact ⟨v, hv⟩
    have hnet := min_net_tail U V hUne hVne hU hV hVnet hs'.le
      (show s' < (s + s') / 2 by linarith)
    have hsub : bad ⊆ {ξ | ∃ u ∈ U, ∀ v ∈ V,
        cUV u v ⬝ᵥ ξ < (1 - δ) * chiMean m - chiMean k - (s + s') / 2} ∪
        {ξ | Lf < nrm ξ} := by
      intro ξ hξ
      by_cases hL : nrm ξ ≤ Lf
      · left
        obtain ⟨u, hu, huv⟩ := min_net_det U V hV hUnet ξ hL hξ
        refine ⟨u, hu, fun v hv => ?_⟩
        have := huv v hv
        nlinarith
      · right
        exact lt_of_not_ge hL
    have hle : gP (Fin k × Fin m) bad ≤
        ENNReal.ofReal (Real.exp (-(s' ^ 2) / 2)) + ENNReal.ofReal ε :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hnet hfrob))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hε.le] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hfin := le_exp_of_forall hs key
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gP (Fin k × Fin m)) bad)]
  exact ENNReal.ofReal_le_ofReal hfin

/-! ### Part E: the mean of the chi distribution -/

lemma chiMean_nonneg (d : ℕ) : 0 ≤ chiMean d := integral_nonneg fun x => nrm_nonneg x

lemma integral_sq_γ₁ : ∫ x : ℝ, x ^ 2 ∂γ₁ = 1 := by
  have hm : MemLp (id : ℝ → ℝ) 2 γ₁ := IsGaussian.memLp_id γ₁ 2 (by norm_num)
  have h := variance_eq_sub hm
  have hv : variance (id : ℝ → ℝ) γ₁ = ((1 : ℝ≥0) : ℝ) := variance_id_gaussianReal
  have h0 : ∫ x : ℝ, id x ∂γ₁ = 0 := integral_id_gaussianReal
  rw [hv, h0] at h
  simp only [Pi.pow_apply, id, NNReal.coe_one] at h
  linarith

lemma integrable_nrm_sq (d : ℕ) : Integrable (fun x : Fin d → ℝ => nrm x ^ 2) (gP (Fin d)) := by
  have h1 : (fun x : Fin d → ℝ => nrm x ^ 2) = fun x => ∑ i, x i ^ 2 := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [h1]
  exact integrable_finsetSum _ fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin d => γ₁) (i := i) integrable_sq_γ₁

lemma integral_nrm_sq (d : ℕ) : ∫ x : Fin d → ℝ, nrm x ^ 2 ∂gP (Fin d) = d := by
  have h1 : (fun x : Fin d → ℝ => nrm x ^ 2) = fun x => ∑ i, x i ^ 2 := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [h1, integral_finsetSum _ fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin d => γ₁) (i := i) integrable_sq_γ₁]
  have h2 : ∀ i : Fin d, ∫ x : Fin d → ℝ, x i ^ 2 ∂gP (Fin d) = 1 := fun i => by
    rw [integral_comp_eval (μ := fun _ : Fin d => γ₁) (i := i) (f := fun t : ℝ => t ^ 2)
      (by fun_prop)]
    exact integral_sq_γ₁
  simp [h2]

lemma chiMean_le_sqrt (d : ℕ) : chiMean d ≤ Real.sqrt d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ x : Fin 0 → ℝ, nrm x = 0 := fun x => by simp [nrm]
    simp [chiMean, h0]
  · have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
    have hss : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdR.le
    have hpt : ∀ x : Fin d → ℝ, nrm x ≤ (nrm x ^ 2 + d) / (2 * Real.sqrt d) := by
      intro x
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (nrm x - Real.sqrt d)]
    have hI : Integrable (fun x : Fin d → ℝ => (nrm x ^ 2 + d) / (2 * Real.sqrt d))
        (gP (Fin d)) := ((integrable_nrm_sq d).add (integrable_const _)).div_const _
    have h1 : chiMean d ≤ ∫ x : Fin d → ℝ, (nrm x ^ 2 + d) / (2 * Real.sqrt d) ∂gP (Fin d) :=
      integral_mono integrable_nrm hI hpt
    have h2 : ∫ x : Fin d → ℝ, (nrm x ^ 2 + d) / (2 * Real.sqrt d) ∂gP (Fin d) =
        ((d : ℝ) + d) / (2 * Real.sqrt d) := by
      rw [integral_div, integral_add (integrable_nrm_sq d) (integrable_const _), integral_nrm_sq]
      simp
    rw [h2] at h1
    have h3 : ((d : ℝ) + d) / (2 * Real.sqrt d) = Real.sqrt d := by
      rw [div_eq_iff (by positivity)]
      nlinarith
    linarith

lemma gP_eq_withDensity (ι : Type*) [Fintype ι] :
    gP ι = (volume : Measure (ι → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (ι → ℝ)).restrict (Set.univ.pi s) =
      Measure.pi fun i => (volume : Measure ℝ).restrict (s i) :=
    Measure.restrict_pi_pi (μ := fun _ : ι => (volume : Measure ℝ)) s
  rw [hvol]
  have hint : ∀ i : ι, Integrable (gaussianPDFReal 0 1) ((volume : Measure ℝ).restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal 0 1).restrict
  have hI : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1) hint
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _)]
  rw [integral_fintype_prod_eq_prod (f := fun _ : ι => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

lemma nrm_toLp_symm {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    nrm ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) = ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold nrm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Polar coordinates for radial functions of a standard Gaussian vector. -/
lemma radial_integral (j : ℕ) (h : ℝ → ℝ) :
    ∫ x : Fin (j + 1) → ℝ, h (nrm x) ∂gP (Fin (j + 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ (j + 1) * (((j + 1 : ℕ) : ℝ) *
        ((volume : Measure (EuclideanSpace ℝ (Fin (j + 1)))).real (Metric.ball 0 1) *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (j + 1 - 1) * (Real.exp (-(r ^ 2) / 2) * h r))) := by
  set d : ℕ := j + 1 with hd
  have hdens : ∀ x : Fin d → ℝ, ∏ i, gaussianPDFReal 0 1 (x i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(nrm x ^ 2) / 2) := by
    intro x
    simp_rw [pdf_std]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [show nrm x ^ 2 = ∑ i, x i ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Finset.sum_div,
      Finset.sum_neg_distrib]
  have hPm : Measurable fun x : Fin d → ℝ =>
      Real.toNNReal (∏ i, gaussianPDFReal 0 1 (x i)) :=
    (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).real_toNNReal
  have e1 : ∫ x, h (nrm x) ∂((volume : Measure (Fin d → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)))) =
      ∫ x : Fin d → ℝ, Real.toNNReal (∏ i, gaussianPDFReal 0 1 (x i)) • h (nrm x) :=
    integral_withDensity_eq_integral_smul hPm _
  have e2 : ∀ x : Fin d → ℝ, Real.toNNReal (∏ i, gaussianPDFReal 0 1 (x i)) • h (nrm x) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ d * (Real.exp (-(nrm x ^ 2) / 2) * h (nrm x)) := by
    intro x
    rw [NNReal.smul_def, Real.coe_toNNReal _
      (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _), hdens, smul_eq_mul, mul_assoc]
  rw [gP_eq_withDensity, e1]
  simp_rw [e2]
  rw [integral_const_mul]
  congr 1
  have mp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have e3 := mp.integral_comp' (fun x : Fin d → ℝ => Real.exp (-(nrm x ^ 2) / 2) * h (nrm x))
  simp_rw [nrm_toLp_symm] at e3
  rw [← e3]
  have e4 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun r : ℝ => Real.exp (-(r ^ 2) / 2) * h r)
  rw [e4, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  simp only [smul_eq_mul]

noncomputable def Zc (q : ℕ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), r ^ q * Real.exp (-(r ^ 2) / 2)

lemma Zc_eq (q : ℕ) : Zc q =
    (1 / 2 : ℝ) ^ (-((q : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
  have hq : (-1 : ℝ) < (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (q : ℝ)) (b := 1 / 2)
    (by norm_num) hq (by norm_num)
  rw [← h]
  unfold Zc
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]
  congr 2
  ring

lemma Zc_pos (q : ℕ) : 0 < Zc q := by
  rw [Zc_eq]
  have h1 : (0 : ℝ) < ((q : ℝ) + 1) / 2 := by positivity
  have h2 := Real.Gamma_pos_of_pos h1
  have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ (-((q : ℝ) + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma Zc_succ_succ (q : ℕ) : Zc (q + 2) = ((q : ℝ) + 1) * Zc q := by
  rw [Zc_eq, Zc_eq]
  have e1 : (((q + 2 : ℕ) : ℝ) + 1) / 2 = ((q : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have hpos : ((q : ℝ) + 1) / 2 ≠ 0 := by positivity
  have e2 : -(((q + 2 : ℕ) : ℝ) + 1) / 2 = -((q : ℝ) + 1) / 2 - 1 := by push_cast; ring
  rw [e1, Real.Gamma_add_one hpos, e2, Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_one]
  field_simp

lemma chiMean_eq (j : ℕ) : chiMean (j + 1) = Zc (j + 1) / Zc j := by
  have h1 := radial_integral j (fun _ => 1)
  have h2 := radial_integral j (fun r => r)
  simp only [Nat.add_sub_cancel, mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  simp only [Nat.add_sub_cancel] at h2
  have i1 : ∫ r in Set.Ioi (0 : ℝ), r ^ j * Real.exp (-(r ^ 2) / 2) = Zc j := rfl
  have i2 : ∫ r in Set.Ioi (0 : ℝ), r ^ j * (Real.exp (-(r ^ 2) / 2) * r) = Zc (j + 1) := by
    unfold Zc
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  rw [i1] at h1
  rw [i2] at h2
  have h3 : chiMean (j + 1) = ∫ x : Fin (j + 1) → ℝ, nrm x ∂gP (Fin (j + 1)) := rfl
  rw [eq_div_iff (Zc_pos j).ne', h3, h2]
  linear_combination (-(Zc (j + 1))) * h1

lemma chiMean_pos (j : ℕ) : 0 < chiMean (j + 1) := by
  rw [chiMean_eq]; exact div_pos (Zc_pos _) (Zc_pos _)

lemma chiMean_mul_succ (j : ℕ) : chiMean (j + 1) * chiMean (j + 2) = (j : ℝ) + 1 := by
  rw [chiMean_eq j, chiMean_eq (j + 1), Zc_succ_succ j]
  have h1 := (Zc_pos j).ne'
  have h2 := (Zc_pos (j + 1)).ne'
  field_simp

lemma chiMean_add_two (n : ℕ) :
    chiMean (n + 3) = chiMean (n + 1) * ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
  have h1 := chiMean_mul_succ n
  have h2 := chiMean_mul_succ (n + 1)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [eq_div_iff hn.ne']
  calc chiMean (n + 3) * ((n : ℝ) + 1)
      = chiMean (n + 3) * (chiMean (n + 1) * chiMean (n + 2)) := by rw [h1]
    _ = chiMean (n + 1) * (chiMean (n + 1 + 1) * chiMean (n + 1 + 2)) := by ring_nf
    _ = chiMean (n + 1) * ((n : ℝ) + 2) := by rw [h2]; push_cast; ring

noncomputable def Ub (x : ℝ) : ℝ := x - 1 / 2 + 1 / (7 * x)

lemma Ub_step {x : ℝ} (hx : 1 ≤ x) : x ^ 2 * Ub (x + 2) ≤ (x + 1) ^ 2 * Ub x := by
  have hx0 : 0 < x := by linarith
  have h : (x + 1) ^ 2 * Ub x - x ^ 2 * Ub (x + 2) = (x - 2) ^ 2 / (14 * x * (x + 2)) := by
    unfold Ub
    field_simp
    ring
  have h2 : 0 ≤ (x - 2) ^ 2 / (14 * x * (x + 2)) := by positivity
  linarith

lemma Ub_ge {x : ℝ} (hx : 1 ≤ x) : x - 1 / 2 ≤ Ub x := by
  unfold Ub
  have : 0 ≤ 1 / (7 * x) := by positivity
  linarith

lemma Ub_pos {x : ℝ} (hx : 1 ≤ x) : 0 < Ub x := by
  have := Ub_ge hx
  linarith

lemma chiMean_sq_le (j : ℕ) : chiMean (j + 1) ^ 2 ≤ Ub ((j : ℝ) + 1) := by
  by_contra hcon
  push_neg at hcon
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hU0 : 0 < Ub ((j : ℝ) + 1) := Ub_pos (by linarith)
  set r : ℝ := chiMean (j + 1) ^ 2 / Ub ((j : ℝ) + 1) with hr
  have hr1 : 1 < r := by
    rw [hr, lt_div_iff₀ hU0]; linarith
  have hrpos : 0 < r := by linarith
  have hind : ∀ i : ℕ, r * Ub (((j + 2 * i : ℕ) : ℝ) + 1) ≤ chiMean (j + 2 * i + 1) ^ 2 := by
    intro i
    induction i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [hr, div_mul_cancel₀ _ hU0.ne']
    | succ i ih =>
      set x : ℝ := ((j + 2 * i : ℕ) : ℝ) + 1 with hx
      have hx1 : 1 ≤ x := by
        have := Nat.cast_nonneg (α := ℝ) (j + 2 * i)
        linarith
      have hx0 : 0 < x := by linarith
      have hidx : j + 2 * (i + 1) + 1 = (j + 2 * i) + 3 := by ring
      have hcast : (((j + 2 * (i + 1) : ℕ) : ℝ) + 1) = x + 2 := by
        rw [hx]; push_cast; ring
      have e : chiMean (j + 2 * i + 3) = chiMean (j + 2 * i + 1) * (x + 1) / x := by
        rw [chiMean_add_two (j + 2 * i), hx]
        ring
      rw [hidx, hcast, e]
      have hstep := Ub_step hx1
      have h1 : (chiMean (j + 2 * i + 1) * (x + 1) / x) ^ 2 =
          chiMean (j + 2 * i + 1) ^ 2 * ((x + 1) ^ 2 / x ^ 2) := by
        field_simp
      rw [h1]
      have h2 : Ub (x + 2) ≤ Ub x * ((x + 1) ^ 2 / x ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith
      calc r * Ub (x + 2) ≤ r * (Ub x * ((x + 1) ^ 2 / x ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hrpos.le
        _ = (r * Ub x) * ((x + 1) ^ 2 / x ^ 2) := by ring
        _ ≤ chiMean (j + 2 * i + 1) ^ 2 * ((x + 1) ^ 2 / x ^ 2) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
  obtain ⟨i, hi⟩ := exists_nat_gt (r / (2 * (r - 1)))
  have h3 := hind i
  set M : ℝ := ((j + 2 * i : ℕ) : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by
    have := Nat.cast_nonneg (α := ℝ) (j + 2 * i)
    linarith
  have hMi : (i : ℝ) ≤ M := by
    rw [hM]; push_cast
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  have h4 : chiMean (j + 2 * i + 1) ^ 2 ≤ M := by
    have h5 := chiMean_le_sqrt (j + 2 * i + 1)
    have h6 : chiMean (j + 2 * i + 1) ^ 2 ≤ Real.sqrt ((j + 2 * i + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (chiMean_nonneg _) h5 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h6
    rw [hM]
    push_cast at h6 ⊢
    linarith
  have h6 := Ub_ge hM1
  have h7 : r * (M - 1 / 2) ≤ M := by nlinarith
  have h8 : M ≤ r / (2 * (r - 1)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

lemma alg_w {M w : ℝ} (hM1 : 1 ≤ M) (hw0 : 0 ≤ w) (hww : w ^ 2 = M * (M + 1)) :
    8 * M ^ 2 + 4 * M - 1 ≤ 8 * M * w := by
  by_contra hcon
  push_neg at hcon
  have hM0 : 0 < M := by linarith
  have h2 : (8 * M * w) ^ 2 < (8 * M ^ 2 + 4 * M - 1) ^ 2 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h3 : (8 * M * w) ^ 2 = 64 * M ^ 2 * (M * (M + 1)) := by rw [mul_pow, hww]; ring
  have h4 : (8 * M ^ 2 + 4 * M - 1) ^ 2 = 64 * M ^ 2 * (M * (M + 1)) - 8 * M + 1 := by ring
  rw [h3, h4] at h2
  linarith

lemma alg_poly {M : ℝ} (hM1 : 1 ≤ M) :
    56 * M ^ 2 * (14 * M ^ 2 - 7 * M + 2) ≤ (7 * M - 2) ^ 2 * (16 * M ^ 2 + 8 * M - 1) := by
  have e : (7 * M - 2) ^ 2 * (16 * M ^ 2 + 8 * M - 1) - 56 * M ^ 2 * (14 * M ^ 2 - 7 * M + 2) =
      336 * (M ^ 2 * (M - 1)) + 15 * M ^ 2 + 60 * M - 4 := by ring
  have h1 : 0 ≤ M ^ 2 * (M - 1) := mul_nonneg (sq_nonneg M) (by linarith)
  have h2 : 0 ≤ M ^ 2 := sq_nonneg M
  linarith

lemma alg_step {M a s s₁ : ℝ} (hM1 : 1 ≤ M) (ha0 : 0 < a)
    (hU' : 14 * (M * a ^ 2) ≤ 14 * M ^ 2 - 7 * M + 2)
    (hs0 : 0 < s) (hs₁0 : 0 < s₁) (hss : s ^ 2 = M) (hss₁ : s₁ ^ 2 = M + 1) :
    s₁ - s ≤ M / a - a := by
  have hM0 : 0 < M := by linarith
  have hww : (s * s₁) ^ 2 = M * (M + 1) := by rw [mul_pow, hss, hss₁]
  have hwlow := alg_w hM1 (mul_pos hs0 hs₁0).le hww
  have hD1 : 7 * M - 2 ≤ 14 * M * (M - a ^ 2) := by
    have e : 14 * M * (M - a ^ 2) = 14 * M ^ 2 - 14 * (M * a ^ 2) := by ring
    linarith
  have hD0 : 0 < M - a ^ 2 := by
    have h1 : 0 < 14 * M * (M - a ^ 2) := by linarith
    have h3 : 0 < 14 * M := by positivity
    exact (mul_pos_iff_of_pos_left h3).mp h1
  have hQ : 16 * M ^ 2 + 8 * M - 1 ≤ 4 * M * (2 * M + 1 + 2 * (s * s₁)) := by
    have e : 4 * M * (2 * M + 1 + 2 * (s * s₁)) = 8 * M ^ 2 + 4 * M + 8 * M * (s * s₁) := by ring
    linarith
  have hsq : (7 * M - 2) ^ 2 ≤ (14 * M * (M - a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hD1 2
  have hQ0 : 0 ≤ 16 * M ^ 2 + 8 * M - 1 := by
    have : 0 ≤ M ^ 2 := sq_nonneg M
    linarith
  have hprod : (7 * M - 2) ^ 2 * (16 * M ^ 2 + 8 * M - 1) ≤
      (14 * M * (M - a ^ 2)) ^ 2 * (4 * M * (2 * M + 1 + 2 * (s * s₁))) :=
    mul_le_mul hsq hQ hQ0 (sq_nonneg _)
  have hpoly := alg_poly hM1
  have ha2 : 784 * M ^ 3 * a ^ 2 ≤ 56 * M ^ 2 * (14 * M ^ 2 - 7 * M + 2) := by
    have h1 := mul_le_mul_of_nonneg_left hU' (by positivity : (0 : ℝ) ≤ 56 * M ^ 2)
    calc 784 * M ^ 3 * a ^ 2 = 56 * M ^ 2 * (14 * (M * a ^ 2)) := by ring
      _ ≤ 56 * M ^ 2 * (14 * M ^ 2 - 7 * M + 2) := h1
  have hsum : (s₁ + s) ^ 2 = 2 * M + 1 + 2 * (s * s₁) := by
    rw [add_sq, hss, hss₁]; ring
  have hX2 : (14 * M * (M - a ^ 2)) ^ 2 * (4 * M * (2 * M + 1 + 2 * (s * s₁))) =
      784 * M ^ 3 * ((M - a ^ 2) * (s₁ + s)) ^ 2 := by
    rw [mul_pow (M - a ^ 2), hsum]; ring
  have hXsq : a ^ 2 ≤ ((M - a ^ 2) * (s₁ + s)) ^ 2 := by
    have h1 : 784 * M ^ 3 * a ^ 2 ≤ 784 * M ^ 3 * ((M - a ^ 2) * (s₁ + s)) ^ 2 := by
      rw [← hX2]; linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hX0 : 0 ≤ (M - a ^ 2) * (s₁ + s) := mul_nonneg hD0.le (by linarith)
  have hXa : a ≤ (M - a ^ 2) * (s₁ + s) := by
    by_contra hcon
    push_neg at hcon
    have := pow_lt_pow_left₀ hcon hX0 (by norm_num : (2 : ℕ) ≠ 0)
    linarith
  have e1 : M / a - a = (M - a ^ 2) / a := by
    field_simp
  have hsp : 0 < s₁ + s := by linarith
  have e2 : s₁ - s = 1 / (s₁ + s) := by
    rw [eq_div_iff hsp.ne']
    have : (s₁ - s) * (s₁ + s) = s₁ ^ 2 - s ^ 2 := by ring
    rw [this, hss, hss₁]; ring
  rw [e1, e2, div_le_div_iff₀ hsp ha0]
  linarith

lemma chiMean_step (j : ℕ) :
    Real.sqrt ((j : ℝ) + 2) - Real.sqrt ((j : ℝ) + 1) ≤ chiMean (j + 2) - chiMean (j + 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hM1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hM0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have ha0 : 0 < chiMean (j + 1) := chiMean_pos j
  have hprod : chiMean (j + 1) * chiMean (j + 2) = (j : ℝ) + 1 := chiMean_mul_succ j
  have ha' : chiMean (j + 2) = ((j : ℝ) + 1) / chiMean (j + 1) := by
    rw [eq_div_iff ha0.ne']; linarith
  have hU : chiMean (j + 1) ^ 2 ≤ Ub ((j : ℝ) + 1) := chiMean_sq_le j
  have hU' : 14 * (((j : ℝ) + 1) * chiMean (j + 1) ^ 2) ≤
      14 * ((j : ℝ) + 1) ^ 2 - 7 * ((j : ℝ) + 1) + 2 := by
    have h1 : ((j : ℝ) + 1) * chiMean (j + 1) ^ 2 ≤ ((j : ℝ) + 1) * Ub ((j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hU hM0.le
    have h2 : ((j : ℝ) + 1) * Ub ((j : ℝ) + 1) =
        ((j : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) / 2 + 1 / 7 := by
      unfold Ub; field_simp
    linarith
  have e3 : (j : ℝ) + 2 = ((j : ℝ) + 1) + 1 := by ring
  rw [e3, ha']
  exact alg_step hM1 ha0 hU' (Real.sqrt_pos.mpr hM0) (Real.sqrt_pos.mpr (by linarith))
    (Real.sq_sqrt hM0.le) (Real.sq_sqrt (by linarith))

lemma chiMean_diff {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Real.sqrt m - Real.sqrt k ≤ chiMean m - chiMean k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h : Real.sqrt ((j : ℝ) + 2) - Real.sqrt ((j : ℝ) + 1) ≤
        chiMean (j + 1 + 1) - chiMean (j + 1) := chiMean_step j
    have c1 : ((j + 1 + 1 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    have c2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
    rw [c1]
    rw [c2] at ih
    linarith


/-! ### Part G: the square case, positive definite square roots, and the final assembly -/

instance instMeasurableSpaceMat (k n : ℕ) : MeasurableSpace (Mat k n) :=
  inferInstanceAs (MeasurableSpace (Fin k → Fin n → ℝ))

instance isProb_gaussianMatrix (k n : ℕ) : IsProbabilityMeasure (gaussianMatrix k n) := by
  have h : IsProbabilityMeasure
      (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1) := inferInstance
  exact h

lemma dot_map_gaussian {ι : Type*} [Fintype ι] (ν : ι → ℝ) (hν : nrm ν = 1) :
    (gP ι).map (fun t : ι → ℝ => ν ⬝ᵥ t) = γ₁ := by
  have hsum : ∑ j, ν j ^ 2 = 1 := by
    have h : (∑ j, ν j ^ 2) = nrm ν ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm
    rw [h, hν]; norm_num
  apply Measure.ext_of_charFun
  ext s
  rw [charFun_apply_real, integral_map (cont_dot ν).measurable.aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have h1 : ∀ t : ι → ℝ, Complex.exp ((s : ℂ) * ((ν ⬝ᵥ t : ℝ) : ℂ) * Complex.I) =
      ∏ j, Complex.exp (((s * ν j : ℝ) : ℂ) * ((t j : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod
    (f := fun j (x : ℝ) => Complex.exp (((s * ν j : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have h2 : ∀ j, ∫ x : ℝ, Complex.exp (((s * ν j : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂γ₁ =
      Complex.exp (-((s * ν j : ℝ) : ℂ) ^ 2 / 2) := by
    intro j
    have h := charFun_gaussianReal (μ := 0) (v := 1) (s * ν j)
    rw [charFun_apply_real] at h
    rw [h]
    congr 1
    simp
    ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  congr 1
  have h3 : (∑ j, -((s * ν j : ℝ) : ℂ) ^ 2 / 2) = ((-(s ^ 2 * ∑ j, ν j ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3, hsum]
  push_cast
  simp
  ring

lemma small_ball {ε : ℝ} (hε : 0 ≤ ε) : γ₁ {y : ℝ | |y| < ε} ≤ ENNReal.ofReal ε := by
  have hS : {y : ℝ | |y| < ε} = Set.Ioo (-ε) ε := by
    ext y; simp [abs_lt]
  rw [hS, gaussianReal_apply_eq_integral 0 one_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : ∀ x ∈ Set.Ioo (-ε) ε, ‖gaussianPDFReal 0 1 x‖ ≤ 1 / 2 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), pdf_std]
    have h1 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt' (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h1
    have h3 : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := sq_nonneg x
      linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) ≤ 1 / 2 * 1 :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
      _ = 1 / 2 := by norm_num
  have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
    (s := Set.Ioo (-ε) ε) (by simp) hb
  rw [Real.volume_real_Ioo_of_le (by linarith), Real.norm_eq_abs] at h
  have h4 := le_trans (le_abs_self _) h
  linarith

lemma transpose_mulVec_eq {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℝ) (u : Fin k → ℝ) :
    Bᵀ.mulVec u = fun l => ∑ j, u j * B j l := by
  funext l
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

lemma exists_unit_orthogonal {k m : ℕ} (hkm : k ≤ m) (z : Fin k → Fin m → ℝ) (i : Fin k) :
    ∃ ν : Fin m → ℝ, nrm ν = 1 ∧ ∀ j, j ≠ i → ν ⬝ᵥ z j = 0 := by
  classical
  set Zm : Matrix {j : Fin k // j ≠ i} (Fin m) ℝ := Matrix.of fun j l => z j.1 l with hZm
  have hfin : Module.finrank ℝ ({j : Fin k // j ≠ i} → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have := Fintype.card_subtype_lt (p := fun j : Fin k => j ≠ i) (x := i) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Zm.mulVecLin) hfin
  obtain ⟨ν, hνker, hν0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨(nrm ν)⁻¹ • ν, nrm_normalize hν0, fun j hj => ?_⟩
  have h1 : Zm.mulVecLin ν = 0 := hνker
  have h2 := congrFun h1 ⟨j, hj⟩
  have h3 : z j ⬝ᵥ ν = 0 := by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hZm] using h2
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, h3, mul_zero]

/-- Tail bound for the smallest singular value when `k ≤ m`, including the square case. -/
theorem tail_square {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {s : ℝ} (hs : 0 < s) :
    gaussianMatrix k m {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
        s * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)} ≤
      ENNReal.ofReal (k * Real.sqrt k * s) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set ε : ℝ := s * Real.sqrt k with hε
  have hεpos : 0 < ε := by positivity
  set μr : Measure (Fin m → ℝ) := gP (Fin m) with hμr
  set μ : Measure (Fin k → Fin m → ℝ) := Measure.pi fun _ : Fin k => μr with hμ
  have hgm : gaussianMatrix k m = μ := rfl
  set T : (Fin k → Fin m → ℝ) → (Fin k → ℝ) → Fin m → ℝ :=
    fun B c l => ∑ j, c j * B j l with hT
  set O : Fin k → Set (Fin k → Fin m → ℝ) :=
    fun i => {B | ∃ c : Fin k → ℝ, c i = 1 ∧ nrm (T B c) < ε} with hO
  -- step 1: the bad event is covered by the sets `O i`
  have hsub : {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
      s * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)} ⊆ ⋃ i, O i := by
    intro B hB
    simp only [Set.mem_setOf_eq, not_forall, not_le] at hB
    obtain ⟨u, hu⟩ := hB
    rw [norm₂_eq_nrm, norm₂_eq_nrm, transpose_mulVec_eq] at hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp [nrm] at hu
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    have hui : u i ≠ 0 := by
      intro h0
      apply hu0
      funext j
      have := hi j (Finset.mem_univ j)
      rw [h0, abs_zero] at this
      exact abs_nonpos_iff.mp this
    have habs : 0 < |u i| := abs_pos.mpr hui
    have hnu : nrm u ≤ Real.sqrt k * |u i| := by
      show Real.sqrt (∑ j, u j ^ 2) ≤ Real.sqrt k * |u i|
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hk'.le, sq_abs]
      calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin k, u i ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hi j (Finset.mem_univ j)
            rw [← sq_abs (u j), ← sq_abs (u i)]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = k * u i ^ 2 := by simp
    refine Set.mem_iUnion.mpr ⟨i, (u i)⁻¹ • u, by simp [hui], ?_⟩
    have hTs : T B ((u i)⁻¹ • u) = (u i)⁻¹ • T B u := by
      funext l
      simp only [hT, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hTs, nrm_smul, abs_inv, inv_mul_lt_iff₀ habs]
    calc nrm (T B u) < s * nrm u := hu
      _ ≤ s * (Real.sqrt k * |u i|) := mul_le_mul_of_nonneg_left hnu hs.le
      _ = |u i| * ε := by rw [hε]; ring
  -- step 2: each `O i` is small, by resampling row `i`
  have hOi : ∀ i, μ (O i) ≤ ENNReal.ofReal ε := by
    intro i
    have hopen : IsOpen (O i) := by
      have e : O i = ⋃ c : {c : Fin k → ℝ // c i = 1}, {B | nrm (T B c.1) < ε} := by
        ext B
        simp [hO]
      rw [e]
      refine isOpen_iUnion fun c => isOpen_lt ?_ continuous_const
      exact continuous_nrm.comp (continuous_pi fun l => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply l).comp (continuous_apply j)))
    have hmeas : MeasurableSet (O i) := hopen.measurableSet
    have mp := mp_update (ι := Fin k) μr i
    rw [← mp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply (mp.measurable hmeas)]
    have hsec : ∀ z : Fin k → Fin m → ℝ, μr (Prod.mk z ⁻¹'
        ((fun q : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => Function.update q.1 i q.2) ⁻¹' O i)) ≤
        ENNReal.ofReal ε := by
      intro z
      obtain ⟨ν, hν1, hνz⟩ := exists_unit_orthogonal hkm z i
      have hss : (Prod.mk z ⁻¹'
          ((fun q : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => Function.update q.1 i q.2) ⁻¹' O i)) ⊆
          (fun t : Fin m → ℝ => ν ⬝ᵥ t) ⁻¹' {y : ℝ | |y| < ε} := by
        intro t ht
        simp only [Set.mem_preimage, hO, Set.mem_setOf_eq] at ht ⊢
        obtain ⟨c, hci, hc⟩ := ht
        have hdot : ν ⬝ᵥ T (Function.update z i t) c = ν ⬝ᵥ t := by
          have e : ν ⬝ᵥ T (Function.update z i t) c =
              ∑ j, c j * (ν ⬝ᵥ Function.update z i t j) := by
            simp only [hT, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
          rw [e, Finset.sum_eq_single i]
          · simp [hci]
          · intro j _ hji
            rw [Function.update_of_ne hji, hνz j hji, mul_zero]
          · intro h
            exact absurd (Finset.mem_univ i) h
        rw [← hdot]
        calc |ν ⬝ᵥ T (Function.update z i t) c|
            ≤ nrm ν * nrm (T (Function.update z i t) c) := abs_dot_le_nrm _ _
          _ = nrm (T (Function.update z i t) c) := by rw [hν1, one_mul]
          _ < ε := hc
      have hmS : MeasurableSet {y : ℝ | |y| < ε} :=
        measurableSet_lt (by fun_prop) measurable_const
      calc μr _ ≤ μr ((fun t : Fin m → ℝ => ν ⬝ᵥ t) ⁻¹' {y : ℝ | |y| < ε}) := measure_mono hss
        _ = (μr.map (fun t : Fin m → ℝ => ν ⬝ᵥ t)) {y : ℝ | |y| < ε} :=
            (Measure.map_apply (cont_dot ν).measurable hmS).symm
        _ = γ₁ {y : ℝ | |y| < ε} := by rw [hμr, dot_map_gaussian ν hν1]
        _ ≤ ENNReal.ofReal ε := small_ball hεpos.le
    calc ∫⁻ z, μr (Prod.mk z ⁻¹'
          ((fun q : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => Function.update q.1 i q.2) ⁻¹' O i)) ∂μ
        ≤ ∫⁻ _z, ENNReal.ofReal ε ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal ε := by simp
  -- step 3: union bound
  rw [hgm]
  calc μ {B : Mat k m | ¬ ∀ u : Fin k → ℝ, s * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)}
      ≤ μ (⋃ i, O i) := measure_mono hsub
    _ ≤ ∑ i, μ (O i) := measure_iUnion_fintype_le μ O
    _ ≤ ∑ _i : Fin k, ENNReal.ofReal ε := Finset.sum_le_sum fun i _ => hOi i
    _ = ENNReal.ofReal (k * Real.sqrt k * s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), hε]
        congr 1
        ring

open scoped MatrixOrder

lemma exists_posDef_sqrt {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.PosDef ∧ S * S = M := by
  have hM0 : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ M := hM.posSemidef.nonneg
  have hSS : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM0
  refine ⟨CFC.sqrt M, ?_, hSS⟩
  have hS : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS.1 fun x hx => ?_
  have h1 : 0 ≤ star x ⬝ᵥ (CFC.sqrt M *ᵥ x) := hS.dotProduct_mulVec_nonneg x
  have h2 : star x ⬝ᵥ (CFC.sqrt M *ᵥ x) ≠ 0 := by
    intro h0
    have h3 := (hS.dotProduct_mulVec_zero_iff x).mp h0
    have h4 : M *ᵥ x = 0 := by
      rw [← hSS, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
    have h5 := hM.dotProduct_mulVec_pos hx
    rw [h4, dotProduct_zero] at h5
    exact lt_irrefl _ h5
  exact lt_of_le_of_ne h1 (Ne.symm h2)

lemma posDef_mul_transpose_of_lower {k m : ℕ} (B : Mat k m) {β : ℝ} (hβ : 0 < β)
    (hB : ∀ u : Fin k → ℝ, β * nrm u ≤ nrm (Bᵀ.mulVec u)) :
    (B * Bᵀ).PosDef := by
  have hH : (B * Bᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self B
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun u hu => ?_
  have hdot : star u ⬝ᵥ ((B * Bᵀ) *ᵥ u) = nrm (Bᵀ.mulVec u) ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, nrm_sq]
  rw [hdot]
  have hu_pos : 0 < nrm u := nrm_pos_of_ne_zero hu
  have hle : β * nrm u ≤ nrm (Bᵀ.mulVec u) := hB u
  have hpos : 0 < nrm (Bᵀ.mulVec u) := lt_of_lt_of_le (mul_pos hβ hu_pos) hle
  positivity

lemma good_of_bounds {k n m : ℕ} {A : Mat k n} {B : Mat k m} {α β : ℝ}
    (hβ : 0 < β)
    (hA : ∀ x : Fin n → ℝ, norm₂ (A.mulVec x) ≤ α * norm₂ x)
    (hB : ∀ u : Fin k → ℝ, β * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)) :
    Good A B (α / β) := by
  have hQ : (B * Bᵀ).PosDef := posDef_mul_transpose_of_lower B hβ hB
  have hQ_det : IsUnit (B * Bᵀ).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  obtain ⟨S, hS_pd, hSS⟩ := exists_posDef_sqrt hQ.inv
  refine ⟨hQ_det, S, hS_pd, hSS, fun x => ?_⟩
  have hSQS : S * (B * Bᵀ) * S = 1 := by
    have h1 : (S * (B * Bᵀ) * S) * S = 1 * S := by
      calc (S * (B * Bᵀ) * S) * S = S * ((B * Bᵀ) * (S * S)) := by simp only [Matrix.mul_assoc]
        _ = S * ((B * Bᵀ) * (B * Bᵀ)⁻¹) := by rw [hSS]
        _ = S * 1 := by rw [Matrix.mul_nonsing_inv _ hQ_det]
        _ = 1 * S := by rw [Matrix.mul_one, Matrix.one_mul]
    exact hS_pd.isUnit.mul_left_inj.mp h1
  have hS_sym : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pd.isHermitian.eq
  have e1 : ∀ (w : Fin m → ℝ) (y : Fin k → ℝ), (Bᵀ *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (B *ᵥ w) := by
    intro w y
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have e2 : ∀ (z w : Fin k → ℝ), (S *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (S *ᵥ w) := by
    intro z w
    have h : S *ᵥ z = z ᵥ* S := by
      rw [← Matrix.mulVec_transpose, hS_sym]
    rw [h, ← Matrix.dotProduct_mulVec]
  have hy_eq : nrm (Bᵀ *ᵥ ((S * A) *ᵥ x)) ^ 2 = nrm (A *ᵥ x) ^ 2 := by
    calc nrm (Bᵀ *ᵥ ((S * A) *ᵥ x)) ^ 2
        = (Bᵀ *ᵥ ((S * A) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ ((S * A) *ᵥ x)) := nrm_sq _
      _ = ((S * A) *ᵥ x) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ ((S * A) *ᵥ x))) := e1 _ _
      _ = (S *ᵥ (A *ᵥ x)) ⬝ᵥ ((B * Bᵀ) *ᵥ (S *ᵥ (A *ᵥ x))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (A *ᵥ x) ⬝ᵥ (S *ᵥ ((B * Bᵀ) *ᵥ (S *ᵥ (A *ᵥ x)))) := e2 _ _
      _ = (A *ᵥ x) ⬝ᵥ ((S * (B * Bᵀ) * S) *ᵥ (A *ᵥ x)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by rw [hSQS, Matrix.one_mulVec]
      _ = nrm (A *ᵥ x) ^ 2 := (nrm_sq _).symm
  have hy_norm : nrm (Bᵀ *ᵥ ((S * A) *ᵥ x)) = nrm (A *ᵥ x) := by
    have h1 := nrm_nonneg (Bᵀ *ᵥ ((S * A) *ᵥ x))
    have h2 := nrm_nonneg (A *ᵥ x)
    nlinarith
  have h1 : β * nrm ((S * A) *ᵥ x) ≤ α * nrm x := by
    calc β * nrm ((S * A) *ᵥ x) ≤ nrm (Bᵀ *ᵥ ((S * A) *ᵥ x)) := hB _
      _ = nrm (A *ᵥ x) := hy_norm
      _ ≤ α * nrm x := hA x
  show nrm ((S * A) *ᵥ x) ≤ α / β * nrm x
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  linarith

lemma probGood_ge {k n m : ℕ} {α β pA pB : ℝ} (hβ : 0 < β) (hpA : 0 ≤ pA) (hpB : 0 ≤ pB)
    (hA : gaussianMatrix k n {A : Mat k n | ¬ ∀ x : Fin n → ℝ,
      norm₂ (A.mulVec x) ≤ α * norm₂ x} ≤ ENNReal.ofReal pA)
    (hB : gaussianMatrix k m {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
      β * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)} ≤ ENNReal.ofReal pB) :
    1 - pB - pA ≤ probabilityGood k n m (α / β) := by
  unfold probabilityGood
  set P := (gaussianMatrix k n).prod (gaussianMatrix k m) with hP
  haveI hPprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  set G : Set (Mat k n × Mat k m) := {z | Good z.1 z.2 (α / β)} with hG
  set bA : Set (Mat k n) := {A : Mat k n | ¬ ∀ x : Fin n → ℝ,
      norm₂ (A.mulVec x) ≤ α * norm₂ x} with hbA
  set bB : Set (Mat k m) := {B : Mat k m | ¬ ∀ u : Fin k → ℝ,
      β * norm₂ u ≤ norm₂ (Bᵀ.mulVec u)} with hbB
  have hcompl : Gᶜ ⊆ (bA ×ˢ Set.univ) ∪ (Set.univ ×ˢ bB) := by
    intro z hz
    by_contra hcon
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hcon
    apply hz
    exact good_of_bounds hβ (not_not.mp hcon.1) (not_not.mp hcon.2)
  have h1 : P Gᶜ ≤ ENNReal.ofReal pA + ENNReal.ofReal pB := by
    calc P Gᶜ ≤ P ((bA ×ˢ Set.univ) ∪ (Set.univ ×ˢ bB)) := measure_mono hcompl
      _ ≤ P (bA ×ˢ Set.univ) + P (Set.univ ×ˢ bB) := measure_union_le _ _
      _ ≤ gaussianMatrix k n bA * gaussianMatrix k m Set.univ +
          gaussianMatrix k n Set.univ * gaussianMatrix k m bB :=
          add_le_add (Measure.prod_prod_le _ _) (Measure.prod_prod_le _ _)
      _ = gaussianMatrix k n bA + gaussianMatrix k m bB := by
          rw [measure_univ, measure_univ, mul_one, one_mul]
      _ ≤ ENNReal.ofReal pA + ENNReal.ofReal pB := add_le_add hA hB
  have h2 : (1 : ℝ≥0∞) ≤ P G + P Gᶜ := by
    have h := measure_union_le (μ := P) G Gᶜ
    rwa [Set.union_compl_self, measure_univ] at h
  have h4 : (1 : ℝ≥0∞) ≤ P G + ENNReal.ofReal (pA + pB) := by
    rw [ENNReal.ofReal_add hpA hpB]
    exact h2.trans (add_le_add le_rfl h1)
  have h5 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P G, ENNReal.ofReal_ne_top⟩) h4
  rw [ENNReal.toReal_add (measure_ne_top P G) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (add_nonneg hpA hpB), ENNReal.toReal_one] at h5
  show 1 - pB - pA ≤ (P G).toReal
  linarith

end OMA.P_mo_218326

theorem OMA.solution : type_of% @OMA.S_mo_218326.main := by
  constructor
  · intro k n m s t hk hkn hs ht hsm
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hkm : k ≤ m := by
      have h1 : Real.sqrt k < Real.sqrt m := by linarith
      have h2 : (k : ℝ) < (m : ℝ) := (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg k)).mp h1
      exact Nat.le_of_lt (Nat.cast_lt.mp h2)
    have hchi : OMA.P_mo_218326.chiMean k + OMA.P_mo_218326.chiMean n ≤
        Real.sqrt k + Real.sqrt n :=
      add_le_add (OMA.P_mo_218326.chiMean_le_sqrt k) (OMA.P_mo_218326.chiMean_le_sqrt n)
    exact OMA.P_mo_218326.probGood_ge (by linarith) (Real.exp_nonneg _) (Real.exp_nonneg _)
      (OMA.P_mo_218326.tail_op hk hn hchi ht)
      (OMA.P_mo_218326.tail_min hk hkm (OMA.P_mo_218326.chiMean_diff hk hkm) hs)
  · intro k n m s t hk hkn hkm hs ht
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hchi : OMA.P_mo_218326.chiMean k + OMA.P_mo_218326.chiMean n ≤
        Real.sqrt k + Real.sqrt n :=
      add_le_add (OMA.P_mo_218326.chiMean_le_sqrt k) (OMA.P_mo_218326.chiMean_le_sqrt n)
    exact OMA.P_mo_218326.probGood_ge hs (Real.exp_nonneg _) (by positivity)
      (OMA.P_mo_218326.tail_op hk hn hchi ht)
      (OMA.P_mo_218326.tail_square hk hkm hs)

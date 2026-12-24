import OMAStatements.S_mo_487762

-- Problem: mo-487762 (statement written in this run, statements/mo-487762.lean)
-- Credit: @julianibarz

open MeasureTheory Filter Function Set LineDeriv
open scoped LineDeriv SchwartzMap FourierTransform ENNReal Laplacian
namespace Mo487762
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := 𝓢(E, ℂ)
abbrev R := 𝓢(E, ℝ)
abbrev T := 𝓢'(E, ℂ)
noncomputable abbrev e (i : Fin 3) : E := EuclideanSpace.single i 1
noncomputable def d (i : Fin 3) (u : T) : T := ∂_{e i} u

noncomputable def tr {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ}
    (hf : MemLp f p volume) : T :=
  Lp.toTemperedDistribution hf.ofReal.toLp

lemma tr_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ}
    (hf : MemLp f p volume) (φ : S) :
    tr hf φ = ∫ x, φ x * (f x : ℂ) := by
  simp only [tr, Lp.toTemperedDistribution_apply, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [hf.ofReal (K := ℂ) |>.coeFn_toLp] with x hx
  rw [hx]
  rfl

lemma post_d {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    (φ : 𝓢(E, F)) (m : E) :
    ∂_{m} (SchwartzMap.postcompCLM L φ) = SchwartzMap.postcompCLM L (∂_{m} φ) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
  change fderiv ℝ (L ∘ φ) x m = _
  rw [(L.hasFDerivAt.comp x (φ.differentiable x).hasFDerivAt).fderiv]
  rfl

lemma integral_parts {p q : ℝ≥0∞} [ENNReal.HolderTriple q p 1] {f : E → ℝ}
    (hf : MemLp f p volume) (φ : S) :
    (∫ x, φ x * (f x : ℂ)).re =
      ∫ x, f x * (SchwartzMap.postcompCLM Complex.reCLM φ) x := by
  have h := (φ.memLp q volume).integrable_mul (hf.ofReal (K := ℂ))
  calc
    _ = ∫ x, Complex.reCLM (φ x * (f x : ℂ)) :=
      (Complex.reCLM.integral_comp_comm h).symm
    _ = _ := by
      congr 1
      funext x
      simp [Complex.mul_re, mul_comm, SchwartzMap.postcompCLM_apply]

lemma integral_parts_im {p q : ℝ≥0∞} [ENNReal.HolderTriple q p 1] {f : E → ℝ}
    (hf : MemLp f p volume) (φ : S) :
    (∫ x, φ x * (f x : ℂ)).im =
      ∫ x, f x * (SchwartzMap.postcompCLM Complex.imCLM φ) x := by
  have h := (φ.memLp q volume).integrable_mul (hf.ofReal (K := ℂ))
  calc
    _ = ∫ x, Complex.imCLM (φ x * (f x : ℂ)) :=
      (Complex.imCLM.integral_comp_comm h).symm
    _ = _ := by
      congr 1
      funext x
      simp [Complex.mul_im, mul_comm, SchwartzMap.postcompCLM_apply]

lemma d_apply (i : Fin 3) (u : T) (φ : S) : d i u φ = -u (∂_{e i} φ) := by
  simp [d]

lemma d_comm (i j : Fin 3) (u : T) : d i (d j u) = d j (d i u) := by
  apply DFunLike.ext
  intro φ
  simp only [d_apply, neg_neg]
  congr 1
  apply (FourierTransform.fourierCLE ℂ S).injective
  ext x
  simp only [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_inner_left _), smul_eq_mul, Complex.real_smul]
  ring

lemma d_sum (i : Fin 3) (u : Fin 3 → T) : d i (∑ j, u j) = ∑ j, d i (u j) := by
  exact map_sum (lineDerivOpCLM ℂ T (e i)) u Finset.univ

lemma lap_eq (u : T) : Δ u = ∑ i, d i (d i u) := by
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [d, EuclideanSpace.basisFun_apply]

lemma lap_relation (u : Fin 3 → T) (z : Fin 3 → Fin 3 → T)
    (hdiv : ∑ i, d i (u i) = 0)
    (hz : ∀ i k, z i k = d i (u k) - d k (u i)) (k : Fin 3) :
    Δ (u k) = ∑ i, d i (z i k) := by
  rw [lap_eq]
  have hsub (i : Fin 3) (a b : T) : d i (a - b) = d i a - d i b :=
    map_sub (lineDerivOpCLM ℂ T (e i)) a b
  simp only [hz, hsub, Finset.sum_sub_distrib]
  rw [show (∑ i, d i (d k (u i))) = ∑ i, d k (d i (u i)) from
    Finset.sum_congr rfl fun i _ ↦ d_comm i k (u i)]
  rw [← d_sum, hdiv, show d k 0 = 0 from (lineDerivOpCLM ℂ T (e k)).map_zero, sub_zero]
-- A positive denominator bounded away from zero gives a temperate reciprocal.
lemma temperate_inv {f : E → ℝ} (hf : f.HasTemperateGrowth) (hb : ∀ x, 1 ≤ f x) :
    (fun x ↦ (f x)⁻¹).HasTemperateGrowth := by
  let U := Set.Ioi (1 / 2 : ℝ)
  have ho : IsOpen U := isOpen_Ioi
  have hs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (Inv.inv : ℝ → ℝ) U :=
    contDiffOn_id.inv fun x hx ↦ (show 0 < x from lt_trans (by norm_num) hx).ne'
  refine HasTemperateGrowth.comp' (t := U) ?_ ho.uniqueDiffOn hs ?_ hf
  · rintro x ⟨y, rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hb y)
  · intro N
    refine ⟨0, ∑ i ∈ Finset.range (N+1), (i.factorial : ℝ) * 2 ^ (i+1),
      by positivity, ?_⟩
    intro n hn x hx
    have hx' : 1 / 2 < x := hx
    have hp : 0 < x := lt_trans (by norm_num) hx'
    have hc : ContDiffAt ℝ n (Inv.inv : ℝ → ℝ) x := contDiffAt_id.inv hp.ne'
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_eq_iteratedDeriv ho.uniqueDiffOn hc hx, iteratedDeriv_eq_iterate,
      iter_deriv_inv, pow_zero, mul_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
    have he : (-1 - (n : ℤ)) = -((n+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_neg, zpow_natCast, ← inv_pow, norm_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    have hi : x⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ hp).2
      linarith
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi _) (by positivity)).trans
        (Finset.single_le_sum (f := fun i : ℕ ↦ (i.factorial : ℝ) * 2 ^ (i+1))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega)))

lemma bump_exists : ∃ (b : E → ℝ), HasCompactSupport b ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) b ∧
    (∀ x, 0 ≤ b x) ∧ (∀ x, ‖x‖ ≤ 1 → b x = 1) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨b, b.hasCompactSupport, b.contDiff, fun x ↦ b.nonneg, fun x hx ↦
    b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, dist_zero_right] using hx)⟩

lemma symbol_exists : ∃ (q : E → ℝ) (b : S),
    q.HasTemperateGrowth ∧ ∀ x, 0 ≤ q x ∧ ‖x‖ ^ 2 * q x ≤ 1 ∧
      (↑(‖x‖ ^ 2 * q x) : ℂ) + b x = 1 := by
  obtain ⟨a, ha, hs, hn, h1⟩ := bump_exists
  let d := fun x : E ↦ ‖x‖ ^ 2 + a x
  have hd : d.HasTemperateGrowth := (Function.hasTemperateGrowth_norm_sq E).add
    (ha.hasTemperateGrowth hs)
  have hd1 (x : E) : 1 ≤ d x := by
    by_cases hx : ‖x‖ ≤ 1
    · dsimp [d]
      rw [h1 x hx]
      linarith [sq_nonneg ‖x‖]
    · dsimp [d]
      have := hn x
      nlinarith [norm_nonneg x]
  let q := fun x ↦ (d x)⁻¹
  have hq : q.HasTemperateGrowth := temperate_inv hd hd1
  have hc : HasCompactSupport (fun x ↦ ((a x * q x : ℝ) : ℂ)) := by
    apply ha.mono
    intro x
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
    exact fun h hz ↦ h (by rw [hz, zero_mul])
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ ((a x * q x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hs.mul hq.1)
  refine ⟨q, hc.toSchwartzMap hcd, hq, fun x ↦ ?_⟩
  have hp : 0 < d x := lt_of_lt_of_le zero_lt_one (hd1 x)
  have hz : d x * q x = 1 := mul_inv_cancel₀ hp.ne'
  have hq0 : 0 ≤ q x := inv_nonneg.mpr hp.le
  refine ⟨hq0, ?_, ?_⟩
  · have hprod := mul_nonneg (hn x) hq0
    dsimp [d] at hz
    linarith only [hprod, hz, add_mul (‖x‖ ^ 2) (a x) (q x)]
  · change (↑(‖x‖ ^ 2 * q x) : ℂ) + (↑(a x * q x) : ℂ) = 1
    rw [← Complex.ofReal_add, ← add_mul]
    exact_mod_cast hz

open scoped RealInnerProductSpace Convolution

noncomputable def dilation (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (isUnit_iff_ne_zero.mpr hr).unit

lemma dilation_apply (r : ℝ) (hr : r ≠ 0) (x : E) :
    dilation r hr x = r • x := by
  simp [dilation, ContinuousLinearEquiv.smulLeft]

noncomputable def scale (r : ℝ) (hr : r ≠ 0) (f : S) : S :=
  (r ^ Module.finrank ℝ E) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilation r hr) f

lemma scale_apply (r : ℝ) (hr : r ≠ 0) (f : S) (x : E) :
    scale r hr f x = (r ^ Module.finrank ℝ E) • f (r • x) := by
  simp [scale, dilation_apply]

lemma fourier_scale {r : ℝ} (hr : 0 < r) (f : S) (x : E) :
    𝓕 (scale r hr.ne' f) x = 𝓕 f (r⁻¹ • x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  let g : E → ℂ := fun y ↦ 𝐞 (-⟪y, r⁻¹ • x⟫) • f y
  calc
    (∫ v, 𝐞 (-⟪v, x⟫) • scale r hr.ne' f v) =
      (r ^ Module.finrank ℝ E) • ∫ v, g (r • v) := by
      rw [← integral_smul]
      congr 1
      funext v
      rw [scale_apply, smul_comm]
      simp [g, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne']
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume _ r (hR := hr.le), smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
 
lemma scale_deriv {r : ℝ} (hr : 0 < r) (m : E) (f : S) :
    ∂_{m} (scale r hr.ne' f) = r • scale r hr.ne' (∂_{m} f) := by
  simp only [scale, lineDerivOp_smul, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
    dilation_apply, lineDerivOp_left_smul, map_smul]
  rw [smul_comm]

lemma integral_norm_scale {r : ℝ} (hr : 0 < r) (f : S) :
    (∫ x, ‖scale r hr.ne' f x‖) = ∫ x, ‖f x‖ := by
  simp_rw [scale_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x ↦ ‖f x‖) r
    (hR := hr.le)]
  change _ * (_ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

noncomputable def conv (f g : S) : S :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g

lemma fourier_conv (f g : S) (x : E) : 𝓕 (conv f g) x = 𝓕 f x * 𝓕 g x := by
  simp [conv, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]

lemma d_conv (f g : S) (m : E) : ∂_{m} (conv f g) = conv (∂_{m} f) g := by
  apply (FourierTransform.fourierCLE ℂ S).injective
  ext x
  simp only [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_inner_left m), fourier_conv, smul_eq_mul,
    Complex.real_smul]
  ring

lemma integral_norm_conv (f g : S) :
    (∫ x, ‖conv f g x‖) ≤ (∫ x, ‖f x‖) * (∫ x, ‖g x‖) := by
  have hi := (f.integrable (μ := volume)).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (g.integrable (μ := volume)).norm
  calc
    _ ≤ ∫ x, ∫ y, ‖f y‖ * ‖g (x - y)‖ := by
      apply integral_mono (conv f g).integrable.norm (hi.integral_prod_left)
      intro x
      change ‖conv f g x‖ ≤ ∫ y, ‖f y‖ * ‖g (x-y)‖
      rw [conv, SchwartzMap.convolution_apply]
      simpa [MeasureTheory.convolution, norm_mul] using
        (norm_integral_le_integral_norm (fun y ↦ f y * g (x - y)))
    _ = _ := by
      have hswap : (∫ x, ∫ y, ‖f y‖ * ‖g (x - y)‖) =
          ∫ y, ∫ x, ‖f y‖ * ‖g (x - y)‖ := integral_integral_swap hi
      rw [hswap]
      simp_rw [integral_const_mul]
      have hshift (y : E) : (∫ x, ‖g (x - y)‖) = ∫ x, ‖g x‖ :=
        integral_sub_right_eq_self (fun x ↦ ‖g x‖) y
      simp_rw [hshift]
      exact integral_mul_const _ _

noncomputable def c : ℂ := 2 * (Real.pi : ℂ) * Complex.I

lemma c_ne : c ≠ 0 := by
  unfold c
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

lemma fD (i : Fin 3) (f : S) (x : E) :
    𝓕 (∂_{e i} f) x = c * (x i : ℂ) * 𝓕 f x := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_inner_left (e i))]
  simp [e, EuclideanSpace.inner_single_right, Complex.real_smul, c, mul_assoc]

lemma fLap (f : S) (x : E) : 𝓕 (Δ f) x = (c * c) * (↑(‖x‖ ^ 2) : ℂ) * 𝓕 f x := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left x
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] at h
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  change (FourierTransform.fourierCLM ℂ S (∑ i, ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i}
    (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} f))) x = _
  rw [map_sum]
  simp only [sum_apply, EuclideanSpace.basisFun_apply,
    FourierTransform.fourierCLM_apply, fD]
  rw [← h, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

-- Invert the Laplacian off the low-frequency cutoff and bound the resulting derivatives.
lemma high_tests (q : E → ℝ) (b : S) (hq : q.HasTemperateGrowth)
    (hb : ∀ x, 0 ≤ q x ∧ ‖x‖ ^ 2 * q x ≤ 1 ∧ (↑(‖x‖ ^ 2 * q x) : ℂ) + b x = 1)
    (φ : S) (j : Fin 3) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : S,
      ∂_{e j} φ = Δ ψ + ∂_{e j} (conv (scale r hr.ne' (𝓕⁻ b)) φ) ∧
      ∀ i : Fin 3, ‖(∂_{e i} ψ).toLp 2 volume‖ ≤ ‖φ.toLp 2 volume‖ := by
  let w : E → ℝ := fun x ↦ (r ^ 2)⁻¹ * q (r⁻¹ • x)
  have hw : w.HasTemperateGrowth := by dsimp [w]; fun_prop (disch := assumption)
  have hscale (x : E) : ‖x‖ ^ 2 * w x = ‖r⁻¹ • x‖ ^ 2 * q (r⁻¹ • x) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow]
    unfold w
    ring
  have hw0 (x : E) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (hb _).1
  let H : S := (c * c)⁻¹ • 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ w (𝓕 φ))
  have hH (x : E) : 𝓕 H x = (c * c)⁻¹ * (w x : ℂ) * 𝓕 φ x := by
    simp [H, FourierTransform.fourier_smul, SchwartzMap.smulLeftCLM_apply_apply hw,
      Complex.real_smul, mul_assoc]
  have hc : c * c ≠ 0 := mul_ne_zero c_ne c_ne
  refine ⟨∂_{e j} H, ?_, ?_⟩
  · apply (FourierTransform.fourierCLE ℂ S).injective
    ext x
    simp only [FourierTransform.fourierCLE_apply, FourierTransform.fourier_add, add_apply,
      fLap, fD, hH, fourier_conv, fourier_scale hr, FourierTransform.fourier_fourierInv_eq]
    have h := (hb (r⁻¹ • x)).2.2
    rw [← hscale] at h
    push_cast at h ⊢
    linear_combination (norm := (field_simp [hc, c_ne]; ring)) (c * (x j : ℂ) * 𝓕 φ x) * (-h)
  · intro i
    have hN (f : S) : ‖f.toLp 2 volume‖ = ‖(𝓕 f).toLp 2 volume‖ := by
      rw [← SchwartzMap.toLp_fourier_eq]
      exact (Lp.norm_fourier_eq (f.toLp 2 volume)).symm
    rw [hN (∂_{e i} (∂_{e j} H)), hN φ]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(𝓕 (∂_{e i} (∂_{e j} H))).coeFn_toLp 2 volume,
      (𝓕 φ).coeFn_toLp 2 volume] with x hx hy
    rw [hx, hy, fD, fD, hH]
    have hcancel : c * (x i : ℂ) * (c * (x j : ℂ) * ((c*c)⁻¹ * (w x : ℂ) * 𝓕 φ x)) =
        (x i : ℂ) * (x j : ℂ) * (w x : ℂ) * 𝓕 φ x := by
      field_simp [hc, c_ne]
    simp only [hcancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    calc
      _ ≤ ‖x‖ ^ 2 * w x := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (PiLp.norm_apply_le x i)
            (PiLp.norm_apply_le x j) (norm_nonneg _) (norm_nonneg _)) (hw0 x)
      _ ≤ 1 := by rw [hscale]; exact (hb _).2.1

noncomputable abbrev L (p : ℝ≥0∞) := Lp ℂ p (volume : Measure E)

noncomputable def pair (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1] :
    L p →L[ℂ] L q →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p q

lemma pairing_bound {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 1] (u : L p) (φ : S) :
    ‖Lp.toTemperedDistribution u φ‖ ≤ ‖pair p q u‖ * ‖φ.toLp q volume‖ := by
  have h : Lp.toTemperedDistribution u φ = pair p q u (φ.toLp q volume) := by
    rw [Lp.toTemperedDistribution_apply, pair, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [φ.coeFn_toLp q volume] with x hx
    simp [hx, mul_comm, smul_eq_mul]
  rw [h]
  exact (pair p q u).le_opNorm _

-- The low-frequency pairing tends to zero by the L¹ estimate for the dilated kernel.
lemma weak_bound (u : L ⊤) (z : Fin 3 → L 2)
    (hz : Δ (Lp.toTemperedDistribution u) = ∑ i, d i (Lp.toTemperedDistribution (z i)))
    (j : Fin 3) :
    ∃ C : ℝ, ∀ φ : S, ‖d j (Lp.toTemperedDistribution u) φ‖ ≤ C * ‖φ.toLp 2 volume‖ := by
  obtain ⟨q, b, hq, hb⟩ := symbol_exists
  let C : ℝ := ∑ i : Fin 3, ‖pair 2 2 (z i)‖
  refine ⟨C, fun φ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let B : ℝ := ‖pair ⊤ 1 u‖ *
    ((∫ x, ‖(∂_{e j} (𝓕⁻ b : S)) x‖) * ∫ x, ‖φ x‖)
  have hB : 0 ≤ B := by unfold B; positivity
  let r := ε / (B + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrB : r * B ≤ ε := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < B + 1)]
    nlinarith
  obtain ⟨ψ, hψ, hψn⟩ := high_tests q b hq hb φ j hr
  let v : T := Lp.toTemperedDistribution u
  let χ : S := ∂_{e j} (conv (scale r hr.ne' (𝓕⁻ b)) φ)
  have hh : v (Δ ψ) = ∑ i : Fin 3, -(Lp.toTemperedDistribution (z i)) (∂_{e i} ψ) := by
    have hz' := congrArg (fun (F : T) ↦ F ψ) hz
    simpa only [v, Fin.sum_univ_three, TemperedDistribution.laplacian_apply_apply,
      add_apply, d_apply] using hz'
  have hlow : ‖v χ‖ ≤ r * B := calc
    _ ≤ ‖pair ⊤ 1 u‖ * ‖χ.toLp 1 volume‖ := pairing_bound (q := 1) u χ
    _ ≤ r * B := by
      rw [SchwartzMap.norm_toLp_one]
      dsimp [χ, B]
      rw [d_conv, scale_deriv hr]
      have hsm (f g : S) : conv (r • f) g = r • conv f g := by
        have hs (h : S) : r • h = (r : ℂ) • h :=
          RCLike.real_smul_eq_coe_smul (K := ℂ) r h
        rw [hs f, hs (conv f g)]
        simp only [conv, map_smul, smul_apply]
      rw [hsm]
      simp_rw [smul_apply, norm_smul, Real.norm_of_nonneg hr.le, integral_const_mul]
      rw [← mul_assoc, mul_comm ‖pair ⊤ 1 u‖ r, mul_assoc]
      gcongr
      exact (integral_norm_conv _ _).trans_eq (by rw [integral_norm_scale hr])
  rw [d_apply, hψ, map_add, norm_neg, hh]
  refine (norm_add_le _ _).trans ?_
  apply add_le_add _ (hlow.trans hrB)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_neg]
  exact (pairing_bound (q := 2) (z i) (∂_{e i} ψ)).trans
    (mul_le_mul_of_nonneg_left (hψn i) (norm_nonneg _))

lemma weak_repr (u : L ⊤) (z : Fin 3 → L 2)
    (hz : Δ (Lp.toTemperedDistribution u) = ∑ i, d i (Lp.toTemperedDistribution (z i)))
    (j : Fin 3) :
    ∃ g : L 2, ∀ φ : S, d j (Lp.toTemperedDistribution u) φ =
      @inner ℂ (L 2) _ g (φ.toLp 2 volume) := by
  let f : S →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ d j (Lp.toTemperedDistribution u) φ
      map_add' := by simp
      map_smul' := by simp }
  let eL := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).toLinearMap
  have hd : DenseRange eL := SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume) (by norm_num)
  let F := f.extendOfNorm eL
  let g := (InnerProductSpace.toDual ℂ (L 2)).symm F
  refine ⟨g, fun φ ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (LinearMap.extendOfNorm_eq hd (weak_bound u z hz j) φ).symm

lemma div_lift (v : E → E) (hv : ∀ i : Fin 3, MemLp (fun x ↦ v x i) ⊤ volume)
    (h : ∀ φ : R, ∫ x, ∑ i : Fin 3, v x i * ∂_{e i} φ x = 0) :
    ∑ i : Fin 3, d i (tr (hv i)) = 0 := by
  have h' (φ : R) : ∑ i : Fin 3, (∫ x, v x i * ∂_{e i} φ x) = 0 := by
    rw [← integral_finsetSum]
    · exact h φ
    · intro i _
      exact (hv i).integrable_mul ((∂_{e i} φ : R).memLp 1 volume)
  apply DFunLike.ext
  intro φ
  apply Complex.ext <;>
    simp only [Fin.sum_univ_three, add_apply, zero_apply, d_apply, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
      tr_apply, integral_parts (q := 1) (hv _), integral_parts_im (q := 1) (hv _),
      ← post_d] <;>
    have hh := h' (SchwartzMap.postcompCLM Complex.reCLM φ) <;>
    have hi := h' (SchwartzMap.postcompCLM Complex.imCLM φ) <;>
    simp only [Fin.sum_univ_three] at hh hi <;> linarith

lemma curl_lift {f g w : E → ℝ} (hf : MemLp f ⊤ volume) (hg : MemLp g ⊤ volume)
    (hw : MemLp w 2 volume) (i j : Fin 3)
    (h : ∀ φ : R, ∫ x, f x * ∂_{e j} φ x - g x * ∂_{e i} φ x = ∫ x, w x * φ x) :
    tr hw = d i (tr hg) - d j (tr hf) := by
  have h' (φ : R) : (∫ x, f x * ∂_{e j} φ x) - (∫ x, g x * ∂_{e i} φ x) =
      ∫ x, w x * φ x := by
    have hfi : Integrable (fun x ↦ f x * ∂_{e j} φ x) volume :=
      hf.integrable_mul ((∂_{e j} φ : R).memLp 1 volume)
    have hgi : Integrable (fun x ↦ g x * ∂_{e i} φ x) volume :=
      hg.integrable_mul ((∂_{e i} φ : R).memLp 1 volume)
    rw [← integral_sub hfi hgi]
    exact h φ
  apply DFunLike.ext
  intro φ
  apply Complex.ext <;>
    simp only [sub_apply, d_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, tr_apply, integral_parts (q := 1) hf, integral_parts (q := 1) hg,
      integral_parts (q := 2) hw, integral_parts_im (q := 1) hf, integral_parts_im (q := 1) hg,
      integral_parts_im (q := 2) hw, ← post_d] <;>
    have hh := h' (SchwartzMap.postcompCLM Complex.reCLM φ) <;>
    have hi := h' (SchwartzMap.postcompCLM Complex.imCLM φ) <;> linarith

-- Restrict the complex Riesz representative to real tests.
lemma repr_real (u : E → ℝ) (hu : MemLp u ⊤ volume) (g : L 2) (j : Fin 3)
    (h : ∀ φ : S, d j (tr hu) φ = @inner ℂ (L 2) _ g (φ.toLp 2 volume)) :
    ∃ f : E → ℝ, MemLp f 2 volume ∧
      ∀ φ : R, ∫ x, f x * φ x = - ∫ x, u x * ∂_{e j} φ x := by
  have hg : MemLp (fun x : E ↦ (g x).re) 2 volume := by
    change MemLp (Complex.reCLM ∘ (g : E → ℂ)) 2 volume
    exact Complex.reCLM.comp_memLp g
  refine ⟨_, hg, fun φ ↦ ?_⟩
  let φC := SchwartzMap.postcompCLM Complex.ofRealCLM φ
  have hφ (x : E) : φC x = (φ x : ℂ) := rfl
  have hrr : SchwartzMap.postcompCLM Complex.reCLM φC = φ := by ext x; simp [hφ]
  have hleft : (d j (tr hu) φC).re = -(∫ x, u x * ∂_{e j} φ x) := by
    rw [d_apply, Complex.neg_re, tr_apply, integral_parts (q := 1) hu, ← post_d, hrr]
  rw [← hleft, h, MeasureTheory.L2.inner_def]
  have hi : (∫ x, @inner ℂ ℂ _ (g x) ((φC.toLp 2 volume) x)) =
      ∫ x, (starRingEnd ℂ) (g x) * φC x := by
    apply integral_congr_ae
    filter_upwards [φC.coeFn_toLp 2 volume] with x hx
    simp [hx, RCLike.inner_apply, mul_comm]
  rw [hi]
  have hconj : MemLp (fun x ↦ (starRingEnd ℂ) (g x)) 2 volume := by
    change MemLp (Complex.conjCLE.toContinuousLinearMap ∘ (g : E → ℂ)) 2 volume
    exact Complex.conjCLE.toContinuousLinearMap.comp_memLp g
  have hi := hconj.integrable_mul (φC.memLp 2 volume)
  symm
  calc
    _ = ∫ x, Complex.reCLM ((starRingEnd ℂ) (g x) * φC x) :=
      (Complex.reCLM.integral_comp_comm hi).symm
    _ = _ := by congr 1; funext x; simp [hφ, Complex.mul_re]

end Mo487762

open Mo487762

theorem OMA.solution : type_of% @OMA.S_mo_487762.main := by
  intro v hv _ hdiv hcurl j k
  obtain ⟨ω, hω, hc⟩ := hcurl
  have hv' (i : Fin 3) : MemLp (fun x ↦ v x i) ⊤ volume :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp_memLp' hv
  have hw' (i : Fin 3) : MemLp (fun x ↦ ω x i) 2 volume :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp_memLp' hω
  let V (i : Fin 3) : L ⊤ := (hv' i).ofReal.toLp
  let W (i : Fin 3) : L 2 := (hw' i).ofReal.toLp
  let Z : Fin 3 → Fin 3 → L 2 := ![![0, W 2, - W 1], ![- W 2, 0, W 0], ![W 1, - W 0, 0]]
  have hc0 (φ : R) : (∫ x, v x 1 * ∂_{e 2} φ x - v x 2 * ∂_{e 1} φ x) =
      ∫ x, ω x 0 * φ x := by
    simpa [Fin.sum_univ_three, sub_eq_add_neg, mul_neg] using hc ![φ, 0, 0]
  have hc1 (φ : R) : (∫ x, v x 2 * ∂_{e 0} φ x - v x 0 * ∂_{e 2} φ x) =
      ∫ x, ω x 1 * φ x := by
    simpa [Fin.sum_univ_three, sub_eq_add_neg, mul_neg, add_comm] using hc ![0, φ, 0]
  have hc2 (φ : R) : (∫ x, v x 0 * ∂_{e 1} φ x - v x 1 * ∂_{e 0} φ x) =
      ∫ x, ω x 2 * φ x := by
    simpa [Fin.sum_univ_three, sub_eq_add_neg, mul_neg] using hc ![0, 0, φ]
  have h0 := curl_lift (hv' 1) (hv' 2) (hw' 0) 1 2 hc0
  have h1 := curl_lift (hv' 2) (hv' 0) (hw' 1) 2 0 hc1
  have h2 := curl_lift (hv' 0) (hv' 1) (hw' 2) 0 1 hc2
  let U (i : Fin 3) : T := tr (hv' i)
  have h0' : Lp.toTemperedDistribution (W 0) = d 1 (U 2) - d 2 (U 1) := h0
  have h1' : Lp.toTemperedDistribution (W 1) = d 2 (U 0) - d 0 (U 2) := h1
  have h2' : Lp.toTemperedDistribution (W 2) = d 0 (U 1) - d 1 (U 0) := h2
  have hdist (i k : Fin 3) : Lp.toTemperedDistribution (Z i k) = d i (U k) - d k (U i) := by
    have hneg (f : L 2) : Lp.toTemperedDistribution (-f) = -Lp.toTemperedDistribution f := by
      simpa only [Lp.toTemperedDistributionCLM_apply] using
        map_neg (Lp.toTemperedDistributionCLM ℂ volume 2) f
    have hz : Lp.toTemperedDistribution (0 : L 2) = 0 :=
      map_zero (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)
    fin_cases i <;> fin_cases k <;> simp [Z, hneg, hz, h0', h1', h2']
  have hLap : Δ (Lp.toTemperedDistribution (V k)) =
      ∑ i, d i (Lp.toTemperedDistribution (Z i k)) :=
    lap_relation U (fun i l ↦ Lp.toTemperedDistribution (Z i l)) (div_lift v hv' hdiv) hdist k
  obtain ⟨g, hg⟩ := weak_repr (V k) (fun i ↦ Z i k) hLap j
  exact repr_real (fun x ↦ v x k) (hv' k) g j hg

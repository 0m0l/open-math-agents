import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1

-- Curvature and singular metric construction adapted from the earlier Antigravity curve formalization.
-- The weighted maximum principle and the componentwise pole-order bound complete the argument.


namespace FujitaR2H1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff Topology ComplexConjugate
open MeasureTheory Metric Set Filter Complex Laplacian InnerProductSpace

noncomputable section

/-! ### Part 0A: Real and Complex Partial Derivatives on `ℂ` -/

def px {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z 1

def py {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (z : ℂ) : E :=
  fderiv ℝ f z Complex.I

def dzC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (px f z - Complex.I * py f z)

def dbarC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (px f z + Complex.I * py f z)

def dzR (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (Complex.ofReal (px f z) - Complex.I * Complex.ofReal (py f z))

def dbarR (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (Complex.ofReal (px f z) + Complex.I * Complex.ofReal (py f z))

lemma px_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : px f z = px g z := by
  simp only [px, h.fderiv_eq]

lemma py_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : py f z = py g z := by
  simp only [py, h.fderiv_eq]

lemma px_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    px (fun w => f w + g w) z = px f z + px g z := by
  change fderiv ℝ (f + g) z 1 = _
  rw [fderiv_add hf hg]; rfl

lemma py_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    py (fun w => f w + g w) z = py f z + py g z := by
  change fderiv ℝ (f + g) z Complex.I = _
  rw [fderiv_add hf hg]; rfl

lemma px_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    px (fun w => f w - g w) z = px f z - px g z := by
  change fderiv ℝ (f - g) z 1 = _
  rw [fderiv_sub hf hg]; rfl

lemma py_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    py (fun w => f w - g w) z = py f z - py g z := by
  change fderiv ℝ (f - g) z Complex.I = _
  rw [fderiv_sub hf hg]; rfl

lemma px_const_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (c : 𝕜) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    px (fun w => c • f w) z = c • px f z := by
  change fderiv ℝ (c • f) z 1 = _
  rw [fderiv_const_smul hf c]; rfl

lemma py_const_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (c : 𝕜) {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    py (fun w => c • f w) z = c • py f z := by
  change fderiv ℝ (c • f) z Complex.I = _
  rw [fderiv_const_smul hf c]; rfl

lemma px_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    px (fun w => f w * g w) z = px f z * g z + f z * px g z := by
  change fderiv ℝ (f * g) z 1 = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, px]
  ring

lemma py_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    py (fun w => f w * g w) z = py f z * g z + f z * py g z := by
  change fderiv ℝ (f * g) z Complex.I = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, py]
  ring

lemma mk_eq_add_mul_I (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)

lemma hasDerivAt_mk_left (x y : ℝ) : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
  simp_rw [mk_eq_add_mul_I]
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)

lemma hasDerivAt_mk_right (x y : ℝ) : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
  simp_rw [mk_eq_add_mul_I]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) y :=
    (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
  simpa using h1.const_add (x : ℂ)

lemma hasDerivAt_px {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {x y : ℝ} (hf : DifferentiableAt ℝ f ⟨x, y⟩) :
    HasDerivAt (fun t : ℝ => f ⟨t, y⟩) (px f ⟨x, y⟩) x :=
  hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mk_left x y)

lemma hasDerivAt_py {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {x y : ℝ} (hf : DifferentiableAt ℝ f ⟨x, y⟩) :
    HasDerivAt (fun t : ℝ => f ⟨x, t⟩) (py f ⟨x, y⟩) y :=
  hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mk_right x y)

lemma hasDerivAt_line_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f (z + t)) :
    HasDerivAt (fun s : ℝ => f (z + s)) (px f (z + t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

lemma hasDerivAt_line_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f (z + t * Complex.I)) :
    HasDerivAt (fun s : ℝ => f (z + s * Complex.I)) (py f (z + t * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

lemma differentiableAt_fderiv_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

lemma px_px_add_py_py_eq_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    px (px f) z + py (py f) z = (Δ f) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  unfold px py
  rw [fderiv_clm_apply hf (differentiableAt_const _),
    fderiv_clm_apply hf (differentiableAt_const _)]
  simp

lemma py_px_eq_px_py {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    py (px f) z = px (py f) z := by
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  unfold px py
  rw [fderiv_clm_apply hdf (differentiableAt_const _),
    fderiv_clm_apply hdf (differentiableAt_const _)]
  have hsym := (hf.isSymmSndFDerivAt (by simp)).eq Complex.I 1
  simpa using hsym

lemma iteratedDeriv_two_line_one {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    iteratedDeriv 2 (fun t : ℝ => f (z + t)) 0 = px (px f) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
  have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := by fun_prop
  have hev : (fun t : ℝ => deriv (fun s : ℝ => f (z + s)) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => px f (z + t)) := by
    filter_upwards [hcont.eventually (by simpa using hdiff)] with t ht
    exact (hasDerivAt_line_one ht).deriv
  rw [hev.deriv_eq]
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  have hpx : DifferentiableAt ℝ (px f) z := hdf.clm_apply (differentiableAt_const _)
  simpa using (hasDerivAt_line_one (z := z) (t := 0) (by simpa using hpx)).deriv

lemma iteratedDeriv_two_line_I {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    iteratedDeriv 2 (fun t : ℝ => f (z + t * Complex.I)) 0 = py (py f) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp)).mono fun w hw => hw.differentiableAt two_ne_zero
  have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ) * Complex.I) 0 := by fun_prop
  have hev : (fun t : ℝ => deriv (fun s : ℝ => f (z + s * Complex.I)) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => py f (z + t * Complex.I)) := by
    filter_upwards [hcont.eventually (by simpa using hdiff)] with t ht
    exact (hasDerivAt_line_I ht).deriv
  rw [hev.deriv_eq]
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  have hpy : DifferentiableAt ℝ (py f) z := hdf.clm_apply (differentiableAt_const _)
  simpa using (hasDerivAt_line_I (z := z) (t := 0) (by simpa using hpy)).deriv

lemma differentiableAt_complex_iff_dbarC_eq_zero {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbarC f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine and_congr_right fun _ => ?_
  unfold dbarC px py
  simp only [smul_eq_mul, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · intro h
    rw [h, ← mul_assoc, Complex.I_mul_I]
    ring
  · intro h
    have h2 := congrArg (Complex.I * ·) h
    rw [mul_add, ← mul_assoc, Complex.I_mul_I] at h2
    linear_combination -h2

lemma dbarC_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbarC f z = 0 :=
  (differentiableAt_complex_iff_dbarC_eq_zero.mp hf).2

lemma dzC_eq_deriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dzC f z = deriv f z := by
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  have hd : deriv f z = fderiv ℝ f z 1 :=
    complexOfReal_deriv hf.real_of_complex hcr
  unfold dzC px py
  rw [hcr, hd, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

lemma px_eq_deriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    px f z = deriv f z :=
  (complexOfReal_deriv hf.real_of_complex
    (differentiableAt_complex_iff_differentiableAt_real.mp hf).2).symm

lemma py_eq_I_mul_deriv_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    py f z = Complex.I * deriv f z := by
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  rw [py, hcr, smul_eq_mul, ← px, px_eq_deriv_of_differentiableAt hf]

lemma det_mulLeft_complex (c : ℂ) :
    LinearMap.det ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap) = ‖c‖ ^ 2 := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b ((c • (1 : ℂ →L[ℝ] ℂ)).toLinearMap)
  rw [Matrix.det_fin_two]
  have hentry (i j : Fin 2) : M i j = b.repr (c * b j) i := by
    simp [M, LinearMap.toMatrix_apply]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp [b, Complex.sq_norm, Complex.normSq_apply]

lemma det_fderiv_real_of_differentiableAt {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℂ w z) :
    (fderiv ℝ w z).det = ‖deriv w z‖ ^ 2 := by
  rw [hw.hasDerivAt.complexToReal_fderiv.fderiv]
  exact det_mulLeft_complex (deriv w z)

lemma px_comp_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {w : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (w z)) (hw : DifferentiableAt ℂ w z) :
    px (f ∘ w) z = (deriv w z).re • px f (w z) + (deriv w z).im • py f (w z) := by
  unfold px py
  rw [fderiv_comp z hf hw.real_of_complex, ContinuousLinearMap.comp_apply,
    hw.hasDerivAt.complexToReal_fderiv.fderiv]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  conv_lhs => rw [← Complex.re_add_im (deriv w z)]
  have hlin : ((deriv w z).re : ℂ) + (deriv w z).im * Complex.I =
      (deriv w z).re • (1 : ℂ) + (deriv w z).im • Complex.I := by simp [Complex.real_smul]
  rw [hlin, map_add, map_smul, map_smul]

lemma py_comp_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {w : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (w z)) (hw : DifferentiableAt ℂ w z) :
    py (f ∘ w) z = -(deriv w z).im • px f (w z) + (deriv w z).re • py f (w z) := by
  unfold px py
  rw [fderiv_comp z hf hw.real_of_complex, ContinuousLinearMap.comp_apply,
    hw.hasDerivAt.complexToReal_fderiv.fderiv]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
  have hlin : deriv w z * Complex.I =
      (-(deriv w z).im) • (1 : ℂ) + (deriv w z).re • Complex.I := by
    apply Complex.ext <;> simp
  rw [hlin, map_add, map_smul, map_smul]

lemma dzC_comp_holomorphic {f w : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (w z)) (hw : DifferentiableAt ℂ w z) :
    dzC (f ∘ w) z = deriv w z * dzC f (w z) := by
  unfold dzC
  rw [px_comp_holomorphic hf hw, py_comp_holomorphic hf hw]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  conv_rhs => rw [← Complex.re_add_im (deriv w z)]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dbarC_comp_holomorphic {f w : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (w z)) (hw : DifferentiableAt ℂ w z) :
    dbarC (f ∘ w) z = conj (deriv w z) * dbarC f (w z) := by
  unfold dbarC
  rw [px_comp_holomorphic hf hw, py_comp_holomorphic hf hw]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  have hconj : conj (deriv w z) = ((deriv w z).re : ℂ) - (deriv w z).im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hconj]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dzC_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzC (fun w => f w * g w) z = dzC f z * g z + f z * dzC g z := by
  unfold dzC
  rw [px_mul hf hg, py_mul hf hg]
  ring

lemma dbarC_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarC (fun w => f w * g w) z = dbarC f z * g z + f z * dbarC g z := by
  unfold dbarC
  rw [px_mul hf hg, py_mul hf hg]
  ring

lemma dbarC_dzC_eq_quarter_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    4 * dbarC (dzC f) z = (Δ f) z := by
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  have hpx : DifferentiableAt ℝ (px f) z := hdf.clm_apply (differentiableAt_const _)
  have hpy : DifferentiableAt ℝ (py f) z := hdf.clm_apply (differentiableAt_const _)
  have hIpy : DifferentiableAt ℝ (fun w => Complex.I • py f w) z := hpy.const_smul Complex.I
  have hsub : DifferentiableAt ℝ (fun w => px f w - Complex.I • py f w) z := hpx.sub hIpy
  have hdz1 : px (dzC f) z = (2 : ℂ)⁻¹ * (px (px f) z - Complex.I * px (py f) z) := by
    unfold dzC
    rw [show (fun w => (2 : ℂ)⁻¹ * (px f w - Complex.I * py f w)) =
        fun w => (2 : ℂ)⁻¹ • (px f w - Complex.I • py f w) by ext; simp]
    rw [px_const_smul (2 : ℂ)⁻¹ hsub, px_sub hpx hIpy, px_const_smul Complex.I hpy]
    simp
  have hdz2 : py (dzC f) z = (2 : ℂ)⁻¹ * (py (px f) z - Complex.I * py (py f) z) := by
    unfold dzC
    rw [show (fun w => (2 : ℂ)⁻¹ * (px f w - Complex.I * py f w)) =
        fun w => (2 : ℂ)⁻¹ • (px f w - Complex.I • py f w) by ext; simp]
    rw [py_const_smul (2 : ℂ)⁻¹ hsub, py_sub hpx hIpy, py_const_smul Complex.I hpy]
    simp
  rw [dbarC, hdz1, hdz2, py_px_eq_px_py hf, ← px_px_add_py_py_eq_laplacian f z hdf]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma laplacian_comp_holomorphic {φ : ℂ → ℝ} {w : ℂ → ℂ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (w z)) (hw : AnalyticAt ℂ w z) :
    (Δ (φ ∘ w)) z = ‖deriv w z‖ ^ 2 * (Δ φ) (w z) := by
  let F : ℂ → ℂ := Complex.ofRealCLM ∘ φ
  have hF : ContDiffAt ℝ 2 F (w z) := Complex.ofRealCLM.contDiff.contDiffAt.comp (w z) hφ
  have hwR : ContDiffAt ℝ 2 w z := hw.contDiffAt.restrict_scalars ℝ
  have hFw : ContDiffAt ℝ 2 (F ∘ w) z := hF.comp z hwR
  have hφw : ContDiffAt ℝ 2 (φ ∘ w) z := hφ.comp z hwR
  have heq : dzC (F ∘ w) =ᶠ[𝓝 z] (fun ζ => deriv w ζ * dzC F (w ζ)) := by
    filter_upwards [hw.eventually_analyticAt,
      hw.continuousAt.eventually (hF.eventually (by simp))] with ζ hζ hFζ
    exact dzC_comp_holomorphic (hFζ.differentiableAt two_ne_zero) hζ.differentiableAt
  have hdbar_eq : dbarC (dzC (F ∘ w)) z = dbarC (fun ζ => deriv w ζ * dzC F (w ζ)) z := by
    unfold dbarC
    rw [px_congr_nhds heq, py_congr_nhds heq]
  have hderiv_holo : DifferentiableAt ℂ (deriv w) z := hw.deriv.differentiableAt
  have hdfF := differentiableAt_fderiv_of_contDiffAt_two hF
  have hdzF_diff : DifferentiableAt ℝ (dzC F) (w z) := by
    unfold dzC
    exact (((hdfF.clm_apply (differentiableAt_const _)).sub
      ((hdfF.clm_apply (differentiableAt_const _)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hprod : dbarC (fun ζ => deriv w ζ * dzC F (w ζ)) z =
      deriv w z * dbarC (dzC F ∘ w) z := by
    change dbarC (fun ζ => deriv w ζ * (dzC F ∘ w) ζ) z = _
    rw [dbarC_mul hderiv_holo.real_of_complex
      (hdzF_diff.comp z hw.differentiableAt.real_of_complex),
      dbarC_eq_zero_of_differentiableAt hderiv_holo, zero_mul, zero_add]
  have h4 : (Δ (F ∘ w)) z = (‖deriv w z‖ : ℂ) ^ 2 * (Δ F) (w z) := by
    rw [← dbarC_dzC_eq_quarter_laplacian hFw, hdbar_eq, hprod,
      dbarC_comp_holomorphic hdzF_diff hw.differentiableAt,
      ← dbarC_dzC_eq_quarter_laplacian hF, ← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  have hL1 : (Δ (F ∘ w)) z = Complex.ofReal ((Δ (φ ∘ w)) z) := hφw.laplacian_CLM_comp_left
  have hL2 : (Δ F) (w z) = Complex.ofReal ((Δ φ) (w z)) := hφ.laplacian_CLM_comp_left
  rw [hL1, hL2] at h4
  exact Complex.ofReal_injective (by simpa using h4)

/-! ### Part 0B: Normalized 1D Bundle `RiemannBundle` and Clopen Reduction -/

structure RiemannBundle (X : Type*) [TopologicalSpace X] where
  chart : X → OpenPartialHomeomorph X ℂ
  target_eq : ∀ p, (chart p).target = Metric.ball 0 4
  center_eq : ∀ p, chart p p = 0
  mem_source : ∀ p, p ∈ (chart p).source
  coord_holo : ∀ p q, AnalyticOnNhd ℂ (chart p ∘ (chart q).symm)
    ((chart q).target ∩ (chart q).symm ⁻¹' (chart p).source)
  g : X → X → X → ℂ
  g_ne : ∀ p q x, x ∈ (chart p).source → x ∈ (chart q).source → g p q x ≠ 0
  g_holo : ∀ p q, AnalyticOnNhd ℂ (g p q ∘ (chart p).symm)
    ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)
  g_comp : ∀ p q r x, x ∈ (chart p).source → x ∈ (chart q).source →
    x ∈ (chart r).source → g q r x * g p q x = g p r x
  φ : X → ℂ → ℝ
  φ_smooth : ∀ p, ContDiffOn ℝ ∞ (φ p) (Metric.ball 0 4)
  φ_trans : ∀ p q x, x ∈ (chart p).source → x ∈ (chart q).source →
    φ p (chart p x) - φ q (chart q x) = -2 * Real.log ‖g p q x‖
  φ_lap_pos : ∀ p z, z ∈ Metric.ball 0 4 → 0 < (Δ (φ p)) z

def riemannAdjTrans {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (m : ℕ) (p q x : X) : ℂ :=
  deriv (B.chart p ∘ (B.chart q).symm) (B.chart q x) * B.g p q x ^ m

abbrev RiemannSection {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) (m : ℕ) :=
  {s : X → ℂ → ℂ //
    (∀ p, AnalyticOnNhd ℂ (s p) (Metric.ball 0 4)) ∧
    (∀ p q x, x ∈ (B.chart p).source → x ∈ (B.chart q).source →
      s q (B.chart q x) = riemannAdjTrans B m p q x * s p (B.chart p x))}

lemma RiemannBundle.g_self {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p x : X) (hx : x ∈ (B.chart p).source) : B.g p p x = 1 :=
  (mul_eq_left₀ (B.g_ne p p x hx hx)).mp (B.g_comp p p p x hx hx hx)

lemma RiemannBundle.g_symm {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p q x : X) (hp : x ∈ (B.chart p).source) (hq : x ∈ (B.chart q).source) :
    B.g q p x = (B.g p q x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [B.g_comp p q p x hp hq hp, B.g_self p x hp]

lemma RiemannBundle.isOpen_overlap {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p q : X) : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' (B.chart p).source) :=
  (B.chart q).isOpen_inter_preimage_symm (B.chart p).open_source

lemma RiemannBundle.deriv_coord_comp {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p q r x : X) (hp : x ∈ (B.chart p).source) (hq : x ∈ (B.chart q).source)
    (hr : x ∈ (B.chart r).source) :
    deriv (B.chart p ∘ (B.chart r).symm) (B.chart r x) =
      deriv (B.chart p ∘ (B.chart q).symm) (B.chart q x) *
        deriv (B.chart q ∘ (B.chart r).symm) (B.chart r x) := by
  have hU : IsOpen ((B.chart r).target ∩
      (B.chart r).symm ⁻¹' ((B.chart q).source ∩ (B.chart p).source)) :=
    (B.chart r).isOpen_inter_preimage_symm ((B.chart q).open_source.inter (B.chart p).open_source)
  have hxU : B.chart r x ∈ (B.chart r).target ∩
      (B.chart r).symm ⁻¹' ((B.chart q).source ∩ (B.chart p).source) :=
    ⟨(B.chart r).map_source hr, by simp [(B.chart r).left_inv hr, hq, hp]⟩
  have heq : (B.chart p ∘ (B.chart r).symm) =ᶠ[𝓝 (B.chart r x)]
      ((B.chart p ∘ (B.chart q).symm) ∘ (B.chart q ∘ (B.chart r).symm)) := by
    filter_upwards [hU.mem_nhds hxU] with z hz
    simp only [Function.comp_apply]
    rw [(B.chart q).left_inv hz.2.1]
  rw [heq.deriv_eq]
  have h1 : DifferentiableAt ℂ (B.chart p ∘ (B.chart q).symm)
      ((B.chart q ∘ (B.chart r).symm) (B.chart r x)) := by
    simp only [Function.comp_apply, (B.chart r).left_inv hr]
    exact (B.coord_holo p q (B.chart q x)
      ⟨(B.chart q).map_source hq, by simp [(B.chart q).left_inv hq, hp]⟩).differentiableAt
  have h2 : DifferentiableAt ℂ (B.chart q ∘ (B.chart r).symm) (B.chart r x) :=
    (B.coord_holo q r (B.chart r x)
      ⟨(B.chart r).map_source hr, by simp [(B.chart r).left_inv hr, hq]⟩).differentiableAt
  simpa [(B.chart r).left_inv hr] using deriv_comp (B.chart r x) h1 h2

lemma RiemannBundle.deriv_coord_self {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p x : X) (hp : x ∈ (B.chart p).source) :
    deriv (B.chart p ∘ (B.chart p).symm) (B.chart p x) = 1 := by
  have heq : (B.chart p ∘ (B.chart p).symm) =ᶠ[𝓝 (B.chart p x)] id := by
    filter_upwards [(B.chart p).open_target.mem_nhds ((B.chart p).map_source hp)] with z hz
    exact (B.chart p).right_inv hz
  rw [heq.deriv_eq, deriv_id]

lemma RiemannBundle.deriv_coord_ne_zero {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p q x : X) (hp : x ∈ (B.chart p).source) (hq : x ∈ (B.chart q).source) :
    deriv (B.chart p ∘ (B.chart q).symm) (B.chart q x) ≠ 0 := by
  intro h0
  have h := B.deriv_coord_comp q p q x hq hp hq
  rw [B.deriv_coord_self q x hq, h0, mul_zero] at h
  exact one_ne_zero h

def e1CLE : Coordinates 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

lemma e1CLE_apply (z : Coordinates 1) : e1CLE z = z 0 := rfl
lemma e1CLE_symm_apply (w : ℂ) : e1CLE.symm w = fun _ => w := rfl

lemma det_fderiv_coordinates_one (F : Coordinates 1 → Coordinates 1) (z : Coordinates 1)
    (hF : DifferentiableAt ℂ F z) :
    LinearMap.det ((fderiv ℂ F z).toLinearMap) =
      deriv (e1CLE ∘ F ∘ e1CLE.symm) (e1CLE z) := by
  let b := Pi.basisFun ℂ (Fin 1)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one]
  simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  have hcomp : HasFDerivAt (e1CLE ∘ F ∘ e1CLE.symm)
      (e1CLE.toContinuousLinearMap.comp
        ((fderiv ℂ F z).comp e1CLE.symm.toContinuousLinearMap)) (e1CLE z) := by
    have h1 : HasFDerivAt e1CLE.symm e1CLE.symm.toContinuousLinearMap (e1CLE z) :=
      e1CLE.symm.hasFDerivAt
    have h2 : HasFDerivAt F (fderiv ℂ F z) (e1CLE.symm (e1CLE z)) := by
      simpa using hF.hasFDerivAt
    have h3 : HasFDerivAt e1CLE e1CLE.toContinuousLinearMap (F (e1CLE.symm (e1CLE z))) :=
      e1CLE.hasFDerivAt
    exact h3.comp (e1CLE z) (h2.comp (e1CLE z) h1)
  rw [hcomp.hasDerivAt.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hs : e1CLE.symm 1 = Pi.single (0 : Fin 1) (1 : ℂ) := by
    ext i; fin_cases i; rfl
  rw [hs]
  rfl

lemma adjointTransition_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j k x : M)
    (hi : x ∈ (L.chart i).source) (hj : x ∈ (L.chart j).source) (hk : x ∈ (L.chart k).source) :
    adjointTransition L m j k x * adjointTransition L m i j x = adjointTransition L m i k x := by
  unfold adjointTransition
  have hcomp_chart : (L.chart i ∘ (L.chart k).symm) =ᶠ[𝓝 (L.chart k x)]
      ((L.chart i ∘ (L.chart j).symm) ∘ (L.chart j ∘ (L.chart k).symm)) := by
    have hU : IsOpen ((L.chart k).target ∩
        (L.chart k).symm ⁻¹' ((L.chart j).source ∩ (L.chart i).source)) :=
      (L.chart k).isOpen_inter_preimage_symm ((L.chart j).open_source.inter (L.chart i).open_source)
    have hxU : L.chart k x ∈ (L.chart k).target ∩
        (L.chart k).symm ⁻¹' ((L.chart j).source ∩ (L.chart i).source) :=
      ⟨(L.chart k).map_source hk, by simp [(L.chart k).left_inv hk, hj, hi]⟩
    filter_upwards [hU.mem_nhds hxU] with z hz
    simp only [Function.comp_apply]
    rw [(L.chart j).left_inv hz.2.1]
  have hdiff (a b : M) (ha : x ∈ (L.chart a).source) (hb : x ∈ (L.chart b).source) :
      DifferentiableAt ℂ (L.chart a ∘ (L.chart b).symm) (L.chart b x) := by
    have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible b) (L.compatible a)
    have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
    have hopen := ((L.chart b).symm ≫ₕ L.chart a).open_source
    have hpt : L.chart b x ∈ ((L.chart b).symm ≫ₕ L.chart a).source :=
      ⟨(L.chart b).map_source hb, by simp [(L.chart b).left_inv hb, ha]⟩
    exact (hcd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hpt)
  have hfderiv : fderiv ℂ (L.chart i ∘ (L.chart k).symm) (L.chart k x) =
      (fderiv ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x)).comp
        (fderiv ℂ (L.chart j ∘ (L.chart k).symm) (L.chart k x)) := by
    rw [hcomp_chart.fderiv_eq]
    have hd1 : DifferentiableAt ℂ (L.chart i ∘ (L.chart j).symm)
        ((L.chart j ∘ (L.chart k).symm) (L.chart k x)) := by
      simpa [(L.chart k).left_inv hk] using hdiff i j hi hj
    simpa [(L.chart k).left_inv hk] using fderiv_comp (L.chart k x) hd1 (hdiff j k hj hk)
  have hdet_mul : LinearMap.det
      (((fderiv ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x)).comp
        (fderiv ℂ (L.chart j ∘ (L.chart k).symm) (L.chart k x))).toLinearMap) =
      LinearMap.det ((fderiv ℂ (L.chart i ∘ (L.chart j).symm) (L.chart j x)).toLinearMap) *
        LinearMap.det ((fderiv ℂ (L.chart j ∘ (L.chart k).symm) (L.chart k x)).toLinearMap) :=
    LinearMap.det_comp _ _
  rw [hfderiv, hdet_mul, ← L.transition_comp i j k x hi hj hk, mul_pow]
  ring

lemma adjointTransition_self {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (m : ℕ) (i x : M)
    (hi : x ∈ (L.chart i).source) :
    adjointTransition L m i i x = 1 := by
  have ht : L.transition i i x = 1 :=
    (mul_eq_left₀ (L.transition_ne i i x hi hi)).mp (L.transition_comp i i i x hi hi hi)
  unfold adjointTransition
  have heq : (L.chart i ∘ (L.chart i).symm) =ᶠ[𝓝 (L.chart i x)] id := by
    filter_upwards [(L.chart i).open_target.mem_nhds ((L.chart i).map_source hi)] with z hz
    exact (L.chart i).right_inv hz
  rw [heq.fderiv_eq, fderiv_id, ht]
  simp

lemma chart_transition_holo_1D {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (i j : M) :
    AnalyticOnNhd ℂ (e1CLE ∘ (L.chart i ∘ (L.chart j).symm) ∘ e1CLE.symm)
      (e1CLE.toHomeomorph '' ((L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source)) := by
  set U := (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source
  have hU : IsOpen U := (L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source
  have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)
  have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
  have hphi_diff : DifferentiableOn ℂ (L.chart i ∘ (L.chart j).symm) U :=
    hcd.differentiableOn (by simp)
  refine DifferentiableOn.analyticOnNhd ?_ (e1CLE.toHomeomorph.isOpenMap U hU)
  rintro _ ⟨z, hz, rfl⟩
  have hd : DifferentiableAt ℂ (L.chart i ∘ (L.chart j).symm) z :=
    hphi_diff.differentiableAt (hU.mem_nhds hz)
  exact (e1CLE.differentiableAt.comp (e1CLE z)
    ((by simpa using hd : DifferentiableAt ℂ _ (e1CLE.symm (e1CLE z))).comp
      (e1CLE z) e1CLE.symm.differentiableAt)).differentiableWithinAt

lemma adjointTransition_holo {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (i j : M) :
    AnalyticOnNhd ℂ (fun z => adjointTransition L m i j ((L.chart j).symm z))
      ((L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source) := by
  set U := (L.chart j).target ∩ (L.chart j).symm ⁻¹' (L.chart i).source
  have hU : IsOpen U := (L.chart j).isOpen_inter_preimage_symm (L.chart i).open_source
  have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible j) (L.compatible i)
  have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
  have hphi_diff : DifferentiableOn ℂ (L.chart i ∘ (L.chart j).symm) U :=
    hcd.differentiableOn (by simp)
  have hw_holo := chart_transition_holo_1D L i j
  have hdet_holo : AnalyticOnNhd ℂ
      (fun z => LinearMap.det ((fderiv ℂ (L.chart i ∘ (L.chart j).symm) z).toLinearMap)) U := by
    intro z hz
    have heq : (fun z' => LinearMap.det ((fderiv ℂ (L.chart i ∘ (L.chart j).symm) z').toLinearMap))
        =ᶠ[𝓝 z] (fun z' => deriv (e1CLE ∘ (L.chart i ∘ (L.chart j).symm) ∘ e1CLE.symm)
          (e1CLE z')) := by
      filter_upwards [hU.mem_nhds hz] with z' hz'
      rw [Function.comp_assoc]
      exact det_fderiv_coordinates_one _ z' (hphi_diff.differentiableAt (hU.mem_nhds hz'))
    rw [analyticAt_congr heq]
    exact (hw_holo.deriv (e1CLE z) ⟨z, hz, rfl⟩).comp (e1CLE.analyticAt z)
  have hg_holo : AnalyticOnNhd ℂ (fun z => L.transition i j ((L.chart j).symm z) ^ m) U := by
    refine AnalyticOnNhd.pow ?_ m
    intro z hz
    have hcomp_ana : AnalyticAt ℂ (L.chart i ∘ (L.chart j).symm) z := by
      have heq : (L.chart i ∘ (L.chart j).symm) =
          e1CLE.symm ∘ (e1CLE ∘ (L.chart i ∘ (L.chart j).symm) ∘ e1CLE.symm) ∘ e1CLE := by
        ext z'; simp
      rw [heq]
      exact (e1CLE.symm.analyticAt _).comp
        ((hw_holo (e1CLE z) ⟨z, hz, rfl⟩).comp (e1CLE.analyticAt z))
    have hti : AnalyticAt ℂ (L.transition i j ∘ (L.chart i).symm)
        (L.chart i ((L.chart j).symm z)) :=
      L.transition_holomorphic i j (L.chart i ((L.chart j).symm z))
        ⟨(L.chart i).map_source hz.2,
          by simp [(L.chart i).left_inv hz.2, (L.chart j).map_target hz.1]⟩
    have heq2 : (fun z' => L.transition i j ((L.chart j).symm z')) =ᶠ[𝓝 z]
        ((L.transition i j ∘ (L.chart i).symm) ∘ (L.chart i ∘ (L.chart j).symm)) := by
      filter_upwards [hU.mem_nhds hz] with z' hz'
      simp [(L.chart i).left_inv hz'.2]
    rw [analyticAt_congr heq2]
    exact AnalyticAt.comp (g := L.transition i j ∘ (L.chart i).symm)
      (f := L.chart i ∘ (L.chart j).symm) hti hcomp_ana
  intro z hz
  have heq : (fun z' => adjointTransition L m i j ((L.chart j).symm z')) =ᶠ[𝓝 z]
      (fun z' => LinearMap.det ((fderiv ℂ (L.chart i ∘ (L.chart j).symm) z').toLinearMap) *
        L.transition i j ((L.chart j).symm z') ^ m) := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    simp [adjointTransition, (L.chart j).right_inv hz'.1]
  rw [analyticAt_congr heq]
  exact (hdet_holo z hz).mul (hg_holo z hz)

lemma isClopen_connectedComponent_of_charted {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates 1) M] (L : HolomorphicLineBundle 1 M) (x₀ : M) :
    IsClopen (connectedComponent x₀) := by
  refine ⟨isClosed_connectedComponent, isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  have hmem : x ∈ (L.chart x).source := L.mem_source x
  have hopen_t : IsOpen (L.chart x).target := (L.chart x).open_target
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_t (L.chart x x) ((L.chart x).map_source hmem)
  set V := (L.chart x).source ∩ L.chart x ⁻¹' Metric.ball (L.chart x x) r
  have hV_open : IsOpen V := (L.chart x).isOpen_inter_preimage isOpen_ball
  have hxV : x ∈ V := ⟨hmem, mem_ball_self hr⟩
  have hV_eq : V = (L.chart x).symm '' Metric.ball (L.chart x x) r := by
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨L.chart x y, hy2, (L.chart x).left_inv hy1⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(L.chart x).map_target (hball hz),
        by simpa [(L.chart x).right_inv (hball hz)] using hz⟩
  have hV_conn : IsConnected V := by
    rw [hV_eq]
    exact (isConnected_ball hr).image _
      ((L.chart x).continuousOn_symm.mono hball)
  have hsub : V ⊆ connectedComponent x₀ := by
    rw [connectedComponent_eq hx]
    exact hV_conn.isPreconnected.subset_connectedComponent hxV
  exact Filter.mem_of_superset (hV_open.mem_nhds hxV) hsub

lemma curvature_eq_laplacian_neg_log {h : Coordinates 1 → ℝ} {z : Coordinates 1}
    (hh : ContDiffAt ℝ ∞ h z) (hpos : 0 < h z) :
    curvature h z (e1CLE.symm 1) =
      (Δ (fun w : ℂ => -Real.log (h (e1CLE.symm w)))) (e1CLE z) := by
  set φ : ℂ → ℝ := fun w => -Real.log (h (e1CLE.symm w))
  have hφ_cd : ContDiffAt ℝ ∞ φ (e1CLE z) := by
    have h1 : ContDiffAt ℝ ∞ (h ∘ e1CLE.symm) (e1CLE z) :=
      (by simpa using hh : ContDiffAt ℝ ∞ h (e1CLE.symm (e1CLE z))).comp (e1CLE z)
        (e1CLE.symm.contDiff.restrict_scalars ℝ).contDiffAt
    exact (h1.log (by simpa using hpos.ne')).neg
  have hφ2 : ContDiffAt ℝ 2 φ (e1CLE z) := hφ_cd.of_le (by decide)
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hφ2
  rw [← px_px_add_py_py_eq_laplacian φ (e1CLE z) hdf,
    ← iteratedDeriv_two_line_one hφ2, ← iteratedDeriv_two_line_I hφ2]
  unfold curvature
  have heq1 : (fun t : ℝ => Real.log (h (z + t • e1CLE.symm 1))) =
      -(fun t : ℝ => φ (e1CLE z + t)) := by
    ext t
    simp only [Pi.neg_apply, φ, neg_neg]
    congr 2
    ext i; fin_cases i
    simp [e1CLE_apply, e1CLE_symm_apply, Complex.real_smul]
  have heq2 : (fun t : ℝ => Real.log (h (z + t • (Complex.I • e1CLE.symm 1)))) =
      -(fun t : ℝ => φ (e1CLE z + t * Complex.I)) := by
    ext t
    simp only [Pi.neg_apply, φ, neg_neg]
    congr 2
    ext i; fin_cases i
    simp [e1CLE_apply, e1CLE_symm_apply, Complex.real_smul]
  rw [heq1, heq2, iteratedDeriv_neg, iteratedDeriv_neg]
  ring

section ComponentBundle

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]

lemma exists_disk_radius (L : HolomorphicLineBundle 1 M) (x₀ : M)
    (p : connectedComponent x₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (0 : ℂ) 4,
      e1CLE.symm (e1CLE (L.chart p.1 p.1) + r * w) ∈
        (L.chart p.1).target ∩ (L.chart p.1).symm ⁻¹' connectedComponent x₀ := by
  have hC := isClopen_connectedComponent_of_charted L x₀
  set U := (L.chart p.1).target ∩ (L.chart p.1).symm ⁻¹' connectedComponent x₀
  have hU : IsOpen U := (L.chart p.1).isOpen_inter_preimage_symm hC.2
  have hpU : L.chart p.1 p.1 ∈ U :=
    ⟨(L.chart p.1).map_source (L.mem_source p.1),
      by simp [(L.chart p.1).left_inv (L.mem_source p.1), p.2]⟩
  have hW : IsOpen (e1CLE.toHomeomorph '' U) := e1CLE.toHomeomorph.isOpenMap U hU
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hW (e1CLE (L.chart p.1 p.1)) ⟨_, hpU, rfl⟩
  refine ⟨R / 5, by linarith, fun w hw => ?_⟩
  rw [mem_ball_zero_iff] at hw
  have hmem : e1CLE (L.chart p.1 p.1) + (R / 5 : ℝ) * w ∈
      Metric.ball (e1CLE (L.chart p.1 p.1)) R := by
    rw [mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨z, hz, heq⟩ := hball hmem
  have hz' : z = e1CLE.symm (e1CLE (L.chart p.1 p.1) + (R / 5 : ℝ) * w) := by
    rw [← heq]; simp
  rwa [← hz']

def diskRad (L : HolomorphicLineBundle 1 M) (x₀ : M) (p : connectedComponent x₀) : ℝ :=
  Classical.choose (exists_disk_radius L x₀ p)

lemma diskRad_pos (L : HolomorphicLineBundle 1 M) (x₀ : M) (p : connectedComponent x₀) :
    0 < diskRad L x₀ p :=
  (Classical.choose_spec (exists_disk_radius L x₀ p)).1

lemma diskRad_mem (L : HolomorphicLineBundle 1 M) (x₀ : M) (p : connectedComponent x₀)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 4) :
    e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w) ∈
      (L.chart p.1).target ∩ (L.chart p.1).symm ⁻¹' connectedComponent x₀ :=
  (Classical.choose_spec (exists_disk_radius L x₀ p)).2 w hw

def mkDiskChartInv (L : HolomorphicLineBundle 1 M) (x₀ : M)
    (p : connectedComponent x₀) (w : ℂ) : connectedComponent x₀ := by
  classical
  exact if hw : w ∈ Metric.ball (0 : ℂ) 4 then
    ⟨(L.chart p.1).symm (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)),
      (diskRad_mem L x₀ p hw).2⟩
  else p

lemma mkDiskChartInv_val (L : HolomorphicLineBundle 1 M) (x₀ : M)
    (p : connectedComponent x₀) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 4) :
    (mkDiskChartInv L x₀ p w).1 =
      (L.chart p.1).symm (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)) := by
  unfold mkDiskChartInv
  split_ifs with h
  · rfl
  · exact (h hw).elim

def mkDiskChart (L : HolomorphicLineBundle 1 M) (x₀ : M)
    (p : connectedComponent x₀) : OpenPartialHomeomorph (connectedComponent x₀) ℂ where
  toFun x := (e1CLE (L.chart p.1 x.1) - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p
  invFun := mkDiskChartInv L x₀ p
  source := {x | x.1 ∈ (L.chart p.1).source ∧
    (e1CLE (L.chart p.1 x.1) - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p ∈ Metric.ball (0 : ℂ) 4}
  target := Metric.ball (0 : ℂ) 4
  map_source' _ hx := hx.2
  map_target' w hw := by
    have hr : (diskRad L x₀ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    have hm := diskRad_mem L x₀ p hw
    change (mkDiskChartInv L x₀ p w).1 ∈ (L.chart p.1).source ∧ _
    rw [mkDiskChartInv_val L x₀ p hw]
    refine ⟨(L.chart p.1).map_target hm.1, ?_⟩
    rw [(L.chart p.1).right_inv hm.1, e1CLE.apply_symm_apply]
    have hcalc : (e1CLE (L.chart p.1 p.1) + (diskRad L x₀ p : ℂ) * w -
        e1CLE (L.chart p.1 p.1)) / (diskRad L x₀ p : ℂ) = w := by
      field_simp [hr]; ring
    rwa [hcalc]
  left_inv' x hx := by
    have hr : (diskRad L x₀ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    apply Subtype.ext
    rw [mkDiskChartInv_val L x₀ p hx.2]
    have hcalc : e1CLE (L.chart p.1 p.1) + (diskRad L x₀ p : ℂ) *
        ((e1CLE (L.chart p.1 x.1) - e1CLE (L.chart p.1 p.1)) / (diskRad L x₀ p : ℂ)) =
        e1CLE (L.chart p.1 x.1) := by
      field_simp [hr]; ring
    rw [hcalc, e1CLE.symm_apply_apply, (L.chart p.1).left_inv hx.1]
  right_inv' w hw := by
    have hr : (diskRad L x₀ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    have hm := diskRad_mem L x₀ p hw
    change (e1CLE (L.chart p.1 (mkDiskChartInv L x₀ p w).1) - e1CLE (L.chart p.1 p.1)) /
      diskRad L x₀ p = w
    rw [mkDiskChartInv_val L x₀ p hw, (L.chart p.1).right_inv hm.1, e1CLE.apply_symm_apply]
    field_simp [hr]; ring
  open_source := by
    have h1 : IsOpen ((L.chart p.1).source ∩ L.chart p.1 ⁻¹'
        ((fun z => (e1CLE z - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p) ⁻¹' Metric.ball 0 4)) :=
      (L.chart p.1).isOpen_inter_preimage (isOpen_ball.preimage (by fun_prop))
    exact h1.preimage continuous_subtype_val
  open_target := isOpen_ball
  continuousOn_toFun := by
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
    exact e1CLE.continuous.comp_continuousOn
      ((L.chart p.1).continuousOn.comp continuous_subtype_val.continuousOn fun _ hx => hx.1)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun w : ℂ =>
        (L.chart p.1).symm (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w))) ?_ ?_
    · refine (L.chart p.1).continuousOn_symm.comp ?_ fun w hw => (diskRad_mem L x₀ p hw).1
      fun_prop
    · intro w hw
      exact mkDiskChartInv_val L x₀ p hw

lemma mkDiskChart_symm_val (L : HolomorphicLineBundle 1 M) (x₀ : M)
    (p : connectedComponent x₀) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 4) :
    ((mkDiskChart L x₀ p).symm w).1 =
      (L.chart p.1).symm (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)) :=
  mkDiskChartInv_val L x₀ p hw

def mkRiemannBundle (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) : RiemannBundle (connectedComponent x₀) where
  chart := mkDiskChart L x₀
  target_eq _ := rfl
  center_eq p := by change (e1CLE _ - e1CLE _) / _ = 0; simp
  mem_source p := ⟨L.mem_source p.1, by simp⟩
  coord_holo p q := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 4 := hw.1
    set z_q := e1CLE.symm (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w)
    have hzq_mem := diskRad_mem L x₀ q hw_ball
    have hxp : (L.chart q.1).symm z_q ∈ (L.chart p.1).source := by
      have := hw.2.1
      rwa [mkDiskChart_symm_val L x₀ q hw_ball] at this
    have heq : (mkDiskChart L x₀ p ∘ (mkDiskChart L x₀ q).symm) =ᶠ[𝓝 w]
        (fun w' => ((e1CLE ∘ (L.chart p.1 ∘ (L.chart q.1).symm) ∘ e1CLE.symm)
          (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w') - e1CLE (L.chart p.1 p.1)) /
            diskRad L x₀ p) := by
      filter_upwards [isOpen_ball.mem_nhds hw_ball] with w' hw'
      simp only [Function.comp_apply]
      rw [← mkDiskChart_symm_val L x₀ q hw']
      rfl
    rw [analyticAt_congr heq]
    have hbase := chart_transition_holo_1D L p.1 q.1
      (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w)
      ⟨z_q, ⟨hzq_mem.1, hxp⟩, by simp [z_q]⟩
    have haff : AnalyticAt ℂ (fun w' => e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w') w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact ((AnalyticAt.comp (g := e1CLE ∘ (L.chart p.1 ∘ (L.chart q.1).symm) ∘ e1CLE.symm)
      (f := fun w' => e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w') hbase haff).sub
      analyticAt_const).mul analyticAt_const
  g p q x := L.transition p.1 q.1 x.1
  g_ne p q x hp hq := L.transition_ne p.1 q.1 x.1 hp.1 hq.1
  g_holo p q := by
    intro w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 4 := hw.1
    have hzp := diskRad_mem L x₀ p hw_ball
    have hxq : (L.chart p.1).symm (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)) ∈
        (L.chart q.1).source := by
      have := hw.2.1
      rwa [mkDiskChart_symm_val L x₀ p hw_ball] at this
    have heq : ((fun x : connectedComponent x₀ => L.transition p.1 q.1 x.1) ∘
        (mkDiskChart L x₀ p).symm) =ᶠ[𝓝 w]
        (fun w' => (L.transition p.1 q.1 ∘ (L.chart p.1).symm)
          (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w'))) := by
      filter_upwards [isOpen_ball.mem_nhds hw_ball] with w' hw'
      simp only [Function.comp_apply]
      rw [mkDiskChart_symm_val L x₀ p hw']
    rw [analyticAt_congr heq]
    have hti : AnalyticAt ℂ (L.transition p.1 q.1 ∘ (L.chart p.1).symm)
        (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)) :=
      L.transition_holomorphic p.1 q.1 _ ⟨hzp.1, hxq⟩
    have haff : AnalyticAt ℂ
        (fun w' => e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')) w :=
      AnalyticAt.comp (g := e1CLE.symm)
        (f := fun w' => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')
        (e1CLE.symm.analyticAt _) (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    exact AnalyticAt.comp (g := L.transition p.1 q.1 ∘ (L.chart p.1).symm)
      (f := fun w' => e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')) hti haff
  g_comp p q r x hp hq hr := L.transition_comp p.1 q.1 r.1 x.1 hp.1 hq.1 hr.1
  φ p w := -Real.log (h p.1 (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)))
  φ_smooth p := by
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    have hm := (diskRad_mem L x₀ p hw).1
    have hcd : ContDiffAt ℝ ∞ (h p.1)
        (e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)) :=
      (hh_smooth p.1).contDiffAt ((L.chart p.1).open_target.mem_nhds hm)
    have haff : ContDiffAt ℝ ∞
        (fun w' : ℂ => e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')) w :=
      (e1CLE.symm.contDiff.restrict_scalars ℝ).contDiffAt.comp w
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    exact ((hcd.comp w haff).log (hh_pos p.1 _ hm).ne').neg
  φ_trans p q x hp hq := by
    have hrp : (diskRad L x₀ p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    have hrq : (diskRad L x₀ q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ q).ne'
    have hcp : e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * mkDiskChart L x₀ p x) =
        L.chart p.1 x.1 := by
      change e1CLE.symm (e1CLE (L.chart p.1 p.1) + (diskRad L x₀ p : ℂ) *
        ((e1CLE (L.chart p.1 x.1) - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p)) = _
      have : e1CLE (L.chart p.1 p.1) + (diskRad L x₀ p : ℂ) *
          ((e1CLE (L.chart p.1 x.1) - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p) =
          e1CLE (L.chart p.1 x.1) := by field_simp [hrp]; ring
      rw [this, e1CLE.symm_apply_apply]
    have hcq : e1CLE.symm (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * mkDiskChart L x₀ q x) =
        L.chart q.1 x.1 := by
      change e1CLE.symm (e1CLE (L.chart q.1 q.1) + (diskRad L x₀ q : ℂ) *
        ((e1CLE (L.chart q.1 x.1) - e1CLE (L.chart q.1 q.1)) / diskRad L x₀ q)) = _
      have : e1CLE (L.chart q.1 q.1) + (diskRad L x₀ q : ℂ) *
          ((e1CLE (L.chart q.1 x.1) - e1CLE (L.chart q.1 q.1)) / diskRad L x₀ q) =
          e1CLE (L.chart q.1 x.1) := by field_simp [hrq]; ring
      rw [this, e1CLE.symm_apply_apply]
    rw [hcp, hcq, hh_trans p.1 q.1 x.1 hp.1 hq.1]
    have hgn : 0 < ‖L.transition p.1 q.1 x.1‖ :=
      norm_pos_iff.mpr (L.transition_ne p.1 q.1 x.1 hp.1 hq.1)
    have hhq : 0 < h q.1 (L.chart q.1 x.1) :=
      hh_pos q.1 _ ((L.chart q.1).map_source hq.1)
    rw [Real.log_mul (pow_pos hgn 2).ne' hhq.ne', Real.log_pow]
    push_cast
    ring
  φ_lap_pos p w hw := by
    set z := e1CLE.symm (e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w)
    have hz : z ∈ (L.chart p.1).target := (diskRad_mem L x₀ p hw).1
    have hcd : ContDiffAt ℝ ∞ (h p.1) z :=
      (hh_smooth p.1).contDiffAt ((L.chart p.1).open_target.mem_nhds hz)
    set φ0 : ℂ → ℝ := fun u => -Real.log (h p.1 (e1CLE.symm u))
    have hφ0_cd : ContDiffAt ℝ 2 φ0 (e1CLE z) := by
      have h1 : ContDiffAt ℝ ∞ (h p.1 ∘ e1CLE.symm) (e1CLE z) :=
        (by simpa using hcd : ContDiffAt ℝ ∞ (h p.1) (e1CLE.symm (e1CLE z))).comp (e1CLE z)
          (e1CLE.symm.contDiff.restrict_scalars ℝ).contDiffAt
      exact ((h1.log (by simpa using (hh_pos p.1 z hz).ne')).neg).of_le (by decide)
    have haff_ana : AnalyticAt ℂ (fun w' => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w') w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hez : e1CLE z = e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w := by simp [z]
    rw [hez] at hφ0_cd
    have hcomp := laplacian_comp_holomorphic (φ := φ0)
      (w := fun w' => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w') hφ0_cd haff_ana
    have hderiv : deriv (fun w' : ℂ => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w') w =
        (diskRad L x₀ p : ℂ) := by
      have hd : HasDerivAt (fun w' : ℂ => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')
          (0 + (diskRad L x₀ p : ℂ) * 1) w :=
        (hasDerivAt_const w _).add ((hasDerivAt_id w).const_mul (diskRad L x₀ p : ℂ))
      simp [hd.deriv]
    change 0 < (Δ (φ0 ∘ fun w' => e1CLE (L.chart p.1 p.1) + diskRad L x₀ p * w')) w
    rw [hcomp, hderiv, ← hez, ← curvature_eq_laplacian_neg_log hcd (hh_pos p.1 z hz)]
    have hv : e1CLE.symm (1 : ℂ) ≠ 0 :=
      fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrArg e1CLE h0)
    have hr_pos : 0 < ‖(diskRad L x₀ p : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (diskRad_pos L x₀ p).le]
      exact pow_pos (diskRad_pos L x₀ p) 2
    exact mul_pos hr_pos (hh_curv p.1 z hz _ hv)

lemma riemannAdjTrans_mkRiemannBundle (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ) (p q x : connectedComponent x₀)
    (hp : x ∈ (mkDiskChart L x₀ p).source) (hq : x ∈ (mkDiskChart L x₀ q).source) :
    riemannAdjTrans (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m p q x =
      (diskRad L x₀ q : ℂ) * (diskRad L x₀ p : ℂ)⁻¹ *
        adjointTransition L m p.1 q.1 x.1 := by
  set B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀
  unfold riemannAdjTrans adjointTransition
  have hw_ball : mkDiskChart L x₀ q x ∈ Metric.ball (0 : ℂ) 4 := hq.2
  have hrq : (diskRad L x₀ q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ q).ne'
  have hmem := IsManifold.compatible_of_mem_maximalAtlas (L.compatible q.1) (L.compatible p.1)
  have hcd := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hmem)
  have hopen := ((L.chart q.1).symm ≫ₕ L.chart p.1).open_source
  have hpt : L.chart q.1 x.1 ∈ ((L.chart q.1).symm ≫ₕ L.chart p.1).source :=
    ⟨(L.chart q.1).map_source hq.1, by simp [(L.chart q.1).left_inv hq.1, hp.1]⟩
  have hdiff_pq : DifferentiableAt ℂ (L.chart p.1 ∘ (L.chart q.1).symm) (L.chart q.1 x.1) :=
    (hcd.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hpt)
  rw [det_fderiv_coordinates_one _ _ hdiff_pq]
  set F1 : ℂ → ℂ := e1CLE ∘ (L.chart p.1 ∘ (L.chart q.1).symm) ∘ e1CLE.symm
  have heq : (B.chart p ∘ (B.chart q).symm) =ᶠ[𝓝 (B.chart q x)]
      (fun w' => (F1 (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w') -
        e1CLE (L.chart p.1 p.1)) * (diskRad L x₀ p : ℂ)⁻¹) := by
    filter_upwards [isOpen_ball.mem_nhds hw_ball] with w' hw'
    simp only [B, mkRiemannBundle, Function.comp_apply, F1]
    rw [← mkDiskChart_symm_val L x₀ q hw']
    rfl
  rw [heq.deriv_eq]
  have hbase_pt : e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * mkDiskChart L x₀ q x =
      e1CLE (L.chart q.1 x.1) := by
    change e1CLE (L.chart q.1 q.1) + (diskRad L x₀ q : ℂ) *
      ((e1CLE (L.chart q.1 x.1) - e1CLE (L.chart q.1 q.1)) / diskRad L x₀ q) = _
    field_simp [hrq]; ring
  have hF1_diff : DifferentiableAt ℂ F1 (e1CLE (L.chart q.1 x.1)) := by
    have := chart_transition_holo_1D L p.1 q.1 (e1CLE (L.chart q.1 x.1))
      ⟨L.chart q.1 x.1, hpt, rfl⟩
    exact this.differentiableAt
  have hd_aff : HasDerivAt (fun w' : ℂ => e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w')
      (diskRad L x₀ q : ℂ) (mkDiskChart L x₀ q x) := by
    have h0 := (hasDerivAt_const (mkDiskChart L x₀ q x) (e1CLE (L.chart q.1 q.1))).add
      ((hasDerivAt_id (mkDiskChart L x₀ q x)).const_mul (diskRad L x₀ q : ℂ))
    simp only [zero_add, mul_one] at h0
    exact h0
  have hd_F1 : HasDerivAt (fun w' => F1 (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w'))
      (deriv F1 (e1CLE (L.chart q.1 x.1)) * (diskRad L x₀ q : ℂ)) (mkDiskChart L x₀ q x) := by
    have h1 := hF1_diff.hasDerivAt
    rw [← hbase_pt] at h1
    have h2 := HasDerivAt.comp (h := fun w' => e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w')
      (mkDiskChart L x₀ q x) h1 hd_aff
    simpa only [Function.comp_def, hbase_pt] using h2
  have hd_all : HasDerivAt
      (fun w' => (F1 (e1CLE (L.chart q.1 q.1) + diskRad L x₀ q * w') -
        e1CLE (L.chart p.1 p.1)) * (diskRad L x₀ p : ℂ)⁻¹)
      ((deriv F1 (e1CLE (L.chart q.1 x.1)) * (diskRad L x₀ q : ℂ)) * (diskRad L x₀ p : ℂ)⁻¹)
      (mkDiskChart L x₀ q x) := by
    simpa using (hd_F1.sub_const (e1CLE (L.chart p.1 p.1))).mul_const (diskRad L x₀ p : ℂ)⁻¹
  change deriv _ (mkDiskChart L x₀ q x) * L.transition p.1 q.1 x.1 ^ m = _
  rw [hd_all.deriv]
  simp only [F1, Function.comp_assoc]
  ring

def extendRiemannSectionFun (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (i : M) (z : Coordinates 1) : ℂ := by
  classical
  exact if hz : z ∈ (L.chart i).target ∧ (L.chart i).symm z ∈ connectedComponent x₀ then
    let x : connectedComponent x₀ := ⟨(L.chart i).symm z, hz.2⟩
    adjointTransition L m x.1 i x.1 * ((diskRad L x₀ x : ℂ)⁻¹ * s.val x 0)
  else 0

lemma extendRiemannSectionFun_pos (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (i : M) (z : Coordinates 1)
    (hz : z ∈ (L.chart i).target ∧ (L.chart i).symm z ∈ connectedComponent x₀) :
    extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i z =
      adjointTransition L m ((L.chart i).symm z) i ((L.chart i).symm z) *
        ((diskRad L x₀ ⟨(L.chart i).symm z, hz.2⟩ : ℂ)⁻¹ *
          s.val ⟨(L.chart i).symm z, hz.2⟩ 0) := by
  unfold extendRiemannSectionFun
  exact dif_pos hz

lemma extendRiemannSectionFun_neg (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (i : M) (z : Coordinates 1)
    (hz : ¬ (z ∈ (L.chart i).target ∧ (L.chart i).symm z ∈ connectedComponent x₀)) :
    extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i z = 0 := by
  unfold extendRiemannSectionFun
  exact dif_neg hz

def extendRiemannSection (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m) :
    GlobalSection L (adjointTransition L m) :=
  ⟨extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s, by
    let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀
    refine ⟨?_, ?_⟩
    · intro i z₀ hz₀
      have hC := isClopen_connectedComponent_of_charted L x₀
      by_cases hx₀C : (L.chart i).symm z₀ ∈ connectedComponent x₀
      · let p₀ : connectedComponent x₀ := ⟨(L.chart i).symm z₀, hx₀C⟩
        set V : Set (Coordinates 1) := {z ∈ (L.chart i).target |
          (L.chart i).symm z ∈ connectedComponent x₀ ∧
          (L.chart i).symm z ∈ (L.chart p₀.1).source ∧
          (e1CLE (L.chart p₀.1 ((L.chart i).symm z)) - e1CLE (L.chart p₀.1 p₀.1)) /
            diskRad L x₀ p₀ ∈ Metric.ball (0 : ℂ) 4}
        have hV_open : IsOpen V := by
          have h1 : IsOpen (connectedComponent x₀ ∩ ((L.chart p₀.1).source ∩
              L.chart p₀.1 ⁻¹' ((fun u => (e1CLE u - e1CLE (L.chart p₀.1 p₀.1)) /
                diskRad L x₀ p₀) ⁻¹' Metric.ball 0 4))) :=
            hC.2.inter ((L.chart p₀.1).isOpen_inter_preimage (isOpen_ball.preimage (by fun_prop)))
          exact (L.chart i).isOpen_inter_preimage_symm h1
        have hz₀V : z₀ ∈ V := ⟨hz₀, hx₀C, L.mem_source p₀.1, by simp [p₀]⟩
        have heq : extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i =ᶠ[𝓝 z₀]
            (fun z => adjointTransition L m p₀.1 i ((L.chart i).symm z) *
              ((diskRad L x₀ p₀ : ℂ)⁻¹ * s.val p₀
                ((e1CLE (L.chart p₀.1 ((L.chart i).symm z)) - e1CLE (L.chart p₀.1 p₀.1)) /
                  diskRad L x₀ p₀))) := by
          filter_upwards [hV_open.mem_nhds hz₀V] with z ⟨hzt, hzc, hzp0, hzball⟩
          rw [extendRiemannSectionFun_pos L h hh_smooth hh_pos hh_trans hh_curv
            x₀ m s i z ⟨hzt, hzc⟩]
          let x : connectedComponent x₀ := ⟨(L.chart i).symm z, hzc⟩
          have hx_p0 : x ∈ (B.chart p₀).source := ⟨hzp0, hzball⟩
          have hx_x : x ∈ (B.chart x).source := B.mem_source x
          have hcoc := s.property.2 p₀ x x hx_p0 hx_x
          rw [B.center_eq x, riemannAdjTrans_mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv
            x₀ m p₀ x x hx_p0 hx_x] at hcoc
          have hr_x : (diskRad L x₀ x : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ x).ne'
          have hcoc2 : (diskRad L x₀ x : ℂ)⁻¹ * s.val x 0 =
              adjointTransition L m p₀.1 x.1 x.1 *
                ((diskRad L x₀ p₀ : ℂ)⁻¹ * s.val p₀ (B.chart p₀ x)) := by
            rw [hcoc]; field_simp [hr_x]; rfl
          change adjointTransition L m x.1 i x.1 * ((diskRad L x₀ x : ℂ)⁻¹ * s.val x 0) = _
          rw [hcoc2, ← mul_assoc,
            adjointTransition_comp L m p₀.1 x.1 i x.1 hzp0 (L.mem_source x.1)
              ((L.chart i).map_target hzt)]
          rfl
        rw [analyticAt_congr heq]
        have hadj := adjointTransition_holo L m p₀.1 i z₀ ⟨hz₀, L.mem_source p₀.1⟩
        have hcoord_ana : AnalyticAt ℂ (fun z =>
            (e1CLE (L.chart p₀.1 ((L.chart i).symm z)) - e1CLE (L.chart p₀.1 p₀.1)) /
              diskRad L x₀ p₀) z₀ := by
          have hw := chart_transition_holo_1D L p₀.1 i (e1CLE z₀)
            ⟨z₀, ⟨hz₀, L.mem_source p₀.1⟩, rfl⟩
          have h1 : AnalyticAt ℂ (fun z => e1CLE (L.chart p₀.1 ((L.chart i).symm z))) z₀ := by
            have heq_c : (fun z => e1CLE (L.chart p₀.1 ((L.chart i).symm z))) =
                (e1CLE ∘ (L.chart p₀.1 ∘ (L.chart i).symm) ∘ e1CLE.symm) ∘ e1CLE := by
              ext z; simp
            rw [heq_c]
            exact AnalyticAt.comp (g := e1CLE ∘ (L.chart p₀.1 ∘ (L.chart i).symm) ∘ e1CLE.symm)
              (f := e1CLE) hw (e1CLE.analyticAt z₀)
          exact (h1.sub analyticAt_const).mul analyticAt_const
        have hs_ana := s.property.1 p₀ _ hz₀V.2.2.2
        exact hadj.mul (analyticAt_const.mul (AnalyticAt.comp (g := s.val p₀)
          (f := fun z => (e1CLE (L.chart p₀.1 ((L.chart i).symm z)) - e1CLE (L.chart p₀.1 p₀.1)) /
            diskRad L x₀ p₀) hs_ana hcoord_ana))
      · set V : Set (Coordinates 1) :=
          (L.chart i).target ∩ (L.chart i).symm ⁻¹' (connectedComponent x₀)ᶜ
        have hV_open : IsOpen V := (L.chart i).isOpen_inter_preimage_symm hC.1.isOpen_compl
        have hz₀V : z₀ ∈ V := ⟨hz₀, hx₀C⟩
        have heq : extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i =ᶠ[𝓝 z₀]
            (fun _ => 0) := by
          filter_upwards [hV_open.mem_nhds hz₀V] with z hzV
          exact extendRiemannSectionFun_neg L h hh_smooth hh_pos hh_trans hh_curv
            x₀ m s i z (fun h => hzV.2 h.2)
        rw [analyticAt_congr heq]
        exact analyticAt_const
    · intro i j x hi hj
      have hzi : L.chart i x ∈ (L.chart i).target := (L.chart i).map_source hi
      have hzj : L.chart j x ∈ (L.chart j).target := (L.chart j).map_source hj
      by_cases hxC : x ∈ connectedComponent x₀
      · have hci : (L.chart i).symm (L.chart i x) ∈ connectedComponent x₀ := by
          rwa [(L.chart i).left_inv hi]
        have hcj : (L.chart j).symm (L.chart j x) ∈ connectedComponent x₀ := by
          rwa [(L.chart j).left_inv hj]
        rw [extendRiemannSectionFun_pos L h hh_smooth hh_pos hh_trans hh_curv x₀ m s j _ ⟨hzj, hcj⟩,
          extendRiemannSectionFun_pos L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i _ ⟨hzi, hci⟩]
        have heqx : (⟨(L.chart i).symm (L.chart i x), hci⟩ : connectedComponent x₀) = ⟨x, hxC⟩ :=
          Subtype.ext ((L.chart i).left_inv hi)
        have heqy : (⟨(L.chart j).symm (L.chart j x), hcj⟩ : connectedComponent x₀) = ⟨x, hxC⟩ :=
          Subtype.ext ((L.chart j).left_inv hj)
        rw [heqx, heqy]
        simp only [(L.chart i).left_inv hi, (L.chart j).left_inv hj]
        rw [← adjointTransition_comp L m x i j x (L.mem_source x) hi hj]
        ring
      · have hci : ¬ ((L.chart i).symm (L.chart i x) ∈ connectedComponent x₀) := by
          rwa [(L.chart i).left_inv hi]
        have hcj : ¬ ((L.chart j).symm (L.chart j x) ∈ connectedComponent x₀) := by
          rwa [(L.chart j).left_inv hj]
        rw [extendRiemannSectionFun_neg L h hh_smooth hh_pos hh_trans hh_curv x₀ m s j _
            (not_and_of_not_right _ hcj),
          extendRiemannSectionFun_neg L h hh_smooth hh_pos hh_trans hh_curv x₀ m s i _
            (not_and_of_not_right _ hci), mul_zero]⟩

lemma extendRiemannSection_eval_same (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (p : connectedComponent x₀) :
    (extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv x₀ m s).val p.1
      (L.chart p.1 p.1) = (diskRad L x₀ p : ℂ)⁻¹ * s.val p 0 := by
  have hzt : L.chart p.1 p.1 ∈ (L.chart p.1).target :=
    (L.chart p.1).map_source (L.mem_source p.1)
  have hzc : (L.chart p.1).symm (L.chart p.1 p.1) ∈ connectedComponent x₀ := by
    rw [(L.chart p.1).left_inv (L.mem_source p.1)]; exact p.2
  change extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s p.1 _ = _
  rw [extendRiemannSectionFun_pos L h hh_smooth hh_pos hh_trans hh_curv x₀ m s p.1 _ ⟨hzt, hzc⟩]
  have heq : (⟨(L.chart p.1).symm (L.chart p.1 p.1), hzc⟩ : connectedComponent x₀) = p :=
    Subtype.ext ((L.chart p.1).left_inv (L.mem_source p.1))
  rw [heq, (L.chart p.1).left_inv (L.mem_source p.1),
    adjointTransition_self L m p.1 p.1 (L.mem_source p.1), one_mul]

lemma extendRiemannSection_eval_other (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (y : M) (hy : y ∉ connectedComponent x₀) :
    (extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv x₀ m s).val y
      (L.chart y y) = 0 := by
  have hzc : ¬ ((L.chart y).symm (L.chart y y) ∈ connectedComponent x₀) := by
    rwa [(L.chart y).left_inv (L.mem_source y)]
  exact extendRiemannSectionFun_neg L h hh_smooth hh_pos hh_trans hh_curv x₀ m s y _
    (not_and_of_not_right _ hzc)

lemma extendRiemannSection_fderiv_self (L : HolomorphicLineBundle 1 M)
    (h : M → Coordinates 1 → ℝ)
    (hh_smooth : ∀ i, ContDiffOn ℝ ∞ (h i) (L.chart i).target)
    (hh_pos : ∀ i z, z ∈ (L.chart i).target → 0 < h i z)
    (hh_trans : ∀ i j x, x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      h i (L.chart i x) = ‖L.transition i j x‖ ^ 2 * h j (L.chart j x))
    (hh_curv : ∀ i z, z ∈ (L.chart i).target → ∀ v ≠ 0, 0 < curvature (h i) z v)
    (x₀ : M) (m : ℕ)
    (s : RiemannSection (mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀) m)
    (p : connectedComponent x₀) (v : Coordinates 1) :
    fderiv ℂ ((extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv x₀ m s).val p.1)
      (L.chart p.1 p.1) v =
      (diskRad L x₀ p : ℂ)⁻¹ ^ 2 * deriv (s.val p) 0 * e1CLE v := by
  let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x₀
  have hC := isClopen_connectedComponent_of_charted L x₀
  set V : Set (Coordinates 1) :=
    ((L.chart p.1).target ∩ (L.chart p.1).symm ⁻¹' connectedComponent x₀) ∩
      ((fun z : Coordinates 1 => (e1CLE z - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p) ⁻¹'
        Metric.ball (0 : ℂ) 4)
  have hV_open : IsOpen V :=
    ((L.chart p.1).isOpen_inter_preimage_symm hC.2).inter
      (isOpen_ball.preimage (by fun_prop))
  have hzpV : L.chart p.1 p.1 ∈ V :=
    ⟨⟨(L.chart p.1).map_source (L.mem_source p.1),
      Set.mem_preimage.mpr (by rw [(L.chart p.1).left_inv (L.mem_source p.1)]; exact p.2)⟩,
      by simp⟩
  have heq : extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s p.1
      =ᶠ[𝓝 (L.chart p.1 p.1)]
      (fun z => (diskRad L x₀ p : ℂ)⁻¹ *
        s.val p ((e1CLE z - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p)) := by
    filter_upwards [hV_open.mem_nhds hzpV] with z ⟨⟨hzt, hzc⟩, hzball⟩
    rw [extendRiemannSectionFun_pos L h hh_smooth hh_pos hh_trans hh_curv x₀ m s p.1 z ⟨hzt, hzc⟩]
    let x : connectedComponent x₀ := ⟨(L.chart p.1).symm z, hzc⟩
    have hx_p : x ∈ (B.chart p).source :=
      ⟨(L.chart p.1).map_target hzt,
        by simpa [x, (L.chart p.1).right_inv hzt] using hzball⟩
    have hcoc := s.property.2 p x x hx_p (B.mem_source x)
    rw [B.center_eq x, riemannAdjTrans_mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv
      x₀ m p x x hx_p (B.mem_source x)] at hcoc
    have hr_x : (diskRad L x₀ x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ x).ne'
    have hcoc2 : (diskRad L x₀ x : ℂ)⁻¹ * s.val x 0 =
        adjointTransition L m p.1 x.1 x.1 *
          ((diskRad L x₀ p : ℂ)⁻¹ * s.val p (B.chart p x)) := by
      rw [hcoc]; field_simp [hr_x]; rfl
    change adjointTransition L m x.1 p.1 x.1 * ((diskRad L x₀ x : ℂ)⁻¹ * s.val x 0) = _
    rw [hcoc2, ← mul_assoc,
      adjointTransition_comp L m p.1 x.1 p.1 x.1 hx_p.1 (L.mem_source x.1) hx_p.1,
      adjointTransition_self L m p.1 x.1 hx_p.1, one_mul]
    simp [B, mkRiemannBundle, mkDiskChart, x, (L.chart p.1).right_inv hzt]
  change fderiv ℂ (extendRiemannSectionFun L h hh_smooth hh_pos hh_trans hh_curv x₀ m s p.1)
    (L.chart p.1 p.1) v = _
  rw [heq.fderiv_eq]
  have hs_diff : HasDerivAt (s.val p) (deriv (s.val p) 0) 0 :=
    (s.property.1 p 0 (mem_ball_self (by norm_num))).differentiableAt.hasDerivAt
  have hlin : HasFDerivAt
      (fun z : Coordinates 1 => (e1CLE z - e1CLE (L.chart p.1 p.1)) * (diskRad L x₀ p : ℂ)⁻¹)
      ((diskRad L x₀ p : ℂ)⁻¹ • e1CLE.toContinuousLinearMap) (L.chart p.1 p.1) := by
    simpa [smul_eq_mul, mul_comm] using
      (e1CLE.hasFDerivAt.sub_const (e1CLE (L.chart p.1 p.1))).mul_const (diskRad L x₀ p : ℂ)⁻¹
  have hcomp : HasFDerivAt
      (fun z : Coordinates 1 => (diskRad L x₀ p : ℂ)⁻¹ *
        s.val p ((e1CLE z - e1CLE (L.chart p.1 p.1)) / diskRad L x₀ p))
      ((diskRad L x₀ p : ℂ)⁻¹ •
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (s.val p) 0)).comp
          ((diskRad L x₀ p : ℂ)⁻¹ • e1CLE.toContinuousLinearMap))) (L.chart p.1 p.1) := by
    simp_rw [div_eq_mul_inv]
    have h1 : HasFDerivAt (s.val p)
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv (s.val p) 0))
        ((e1CLE (L.chart p.1 p.1) - e1CLE (L.chart p.1 p.1)) * (diskRad L x₀ p : ℂ)⁻¹) := by
      simpa using hs_diff.hasFDerivAt
    exact (h1.comp (L.chart p.1 p.1) hlin).const_mul (diskRad L x₀ p : ℂ)⁻¹
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  ring

theorem reduce_H1_to_riemannBundle
    (h_eval : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [Nonempty X] (B : RiemannBundle X) (m : ℕ), 2 ≤ m →
      ∀ x : X, ∃ s : RiemannSection B m, s.val x 0 ≠ 0)
    (h_sep : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [Nonempty X] (B : RiemannBundle X) (m : ℕ), 3 ≤ m →
      ∀ x y : X, x ≠ y → ∃ s : RiemannSection B m, s.val x 0 = 0 ∧ s.val y 0 ≠ 0)
    (h_jet : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ConnectedSpace X] [Nonempty X] (B : RiemannBundle X) (m : ℕ), 3 ≤ m →
      ∀ x : X, ∃ s : RiemannSection B m, s.val x 0 = 0 ∧ deriv (s.val x) 0 ≠ 0) :
    OMA.R_wp_fujita_conjecture_R2.H1 := by
  intro M _ _ _ _ _ L ⟨h, hh_smooth, hh_pos, hh_trans, hh_curv⟩ m
  have hspan (hm : 2 ≤ m) : SpannedBySections L (adjointTransition L m) := by
    intro x
    let C := connectedComponent x
    have hC := isClopen_connectedComponent_of_charted L x
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.isCompact
    have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
    have : Nonempty C := ⟨⟨x, mem_connectedComponent⟩⟩
    let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x
    obtain ⟨s, hs⟩ := h_eval C B m hm ⟨x, mem_connectedComponent⟩
    refine ⟨extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv x m s, ?_⟩
    rw [extendRiemannSection_eval_same L h hh_smooth hh_pos hh_trans hh_curv
      x m s ⟨x, mem_connectedComponent⟩]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (diskRad_pos L x ⟨x, mem_connectedComponent⟩).ne')) hs
  refine ⟨hspan, fun hm => ⟨hspan (by omega), ?_, ?_⟩⟩
  · intro x y hxy
    by_cases hsame : x ∈ connectedComponent y
    · let C := connectedComponent y
      have hC := isClopen_connectedComponent_of_charted L y
      have : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.isCompact
      have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
      have : Nonempty C := ⟨⟨y, mem_connectedComponent⟩⟩
      let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv y
      have hxy' : (⟨x, hsame⟩ : C) ≠ ⟨y, mem_connectedComponent⟩ :=
        fun heq => hxy (congrArg Subtype.val heq)
      obtain ⟨s, hsx, hsy⟩ := h_sep C B m hm ⟨x, hsame⟩ ⟨y, mem_connectedComponent⟩ hxy'
      refine ⟨extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv y m s, ?_, ?_⟩
      · rw [extendRiemannSection_eval_same L h hh_smooth hh_pos hh_trans hh_curv
          y m s ⟨x, hsame⟩, hsx, mul_zero]
      · rw [extendRiemannSection_eval_same L h hh_smooth hh_pos hh_trans hh_curv
          y m s ⟨y, mem_connectedComponent⟩]
        exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (diskRad_pos L y ⟨y, mem_connectedComponent⟩).ne')) hsy
    · let C := connectedComponent y
      have hC := isClopen_connectedComponent_of_charted L y
      have : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.isCompact
      have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
      have : Nonempty C := ⟨⟨y, mem_connectedComponent⟩⟩
      let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv y
      obtain ⟨s, hsy⟩ := h_eval C B m (by omega) ⟨y, mem_connectedComponent⟩
      refine ⟨extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv y m s, ?_, ?_⟩
      · exact extendRiemannSection_eval_other L h hh_smooth hh_pos hh_trans hh_curv
          y m s x hsame
      · rw [extendRiemannSection_eval_same L h hh_smooth hh_pos hh_trans hh_curv
          y m s ⟨y, mem_connectedComponent⟩]
        exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (diskRad_pos L y ⟨y, mem_connectedComponent⟩).ne')) hsy
  · intro x v hv
    let C := connectedComponent x
    have hC := isClopen_connectedComponent_of_charted L x
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.isCompact
    have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
    have : Nonempty C := ⟨⟨x, mem_connectedComponent⟩⟩
    let B := mkRiemannBundle L h hh_smooth hh_pos hh_trans hh_curv x
    obtain ⟨s, hs0, hsd⟩ := h_jet C B m hm ⟨x, mem_connectedComponent⟩
    refine ⟨extendRiemannSection L h hh_smooth hh_pos hh_trans hh_curv x m s, ?_, ?_⟩
    · rw [extendRiemannSection_eval_same L h hh_smooth hh_pos hh_trans hh_curv
        x m s ⟨x, mem_connectedComponent⟩, hs0, mul_zero]
    · rw [extendRiemannSection_fderiv_self L h hh_smooth hh_pos hh_trans hh_curv
        x m s ⟨x, mem_connectedComponent⟩ v]
      have hr : (diskRad L x ⟨x, mem_connectedComponent⟩ : ℂ)⁻¹ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (diskRad_pos L x ⟨x, mem_connectedComponent⟩).ne'))
      have hv1 : e1CLE v ≠ 0 := fun h0 => hv (e1CLE.injective (by simpa using h0))
      exact mul_ne_zero (mul_ne_zero hr hsd) hv1

end ComponentBundle

/-! ### Part 0C: Finite Atlas Cover, Partition of Unity, Invariant Integration, and Global Stokes -/

structure AtlasCover {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) where
  N : ℕ
  pts : Fin N → X
  cover_ball1 : ∀ x : X, ∃ k : Fin N,
    x ∈ (B.chart (pts k)).source ∧ B.chart (pts k) x ∈ Metric.ball 0 1
  ρ : Fin N → X → ℝ
  ρ_nonneg : ∀ k x, 0 ≤ ρ k x
  ρ_le_one : ∀ k x, ρ k x ≤ 1
  ρ_sum : ∀ x, ∑ k : Fin N, ρ k x = 1
  ρ_supp : ∀ k x, x ∉ (B.chart (pts k)).symm '' Metric.closedBall 0 2 → ρ k x = 0
  ρ_smooth : ∀ k p, ContDiffOn ℝ ∞ (ρ k ∘ (B.chart p).symm) (Metric.ball 0 4)

lemma chart_symm_closedBall_isCompact {X : Type*} [TopologicalSpace X]
    (B : RiemannBundle X) (p : X) {r : ℝ} (hr : r < 4) :
    IsCompact ((B.chart p).symm '' Metric.closedBall 0 r) := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ (B.chart p).target := by
    rw [B.target_eq p]
    exact closedBall_subset_ball hr
  exact (isCompact_closedBall 0 r).image_of_continuousOn ((B.chart p).continuousOn_symm.mono hsub)

lemma mem_chart_symm_closedBall_iff {X : Type*} [TopologicalSpace X]
    (B : RiemannBundle X) (p : X) {r : ℝ} (hr : r < 4) (x : X) :
    x ∈ (B.chart p).symm '' Metric.closedBall 0 r ↔
      x ∈ (B.chart p).source ∧ B.chart p x ∈ Metric.closedBall 0 r := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ (B.chart p).target := by
    rw [B.target_eq p]
    exact closedBall_subset_ball hr
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(B.chart p).map_target (hsub hz), by rwa [(B.chart p).right_inv (hsub hz)]⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨B.chart p x, hx2, (B.chart p).left_inv hx1⟩

lemma exists_atlasCover {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (B : RiemannBundle X) : Nonempty (AtlasCover B) := by
  classical
  have hopen (p : X) : IsOpen ((B.chart p).source ∩ B.chart p ⁻¹' Metric.ball 0 1) :=
    (B.chart p).isOpen_inter_preimage isOpen_ball
  have hcov : (Set.univ : Set X) ⊆ ⋃ p : X, ((B.chart p).source ∩ B.chart p ⁻¹' Metric.ball 0 1) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, B.mem_source x, by simp [B.center_eq x]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  let N := s.card
  let eqv : Fin N ≃ s := s.equivFin.symm
  let pts : Fin N → X := fun k => (eqv k).1
  let b0 : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : Fin N → X → ℝ := fun k x =>
    if x ∈ (B.chart (pts k)).source then b0 (B.chart (pts k) x) else 0
  have hη_nonneg (k : Fin N) (x : X) : 0 ≤ η k x := by
    dsimp only [η]
    split_ifs
    · exact b0.nonneg
    · exact le_rfl
  have hη_supp (k : Fin N) (x : X)
      (hx : x ∉ (B.chart (pts k)).symm '' Metric.closedBall 0 2) : η k x = 0 := by
    dsimp only [η]
    split_ifs with hxs
    · apply b0.zero_of_le_dist
      rw [dist_zero_right]
      by_contra hlt
      have hlt' : ‖B.chart (pts k) x‖ < 2 := lt_of_not_ge hlt
      exact hx ((mem_chart_symm_closedBall_iff B (pts k) (by norm_num) x).mpr
        ⟨hxs, mem_closedBall_zero_iff.mpr hlt'.le⟩)
    · rfl
  have hη_smooth (k : Fin N) (p : X) :
      ContDiffOn ℝ ∞ (η k ∘ (B.chart p).symm) (Metric.ball 0 4) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have hzt : z ∈ (B.chart p).target := by rwa [B.target_eq p]
    by_cases hxs : (B.chart p).symm z ∈ (B.chart (pts k)).source
    · have hU : IsOpen ((B.chart p).target ∩ (B.chart p).symm ⁻¹' (B.chart (pts k)).source) :=
        B.isOpen_overlap (pts k) p
      have heq : (η k ∘ (B.chart p).symm) =ᶠ[𝓝 z]
          (b0 ∘ (B.chart (pts k) ∘ (B.chart p).symm)) := by
        filter_upwards [hU.mem_nhds ⟨hzt, hxs⟩] with z' hz'
        dsimp only [Function.comp_apply, η]
        exact if_pos hz'.2
      have hw : ContDiffAt ℝ ∞ (B.chart (pts k) ∘ (B.chart p).symm) z :=
        (B.coord_holo (pts k) p z ⟨hzt, hxs⟩).contDiffAt.restrict_scalars ℝ
      exact (b0.contDiff.contDiffAt.comp z hw).congr_of_eventuallyEq heq
    · set K := (B.chart (pts k)).symm '' Metric.closedBall 0 2
      have hK : IsClosed K := (chart_symm_closedBall_isCompact B (pts k) (by norm_num)).isClosed
      have hxK : (B.chart p).symm z ∉ K := fun hm =>
        hxs (((mem_chart_symm_closedBall_iff B (pts k) (by norm_num) _).mp hm).1)
      have hU : IsOpen ((B.chart p).target ∩ (B.chart p).symm ⁻¹' Kᶜ) :=
        (B.chart p).isOpen_inter_preimage_symm hK.isOpen_compl
      have heq : (η k ∘ (B.chart p).symm) =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with z' hz'
        exact hη_supp k ((B.chart p).symm z') hz'.2
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hsum_pos (x : X) : 0 < ∑ j : Fin N, η j x := by
    have hcov_x := hs (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hcov_x
    rcases hcov_x with ⟨p, hps, hxp1, hxp2⟩
    let k₀ : Fin N := eqv.symm ⟨p, hps⟩
    have hk₀ : pts k₀ = p := by simp [pts, k₀]
    have h1 : η k₀ x = 1 := by
      simp only [η, hk₀, if_pos hxp1]
      exact b0.one_of_mem_closedBall (ball_subset_closedBall hxp2)
    have hle : η k₀ x ≤ ∑ j : Fin N, η j x :=
      Finset.single_le_sum (fun j _ => hη_nonneg j x) (Finset.mem_univ k₀)
    linarith
  refine ⟨{
    N := N
    pts := pts
    cover_ball1 := fun x => by
      have hcov_x := hs (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at hcov_x
      rcases hcov_x with ⟨p, hps, hxp1, hxp2⟩
      refine ⟨eqv.symm ⟨p, hps⟩, ?_⟩
      simpa [pts] using And.intro hxp1 hxp2
    ρ := fun k x => η k x / ∑ j : Fin N, η j x
    ρ_nonneg := fun k x => div_nonneg (hη_nonneg k x) (hsum_pos x).le
    ρ_le_one := fun k x => (div_le_one (hsum_pos x)).mpr
      (Finset.single_le_sum (fun j _ => hη_nonneg j x) (Finset.mem_univ k))
    ρ_sum := fun x => by
      rw [← Finset.sum_div, div_self (hsum_pos x).ne']
    ρ_supp := fun k x hx => by simp [hη_supp k x hx]
    ρ_smooth := fun k p => by
      change ContDiffOn ℝ ∞ (fun z => (η k ∘ (B.chart p).symm) z /
        ∑ j : Fin N, (η j ∘ (B.chart p).symm) z) (Metric.ball 0 4)
      refine (hη_smooth k p).div (ContDiffOn.sum fun j _ => hη_smooth j p) ?_
      intro z _
      exact (hsum_pos ((B.chart p).symm z)).ne'
  }⟩

def intX {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : RiemannBundle X} (C : AtlasCover B) (F : X → ℂ → E) : E :=
  ∑ k : Fin C.N, ∫ z in Metric.ball (0 : ℂ) 3,
    C.ρ k ((B.chart (C.pts k)).symm z) • F (C.pts k) z

lemma integrableOn_ball3_of_continuousOn {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : RiemannBundle X}
    (C : AtlasCover B) (k : Fin C.N) {f : ℂ → E} (hf : ContinuousOn f (Metric.ball 0 4)) :
    IntegrableOn (fun z => C.ρ k ((B.chart (C.pts k)).symm z) • f z) (Metric.ball 0 3) := by
  classical
  let g : ℂ → E := fun z =>
    if z ∈ Metric.ball (0 : ℂ) 3 then C.ρ k ((B.chart (C.pts k)).symm z) • f z else 0
  have hsupp_cb : Function.support g ⊆ Metric.closedBall (0 : ℂ) 2 := by
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnb
    by_cases hz3 : z ∈ Metric.ball (0 : ℂ) 3
    · have hρ0 : C.ρ k ((B.chart (C.pts k)).symm z) = 0 := by
        apply C.ρ_supp k
        intro ⟨w, hw, hw_eq⟩
        have hz4 : z ∈ (B.chart (C.pts k)).target := by
          rw [B.target_eq]; exact ball_subset_ball (by norm_num) hz3
        have hw4 : w ∈ (B.chart (C.pts k)).target := by
          rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hw
        exact hnb ((B.chart (C.pts k)).symm.injOn hw4 hz4 hw_eq ▸ hw)
      exact hz (by dsimp only [g]; rw [if_pos hz3, hρ0, zero_smul])
    · exact hz (by dsimp only [g]; exact if_neg hz3)
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) hsupp_cb
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 3
    · have hρc : ContinuousAt (C.ρ k ∘ (B.chart (C.pts k)).symm) z₀ :=
        ((C.ρ_smooth k (C.pts k)).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz₀)))
      have hfc : ContinuousAt f z₀ :=
        hf.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz₀))
      refine (hρc.smul hfc).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      dsimp only [g]; exact (if_pos hz).symm
    · have hz₀_out : z₀ ∈ (Metric.closedBall (0 : ℂ) 2)ᶜ :=
        fun hm => hz₀ (closedBall_subset_ball (by norm_num) hm)
      have heq : g =ᶠ[𝓝 z₀] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz₀_out] with z hz
        exact Function.notMem_support.mp (fun h => hz (hsupp_cb h))
      exact continuousAt_const.congr heq.symm
  have hint : IntegrableOn g (Metric.ball 0 3) :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn
  exact hint.congr_fun (fun z hz => by dsimp only [g]; exact if_pos hz) measurableSet_ball

lemma intX_eq_chart_integral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : RiemannBundle X}
    (C : AtlasCover B) (p : X) (F : X → ℂ → E)
    (hcont : ∀ q, ContinuousOn (F q) (Metric.ball 0 4))
    (htrans : ∀ q z, z ∈ Metric.ball 0 4 → (B.chart q).symm z ∈ (B.chart p).source →
      F q z = ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 •
        F p (B.chart p ((B.chart q).symm z)))
    (hsupp : ∀ q z, z ∈ Metric.ball 0 4 →
      (B.chart q).symm z ∉ (B.chart p).symm '' Metric.closedBall 0 (5 / 2) → F q z = 0) :
    intX C F = ∫ w in Metric.ball (0 : ℂ) 3, F p w := by
  classical
  have hterm (k : Fin C.N) :
      ∫ z in Metric.ball (0 : ℂ) 3, C.ρ k ((B.chart (C.pts k)).symm z) • F (C.pts k) z =
        ∫ w in Metric.ball (0 : ℂ) 3, C.ρ k ((B.chart p).symm w) • F p w := by
    set q := C.pts k
    set U : Set ℂ := Metric.ball (0 : ℂ) 3 ∩
      (B.chart q).symm ⁻¹' ((B.chart p).source ∩ B.chart p ⁻¹' Metric.ball (0 : ℂ) 3)
    have hVp_open : IsOpen ((B.chart p).source ∩ B.chart p ⁻¹' Metric.ball (0 : ℂ) 3) :=
      (B.chart p).isOpen_inter_preimage isOpen_ball
    have hU_open : IsOpen U := by
      have hU_eq : U = Metric.ball (0 : ℂ) 3 ∩
          ((B.chart q).target ∩ (B.chart q).symm ⁻¹'
            ((B.chart p).source ∩ B.chart p ⁻¹' Metric.ball (0 : ℂ) 3)) := by
        ext z; simp only [U, Set.mem_inter_iff, B.target_eq q]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ball_subset_ball (by norm_num) h1, h2⟩,
          fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hU_eq]
      exact isOpen_ball.inter ((B.chart q).isOpen_inter_preimage_symm hVp_open)
    set f : ℂ → ℂ := B.chart p ∘ (B.chart q).symm
    have hf_inj : Set.InjOn f U := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have h₁t : z₁ ∈ (B.chart q).target := by
        rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz₁.1
      have h₂t : z₂ ∈ (B.chart q).target := by
        rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz₂.1
      have hx : (B.chart q).symm z₁ = (B.chart q).symm z₂ :=
        (B.chart p).injOn hz₁.2.1 hz₂.2.1 hfeq
      exact (B.chart q).symm.injOn h₁t h₂t hx
    have hf_deriv : ∀ z ∈ U, HasFDerivWithinAt f (fderiv ℝ f z) U z := by
      intro z hz
      have hzt : z ∈ (B.chart q).target := by
        rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz.1
      have hana := B.coord_holo p q z ⟨hzt, hz.2.1⟩
      exact hana.differentiableAt.real_of_complex.hasFDerivAt.hasFDerivWithinAt
    have hL : ∫ z in Metric.ball (0 : ℂ) 3, C.ρ k ((B.chart q).symm z) • F q z =
        ∫ z in U, C.ρ k ((B.chart q).symm z) • F q z := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℂ) 3)).nullMeasurableSet
        inter_subset_left ?_
      refine Filter.Eventually.of_forall fun z ⟨hz3, hzU⟩ => ?_
      have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz3
      have hnot : (B.chart q).symm z ∉ (B.chart p).symm '' Metric.closedBall 0 (5 / 2) := by
        intro hm
        have hm' := (mem_chart_symm_closedBall_iff B p (by norm_num) _).mp hm
        exact hzU ⟨hz3, hm'.1, closedBall_subset_ball (by norm_num) hm'.2⟩
      simp [hsupp q z hz4 hnot]
    set V : Set ℂ := Metric.ball (0 : ℂ) 3 ∩
      (B.chart p).symm ⁻¹' ((B.chart q).source ∩ B.chart q ⁻¹' Metric.ball (0 : ℂ) 3)
    have hV_open : IsOpen V := by
      have hVq_open : IsOpen ((B.chart q).source ∩ B.chart q ⁻¹' Metric.ball (0 : ℂ) 3) :=
        (B.chart q).isOpen_inter_preimage isOpen_ball
      have hV_eq : V = Metric.ball (0 : ℂ) 3 ∩
          ((B.chart p).target ∩ (B.chart p).symm ⁻¹'
            ((B.chart q).source ∩ B.chart q ⁻¹' Metric.ball (0 : ℂ) 3)) := by
        ext w; simp only [V, Set.mem_inter_iff, B.target_eq p]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ball_subset_ball (by norm_num) h1, h2⟩,
          fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hV_eq]
      exact isOpen_ball.inter ((B.chart p).isOpen_inter_preimage_symm hVq_open)
    have himg : f '' U = V := by
      ext w
      constructor
      · rintro ⟨z, ⟨hz3, hxp, hwp3⟩, rfl⟩
        have hzt : z ∈ (B.chart q).target := by
          rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz3
        refine ⟨hwp3, ?_⟩
        simp only [Set.mem_preimage, f, Function.comp_apply, (B.chart p).left_inv hxp]
        exact ⟨(B.chart q).map_target hzt,
          Set.mem_preimage.mpr (by rwa [(B.chart q).right_inv hzt])⟩
      · rintro ⟨hw3, hxq, hzq3⟩
        have hwt : w ∈ (B.chart p).target := by
          rw [B.target_eq p]; exact ball_subset_ball (by norm_num) hw3
        refine ⟨B.chart q ((B.chart p).symm w), ⟨hzq3, ?_⟩, ?_⟩
        · simp only [Set.mem_preimage, (B.chart q).left_inv hxq]
          exact ⟨(B.chart p).map_target hwt,
            Set.mem_preimage.mpr (by rwa [(B.chart p).right_inv hwt])⟩
        · simp [f, (B.chart q).left_inv hxq, (B.chart p).right_inv hwt]
    have hR : ∫ w in Metric.ball (0 : ℂ) 3, C.ρ k ((B.chart p).symm w) • F p w =
        ∫ w in f '' U, C.ρ k ((B.chart p).symm w) • F p w := by
      rw [himg]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℂ) 3)).nullMeasurableSet
        inter_subset_left ?_
      refine Filter.Eventually.of_forall fun w ⟨hw3, hwV⟩ => ?_
      have hnot : (B.chart p).symm w ∉ (B.chart q).symm '' Metric.closedBall 0 2 := by
        intro hm
        have hm' := (mem_chart_symm_closedBall_iff B q (by norm_num) _).mp hm
        exact hwV ⟨hw3, hm'.1, closedBall_subset_ball (by norm_num) hm'.2⟩
      simp [C.ρ_supp k _ hnot]
    rw [hL, hR,
      integral_image_eq_integral_abs_det_fderiv_smul volume hU_open.measurableSet hf_deriv hf_inj]
    refine setIntegral_congr_fun hU_open.measurableSet fun z hz => ?_
    have hzt : z ∈ (B.chart q).target := by
      rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz.1
    have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz.1
    have hana := B.coord_holo p q z ⟨hzt, hz.2.1⟩
    rw [det_fderiv_real_of_differentiableAt hana.differentiableAt, abs_of_nonneg (sq_nonneg _),
      htrans q z hz4 hz.2.1]
    simp only [f, Function.comp_apply, (B.chart p).left_inv hz.2.1]
    rw [smul_comm]
  have hF_int : IntegrableOn (F p) (Metric.ball 0 3) := by
    let g : ℂ → E := fun w => if w ∈ Metric.ball (0 : ℂ) 3 then F p w else 0
    have hsupp_cb : Function.support g ⊆ Metric.closedBall (0 : ℂ) (5 / 2) := by
      intro w hw
      rw [Function.mem_support] at hw
      by_contra hnb
      by_cases hw3 : w ∈ Metric.ball (0 : ℂ) 3
      · have hw4 : w ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hw3
        have hwt : w ∈ (B.chart p).target := by rwa [B.target_eq p]
        have hnot : (B.chart p).symm w ∉ (B.chart p).symm '' Metric.closedBall 0 (5 / 2) := by
          intro ⟨u, hu, heq⟩
          have hut : u ∈ (B.chart p).target := by
            rw [B.target_eq p]; exact closedBall_subset_ball (by norm_num) hu
          exact hnb ((B.chart p).symm.injOn hut hwt heq ▸ hu)
        exact hw (by dsimp only [g]; rw [if_pos hw3, hsupp p w hw4 hnot])
      · exact hw (by dsimp only [g]; exact if_neg hw3)
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) (5 / 2)) hsupp_cb
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro w₀
      by_cases hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 3
      · refine ((hcont p).continuousAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hw₀))).congr ?_
        filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
        dsimp only [g]; exact (if_pos hw).symm
      · have hw₀_out : w₀ ∈ (Metric.closedBall (0 : ℂ) (5 / 2))ᶜ :=
          fun hm => hw₀ (closedBall_subset_ball (by norm_num) hm)
        have heq : g =ᶠ[𝓝 w₀] (fun _ => 0) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw₀_out] with w hw
          exact Function.notMem_support.mp (fun h => hw (hsupp_cb h))
        exact continuousAt_const.congr heq.symm
    exact (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn.congr_fun
      (fun w hw => by dsimp only [g]; exact if_pos hw) measurableSet_ball
  unfold intX
  simp_rw [hterm]
  have h_each_int : ∀ k : Fin C.N,
      IntegrableOn (fun w => C.ρ k ((B.chart p).symm w) • F p w) (Metric.ball 0 3) := by
    intro k
    have hmeas : AEStronglyMeasurable
        (fun w => C.ρ k ((B.chart p).symm w) • F p w)
        (volume.restrict (Metric.ball (0 : ℂ) 3)) :=
      ((C.ρ_smooth k p).continuousOn.mono (ball_subset_ball (by norm_num))).aestronglyMeasurable
        measurableSet_ball |>.smul hF_int.aestronglyMeasurable
    refine Integrable.mono' hF_int.norm hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w _
    rw [norm_smul, Real.norm_of_nonneg (C.ρ_nonneg k _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (C.ρ_le_one k _)
  rw [← integral_finsetSum Finset.univ (fun k _ => h_each_int k)]
  refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
  rw [← Finset.sum_smul, C.ρ_sum, one_smul]

def IsSmoothOneForm {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : RiemannBundle X) (P Q : X → ℂ → E) : Prop :=
  (∀ p, ContDiffOn ℝ 1 (P p) (Metric.ball 0 4) ∧ ContDiffOn ℝ 1 (Q p) (Metric.ball 0 4)) ∧
  (∀ p q z, z ∈ Metric.ball 0 4 → (B.chart q).symm z ∈ (B.chart p).source →
    P q z = (deriv (B.chart p ∘ (B.chart q).symm) z).re •
        P p (B.chart p ((B.chart q).symm z)) +
      (deriv (B.chart p ∘ (B.chart q).symm) z).im •
        Q p (B.chart p ((B.chart q).symm z)) ∧
    Q q z = -(deriv (B.chart p ∘ (B.chart q).symm) z).im •
        P p (B.chart p ((B.chart q).symm z)) +
      (deriv (B.chart p ∘ (B.chart q).symm) z).re •
        Q p (B.chart p ((B.chart q).symm z)))

def curlForm {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : X → ℂ → E) (p : X) (z : ℂ) : E :=
  px (Q p) z - py (P p) z

lemma integral_ball3_curl_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P Q : ℂ → E}
    (hP : ContDiffOn ℝ 1 P (Metric.ball 0 4))
    (hQ : ContDiffOn ℝ 1 Q (Metric.ball 0 4))
    (hsupp : ∀ z ∈ Metric.ball (0 : ℂ) 4, z ∉ Metric.closedBall 0 (5 / 2) → P z = 0 ∧ Q z = 0) :
    ∫ z in Metric.ball (0 : ℂ) 3, (px Q z - py P z) = 0 := by
  classical
  let P0 : ℂ → E := fun z => if z ∈ Metric.ball (0 : ℂ) 4 then P z else 0
  let Q0 : ℂ → E := fun z => if z ∈ Metric.ball (0 : ℂ) 4 then Q z else 0
  have hP0_cd : ContDiff ℝ 1 P0 := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 4
    · refine (hP.contDiffAt (isOpen_ball.mem_nhds hz₀)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      dsimp only [P0]; exact if_pos hz
    · have hz_out : z₀ ∈ (Metric.closedBall (0 : ℂ) (5 / 2))ᶜ :=
        fun hm => hz₀ (closedBall_subset_ball (by norm_num) hm)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with z hz
      by_cases hz4 : z ∈ Metric.ball (0 : ℂ) 4
      · dsimp only [P0]; rw [if_pos hz4, (hsupp z hz4 hz).1]
      · dsimp only [P0]; exact if_neg hz4
  have hQ0_cd : ContDiff ℝ 1 Q0 := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 4
    · refine (hQ.contDiffAt (isOpen_ball.mem_nhds hz₀)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
      dsimp only [Q0]; exact if_pos hz
    · have hz_out : z₀ ∈ (Metric.closedBall (0 : ℂ) (5 / 2))ᶜ :=
        fun hm => hz₀ (closedBall_subset_ball (by norm_num) hm)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with z hz
      by_cases hz4 : z ∈ Metric.ball (0 : ℂ) 4
      · dsimp only [Q0]; rw [if_pos hz4, (hsupp z hz4 hz).2]
      · dsimp only [Q0]; exact if_neg hz4
  have hzero_out (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) (5 / 2)) :
      P0 z = 0 ∧ Q0 z = 0 := by
    by_cases hz4 : z ∈ Metric.ball (0 : ℂ) 4
    · dsimp only [P0, Q0]
      rw [if_pos hz4, if_pos hz4, (hsupp z hz4 hz).1, (hsupp z hz4 hz).2]
      exact ⟨rfl, rfl⟩
    · dsimp only [P0, Q0]; rw [if_neg hz4, if_neg hz4]; exact ⟨rfl, rfl⟩
  have hpxQ0_cb : Function.support (px Q0) ⊆ Metric.closedBall (0 : ℂ) (5 / 2) := by
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnb
    have heq : Q0 =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnb] with w hw
      exact (hzero_out w hw).2
    exact hz (by rw [px_congr_nhds heq]; simp [px])
  have hpyP0_cb : Function.support (py P0) ⊆ Metric.closedBall (0 : ℂ) (5 / 2) := by
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnb
    have heq : P0 =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnb] with w hw
      exact (hzero_out w hw).1
    exact hz (by rw [py_congr_nhds heq]; simp [py])
  have hpxQ0_supp : HasCompactSupport (px Q0) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (5 / 2)) hpxQ0_cb
  have hpyP0_supp : HasCompactSupport (py P0) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (5 / 2)) hpyP0_cb
  have hpxQ0_cont : Continuous (px Q0) :=
    (ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.comp (hQ0_cd.continuous_fderiv one_ne_zero)
  have hpyP0_cont : Continuous (py P0) :=
    (ContinuousLinearMap.apply ℝ E Complex.I).continuous.comp (hP0_cd.continuous_fderiv one_ne_zero)
  have hpx_int : Integrable (px Q0) := hpxQ0_cont.integrable_of_hasCompactSupport hpxQ0_supp
  have hpy_int : Integrable (py P0) := hpyP0_cont.integrable_of_hasCompactSupport hpyP0_supp
  have heq_ball : ∫ z in Metric.ball (0 : ℂ) 3, (px Q z - py P z) =
      ∫ z : ℂ, (px Q0 z - py P0 z) := by
    have h1 : ∫ z in Metric.ball (0 : ℂ) 3, (px Q z - py P z) =
        ∫ z in Metric.ball (0 : ℂ) 3, (px Q0 z - py P0 z) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz
      have heqP : P =ᶠ[𝓝 z] P0 := by
        filter_upwards [isOpen_ball.mem_nhds hz4] with w hw
        dsimp only [P0]; exact (if_pos hw).symm
      have heqQ : Q =ᶠ[𝓝 z] Q0 := by
        filter_upwards [isOpen_ball.mem_nhds hz4] with w hw
        dsimp only [Q0]; exact (if_pos hw).symm
      rw [px_congr_nhds heqQ, py_congr_nhds heqP]
    rw [h1]
    conv_rhs => rw [← setIntegral_univ]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Filter.Eventually.of_forall fun z ⟨_, hz3⟩ => ?_)
    have hnb : z ∉ Metric.closedBall (0 : ℂ) (5 / 2) :=
      fun hm => hz3 (closedBall_subset_ball (by norm_num) hm)
    have hx0 := Function.notMem_support.mp (fun hm => hnb (hpxQ0_cb hm))
    have hy0 := Function.notMem_support.mp (fun hm => hnb (hpyP0_cb hm))
    simp [hx0, hy0]
  rw [heq_ball, integral_sub hpx_int hpy_int]
  have h_int_px : ∫ z : ℂ, px Q0 z = 0 := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      measurableEquivRealProd.symm.measurableEmbedding]
    have hprod_int : Integrable (fun p : ℝ × ℝ => px Q0 ⟨p.1, p.2⟩) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        measurableEquivRealProd.symm.measurableEmbedding).mpr hpx_int
    change ∫ p : ℝ × ℝ, px Q0 ⟨p.1, p.2⟩ = 0
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int,
      MeasureTheory.integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Pi.zero_apply]
    have h_ioc : ∫ x : ℝ, px Q0 ⟨x, y⟩ = ∫ x in Set.Ioc (-3 : ℝ) 3, px Q0 ⟨x, y⟩ := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Filter.Eventually.of_forall fun x ⟨_, hx⟩ => ?_)
      apply Function.notMem_support.mp
      intro hm
      have hcb := hpxQ0_cb hm
      rw [mem_closedBall_zero_iff] at hcb
      have habs : |x| ≤ 5 / 2 := (Complex.abs_re_le_norm ⟨x, y⟩).trans hcb
      rw [abs_le] at habs
      exact hx ⟨by linarith, by linarith⟩
    rw [h_ioc, ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Q0 ⟨x, y⟩) (f' := fun x : ℝ => px Q0 ⟨x, y⟩) (a := -3) (b := 3)
      (fun x _ => hasDerivAt_px (hQ0_cd.differentiable one_ne_zero ⟨x, y⟩))
      ((hpxQ0_cont.comp (by simp_rw [mk_eq_add_mul_I]; fun_prop :
        Continuous fun x : ℝ => (⟨x, y⟩ : ℂ))).intervalIntegrable _ _)
    rw [hftc]
    have h3 : (⟨3, y⟩ : ℂ) ∉ Metric.closedBall 0 (5 / 2) := by
      intro hm; rw [mem_closedBall_zero_iff] at hm
      have := (Complex.abs_re_le_norm ⟨3, y⟩).trans hm
      norm_num at this
    have hm3 : (⟨-3, y⟩ : ℂ) ∉ Metric.closedBall 0 (5 / 2) := by
      intro hm; rw [mem_closedBall_zero_iff] at hm
      have := (Complex.abs_re_le_norm ⟨-3, y⟩).trans hm
      norm_num at this
    rw [(hzero_out _ h3).2, (hzero_out _ hm3).2, sub_self]
  have h_int_py : ∫ z : ℂ, py P0 z = 0 := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp
      measurableEquivRealProd.symm.measurableEmbedding]
    have hprod_int : Integrable (fun p : ℝ × ℝ => py P0 ⟨p.1, p.2⟩) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        measurableEquivRealProd.symm.measurableEmbedding).mpr hpy_int
    change ∫ p : ℝ × ℝ, py P0 ⟨p.1, p.2⟩ = 0
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.zero_apply]
    have h_ioc : ∫ y : ℝ, py P0 ⟨x, y⟩ = ∫ y in Set.Ioc (-3 : ℝ) 3, py P0 ⟨x, y⟩ := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Filter.Eventually.of_forall fun y ⟨_, hy⟩ => ?_)
      apply Function.notMem_support.mp
      intro hm
      have hcb := hpyP0_cb hm
      rw [mem_closedBall_zero_iff] at hcb
      have habs : |y| ≤ 5 / 2 := (Complex.abs_im_le_norm ⟨x, y⟩).trans hcb
      rw [abs_le] at habs
      exact hy ⟨by linarith, by linarith⟩
    rw [h_ioc, ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => P0 ⟨x, y⟩) (f' := fun y : ℝ => py P0 ⟨x, y⟩) (a := -3) (b := 3)
      (fun y _ => hasDerivAt_py (hP0_cd.differentiable one_ne_zero ⟨x, y⟩))
      ((hpyP0_cont.comp (by simp_rw [mk_eq_add_mul_I]; fun_prop :
        Continuous fun y : ℝ => (⟨x, y⟩ : ℂ))).intervalIntegrable _ _)
    rw [hftc]
    have h3 : (⟨x, 3⟩ : ℂ) ∉ Metric.closedBall 0 (5 / 2) := by
      intro hm; rw [mem_closedBall_zero_iff] at hm
      have := (Complex.abs_im_le_norm ⟨x, 3⟩).trans hm
      norm_num at this
    have hm3 : (⟨x, -3⟩ : ℂ) ∉ Metric.closedBall 0 (5 / 2) := by
      intro hm; rw [mem_closedBall_zero_iff] at hm
      have := (Complex.abs_im_le_norm ⟨x, -3⟩).trans hm
      norm_num at this
    rw [(hzero_out _ h3).1, (hzero_out _ hm3).1, sub_self]
  rw [h_int_px, h_int_py, sub_zero]

lemma curlForm_trans {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : RiemannBundle X} {P Q : X → ℂ → E} (hPQ : IsSmoothOneForm B P Q)
    (p q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
    (hxp : (B.chart q).symm z ∈ (B.chart p).source) :
    curlForm P Q q z = ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 •
      curlForm P Q p (B.chart p ((B.chart q).symm z)) := by
  set w : ℂ → ℂ := B.chart p ∘ (B.chart q).symm
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' (B.chart p).source) :=
    B.isOpen_overlap p q
  have heqP : P q =ᶠ[𝓝 z] (fun ζ => (deriv w ζ).re • (P p ∘ w) ζ +
      (deriv w ζ).im • (Q p ∘ w) ζ) := by
    filter_upwards [isOpen_ball.mem_nhds hz, hU.mem_nhds ⟨hzt, hxp⟩] with ζ hζ1 hζ2
    exact (hPQ.2 p q ζ hζ1 hζ2.2).1
  have heqQ : Q q =ᶠ[𝓝 z] (fun ζ => -(deriv w ζ).im • (P p ∘ w) ζ +
      (deriv w ζ).re • (Q p ∘ w) ζ) := by
    filter_upwards [isOpen_ball.mem_nhds hz, hU.mem_nhds ⟨hzt, hxp⟩] with ζ hζ1 hζ2
    exact (hPQ.2 p q ζ hζ1 hζ2.2).2
  unfold curlForm
  rw [px_congr_nhds heqQ, py_congr_nhds heqP]
  have hw_ana : AnalyticAt ℂ w z := B.coord_holo p q z ⟨hzt, hxp⟩
  have hdw_diff : DifferentiableAt ℂ (deriv w) z := hw_ana.deriv.differentiableAt
  have hwz_ball : w z ∈ Metric.ball 0 4 := by
    rw [← B.target_eq p]; exact (B.chart p).map_source hxp
  have hPp_diff : DifferentiableAt ℝ (P p) (w z) :=
    (hPQ.1 p).1.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hwz_ball)
  have hQp_diff : DifferentiableAt ℝ (Q p) (w z) :=
    (hPQ.1 p).2.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hwz_ball)
  have hPpw : DifferentiableAt ℝ (P p ∘ w) z := hPp_diff.comp z hw_ana.differentiableAt.real_of_complex
  have hQpw : DifferentiableAt ℝ (Q p ∘ w) z := hQp_diff.comp z hw_ana.differentiableAt.real_of_complex
  have hre_diff : DifferentiableAt ℝ (fun ζ => (deriv w ζ).re) z :=
    Complex.reCLM.differentiableAt.comp z hdw_diff.real_of_complex
  have him_diff : DifferentiableAt ℝ (fun ζ => (deriv w ζ).im) z :=
    Complex.imCLM.differentiableAt.comp z hdw_diff.real_of_complex
  have hpx_smul {g : ℂ → ℝ} {F : ℂ → E} (hg : DifferentiableAt ℝ g z)
      (hF : DifferentiableAt ℝ F z) :
      px (fun ζ => g ζ • F ζ) z = px g z • F z + g z • px F z := by
    change fderiv ℝ (g • F) z 1 = _
    rw [(hg.hasFDerivAt.smul hF.hasFDerivAt).fderiv]
    simp [px, add_comm]
  have hpy_smul {g : ℂ → ℝ} {F : ℂ → E} (hg : DifferentiableAt ℝ g z)
      (hF : DifferentiableAt ℝ F z) :
      py (fun ζ => g ζ • F ζ) z = py g z • F z + g z • py F z := by
    change fderiv ℝ (g • F) z Complex.I = _
    rw [(hg.hasFDerivAt.smul hF.hasFDerivAt).fderiv]
    simp [py, add_comm]
  have hcr1 : px (fun ζ => (deriv w ζ).re) z = py (fun ζ => (deriv w ζ).im) z := by
    have hx : px (fun ζ => (deriv w ζ).re) z = (px (deriv w) z).re := by
      unfold px
      change (fderiv ℝ (Complex.reCLM ∘ deriv w) z) 1 = _
      rw [fderiv_comp z Complex.reCLM.differentiableAt hdw_diff.real_of_complex]; simp
    have hy : py (fun ζ => (deriv w ζ).im) z = (py (deriv w) z).im := by
      unfold py
      change (fderiv ℝ (Complex.imCLM ∘ deriv w) z) Complex.I = _
      rw [fderiv_comp z Complex.imCLM.differentiableAt hdw_diff.real_of_complex]; simp
    rw [hx, hy, px_eq_deriv_of_differentiableAt hdw_diff,
      py_eq_I_mul_deriv_of_differentiableAt hdw_diff]
    simp
  have hcr2 : px (fun ζ => -(deriv w ζ).im) z = py (fun ζ => (deriv w ζ).re) z := by
    have hx : px (fun ζ => -(deriv w ζ).im) z = -(px (deriv w) z).im := by
      have hx0 : px (fun ζ => (deriv w ζ).im) z = (px (deriv w) z).im := by
        unfold px
        change (fderiv ℝ (Complex.imCLM ∘ deriv w) z) 1 = _
        rw [fderiv_comp z Complex.imCLM.differentiableAt hdw_diff.real_of_complex]; simp
      unfold px at hx0 ⊢
      change fderiv ℝ (-(fun ζ => (deriv w ζ).im)) z 1 = _
      rw [fderiv_neg, ContinuousLinearMap.neg_apply, hx0]
    have hy : py (fun ζ => (deriv w ζ).re) z = (py (deriv w) z).re := by
      unfold py
      change (fderiv ℝ (Complex.reCLM ∘ deriv w) z) Complex.I = _
      rw [fderiv_comp z Complex.reCLM.differentiableAt hdw_diff.real_of_complex]; simp
    rw [hx, hy, px_eq_deriv_of_differentiableAt hdw_diff,
      py_eq_I_mul_deriv_of_differentiableAt hdw_diff]
    simp
  have hn_im_diff : DifferentiableAt ℝ (fun ζ => -(deriv w ζ).im) z := him_diff.neg
  rw [px_add (f := fun ζ => -(deriv w ζ).im • (P p ∘ w) ζ)
        (g := fun ζ => (deriv w ζ).re • (Q p ∘ w) ζ)
        (hn_im_diff.smul hPpw) (hre_diff.smul hQpw),
    py_add (f := fun ζ => (deriv w ζ).re • (P p ∘ w) ζ)
        (g := fun ζ => (deriv w ζ).im • (Q p ∘ w) ζ)
        (hre_diff.smul hPpw) (him_diff.smul hQpw),
    show (fun ζ => -(deriv w ζ).im • (P p ∘ w) ζ) =
      (fun ζ => (-(deriv w ζ).im) • (P p ∘ w) ζ) by ext; simp,
    hpx_smul hn_im_diff hPpw, hpx_smul hre_diff hQpw,
    hpy_smul hre_diff hPpw, hpy_smul him_diff hQpw,
    hcr1, hcr2,
    px_comp_holomorphic hPp_diff hw_ana.differentiableAt,
    px_comp_holomorphic hQp_diff hw_ana.differentiableAt,
    py_comp_holomorphic hPp_diff hw_ana.differentiableAt,
    py_comp_holomorphic hQp_diff hw_ana.differentiableAt]
  set ur := (deriv w z).re
  set ui := (deriv w z).im
  have hnorm : ‖deriv w z‖ ^ 2 = ur * ur + ui * ui := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hnorm]
  dsimp only [w, Function.comp_apply]
  module

lemma intX_curl_eq_zero {X E : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : RiemannBundle X} (C : AtlasCover B) {P Q : X → ℂ → E}
    (hPQ : IsSmoothOneForm B P Q) :
    intX C (curlForm P Q) = 0 := by
  let Pj (j : Fin C.N) (p : X) (z : ℂ) : E := C.ρ j ((B.chart p).symm z) • P p z
  let Qj (j : Fin C.N) (p : X) (z : ℂ) : E := C.ρ j ((B.chart p).symm z) • Q p z
  have hPQj (j : Fin C.N) : IsSmoothOneForm B (Pj j) (Qj j) := by
    refine ⟨fun p => ⟨((C.ρ_smooth j p).of_le (by decide)).smul (hPQ.1 p).1,
      ((C.ρ_smooth j p).of_le (by decide)).smul (hPQ.1 p).2⟩, ?_⟩
    intro p q z hz hxp
    have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
    have hleft : (B.chart p).symm (B.chart p ((B.chart q).symm z)) = (B.chart q).symm z :=
      (B.chart p).left_inv hxp
    rcases hPQ.2 p q z hz hxp with ⟨h1, h2⟩
    dsimp only [Pj, Qj]
    rw [hleft, h1, h2]
    exact ⟨by module, by module⟩
  have hcurl_cont (j : Fin C.N) (q : X) : ContinuousOn (curlForm (Pj j) (Qj j) q) (Metric.ball 0 4) := by
    have hcdP := ((hPQj j).1 q).1
    have hcdQ := ((hPQj j).1 q).2
    have h1 : ContinuousOn (px (Qj j q)) (Metric.ball 0 4) := by
      unfold px
      exact (ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.comp_continuousOn
        (hcdQ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    have h2 : ContinuousOn (py (Pj j q)) (Metric.ball 0 4) := by
      unfold py
      exact (ContinuousLinearMap.apply ℝ E Complex.I).continuous.comp_continuousOn
        (hcdP.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    exact h1.sub h2
  have hcurl_supp (j : Fin C.N) (q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
      (hnot : (B.chart q).symm z ∉ (B.chart (C.pts j)).symm '' Metric.closedBall 0 (5 / 2)) :
      curlForm (Pj j) (Qj j) q z = 0 := by
    have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
    set K := (B.chart (C.pts j)).symm '' Metric.closedBall 0 2
    have hK : IsClosed K := (chart_symm_closedBall_isCompact B (C.pts j) (by norm_num)).isClosed
    have hxK : (B.chart q).symm z ∉ K := by
      intro ⟨w, hw, heq⟩
      exact hnot ⟨w, closedBall_subset_closedBall (by norm_num) hw, heq⟩
    have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
      (B.chart q).isOpen_inter_preimage_symm hK.isOpen_compl
    have heqP : Pj j q =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with w hw
      simp [Pj, C.ρ_supp j _ hw.2]
    have heqQ : Qj j q =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with w hw
      simp [Qj, C.ρ_supp j _ hw.2]
    unfold curlForm
    rw [px_congr_nhds heqQ, py_congr_nhds heqP]
    simp [px, py]
  have hj_zero (j : Fin C.N) : intX C (curlForm (Pj j) (Qj j)) = 0 := by
    rw [intX_eq_chart_integral C (C.pts j) (curlForm (Pj j) (Qj j))
      (hcurl_cont j) (curlForm_trans (hPQj j) (C.pts j)) (hcurl_supp j)]
    apply integral_ball3_curl_eq_zero ((hPQj j).1 (C.pts j)).1 ((hPQj j).1 (C.pts j)).2
    intro z hz hnb
    have hzt : z ∈ (B.chart (C.pts j)).target := by rwa [B.target_eq]
    have hnot : (B.chart (C.pts j)).symm z ∉
        (B.chart (C.pts j)).symm '' Metric.closedBall 0 2 := by
      intro ⟨w, hw, heq⟩
      have hwt : w ∈ (B.chart (C.pts j)).target := by
        rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hw
      have hzw := (B.chart (C.pts j)).symm.injOn hwt hzt heq
      exact hnb (closedBall_subset_closedBall (by norm_num) (hzw ▸ hw))
    simp [Pj, Qj, C.ρ_supp j _ hnot]
  have hcurl_sum (p : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4) :
      curlForm P Q p z = ∑ j : Fin C.N, curlForm (Pj j) (Qj j) p z := by
    have heqP : P p =ᶠ[𝓝 z] (∑ j ∈ Finset.univ, Pj j p) := by
      filter_upwards with w
      simp only [Finset.sum_apply, Pj, ← Finset.sum_smul, C.ρ_sum, one_smul]
    have heqQ : Q p =ᶠ[𝓝 z] (∑ j ∈ Finset.univ, Qj j p) := by
      filter_upwards with w
      simp only [Finset.sum_apply, Qj, ← Finset.sum_smul, C.ρ_sum, one_smul]
    have hdP (j : Fin C.N) : DifferentiableAt ℝ (Pj j p) z :=
      ((hPQj j).1 p).1.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdQ (j : Fin C.N) : DifferentiableAt ℝ (Qj j p) z :=
      ((hPQj j).1 p).2.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hz)
    unfold curlForm
    rw [px_congr_nhds heqQ, py_congr_nhds heqP]
    unfold px py
    rw [fderiv_sum (fun j _ => hdQ j), fderiv_sum (fun j _ => hdP j)]
    simp [Finset.sum_sub_distrib]
  have hsum_intX : intX C (curlForm P Q) = ∑ j : Fin C.N, intX C (curlForm (Pj j) (Qj j)) := by
    unfold intX
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hint_j (j : Fin C.N) : IntegrableOn
        (fun z => C.ρ k ((B.chart (C.pts k)).symm z) • curlForm (Pj j) (Qj j) (C.pts k) z)
        (Metric.ball 0 3) :=
      integrableOn_ball3_of_continuousOn C k (hcurl_cont j (C.pts k))
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_j j)]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    rw [hcurl_sum (C.pts k) z (ball_subset_ball (by norm_num) hz), Finset.smul_sum]
  rw [hsum_intX]
  simp [hj_zero]

end
end FujitaR2H1


namespace FujitaR2H1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff Topology ComplexConjugate
open MeasureTheory Metric Set Filter Complex Laplacian InnerProductSpace

noncomputable section

/-! ### Part 1A: Smooth Section of `B` with Finitely Many Nondegenerate Zeros -/

lemma det_clm_eq (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have hentry (i j : Fin 2) :
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap i j =
        Complex.basisOneI.repr (A (Complex.basisOneI j)) i := by
    simp [LinearMap.toMatrix_apply]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp

lemma continuous_det_clm : Continuous (fun A : ℂ →L[ℝ] ℂ => A.det) := by
  simp_rw [det_clm_eq]
  have h1 : Continuous (fun A : ℂ →L[ℝ] ℂ => A 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous
  have hI : Continuous (fun A : ℂ →L[ℝ] ℂ => A Complex.I) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous
  exact ((Complex.reCLM.continuous.comp h1).mul (Complex.imCLM.continuous.comp hI)).sub
    ((Complex.reCLM.continuous.comp hI).mul (Complex.imCLM.continuous.comp h1))

lemma clm_eq_zero_of_det_ne_zero {A : ℂ →L[ℝ] ℂ} (hdet : A.det ≠ 0) {w : ℂ} (hw : A w = 0) :
    w = 0 := by
  have hw_lin : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hw_lin, map_add, map_smul, map_smul] at hw
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re,
    Complex.add_im, Complex.smul_im, Complex.zero_im] at hre him
  rw [det_clm_eq] at hdet
  have hx : w.re * ((A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) = 0 := by
    linear_combination (A Complex.I).im * hre - (A Complex.I).re * him
  have hy : w.im * ((A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) = 0 := by
    linear_combination -(A 1).im * hre + (A 1).re * him
  exact Complex.ext (mul_eq_zero.mp hx |>.resolve_right hdet)
    (mul_eq_zero.mp hy |>.resolve_right hdet)

lemma clm_lower_bound_of_det_ne_zero {A : ℂ →L[ℝ] ℂ} (hdet : A.det ≠ 0) :
    ∃ c > 0, ∀ w : ℂ, c * ‖w‖ ≤ ‖A w‖ := by
  have hS : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : ℂ) 1).Nonempty :=
    ⟨1, by simp⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hSne A.continuous.norm.continuousOn
  have hc_pos : 0 < ‖A u₀‖ := by
    rw [norm_pos_iff]
    intro h0
    have hu_zero := clm_eq_zero_of_det_ne_zero hdet h0
    rw [mem_sphere_zero_iff_norm, hu_zero, norm_zero] at hu₀
    exact zero_ne_one hu₀
  refine ⟨‖A u₀‖, hc_pos, fun w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : (‖w‖⁻¹ : ℝ) • w ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have hle : ‖A u₀‖ ≤ ‖A ((‖w‖⁻¹ : ℝ) • w)‖ := hmin hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at hle
    exact (le_inv_mul_iff₀' hn).mp hle

abbrev SmoothScalarSection {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) :=
  {σ : X → ℂ → ℂ //
    (∀ p, ContDiffOn ℝ ∞ (σ p) (Metric.ball 0 4)) ∧
    (∀ p q x, x ∈ (B.chart p).source → x ∈ (B.chart q).source →
      σ q (B.chart q x) = B.g p q x * σ p (B.chart p x))}

def bump152 : ContDiffBump (0 : ℂ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

def bumpSecFun {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p : X) (c : ℂ) (q : X) (z : ℂ) : ℂ := by
  classical
  exact if (B.chart q).symm z ∈ (B.chart p).source then
    B.g p q ((B.chart q).symm z) * (c * (bump152 (B.chart p ((B.chart q).symm z)) : ℂ))
  else 0

def bumpSec {X : Type*} [TopologicalSpace X] [T2Space X] (B : RiemannBundle X)
    (p : X) (c : ℂ) : SmoothScalarSection B :=
  ⟨bumpSecFun B p c, by
    classical
    have hsupp_out (q : X) (z : ℂ)
        (hx : (B.chart q).symm z ∉ (B.chart p).symm '' Metric.closedBall 0 2) :
        bumpSecFun B p c q z = 0 := by
      unfold bumpSecFun
      split_ifs with hxs
      · have hb0 : bump152 (B.chart p ((B.chart q).symm z)) = 0 := by
          apply bump152.zero_of_le_dist
          rw [dist_zero_right]
          by_contra hlt
          exact hx ((mem_chart_symm_closedBall_iff B p (by norm_num) _).mpr
            ⟨hxs, mem_closedBall_zero_iff.mpr (lt_of_not_ge hlt).le⟩)
        simp [hb0]
      · rfl
    refine ⟨?_, ?_⟩
    · intro q z₀ hz₀
      apply ContDiffAt.contDiffWithinAt
      have hzt : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
      by_cases hxs : (B.chart q).symm z₀ ∈ (B.chart p).source
      · have hU := B.isOpen_overlap p q
        have heq : bumpSecFun B p c q =ᶠ[𝓝 z₀]
            (fun z => ((B.g p q ∘ (B.chart p).symm) ∘ (B.chart p ∘ (B.chart q).symm)) z *
              (c * (bump152 ((B.chart p ∘ (B.chart q).symm) z) : ℂ))) := by
          filter_upwards [hU.mem_nhds ⟨hzt, hxs⟩] with z hz
          unfold bumpSecFun
          have hz2 : (B.chart q).symm z ∈ (B.chart p).source := hz.2
          rw [if_pos hz2]
          simp only [Function.comp_apply, (B.chart p).left_inv hz2]
        have hw : AnalyticAt ℂ (B.chart p ∘ (B.chart q).symm) z₀ :=
          B.coord_holo p q z₀ ⟨hzt, hxs⟩
        have hg_ana : AnalyticAt ℂ (B.g p q ∘ (B.chart p).symm)
            (B.chart p ((B.chart q).symm z₀)) :=
          B.g_holo p q _ ⟨(B.chart p).map_source hxs,
            by simp [(B.chart p).left_inv hxs, (B.chart q).map_target hzt]⟩
        have hg_cd : ContDiffAt ℝ ∞
            ((B.g p q ∘ (B.chart p).symm) ∘ (B.chart p ∘ (B.chart q).symm)) z₀ :=
          (AnalyticAt.comp (g := B.g p q ∘ (B.chart p).symm)
            (f := B.chart p ∘ (B.chart q).symm) hg_ana hw).contDiffAt.restrict_scalars ℝ
        have hb_cd : ContDiffAt ℝ ∞
            (fun z => (bump152 ((B.chart p ∘ (B.chart q).symm) z) : ℂ)) z₀ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp z₀
            (bump152.contDiff.contDiffAt.comp z₀ (hw.contDiffAt.restrict_scalars ℝ))
        exact (hg_cd.mul (contDiffAt_const.mul hb_cd)).congr_of_eventuallyEq heq
      · set K := (B.chart p).symm '' Metric.closedBall 0 2
        have hK : IsClosed K := (chart_symm_closedBall_isCompact B p (by norm_num)).isClosed
        have hxK : (B.chart q).symm z₀ ∉ K := fun hm =>
          hxs (((mem_chart_symm_closedBall_iff B p (by norm_num) _).mp hm).1)
        have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
          (B.chart q).isOpen_inter_preimage_symm hK.isOpen_compl
        have heq : bumpSecFun B p c q =ᶠ[𝓝 z₀] (fun _ => 0) := by
          filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with z hz
          exact hsupp_out q z hz.2
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq heq
    · intro q₁ q₂ x hq₁ hq₂
      unfold bumpSecFun
      rw [(B.chart q₁).left_inv hq₁, (B.chart q₂).left_inv hq₂]
      split_ifs with hxp
      · rw [← B.g_comp p q₁ q₂ x hxp hq₁ hq₂]; ring
      · simp⟩

lemma bumpSec_self_eq_const {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p : X) (c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball 0 (3 / 2)) :
    (bumpSec B p c).val p z = c := by
  classical
  have hzt : z ∈ (B.chart p).target := by
    rw [B.target_eq p]; exact ball_subset_ball (by norm_num) hz
  have hxs : (B.chart p).symm z ∈ (B.chart p).source := (B.chart p).map_target hzt
  change bumpSecFun B p c p z = c
  unfold bumpSecFun
  rw [if_pos hxs, (B.chart p).right_inv hzt, B.g_self p _ hxs]
  have hb1 : bump152 z = 1 := bump152.one_of_mem_closedBall (ball_subset_closedBall hz)
  simp [hb1]

lemma bumpSec_smul_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p : X) (c : ℂ) (q : X) (z : ℂ) :
    (bumpSec B p c).val q z = c * (bumpSec B p 1).val q z := by
  change bumpSecFun B p c q z = c * bumpSecFun B p 1 q z
  unfold bumpSecFun
  split_ifs <;> ring

lemma nondeg_zero_stability {f ψ : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 4))
    (hψ : ContDiffOn ℝ 2 ψ (Metric.ball 0 4))
    (hnondeg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z = 0 → (fderiv ℝ f z).det ≠ 0) :
    ∃ δ > 0, ∀ c : ℂ, ‖c‖ < δ → ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      f z + c * ψ z = 0 → (fderiv ℝ (fun w => f w + c * ψ w) z).det ≠ 0 := by
  let K := Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hsub : K ⊆ Metric.ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num)
  have hdf_cont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).mono hsub
  have hdψ_cont : ContinuousOn (fderiv ℝ ψ) K :=
    (hψ.continuousOn_fderiv_of_isOpen isOpen_ball (by decide)).mono hsub
  let G : ℂ → ℝ := fun z => ‖f z‖ + |(fderiv ℝ f z).det|
  have hG_cont : ContinuousOn G K :=
    (hf.continuousOn.mono hsub).norm.add
      (continuous_abs.comp_continuousOn (continuous_det_clm.comp_continuousOn hdf_cont))
  obtain ⟨z_min, hz_min, hmin⟩ := hK.exists_isMinOn hKne hG_cont
  have hμ_pos : 0 < G z_min := by
    dsimp only [G]
    by_cases hfz : f z_min = 0
    · simp [hfz, hnondeg z_min hz_min hfz]
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hfz) (abs_nonneg _)
  set μ := G z_min
  obtain ⟨z₁, hz₁, hmax_ψ⟩ := hK.exists_isMaxOn hKne (hψ.continuousOn.mono hsub).norm
  obtain ⟨z₂, hz₂, hmax_df⟩ := hK.exists_isMaxOn hKne hdf_cont.norm
  obtain ⟨z₃, hz₃, hmax_dψ⟩ := hK.exists_isMaxOn hKne hdψ_cont.norm
  set M_ψ := ‖ψ z₁‖ + 1
  set R_op := ‖fderiv ℝ f z₂‖ + ‖fderiv ℝ ψ z₃‖ + 1
  have huc : UniformContinuousOn (fun A : ℂ →L[ℝ] ℂ => A.det) (Metric.closedBall 0 R_op) :=
    (ProperSpace.isCompact_closedBall (0 : ℂ →L[ℝ] ℂ) R_op).uniformContinuousOn_of_continuous
      continuous_det_clm.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (μ / 3) (by positivity)
  refine ⟨min 1 (min ((μ / 3) / M_ψ) (η / (‖fderiv ℝ ψ z₃‖ + 1))), by positivity, ?_⟩
  intro c hc z hz hzero
  have hc1 : ‖c‖ < 1 := lt_of_lt_of_le hc (min_le_left _ _)
  have hc2 : ‖c‖ < (μ / 3) / M_ψ := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : ‖c‖ < η / (‖fderiv ℝ ψ z₃‖ + 1) :=
    lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
  have hfz_lt : ‖f z‖ < μ / 3 := by
    have hf_eq : f z = -(c * ψ z) := eq_neg_of_add_eq_zero_left hzero
    rw [hf_eq, norm_neg, norm_mul]
    have hψ_le : ‖ψ z‖ ≤ M_ψ := by
      have : ‖ψ z‖ ≤ ‖ψ z₁‖ := hmax_ψ hz
      linarith
    calc ‖c‖ * ‖ψ z‖ ≤ ‖c‖ * M_ψ := mul_le_mul_of_nonneg_left hψ_le (norm_nonneg c)
      _ < ((μ / 3) / M_ψ) * M_ψ := mul_lt_mul_of_pos_right hc2 (by positivity)
      _ = μ / 3 := div_mul_cancel₀ _ (by positivity)
  have hdet_ge : 2 * μ / 3 < |(fderiv ℝ f z).det| := by
    have hle : μ ≤ ‖f z‖ + |(fderiv ℝ f z).det| := hmin hz
    linarith
  have hf_diff : DifferentiableAt ℝ f z :=
    (hf.differentiableOn two_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
  have hψ_diff : DifferentiableAt ℝ ψ z :=
    (hψ.differentiableOn two_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
  have hdf_sum : fderiv ℝ (fun w => f w + c * ψ w) z = fderiv ℝ f z + c • fderiv ℝ ψ z := by
    change fderiv ℝ (f + c • ψ) z = _
    rw [fderiv_add hf_diff (hψ_diff.const_smul c), fderiv_const_smul hψ_diff c]
  rw [hdf_sum]
  set A := fderiv ℝ f z
  set B_op := A + c • fderiv ℝ ψ z
  have hA_mem : A ∈ Metric.closedBall 0 R_op := by
    rw [mem_closedBall_zero_iff]
    have : ‖A‖ ≤ ‖fderiv ℝ f z₂‖ := hmax_df hz
    have : 0 ≤ ‖fderiv ℝ ψ z₃‖ := norm_nonneg _
    linarith
  have hB_mem : B_op ∈ Metric.closedBall 0 R_op := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖A‖ ≤ ‖fderiv ℝ f z₂‖ := hmax_df hz
    have h2 : ‖fderiv ℝ ψ z‖ ≤ ‖fderiv ℝ ψ z₃‖ := hmax_dψ hz
    have h3 : ‖B_op‖ ≤ ‖A‖ + ‖c • fderiv ℝ ψ z‖ := norm_add_le _ _
    rw [norm_smul] at h3
    have h4 : ‖c‖ * ‖fderiv ℝ ψ z‖ ≤ 1 * ‖fderiv ℝ ψ z₃‖ :=
      mul_le_mul hc1.le h2 (norm_nonneg _) zero_le_one
    linarith
  have hdist_AB : dist B_op A < η := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h2 : ‖fderiv ℝ ψ z‖ ≤ ‖fderiv ℝ ψ z₃‖ := hmax_dψ hz
    calc ‖c‖ * ‖fderiv ℝ ψ z‖
        ≤ ‖c‖ * (‖fderiv ℝ ψ z₃‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (η / (‖fderiv ℝ ψ z₃‖ + 1)) * (‖fderiv ℝ ψ z₃‖ + 1) :=
          mul_lt_mul_of_pos_right hc3 (by positivity)
      _ = η := div_mul_cancel₀ _ (by positivity)
  have hdet_close : |B_op.det - A.det| < μ / 3 := by
    simpa [Real.dist_eq] using hη B_op hB_mem A hA_mem hdist_AB
  intro hB0
  rw [hB0, zero_sub, abs_neg] at hdet_close
  linarith

lemma exists_nondeg_smooth_section {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (B : RiemannBundle X) (C : AtlasCover B) :
    ∃ σ : SmoothScalarSection B,
      ∀ p : X, σ.val p 0 = 0 → (fderiv ℝ (σ.val p) 0).det ≠ 0 := by
  have hstep : ∀ m : ℕ, m ≤ C.N → ∃ σ : SmoothScalarSection B,
      ∀ j : Fin C.N, j.1 < m → ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        σ.val (C.pts j) z = 0 → (fderiv ℝ (σ.val (C.pts j)) z).det ≠ 0 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ _ => by simp⟩, ?_⟩
      intro j hj
      exact (Nat.not_lt_zero j.1 hj).elim
    | succ m ih =>
      obtain ⟨σ, hσ⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin C.N := ⟨m, hm⟩
      let pk := C.pts k
      have hex_δ : ∀ j : Fin m, ∃ δ > 0, ∀ c : ℂ, ‖c‖ < δ →
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
            σ.val (C.pts ⟨j.1, lt_trans j.2 hm⟩) z +
              c * (bumpSec B pk 1).val (C.pts ⟨j.1, lt_trans j.2 hm⟩) z = 0 →
            (fderiv ℝ (fun w => σ.val (C.pts ⟨j.1, lt_trans j.2 hm⟩) w +
              c * (bumpSec B pk 1).val (C.pts ⟨j.1, lt_trans j.2 hm⟩) w) z).det ≠ 0 := by
        intro j
        exact nondeg_zero_stability
          ((σ.property.1 _).of_le (by decide))
          (((bumpSec B pk 1).property.1 _).of_le (by decide))
          (hσ ⟨j.1, lt_trans j.2 hm⟩ j.2)
      choose δf hδ_pos hδ_spec using hex_δ
      let δ : ℝ := Finset.inf' (Finset.univ : Finset (Option (Fin m)))
        ⟨none, Finset.mem_univ _⟩ (fun o => Option.elim o 1 δf)
      have hδ_gt : 0 < δ :=
        (Finset.lt_inf'_iff ⟨none, Finset.mem_univ _⟩).mpr fun o _ =>
          match o with
          | none => zero_lt_one
          | some j => hδ_pos j
      set Crit : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) 1 | (fderiv ℝ (σ.val pk) z).det = 0}
      have hnull : volume ((fun z => -σ.val pk z) '' Crit) = 0 := by
        refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
          (f' := fun z => -fderiv ℝ (σ.val pk) z) ?_ ?_
        · intro z hz
          have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num) hz.1
          have hd := ((σ.property.1 pk).differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds hz4)
          exact hd.hasFDerivAt.neg.hasFDerivWithinAt
        · intro z hz
          rw [det_clm_eq]
          simp only [neg_apply, Complex.neg_re, Complex.neg_im]
          have h0 := hz.2
          rw [det_clm_eq] at h0
          linarith
      have hball_pos : volume (Metric.ball (0 : ℂ) δ) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : ℂ) hδ_gt).ne'
      have hex_c : ∃ c ∈ Metric.ball (0 : ℂ) δ, c ∉ (fun z => -σ.val pk z) '' Crit := by
        by_contra hall
        have hsub : Metric.ball (0 : ℂ) δ ⊆ (fun z => -σ.val pk z) '' Crit := by
          intro c hc
          by_contra hc'
          exact hall ⟨c, hc, hc'⟩
        exact hball_pos (measure_mono_null hsub hnull)
      obtain ⟨c, hc_ball, hc_not⟩ := hex_c
      rw [mem_ball_zero_iff] at hc_ball
      let σ' : SmoothScalarSection B :=
        ⟨fun p z => σ.val p z + (bumpSec B pk c).val p z,
          fun p => (σ.property.1 p).add ((bumpSec B pk c).property.1 p),
          fun p q x hp hq => by
            dsimp only
            rw [σ.property.2 p q x hp hq, (bumpSec B pk c).property.2 p q x hp hq]
            ring⟩
      refine ⟨σ', fun j hj z hz hzero => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · let jm : Fin m := ⟨j.1, hj_lt⟩
        have hjeq : (⟨jm.1, lt_trans jm.2 hm⟩ : Fin C.N) = j := Fin.ext rfl
        have hc_lt : ‖c‖ < δf jm := by
          refine lt_of_lt_of_le hc_ball ?_
          exact Finset.inf'_le _ (Finset.mem_univ (some jm))
        have hfun_eq : σ'.val (C.pts j) =
            (fun w => σ.val (C.pts j) w + c * (bumpSec B pk 1).val (C.pts j) w) := by
          ext w
          dsimp only [σ']
          rw [bumpSec_smul_eq]
        rw [hfun_eq] at hzero ⊢
        rw [← hjeq] at hzero ⊢
        exact hδ_spec jm c hc_lt z hz hzero
      · have hjk : j = k := Fin.ext hj_eq
        subst hjk
        have heq_nhds : σ'.val pk =ᶠ[𝓝 z] (fun w => σ.val pk w + c) := by
          have hz32 : z ∈ Metric.ball (0 : ℂ) (3 / 2) :=
            closedBall_subset_ball (by norm_num) hz
          filter_upwards [isOpen_ball.mem_nhds hz32] with w hw
          dsimp only [σ']
          rw [bumpSec_self_eq_const B pk c hw]
        have hz_eq : σ.val pk z + c = 0 := by
          have := heq_nhds.self_of_nhds
          rwa [this] at hzero
        have hc_eq : c = -σ.val pk z := eq_neg_of_add_eq_zero_right hz_eq
        have hdf_eq : fderiv ℝ (σ'.val pk) z = fderiv ℝ (σ.val pk) z := by
          rw [heq_nhds.fderiv_eq]
          have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num) hz
          have hd := ((σ.property.1 pk).differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds hz4)
          exact (hd.hasFDerivAt.add_const c).fderiv
        rw [hdf_eq]
        intro hdet0
        exact hc_not ⟨z, ⟨hz, hdet0⟩, hc_eq.symm⟩
  obtain ⟨σ, hσ⟩ := hstep C.N le_rfl
  refine ⟨σ, fun p hp0 => ?_⟩
  obtain ⟨k, hpk1, hpk2⟩ := C.cover_ball1 p
  set q := C.pts k
  have hzq_cb : B.chart q p ∈ Metric.closedBall (0 : ℂ) 1 := ball_subset_closedBall hpk2
  have hσq0 : σ.val q (B.chart q p) = 0 := by
    rw [σ.property.2 p q p (B.mem_source p) hpk1, B.center_eq p, hp0, mul_zero]
  have hdet_q : (fderiv ℝ (σ.val q) (B.chart q p)).det ≠ 0 :=
    hσ k k.2 (B.chart q p) hzq_cb hσq0
  set w : ℂ → ℂ := B.chart q ∘ (B.chart p).symm
  have hU := B.isOpen_overlap q p
  have h0U : (0 : ℂ) ∈ (B.chart p).target ∩ (B.chart p).symm ⁻¹' (B.chart q).source := by
    rw [B.target_eq p]
    refine ⟨mem_ball_self (by norm_num), Set.mem_preimage.mpr ?_⟩
    rw [← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
    exact hpk1
  have heq : ((σ.val q) ∘ w) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (B.g p q ((B.chart p).symm z)) * σ.val p z) := by
    filter_upwards [hU.mem_nhds h0U] with z hz
    have hxp : (B.chart p).symm z ∈ (B.chart p).source := (B.chart p).map_target hz.1
    simp only [Function.comp_apply, w]
    rw [σ.property.2 p q ((B.chart p).symm z) hxp hz.2, (B.chart p).right_inv hz.1]
  have hw_ana : AnalyticAt ℂ w 0 := B.coord_holo q p 0 h0U
  have hw0 : w 0 = B.chart q p := by
    simp [w, ← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
  have hσq_diff : DifferentiableAt ℝ (σ.val q) (w 0) := by
    rw [hw0]
    exact ((σ.property.1 q).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hpk2))
  have hg_diff : DifferentiableAt ℝ (fun z => B.g p q ((B.chart p).symm z)) 0 := by
    have hga := B.g_holo p q 0 h0U
    exact hga.differentiableAt.real_of_complex
  have hσp_diff : DifferentiableAt ℝ (σ.val p) 0 :=
    ((σ.property.1 p).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  have hLHS : fderiv ℝ ((σ.val q) ∘ w) 0 =
      (fderiv ℝ (σ.val q) (w 0)).comp (fderiv ℝ w 0) :=
    fderiv_comp 0 hσq_diff hw_ana.differentiableAt.real_of_complex
  have hRHS : fderiv ℝ (fun z => B.g p q ((B.chart p).symm z) * σ.val p z) 0 =
      B.g p q p • fderiv ℝ (σ.val p) 0 := by
    have hp_mul := (hg_diff.hasFDerivAt.mul hσp_diff.hasFDerivAt).fderiv
    have hcenter : (B.chart p).symm 0 = p := by
      rw [← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
    change fderiv ℝ ((fun z => B.g p q ((B.chart p).symm z)) * σ.val p) 0 = _
    rw [hp_mul, hp0, zero_smul, add_zero, hcenter]
  have hfderiv_eq : (fderiv ℝ (σ.val q) (B.chart q p)).comp (fderiv ℝ w 0) =
      (B.g p q p • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ (σ.val p) 0) := by
    rw [← hw0, ← hLHS, heq.fderiv_eq, hRHS]
    ext v; simp
  have hdet_eq : (fderiv ℝ (σ.val q) (B.chart q p)).det * (fderiv ℝ w 0).det =
      (B.g p q p • (1 : ℂ →L[ℝ] ℂ)).det * (fderiv ℝ (σ.val p) 0).det := by
    have h1 : LinearMap.det
        (((fderiv ℝ (σ.val q) (B.chart q p)).comp (fderiv ℝ w 0)).toLinearMap) =
        (fderiv ℝ (σ.val q) (B.chart q p)).det * (fderiv ℝ w 0).det :=
      LinearMap.det_comp _ _
    have h2 : LinearMap.det
        (((B.g p q p • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ (σ.val p) 0)).toLinearMap) =
        (B.g p q p • (1 : ℂ →L[ℝ] ℂ)).det * (fderiv ℝ (σ.val p) 0).det :=
      LinearMap.det_comp _ _
    rw [← h1, ← h2, hfderiv_eq]
  intro hdet_p0
  rw [hdet_p0, mul_zero] at hdet_eq
  have hdw_ne : (fderiv ℝ w 0).det ≠ 0 := by
    rw [det_fderiv_real_of_differentiableAt hw_ana.differentiableAt]
    have h0eq : (0 : ℂ) = B.chart p p := (B.center_eq p).symm
    rw [h0eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (B.deriv_coord_ne_zero q p p hpk1 (B.mem_source p)))
  exact mul_ne_zero hdet_q hdw_ne hdet_eq

/-! ### Part 1B: Finite Zeros & Connection 1-Form `ω = β - α` -/

lemma isolated_zero_of_det_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℝ f z₀) (hz0 : f z₀ = 0) (hdet : (fderiv ℝ f z₀).det ≠ 0) :
    ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, f z = 0 → z = z₀ := by
  obtain ⟨c, hc, hlow⟩ := clm_lower_bound_of_det_ne_zero hdet
  have ho := hf.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (ho (show (0 : ℝ) < c / 2 by positivity))
  refine ⟨r, hr, fun z hz hfz => ?_⟩
  have h1 := hball (mem_ball.mp hz)
  rw [hz0, hfz, sub_zero, zero_sub, norm_neg] at h1
  have h2 := hlow (z - z₀)
  have h3 : ‖z - z₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z - z₀‖ := (norm_nonneg _).lt_of_ne' hne
    linarith [mul_lt_mul_of_pos_right (show c / 2 < c by linarith) hpos]
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

lemma finite_zeros_of_nondeg {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (B : RiemannBundle X) (σ : SmoothScalarSection B)
    (hnondeg : ∀ p : X, σ.val p 0 = 0 → (fderiv ℝ (σ.val p) 0).det ≠ 0) :
    Set.Finite {p : X | σ.val p 0 = 0} := by
  classical
  set Z := {p : X | σ.val p 0 = 0}
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    have hp0 : σ.val p 0 ≠ 0 := hp
    have hcont : ContinuousAt (σ.val p) 0 :=
      (σ.property.1 p).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hp0)
    let r' := min r 1
    have hr' : 0 < r' := lt_min hr zero_lt_one
    set V := (B.chart p).source ∩ B.chart p ⁻¹' Metric.ball 0 r'
    have hV_open : IsOpen V := (B.chart p).isOpen_inter_preimage isOpen_ball
    have hpV : p ∈ V := ⟨B.mem_source p, by simp [B.center_eq p, hr']⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hpV) fun x ⟨hxs, hxb⟩ hx0 => ?_
    have hzx_lt : dist (B.chart p x) 0 < r :=
      lt_of_lt_of_le (mem_ball.mp hxb) (min_le_left _ _)
    have hne : σ.val p (B.chart p x) ≠ 0 := hball hzx_lt
    have heq := σ.property.2 x p x (B.mem_source x) hxs
    rw [B.center_eq x, hx0, mul_zero] at heq
    exact hne heq
  have hZ_compact : IsCompact Z := hZ_closed.isCompact
  have hiso : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ (p ∈ Z → ∀ q ∈ U ∩ Z, q = p) := by
    intro p
    by_cases hp : p ∈ Z
    · have hdf : DifferentiableAt ℝ (σ.val p) 0 :=
        ((σ.property.1 p).differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
      obtain ⟨r, hr, hiso_r⟩ := isolated_zero_of_det_ne_zero hdf hp (hnondeg p hp)
      let r' := min r 4
      have hr' : 0 < r' := lt_min hr (by norm_num)
      set U := (B.chart p).source ∩ B.chart p ⁻¹' Metric.ball 0 r'
      refine ⟨U, (B.chart p).isOpen_inter_preimage isOpen_ball,
        ⟨B.mem_source p, by simp [B.center_eq p, hr']⟩, fun _ q ⟨⟨hqs, hqb⟩, hqZ⟩ => ?_⟩
      have hσp_q : σ.val p (B.chart p q) = 0 := by
        have heq := σ.property.2 q p q (B.mem_source q) hqs
        rw [B.center_eq q, hqZ, mul_zero] at heq
        exact heq
      have hbq_r : B.chart p q ∈ Metric.ball 0 r :=
        ball_subset_ball (min_le_left _ _) hqb
      have h0 := hiso_r (B.chart p q) hbq_r hσp_q
      rw [← B.center_eq p] at h0
      exact (B.chart p).injOn hqs (B.mem_source p) h0
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ p, fun hpZ => (hp hpZ).elim⟩
  choose U hU_open hpU hU_uniq using hiso
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hZ_compact.elim_finite_subcover_image
    (fun p _ => hU_open p) (fun p hp => Set.mem_biUnion hp (hpU p))
  refine hs_fin.subset fun q hq => ?_
  obtain ⟨p, hp_s, hqU⟩ := Set.mem_iUnion₂.mp (hs_cov hq)
  have hqp : q = p := hU_uniq p (hs_sub hp_s) q ⟨hqU, hq⟩
  rwa [hqp]

def formBetaP {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) (p : X) (z : ℂ) : ℝ :=
  -(2 : ℝ)⁻¹ * py (B.φ p) z

def formBetaQ {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) (p : X) (z : ℂ) : ℝ :=
  (2 : ℝ)⁻¹ * px (B.φ p) z

def formAlphaP (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (px f z / f z).im

def formAlphaQ (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (py f z / f z).im

lemma curl_formBeta {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p : X) {z : ℂ} (hz : z ∈ Metric.ball 0 4) :
    px (formBetaQ B p) z - py (formBetaP B p) z = (2 : ℝ)⁻¹ * (Δ (B.φ p)) z := by
  have hφ2 : ContDiffAt ℝ 2 (B.φ p) z :=
    ((B.φ_smooth p).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hφ2
  have hpx : DifferentiableAt ℝ (px (B.φ p)) z := hdf.clm_apply (differentiableAt_const _)
  have hpy : DifferentiableAt ℝ (py (B.φ p)) z := hdf.clm_apply (differentiableAt_const _)
  unfold formBetaP formBetaQ
  have h1 : px (fun w => (2 : ℝ)⁻¹ * px (B.φ p) w) z = (2 : ℝ)⁻¹ * px (px (B.φ p)) z :=
    px_const_smul (2 : ℝ)⁻¹ hpx
  have h2 : py (fun w => -(2 : ℝ)⁻¹ * py (B.φ p) w) z = -(2 : ℝ)⁻¹ * py (py (B.φ p)) z :=
    py_const_smul (-(2 : ℝ)⁻¹) hpy
  rw [h1, h2, ← px_px_add_py_py_eq_laplacian (B.φ p) z hdf]
  ring

lemma curl_formAlpha_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hne : f z ≠ 0) :
    px (formAlphaQ f) z - py (formAlphaP f) z = 0 := by
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  have hpx_diff : DifferentiableAt ℝ (px f) z := hdf.clm_apply (differentiableAt_const _)
  have hpy_diff : DifferentiableAt ℝ (py f) z := hdf.clm_apply (differentiableAt_const _)
  have hf_diff : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  have hinv_diff : DifferentiableAt ℝ (fun w => (f w)⁻¹) z := by
    have h1 : AnalyticAt ℂ (fun u : ℂ => u⁻¹) (f z) := analyticAt_inv hne
    exact h1.differentiableAt.real_of_complex.comp z hf_diff
  have hpx_inv : px (fun w => (f w)⁻¹) z = -px f z / (f z) ^ 2 := by
    have hmul0 : px (fun w => f w * (f w)⁻¹) z = 0 := by
      have heq : (fun w => f w * (f w)⁻¹) =ᶠ[𝓝 z] (fun _ => 1) := by
        filter_upwards [hf_diff.continuousAt.eventually_ne hne] with w hw
        exact mul_inv_cancel₀ hw
      rw [px_congr_nhds heq]; simp [px]
    rw [px_mul hf_diff hinv_diff] at hmul0
    have hsq : f z ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hcancel : f z * (f z)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [eq_div_iff hsq]
    linear_combination f z * hmul0 - px f z * hcancel
  have hpy_inv : py (fun w => (f w)⁻¹) z = -py f z / (f z) ^ 2 := by
    have hmul0 : py (fun w => f w * (f w)⁻¹) z = 0 := by
      have heq : (fun w => f w * (f w)⁻¹) =ᶠ[𝓝 z] (fun _ => 1) := by
        filter_upwards [hf_diff.continuousAt.eventually_ne hne] with w hw
        exact mul_inv_cancel₀ hw
      rw [py_congr_nhds heq]; simp [py]
    rw [py_mul hf_diff hinv_diff] at hmul0
    have hsq : f z ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hcancel : f z * (f z)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [eq_div_iff hsq]
    linear_combination f z * hmul0 - py f z * hcancel
  have h1 : px (formAlphaQ f) z = (px (fun w => py f w * (f w)⁻¹) z).im := by
    unfold formAlphaQ px
    simp_rw [div_eq_mul_inv]
    change (fderiv ℝ (Complex.imCLM ∘ fun w => py f w * (f w)⁻¹) z) 1 = _
    rw [fderiv_comp z Complex.imCLM.differentiableAt
      (hpy_diff.fun_mul hinv_diff)]; simp
  have h2 : py (formAlphaP f) z = (py (fun w => px f w * (f w)⁻¹) z).im := by
    unfold formAlphaP py
    simp_rw [div_eq_mul_inv]
    change (fderiv ℝ (Complex.imCLM ∘ fun w => px f w * (f w)⁻¹) z) Complex.I = _
    rw [fderiv_comp z Complex.imCLM.differentiableAt
      (hpx_diff.fun_mul hinv_diff)]; simp
  rw [h1, h2, px_mul hpy_diff hinv_diff, py_mul hpx_diff hinv_diff,
    hpx_inv, hpy_inv, py_px_eq_px_py hf]
  have hceq : px (py f) z * (f z)⁻¹ + py f z * (-px f z / f z ^ 2) =
      px (py f) z * (f z)⁻¹ + px f z * (-py f z / f z ^ 2) := by
    field_simp [hne]
  rw [hceq, sub_self]

lemma px_py_log_norm_holo {G : ℂ → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℂ G z) (hne : G z ≠ 0) :
    px (fun w => Real.log ‖G w‖) z = (deriv G z / G z).re ∧
      py (fun w => Real.log ‖G w‖) z = -(deriv G z / G z).im := by
  have heq : (fun w => Real.log ‖G w‖) =ᶠ[𝓝 z]
      (fun w => (2 : ℝ)⁻¹ * Real.log (Complex.normSq (G w))) := by
    filter_upwards [hG.continuousAt.eventually_ne hne] with w hw
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
    ring
  rw [px_congr_nhds heq, py_congr_nhds heq]
  have hG_real := hG.real_of_complex
  have hre_d : DifferentiableAt ℝ (fun w => (G w).re) z :=
    Complex.reCLM.differentiableAt.comp z hG_real
  have him_d : DifferentiableAt ℝ (fun w => (G w).im) z :=
    Complex.imCLM.differentiableAt.comp z hG_real
  have hnsq_pt (w : ℂ) : Complex.normSq (G w) = (G w).re ^ 2 + (G w).im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hnsq_pos : 0 < (G z).re ^ 2 + (G z).im ^ 2 := by
    simpa [sq, Complex.normSq_apply] using Complex.normSq_pos.mpr hne
  have hpx_re : px (fun w => (G w).re) z = (deriv G z).re := by
    unfold px
    change (fderiv ℝ (Complex.reCLM ∘ G) z) 1 = _
    rw [fderiv_comp z Complex.reCLM.differentiableAt hG_real, ContinuousLinearMap.comp_apply,
      Complex.reCLM.fderiv, Complex.reCLM_apply, ← px, px_eq_deriv_of_differentiableAt hG]
  have hpx_im : px (fun w => (G w).im) z = (deriv G z).im := by
    unfold px
    change (fderiv ℝ (Complex.imCLM ∘ G) z) 1 = _
    rw [fderiv_comp z Complex.imCLM.differentiableAt hG_real, ContinuousLinearMap.comp_apply,
      Complex.imCLM.fderiv, Complex.imCLM_apply, ← px, px_eq_deriv_of_differentiableAt hG]
  have hpy_re : py (fun w => (G w).re) z = -(deriv G z).im := by
    unfold py
    change (fderiv ℝ (Complex.reCLM ∘ G) z) Complex.I = _
    rw [fderiv_comp z Complex.reCLM.differentiableAt hG_real, ContinuousLinearMap.comp_apply,
      Complex.reCLM.fderiv, Complex.reCLM_apply, ← py, py_eq_I_mul_deriv_of_differentiableAt hG]
    simp
  have hpy_im : py (fun w => (G w).im) z = (deriv G z).re := by
    unfold py
    change (fderiv ℝ (Complex.imCLM ∘ G) z) Complex.I = _
    rw [fderiv_comp z Complex.imCLM.differentiableAt hG_real, ContinuousLinearMap.comp_apply,
      Complex.imCLM.fderiv, Complex.imCLM_apply, ← py, py_eq_I_mul_deriv_of_differentiableAt hG]
    simp
  have hdx : HasFDerivAt (fun w => (2 : ℝ)⁻¹ * Real.log (Complex.normSq (G w)))
      ((2 : ℝ)⁻¹ • ((Complex.normSq (G z))⁻¹ •
        (((2 : ℕ) * (G z).re ^ (2 - 1)) • fderiv ℝ (fun w => (G w).re) z +
          ((2 : ℕ) * (G z).im ^ (2 - 1)) • fderiv ℝ (fun w => (G w).im) z))) z := by
    simp_rw [hnsq_pt]
    have hlog := ((hre_d.hasFDerivAt.pow 2).add (him_d.hasFDerivAt.pow 2)).log hnsq_pos.ne'
    simpa [← hnsq_pt, div_eq_inv_mul] using hlog.const_mul (2 : ℝ)⁻¹
  have hdf := hdx.fderiv
  have hnsq_ne : Complex.normSq (G z) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
  constructor
  · unfold px
    rw [hdf]
    simp only [smul_apply, add_apply, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change (2 : ℝ)⁻¹ * ((Complex.normSq (G z))⁻¹ *
      (2 * (G z).re * px (fun w => (G w).re) z + 2 * (G z).im * px (fun w => (G w).im) z)) = _
    rw [hpx_re, hpx_im, Complex.div_re]
    field_simp [hnsq_ne]
  · unfold py
    rw [hdf]
    simp only [smul_apply, add_apply, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change (2 : ℝ)⁻¹ * ((Complex.normSq (G z))⁻¹ *
      (2 * (G z).re * py (fun w => (G w).re) z + 2 * (G z).im * py (fun w => (G w).im) z)) = _
    rw [hpy_re, hpy_im, Complex.div_im]
    field_simp [hnsq_ne]
    ring

lemma connection_form_trans {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (σ : SmoothScalarSection B) (p q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
    (hxp : (B.chart q).symm z ∈ (B.chart p).source)
    (hσnz : σ.val q z ≠ 0) :
    let w := B.chart p ∘ (B.chart q).symm
    (formBetaP B q z - formAlphaP (σ.val q) z =
      (deriv w z).re * (formBetaP B p (w z) - formAlphaP (σ.val p) (w z)) +
        (deriv w z).im * (formBetaQ B p (w z) - formAlphaQ (σ.val p) (w z))) ∧
    (formBetaQ B q z - formAlphaQ (σ.val q) z =
      -(deriv w z).im * (formBetaP B p (w z) - formAlphaP (σ.val p) (w z)) +
        (deriv w z).re * (formBetaQ B p (w z) - formAlphaQ (σ.val p) (w z))) := by
  intro w
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  have hxq : (B.chart q).symm z ∈ (B.chart q).source := (B.chart q).map_target hzt
  have hU := B.isOpen_overlap p q
  have hw_ana : AnalyticAt ℂ w z := B.coord_holo p q z ⟨hzt, hxp⟩
  set G : ℂ → ℂ := (B.g p q ∘ (B.chart p).symm) ∘ w
  have hG_ana : AnalyticAt ℂ G z :=
    AnalyticAt.comp (g := B.g p q ∘ (B.chart p).symm) (f := w)
      (B.g_holo p q _ ⟨(B.chart p).map_source hxp,
        by simp [w, (B.chart p).left_inv hxp, hxq]⟩) hw_ana
  have hGz_eq : G z = B.g p q ((B.chart q).symm z) := by
    simp [G, w, (B.chart p).left_inv hxp]
  have hGz_ne : G z ≠ 0 := by
    rw [hGz_eq]; exact B.g_ne p q _ hxp hxq
  have hσp_nz : σ.val p (w z) ≠ 0 := by
    intro h0
    have htr := σ.property.2 p q ((B.chart q).symm z) hxp hxq
    rw [(B.chart q).right_inv hzt] at htr
    change σ.val q z = B.g p q ((B.chart q).symm z) * σ.val p (w z) at htr
    rw [h0, mul_zero] at htr
    exact hσnz htr
  have hφ_eq : B.φ q =ᶠ[𝓝 z] (fun ζ => (B.φ p ∘ w) ζ + 2 * Real.log ‖G ζ‖) := by
    filter_upwards [hU.mem_nhds ⟨hzt, hxp⟩] with ζ hζ
    have hζq : (B.chart q).symm ζ ∈ (B.chart q).source := (B.chart q).map_target hζ.1
    have htr := B.φ_trans p q ((B.chart q).symm ζ) hζ.2 hζq
    rw [(B.chart q).right_inv hζ.1] at htr
    have hGζ : G ζ = B.g p q ((B.chart q).symm ζ) := by
      simp [G, w, (B.chart p).left_inv hζ.2]
    change B.φ q ζ = B.φ p (B.chart p ((B.chart q).symm ζ)) + 2 * Real.log ‖G ζ‖
    rw [hGζ]; linarith
  have hwz_ball : w z ∈ Metric.ball 0 4 := by
    rw [← B.target_eq p]; exact (B.chart p).map_source hxp
  have hφp_diff : DifferentiableAt ℝ (B.φ p) (w z) :=
    ((B.φ_smooth p).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hwz_ball)
  have hφpw_diff : DifferentiableAt ℝ (B.φ p ∘ w) z :=
    hφp_diff.comp z hw_ana.differentiableAt.real_of_complex
  have hlogG_diff : DifferentiableAt ℝ (fun ζ => Real.log ‖G ζ‖) z :=
    ((hG_ana.harmonicAt_log_norm hGz_ne).1).differentiableAt two_ne_zero
  rcases px_py_log_norm_holo hG_ana.differentiableAt hGz_ne with ⟨hpx_log, hpy_log⟩
  have hβP : formBetaP B q z =
      (deriv w z).re * formBetaP B p (w z) + (deriv w z).im * formBetaQ B p (w z) +
        (deriv G z / G z).im := by
    unfold formBetaP formBetaQ
    rw [py_congr_nhds hφ_eq]
    change -(2 : ℝ)⁻¹ * py (fun ζ => (B.φ p ∘ w) ζ + (2 : ℝ) • Real.log ‖G ζ‖) z = _
    rw [py_add (f := B.φ p ∘ w) (g := fun ζ => (2 : ℝ) • Real.log ‖G ζ‖)
        hφpw_diff (hlogG_diff.const_smul (2 : ℝ)),
      py_const_smul (2 : ℝ) hlogG_diff,
      py_comp_holomorphic hφp_diff hw_ana.differentiableAt, hpy_log]
    simp only [smul_eq_mul]
    ring
  have hβQ : formBetaQ B q z =
      -(deriv w z).im * formBetaP B p (w z) + (deriv w z).re * formBetaQ B p (w z) +
        (deriv G z / G z).re := by
    unfold formBetaP formBetaQ
    rw [px_congr_nhds hφ_eq]
    change (2 : ℝ)⁻¹ * px (fun ζ => (B.φ p ∘ w) ζ + (2 : ℝ) • Real.log ‖G ζ‖) z = _
    rw [px_add (f := B.φ p ∘ w) (g := fun ζ => (2 : ℝ) • Real.log ‖G ζ‖)
        hφpw_diff (hlogG_diff.const_smul (2 : ℝ)),
      px_const_smul (2 : ℝ) hlogG_diff,
      px_comp_holomorphic hφp_diff hw_ana.differentiableAt, hpx_log]
    simp only [smul_eq_mul]
    ring
  have hσ_eq : σ.val q =ᶠ[𝓝 z] (fun ζ => G ζ * (σ.val p ∘ w) ζ) := by
    filter_upwards [hU.mem_nhds ⟨hzt, hxp⟩] with ζ hζ
    have hζq : (B.chart q).symm ζ ∈ (B.chart q).source := (B.chart q).map_target hζ.1
    have htr := σ.property.2 p q ((B.chart q).symm ζ) hζ.2 hζq
    rw [(B.chart q).right_inv hζ.1] at htr
    simpa [G, w, (B.chart p).left_inv hζ.2] using htr
  have hσp_diff : DifferentiableAt ℝ (σ.val p) (w z) :=
    ((σ.property.1 p).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hwz_ball)
  have hσpw_diff : DifferentiableAt ℝ (σ.val p ∘ w) z :=
    hσp_diff.comp z hw_ana.differentiableAt.real_of_complex
  have hσz_eq : σ.val q z = G z * σ.val p (w z) := hσ_eq.self_of_nhds
  have hαP : formAlphaP (σ.val q) z =
      (deriv w z).re * formAlphaP (σ.val p) (w z) + (deriv w z).im * formAlphaQ (σ.val p) (w z) +
        (deriv G z / G z).im := by
    unfold formAlphaP formAlphaQ
    rw [px_congr_nhds hσ_eq, px_mul hG_ana.differentiableAt.real_of_complex hσpw_diff,
      px_eq_deriv_of_differentiableAt hG_ana.differentiableAt,
      px_comp_holomorphic hσp_diff hw_ana.differentiableAt, hσz_eq]
    have hdiv : (deriv G z * (σ.val p ∘ w) z +
        G z * ((deriv w z).re • px (σ.val p) (w z) + (deriv w z).im • py (σ.val p) (w z))) /
        (G z * σ.val p (w z)) =
        deriv G z / G z + ((deriv w z).re : ℂ) * (px (σ.val p) (w z) / σ.val p (w z)) +
          ((deriv w z).im : ℂ) * (py (σ.val p) (w z) / σ.val p (w z)) := by
      simp only [Function.comp_apply, Complex.real_smul]
      field_simp [hGz_ne, hσp_nz]
      ring
    rw [hdiv]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    ring
  have hαQ : formAlphaQ (σ.val q) z =
      -(deriv w z).im * formAlphaP (σ.val p) (w z) + (deriv w z).re * formAlphaQ (σ.val p) (w z) +
        (deriv G z / G z).re := by
    unfold formAlphaP formAlphaQ
    rw [py_congr_nhds hσ_eq, py_mul hG_ana.differentiableAt.real_of_complex hσpw_diff,
      py_eq_I_mul_deriv_of_differentiableAt hG_ana.differentiableAt,
      py_comp_holomorphic hσp_diff hw_ana.differentiableAt, hσz_eq]
    have hdiv : (Complex.I * deriv G z * (σ.val p ∘ w) z +
        G z * (-(deriv w z).im • px (σ.val p) (w z) + (deriv w z).re • py (σ.val p) (w z))) /
        (G z * σ.val p (w z)) =
        Complex.I * (deriv G z / G z) -
          ((deriv w z).im : ℂ) * (px (σ.val p) (w z) / σ.val p (w z)) +
          ((deriv w z).re : ℂ) * (py (σ.val p) (w z) / σ.val p (w z)) := by
      simp only [Function.comp_apply, Complex.real_smul, Complex.ofReal_neg]
      field_simp [hGz_ne, hσp_nz]
      ring
    rw [hdiv]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, add_zero]
    ring
  rw [hβP, hαP, hβQ, hαQ]
  exact ⟨by ring, by ring⟩

/-! ### Part 1C: Winding Number `± 2π` and Chern-Weil Lower Bound `4π` -/

lemma unitCircle_apply_clm (A : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    A (Real.cos θ + Real.sin θ * Complex.I) =
      ((A 1).re * Real.cos θ + (A Complex.I).re * Real.sin θ : ℝ) +
        ((A 1).im * Real.cos θ + (A Complex.I).im * Real.sin θ : ℝ) * Complex.I := by
  have h1 : (Real.cos θ : ℂ) + Real.sin θ * Complex.I =
      Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.real_smul, Complex.one_re, Complex.one_im]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.real_smul, Complex.one_re, Complex.one_im]
      ring
  rw [h1, map_add, map_smul, map_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.real_smul]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.real_smul]
    ring

lemma norm_sq_unitCircle_clm (A : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2 =
      ((A 1).re * Real.cos θ + (A Complex.I).re * Real.sin θ) ^ 2 +
        ((A 1).im * Real.cos θ + (A Complex.I).im * Real.sin θ) ^ 2 := by
  rw [unitCircle_apply_clm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma linear_winding_integral {A : ℂ →L[ℝ] ℂ} (hdet : A.det ≠ 0) :
    ∃ k : ℤ,
      (∫ θ in (-Real.pi)..Real.pi,
        A.det / ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2) =
      (k : ℝ) * (2 * Real.pi) := by
  set a := (A 1).re
  set c := (A 1).im
  set b := (A Complex.I).re
  set d := (A Complex.I).im
  set D := A.det
  have hD_eq : D = a * d - b * c := det_clm_eq A
  have hB_pos : 0 < b ^ 2 + d ^ 2 := by
    have hAI_ne : A Complex.I ≠ 0 := fun h0 => Complex.I_ne_zero (clm_eq_zero_of_det_ne_zero hdet h0)
    simpa [b, d, sq, Complex.normSq_apply] using Complex.normSq_pos.mpr hAI_ne
  let f : ℝ → ℝ := fun θ => D / ((a * Real.cos θ + b * Real.sin θ) ^ 2 +
    (c * Real.cos θ + d * Real.sin θ) ^ 2)
  have hf_eq (θ : ℝ) : D / ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2 = f θ := by
    rw [norm_sq_unitCircle_clm]
  simp_rw [hf_eq]
  have hden_pos (θ : ℝ) : 0 < (a * Real.cos θ + b * Real.sin θ) ^ 2 +
      (c * Real.cos θ + d * Real.sin θ) ^ 2 := by
    rw [← norm_sq_unitCircle_clm]
    have hu_ne : (Real.cos θ : ℂ) + Real.sin θ * Complex.I ≠ 0 := by
      intro h0
      have hre : Real.cos θ = 0 := by
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re] at this
        linarith
      have him : Real.sin θ = 0 := by
        have := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im] at this
        linarith
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hre, him] at hcs
      norm_num at hcs
    exact pow_pos (norm_pos_iff.mpr fun hA0 => hu_ne (clm_eq_zero_of_det_ne_zero hdet hA0)) 2
  have hf_cont : Continuous f := by
    refine continuous_const.div ?_ fun θ => (hden_pos θ).ne'
    fun_prop
  have hf_per (θ : ℝ) : f (θ + Real.pi) = f θ ∧ f (θ - Real.pi) = f θ := by
    dsimp only [f]
    simp only [Real.cos_add_pi, Real.sin_add_pi, Real.cos_sub_pi, Real.sin_sub_pi]
    exact ⟨by ring_nf, by ring_nf⟩
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, f θ) =
      2 * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
    have hi (x y : ℝ) : IntervalIntegrable f volume x y := hf_cont.intervalIntegrable x y
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi (-Real.pi) (-(Real.pi / 2))) (hi (-(Real.pi / 2)) (Real.pi / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi (-Real.pi) (Real.pi / 2)) (hi (Real.pi / 2) Real.pi)
    have hleft : (∫ θ in (-Real.pi)..(-(Real.pi / 2)), f θ) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
      have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi / 2) f (-Real.pi)
      simp only [zero_add, show Real.pi / 2 + -Real.pi = -(Real.pi / 2) by ring] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simpa [sub_eq_add_neg] using (hf_per θ).2
    have hright : (∫ θ in (Real.pi / 2)..Real.pi, f θ) =
        ∫ θ in (-(Real.pi / 2))..(0 : ℝ), f θ := by
      have hc := intervalIntegral.integral_comp_add_right (a := -(Real.pi / 2)) (b := 0) f Real.pi
      simp only [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      exact (hf_per θ).1
    have hmid := intervalIntegral.integral_add_adjacent_intervals
      (hi (-(Real.pi / 2)) 0) (hi 0 (Real.pi / 2))
    linarith
  rw [hsplit]
  let G : ℝ → ℝ := fun θ =>
    Real.arctan (((a * b + c * d) + (b ^ 2 + d ^ 2) * Real.tan θ) / D)
  have hG_deriv : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt G (f θ) θ := by
    intro θ hθ
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have htan := Real.hasDerivAt_tan_of_mem_Ioo hθ
    have hlin : HasDerivAt (fun θ => ((a * b + c * d) + (b ^ 2 + d ^ 2) * Real.tan θ) / D)
        (((b ^ 2 + d ^ 2) * (1 / Real.cos θ ^ 2)) / D) θ := by
      have h1 := (htan.const_mul (b ^ 2 + d ^ 2)).const_add (a * b + c * d)
      simpa using h1.div_const D
    have harc := (Real.hasDerivAt_arctan _).comp θ hlin
    refine harc.congr_deriv ?_
    have hden := (hden_pos θ).ne'
    have hcos_ne := hcos.ne'
    have hsin_eq : Real.sin θ = Real.tan θ * Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
    set t := Real.tan θ
    have h1_pos : 0 < 1 + (((a * b + c * d) + (b ^ 2 + d ^ 2) * t) / D) ^ 2 := by positivity
    rw [hsin_eq] at hden
    have hqt : (a + b * t) ^ 2 + (c + d * t) ^ 2 ≠ 0 := by
      intro h0; apply hden; linear_combination Real.cos θ ^ 2 * h0
    dsimp only [f]
    rw [hsin_eq]
    field_simp [hdet, hcos_ne, h1_pos.ne', hqt]
    rw [hD_eq]
    ring
  rcases lt_or_gt_of_ne hdet with hD_neg | hD_pos
  · have htop : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 (-(Real.pi / 2))) := by
      have h1 : Tendsto (fun t : ℝ => ((a * b + c * d) + (b ^ 2 + d ^ 2) * t) / D) atTop atBot := by
        have hm : Tendsto (fun t : ℝ => ((b ^ 2 + d ^ 2) / D) * t + (a * b + c * d) / D)
            atTop atBot :=
          (Filter.tendsto_id.const_mul_atTop_of_neg
            (div_neg_of_pos_of_neg hB_pos hD_neg)).atBot_add tendsto_const_nhds
        exact hm.congr fun t => by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (h1.comp Real.tendsto_tan_pi_div_two)
    have hbot : Tendsto G (𝓝[>] (-(Real.pi / 2))) (𝓝 (Real.pi / 2)) := by
      have h1 : Tendsto (fun t : ℝ => ((a * b + c * d) + (b ^ 2 + d ^ 2) * t) / D) atBot atTop := by
        have hm : Tendsto (fun t : ℝ => ((b ^ 2 + d ^ 2) / D) * t + (a * b + c * d) / D)
            atBot atTop :=
          (Filter.tendsto_id.const_mul_atBot_of_neg
            (div_neg_of_pos_of_neg hB_pos hD_neg)).atTop_add tendsto_const_nhds
        exact hm.congr fun t => by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (h1.comp Real.tendsto_tan_neg_pi_div_two)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)
      hG_deriv (hf_cont.intervalIntegrable _ _) hbot htop
    refine ⟨-1, ?_⟩
    rw [hint]
    push_cast
    ring
  · have htop : Tendsto G (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) := by
      have h1 : Tendsto (fun t : ℝ => ((a * b + c * d) + (b ^ 2 + d ^ 2) * t) / D) atTop atTop := by
        have hm : Tendsto (fun t : ℝ => ((b ^ 2 + d ^ 2) / D) * t + (a * b + c * d) / D)
            atTop atTop :=
          (Filter.tendsto_id.const_mul_atTop
            (div_pos hB_pos hD_pos)).atTop_add tendsto_const_nhds
        exact hm.congr fun t => by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (h1.comp Real.tendsto_tan_pi_div_two)
    have hbot : Tendsto G (𝓝[>] (-(Real.pi / 2))) (𝓝 (-(Real.pi / 2))) := by
      have h1 : Tendsto (fun t : ℝ => ((a * b + c * d) + (b ^ 2 + d ^ 2) * t) / D) atBot atBot := by
        have hm : Tendsto (fun t : ℝ => ((b ^ 2 + d ^ 2) / D) * t + (a * b + c * d) / D)
            atBot atBot :=
          (Filter.tendsto_id.const_mul_atBot
            (div_pos hB_pos hD_pos)).atBot_add tendsto_const_nhds
        exact hm.congr fun t => by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (h1.comp Real.tendsto_tan_neg_pi_div_two)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)
      hG_deriv (hf_cont.intervalIntegrable _ _) hbot htop
    refine ⟨1, ?_⟩
    rw [hint]
    push_cast
    ring

def chiRad (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

def eta1 (w : ℂ) : ℝ := chiRad (‖w‖ ^ 2)

lemma chiRad_contDiff : ContDiff ℝ ∞ chiRad :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma eta1_contDiff : ContDiff ℝ ∞ eta1 := by
  have hnsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => (Complex.reCLM w) ^ 2 + (Complex.imCLM w) ^ 2 := by
      ext w
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      ring
    rw [this]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact chiRad_contDiff.comp hnsq

lemma chiRad_eq_one {s : ℝ} (hs : s ≤ 1) : chiRad s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma chiRad_eq_zero {s : ℝ} (hs : 2 ≤ s) : chiRad s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma px_py_eta1 (w : ℂ) :
    px eta1 w = 2 * w.re * deriv chiRad (‖w‖ ^ 2) ∧
      py eta1 w = 2 * w.im * deriv chiRad (‖w‖ ^ 2) := by
  have hnsq_eq : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    ext z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hd_nsq : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      (((2 : ℕ) • w.re ^ (2 - 1)) • (Complex.reCLM : ℂ →L[ℝ] ℝ) +
        ((2 : ℕ) • w.im ^ (2 - 1)) • (Complex.imCLM : ℂ →L[ℝ] ℝ)) w := by
    rw [hnsq_eq]
    exact (Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)
  have hd_eta : HasFDerivAt eta1
      (deriv chiRad (‖w‖ ^ 2) •
        (((2 : ℕ) • w.re ^ (2 - 1)) • (Complex.reCLM : ℂ →L[ℝ] ℝ) +
          ((2 : ℕ) • w.im ^ (2 - 1)) • (Complex.imCLM : ℂ →L[ℝ] ℝ))) w :=
    (chiRad_contDiff.differentiable (by simp) (‖w‖ ^ 2)).hasDerivAt.comp_hasFDerivAt w hd_nsq
  unfold px py
  rw [hd_eta.fderiv]
  simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨by ring, by ring⟩

lemma px_py_eta1_eq_zero_of_out {w : ℂ} (hw : ‖w‖ < 1 ∨ (3 / 2 : ℝ) < ‖w‖) :
    px eta1 w = 0 ∧ py eta1 w = 0 := by
  rcases hw with hlt | hgt
  · have heq : eta1 =ᶠ[𝓝 w] (fun _ => 1) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with z hz
      rw [mem_ball_zero_iff] at hz
      exact chiRad_eq_one (by nlinarith [norm_nonneg z])
    rw [px_congr_nhds heq, py_congr_nhds heq]
    simp [px, py]
  · have hopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have heq : eta1 =ᶠ[𝓝 w] (fun _ => 0) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      change (3 / 2 : ℝ) < ‖z‖ at hz
      exact chiRad_eq_zero (by nlinarith)
    rw [px_congr_nhds heq, py_congr_nhds heq]
    simp [px, py]

lemma cutoff_linear_curl_integral {A : ℂ →L[ℝ] ℂ} (hdet : A.det ≠ 0) :
    ∃ k : ℤ,
      (∫ w in Metric.ball (0 : ℂ) 2,
        -(px eta1 w * formAlphaQ A w - py eta1 w * formAlphaP A w)) =
      (k : ℝ) * (2 * Real.pi) := by
  let F : ℂ → ℝ := fun w => -(px eta1 w * formAlphaQ A w - py eta1 w * formAlphaP A w)
  have hF_supp_out (w : ℂ) (hw : ‖w‖ < 1 ∨ (3 / 2 : ℝ) < ‖w‖) : F w = 0 := by
    rcases px_py_eta1_eq_zero_of_out hw with ⟨h1, h2⟩
    simp [F, h1, h2]
  have hball_eq_univ : ∫ w in Metric.ball (0 : ℂ) 2, F w = ∫ w : ℂ, F w := by
    conv_rhs => rw [← setIntegral_univ]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Filter.Eventually.of_forall fun w ⟨_, hw2⟩ => ?_)
    rw [mem_ball_zero_iff, not_lt] at hw2
    exact hF_supp_out w (Or.inr (by linarith))
  rw [hball_eq_univ, ← Complex.integral_comp_polarCoord_symm F]
  have hpolar_val (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • F (Complex.polarCoord.symm p) =
        (-2 * p.1 * deriv chiRad (p.1 ^ 2)) *
          (A.det / ‖A (Real.cos p.2 + Real.sin p.2 * Complex.I)‖ ^ 2) := by
    have hr : 0 < p.1 := hp.1
    set r := p.1
    set θ := p.2
    set u : ℂ := Real.cos θ + Real.sin θ * Complex.I
    have hw_eq : Complex.polarCoord.symm p = (r : ℝ) • u := by
      rw [Complex.polarCoord_symm_apply]
      simp only [u, r, θ, Complex.real_smul]
    have hnorm_w : ‖Complex.polarCoord.symm p‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    rcases px_py_eta1 (Complex.polarCoord.symm p) with ⟨hpx_e, hpy_e⟩
    have hpx_A : px A (Complex.polarCoord.symm p) = A 1 := by
      unfold px; rw [A.fderiv]
    have hpy_A : py A (Complex.polarCoord.symm p) = A Complex.I := by
      unfold py; rw [A.fderiv]
    have hAw : A (Complex.polarCoord.symm p) = (r : ℂ) * A u := by
      rw [hw_eq, map_smul, Complex.real_smul]
    have hu_ne : u ≠ 0 := by
      intro h0
      have hre : Real.cos θ = 0 := by
        have := congrArg Complex.re h0
        simp only [u, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re] at this
        linarith
      have him : Real.sin θ = 0 := by
        have := congrArg Complex.im h0
        simp only [u, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im] at this
        linarith
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hre, him] at hcs; norm_num at hcs
    have hAu_ne : A u ≠ 0 := fun h0 => hu_ne (clm_eq_zero_of_det_ne_zero hdet h0)
    have hnsq_Au : Complex.normSq (A u) = ‖A u‖ ^ 2 := (Complex.sq_norm (A u)).symm
    have hPA : formAlphaP A (Complex.polarCoord.symm p) =
        r⁻¹ * ((A 1).im * (A u).re - (A 1).re * (A u).im) / ‖A u‖ ^ 2 := by
      unfold formAlphaP
      rw [hpx_A, hAw]
      have hdiv : A 1 / ((r : ℂ) * A u) = (r⁻¹ : ℝ) * (A 1 / A u) := by
        push_cast; field_simp [hr.ne', hAu_ne]
      rw [hdiv]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.div_im, hnsq_Au]
      ring
    have hQA : formAlphaQ A (Complex.polarCoord.symm p) =
        r⁻¹ * ((A Complex.I).im * (A u).re - (A Complex.I).re * (A u).im) / ‖A u‖ ^ 2 := by
      unfold formAlphaQ
      rw [hpy_A, hAw]
      have hdiv : A Complex.I / ((r : ℂ) * A u) = (r⁻¹ : ℝ) * (A Complex.I / A u) := by
        push_cast; field_simp [hr.ne', hAu_ne]
      rw [hdiv]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.div_im, hnsq_Au]
      ring
    have hre_w : (Complex.polarCoord.symm p).re = r * Real.cos θ := by
      rw [hw_eq]
      simp only [u, Complex.real_smul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him_w : (Complex.polarCoord.symm p).im = r * Real.sin θ := by
      rw [hw_eq]
      simp only [u, Complex.real_smul, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hAu_re : (A u).re = (A 1).re * Real.cos θ + (A Complex.I).re * Real.sin θ := by
      rw [unitCircle_apply_clm]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hAu_im : (A u).im = (A 1).im * Real.cos θ + (A Complex.I).im * Real.sin θ := by
      rw [unitCircle_apply_clm]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    dsimp only [F]
    rw [hpx_e, hpy_e, hnorm_w, hre_w, him_w, hPA, hQA, hAu_re, hAu_im, det_clm_eq]
    have hAu_pos : 0 < ‖A u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hAu_ne) 2
    have hcs := Real.cos_sq_add_sin_sq θ
    simp only [smul_eq_mul]
    field_simp [hr.ne', hAu_pos.ne']
    linear_combination -deriv chiRad (r ^ 2) *
      ((A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im) * hcs
  change ∃ k : ℤ, (∫ p in polarCoord.target, p.1 • F (Complex.polarCoord.symm p)) = _
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_val]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun r : ℝ => -2 * r * deriv chiRad (r ^ 2))
      (g := fun θ : ℝ => A.det / ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2)]
  have hr_int : (∫ r in Set.Ioi (0 : ℝ), -2 * r * deriv chiRad (r ^ 2)) = 1 := by
    have h_ioc : (∫ r in Set.Ioi (0 : ℝ), -2 * r * deriv chiRad (r ^ 2)) =
        ∫ r in Set.Ioc (0 : ℝ) 2, -2 * r * deriv chiRad (r ^ 2) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun r ⟨hr0, hr2⟩ => ?_)
      have hgt : 2 < r := lt_of_not_ge fun hle => hr2 ⟨hr0, hle⟩
      have heq : chiRad =ᶠ[𝓝 (r ^ 2)] (fun _ => 0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds
          (show (2 : ℝ) < r ^ 2 by nlinarith)] with s hs
        exact chiRad_eq_zero (le_of_lt hs)
      rw [heq.deriv_eq, deriv_const, mul_zero]
    rw [h_ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hderiv_r : ∀ r ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun t : ℝ => -chiRad (t ^ 2)) (-2 * r * deriv chiRad (r ^ 2)) r := by
      intro r _
      have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r :=
        hasDerivAt_pow 2 r
      have hd2 := ((chiRad_contDiff.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r hd1).neg
      refine hd2.congr_deriv ?_
      simp; ring
    have hcont_r : Continuous (fun r : ℝ => -2 * r * deriv chiRad (r ^ 2)) := by
      have hd_cont : Continuous (deriv chiRad) :=
        chiRad_contDiff.continuous_deriv (by simp)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r (hcont_r.intervalIntegrable _ _)]
    rw [chiRad_eq_zero (by norm_num : (2 : ℝ) ≤ 2 ^ 2),
      chiRad_eq_one (by norm_num : (0 : ℝ) ^ 2 ≤ 1)]
    ring
  have hθ_eq : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      A.det / ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi,
        A.det / ‖A (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  obtain ⟨k, hk⟩ := linear_winding_integral hdet
  exact ⟨k, by rw [hr_int, hθ_eq, hk, one_mul]⟩

lemma laplacian_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : (Δ f) z = (Δ g) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [(h.iteratedFDeriv ℝ 2).self_of_nhds]

lemma laplacian_add_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    (Δ (fun w => f w + g w)) z = (Δ f) z + (Δ g) z := by
  have hdf := differentiableAt_fderiv_of_contDiffAt_two hf
  have hdg := differentiableAt_fderiv_of_contDiffAt_two hg
  have hd_add := differentiableAt_fderiv_of_contDiffAt_two (hf.add hg)
  change (Δ (f + g)) z = (Δ f) z + (Δ g) z
  rw [← px_px_add_py_py_eq_laplacian (f + g) z hd_add,
    ← px_px_add_py_py_eq_laplacian f z hdf,
    ← px_px_add_py_py_eq_laplacian g z hdg]
  have hpx_eq : px (f + g) =ᶠ[𝓝 z] fun w => px f w + px g w := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with w ⟨hwf, hwg⟩
    exact px_add (hwf.differentiableAt two_ne_zero) (hwg.differentiableAt two_ne_zero)
  have hpy_eq : py (f + g) =ᶠ[𝓝 z] fun w => py f w + py g w := by
    filter_upwards [(hf.eventually (by simp)).and (hg.eventually (by simp))] with w ⟨hwf, hwg⟩
    exact py_add (hwf.differentiableAt two_ne_zero) (hwg.differentiableAt two_ne_zero)
  rw [px_congr_nhds hpx_eq, py_congr_nhds hpy_eq,
    px_add (f := px f) (g := px g) (hdf.clm_apply (differentiableAt_const _))
      (hdg.clm_apply (differentiableAt_const _)),
    py_add (f := py f) (g := py g) (hdf.clm_apply (differentiableAt_const _))
      (hdg.clm_apply (differentiableAt_const _))]
  abel

lemma RiemannBundle.φ_lap_trans {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
    (hxp : (B.chart q).symm z ∈ (B.chart p).source) :
    (Δ (B.φ q)) z = ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 *
      (Δ (B.φ p)) (B.chart p ((B.chart q).symm z)) := by
  set w : ℂ → ℂ := B.chart p ∘ (B.chart q).symm
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  have hxq : (B.chart q).symm z ∈ (B.chart q).source := (B.chart q).map_target hzt
  have hw_ana : AnalyticAt ℂ w z := B.coord_holo p q z ⟨hzt, hxp⟩
  set G : ℂ → ℂ := (B.g p q ∘ (B.chart p).symm) ∘ w
  have hG_ana : AnalyticAt ℂ G z :=
    AnalyticAt.comp (g := B.g p q ∘ (B.chart p).symm) (f := w)
      (B.g_holo p q _ ⟨(B.chart p).map_source hxp,
        by simp [w, (B.chart p).left_inv hxp, hxq]⟩) hw_ana
  have hGz_ne : G z ≠ 0 := by
    change B.g p q ((B.chart p).symm (w z)) ≠ 0
    dsimp only [w, Function.comp_apply]
    rw [(B.chart p).left_inv hxp]
    exact B.g_ne p q _ hxp hxq
  have hφ_eq : B.φ q =ᶠ[𝓝 z] fun ζ => (B.φ p ∘ w) ζ + (2 : ℝ) • Real.log ‖G ζ‖ := by
    filter_upwards [(B.isOpen_overlap p q).mem_nhds ⟨hzt, hxp⟩] with ζ hζ
    have hζq : (B.chart q).symm ζ ∈ (B.chart q).source := (B.chart q).map_target hζ.1
    have htr := B.φ_trans p q ((B.chart q).symm ζ) hζ.2 hζq
    rw [(B.chart q).right_inv hζ.1] at htr
    have hGζ : G ζ = B.g p q ((B.chart q).symm ζ) := by
      simp [G, w, (B.chart p).left_inv hζ.2]
    change B.φ q ζ = B.φ p (B.chart p ((B.chart q).symm ζ)) + 2 * Real.log ‖G ζ‖
    rw [hGζ]; linarith
  have hwz_ball : w z ∈ Metric.ball 0 4 := by
    rw [← B.target_eq p]; exact (B.chart p).map_source hxp
  have hφp2 : ContDiffAt ℝ 2 (B.φ p) (w z) :=
    ((B.φ_smooth p).contDiffAt (isOpen_ball.mem_nhds hwz_ball)).of_le (by decide)
  have hφpw2 : ContDiffAt ℝ 2 (B.φ p ∘ w) z :=
    hφp2.comp z (hw_ana.contDiffAt.restrict_scalars ℝ)
  have hharm := hG_ana.harmonicAt_log_norm hGz_ne
  rw [laplacian_congr_nhds hφ_eq, laplacian_add_at hφpw2 (hharm.1.const_smul (2 : ℝ))]
  change (Δ (B.φ p ∘ w)) z + (Δ ((2 : ℝ) • fun x => Real.log ‖G x‖)) z = _
  rw [InnerProductSpace.laplacian_smul (2 : ℝ) hharm.1, hharm.2.self_of_nhds,
    Pi.zero_apply, smul_zero, add_zero, laplacian_comp_holomorphic hφp2 hw_ana]
  rfl

def etaEps (ε : ℝ) (z : ℂ) : ℝ := eta1 (ε⁻¹ • z)

lemma etaEps_contDiff (ε : ℝ) : ContDiff ℝ ∞ (etaEps ε) :=
  eta1_contDiff.comp (contDiff_id.const_smul ε⁻¹)

lemma etaEps_eq_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ ≤ ε) : etaEps ε z = 1 := by
  unfold etaEps eta1
  apply chiRad_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow]
  have h1 : ε⁻¹ * ‖z‖ ≤ 1 := (inv_mul_le_iff₀ hε).mpr (by linarith)
  have h0 : 0 ≤ ε⁻¹ * ‖z‖ := by positivity
  nlinarith

lemma etaEps_eq_zero {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : (3 / 2) * ε ≤ ‖z‖) : etaEps ε z = 0 := by
  unfold etaEps eta1
  apply chiRad_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have h1 : 3 / 2 ≤ ε⁻¹ * ‖z‖ := (le_inv_mul_iff₀ hε).mpr (by linarith)
  nlinarith

lemma px_py_etaEps (ε : ℝ) (z : ℂ) :
    px (etaEps ε) z = ε⁻¹ * px eta1 (ε⁻¹ • z) ∧
      py (etaEps ε) z = ε⁻¹ * py eta1 (ε⁻¹ • z) := by
  have hd_lin : HasFDerivAt (fun w : ℂ => ε⁻¹ • w) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := ℂ) z).const_smul ε⁻¹
  have hd_eta : HasFDerivAt (etaEps ε)
      ((fderiv ℝ eta1 (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (eta1_contDiff.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt.comp z hd_lin
  unfold px py
  rw [hd_eta.fderiv]
  simp [smul_eq_mul]

lemma px_py_etaEps_eq_zero_of_out {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : ‖z‖ < ε ∨ (3 / 2) * ε < ‖z‖) :
    px (etaEps ε) z = 0 ∧ py (etaEps ε) z = 0 := by
  have hout : ‖ε⁻¹ • z‖ < 1 ∨ (3 / 2 : ℝ) < ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    rcases hz with hlt | hgt
    · exact Or.inl ((inv_mul_lt_iff₀ hε).mpr (by linarith))
    · exact Or.inr ((lt_inv_mul_iff₀ hε).mpr (by linarith))
  rcases px_py_eta1_eq_zero_of_out hout with ⟨h1, h2⟩
  rcases px_py_etaEps ε z with ⟨hx, hy⟩
  rw [hx, hy, h1, h2]
  simp

lemma cutoff_nondeg_zero_tendsto {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 4))
    (hf0 : f 0 = 0) (hdet : (fderiv ℝ f 0).det ≠ 0)
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_seq n) (hε_le : ∀ n, ε_seq n ≤ 1)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0)) :
    ∃ k : ℤ, Tendsto (fun n =>
      ∫ z in Metric.ball (0 : ℂ) 3,
        -(px (etaEps (ε_seq n)) z * formAlphaQ f z -
          py (etaEps (ε_seq n)) z * formAlphaP f z))
      atTop (𝓝 ((k : ℝ) * (2 * Real.pi))) := by
  set A := fderiv ℝ f 0
  obtain ⟨k, hk⟩ := cutoff_linear_curl_integral (A := A) hdet
  refine ⟨k, ?_⟩
  rw [← hk]
  let H (ε : ℝ) (w : ℂ) : ℝ :=
    -(px eta1 w * (py f (ε • w) / (ε⁻¹ • f (ε • w))).im -
      py eta1 w * (px f (ε • w) / (ε⁻¹ • f (ε • w))).im)
  let H₀ (w : ℂ) : ℝ := -(px eta1 w * formAlphaQ A w - py eta1 w * formAlphaP A w)
  have hchange (n : ℕ) :
      (∫ z in Metric.ball (0 : ℂ) 3,
        -(px (etaEps (ε_seq n)) z * formAlphaQ f z -
          py (etaEps (ε_seq n)) z * formAlphaP f z)) =
      ∫ w in Metric.ball (0 : ℂ) 2, H (ε_seq n) w := by
    set ε := ε_seq n
    have hε : 0 < ε := hε_pos n
    have hε1 : ε ≤ 1 := hε_le n
    let φ : ℂ → ℂ := fun w => (ε : ℂ) * w
    have hφ_sub : φ '' Metric.ball (0 : ℂ) 2 ⊆ Metric.ball (0 : ℂ) 3 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw ⊢
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      nlinarith
    have hsdiff : ∫ z in Metric.ball (0 : ℂ) 3,
        -(px (etaEps ε) z * formAlphaQ f z - py (etaEps ε) z * formAlphaP f z) =
        ∫ z in φ '' Metric.ball (0 : ℂ) 2,
          -(px (etaEps ε) z * formAlphaQ f z - py (etaEps ε) z * formAlphaP f z) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet hφ_sub
        (Filter.Eventually.of_forall fun z ⟨_, hz_not⟩ => ?_)
      have hge : 2 * ε ≤ ‖z‖ := by
        by_contra hlt
        replace hlt : ‖z‖ < 2 * ε := lt_of_not_ge hlt
        apply hz_not
        refine ⟨ε⁻¹ • z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
          exact (inv_mul_lt_iff₀ hε).mpr (by linarith)
        · simp [φ, Complex.real_smul, hε.ne']
      rcases px_py_etaEps_eq_zero_of_out (z := z) hε (Or.inr (by linarith)) with ⟨h1, h2⟩
      simp [h1, h2]
    have hφ_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 2,
        HasFDerivWithinAt φ (fderiv ℝ φ w) (Metric.ball (0 : ℂ) 2) w := fun w _ =>
      ((differentiableAt_id.const_mul (ε : ℂ)).real_of_complex).hasFDerivAt.hasFDerivWithinAt
    have hφ_inj : Set.InjOn φ (Metric.ball (0 : ℂ) 2) :=
      (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hε.ne')).injOn
    rw [hsdiff,
      integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet hφ_deriv hφ_inj]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun w _ => ?_
    have hφ_holo : DifferentiableAt ℂ φ w := differentiableAt_id.const_mul (ε : ℂ)
    have hderiv_φ : deriv φ w = (ε : ℂ) := by simp [φ]
    rw [det_fderiv_real_of_differentiableAt hφ_holo, hderiv_φ, Complex.norm_real,
      Real.norm_of_nonneg hε.le, abs_of_nonneg (sq_nonneg _)]
    have hφw : φ w = ε • w := by simp [φ, Complex.real_smul]
    rw [hφw]
    rcases px_py_etaEps ε (ε • w) with ⟨hx, hy⟩
    have hinv_smul : ε⁻¹ • (ε • w) = w := inv_smul_smul₀ hε.ne' w
    rw [hinv_smul] at hx hy
    have him_scale (u v : ℂ) : ε * (u / v).im = (u / (ε⁻¹ • v)).im := by
      have h1 : u / (ε⁻¹ • v) = (ε : ℂ) * (u / v) := by
        rw [Complex.real_smul]
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        push_cast
        field_simp [hεc]
      rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    dsimp only [H, formAlphaP, formAlphaQ]
    rw [hx, hy, smul_eq_mul]
    have hmul1 : ε ^ 2 * (ε⁻¹ * px eta1 w * (py f (ε • w) / f (ε • w)).im) =
        px eta1 w * (ε * (py f (ε • w) / f (ε • w)).im) := by
      field_simp [hε.ne']
    have hmul2 : ε ^ 2 * (ε⁻¹ * py eta1 w * (px f (ε • w) / f (ε • w)).im) =
        py eta1 w * (ε * (px f (ε • w) / f (ε • w)).im) := by
      field_simp [hε.ne']
    have hlin : ε ^ 2 * -(ε⁻¹ * px eta1 w * (py f (ε • w) / f (ε • w)).im -
        ε⁻¹ * py eta1 w * (px f (ε • w) / f (ε • w)).im) =
        -(ε ^ 2 * (ε⁻¹ * px eta1 w * (py f (ε • w) / f (ε • w)).im) -
          ε ^ 2 * (ε⁻¹ * py eta1 w * (px f (ε • w) / f (ε • w)).im)) := by ring
    rw [hlin, hmul1, hmul2, him_scale, him_scale]
  simp_rw [hchange]
  obtain ⟨c, hc_pos, hA_low⟩ := clm_lower_bound_of_det_ne_zero hdet
  have hf_diff0 : DifferentiableAt ℝ f 0 :=
    (hf.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp
    (hf_diff0.hasFDerivAt.isLittleO.bound (show (0 : ℝ) < c / 2 by positivity))
  let δ₁ := min (δ₀ / 2) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) zero_lt_one
  have hpx_eta_cont : Continuous (px eta1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (eta1_contDiff.continuous_fderiv (by simp))
  have hpy_eta_cont : Continuous (py eta1) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (eta1_contDiff.continuous_fderiv (by simp))
  have hcb2_sub : Metric.closedBall (0 : ℂ) 2 ⊆ Metric.ball (0 : ℂ) 4 :=
    closedBall_subset_ball (by norm_num)
  have hpx_f_cont : ContinuousOn (px f) (Metric.ball 0 4) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have hpy_f_cont : ContinuousOn (py f) (Metric.ball 0 4) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have hcb2_comp : IsCompact (Metric.closedBall (0 : ℂ) 2) := isCompact_closedBall 0 2
  obtain ⟨M_η, hM_η⟩ := hcb2_comp.exists_bound_of_continuousOn
    (hpx_eta_cont.norm.add hpy_eta_cont.norm).continuousOn
  obtain ⟨M_f, hM_f⟩ := hcb2_comp.exists_bound_of_continuousOn
    ((hpx_f_cont.norm.add hpy_f_cont.norm).mono hcb2_sub)
  have hMη_nonneg : 0 ≤ M_η := by
    have := hM_η 0 (mem_closedBall_self (by norm_num))
    dsimp only [Pi.add_apply] at this
    exact le_trans (by positivity) this
  have hMf_nonneg : 0 ≤ M_f := by
    have := hM_f 0 (mem_closedBall_self (by norm_num))
    dsimp only [Pi.add_apply] at this
    exact le_trans (by positivity) this
  let B_dom : ℝ := 2 * (M_η * M_f / (c / 2))
  have hlow_scaled {ε : ℝ} (hε0 : 0 < ε) (hεδ : ε < δ₁) {w : ℂ} (hw2 : w ∈ Metric.ball (0 : ℂ) 2) :
      (c / 2) * ‖w‖ ≤ ‖ε⁻¹ • f (ε • w)‖ := by
    rw [mem_ball_zero_iff] at hw2
    have hnorm_ew : dist (ε • w) 0 < δ₀ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε0.le]
      have h1 : δ₁ ≤ δ₀ / 2 := min_le_left _ _
      nlinarith
    have hbo := hδ₀_ball hnorm_ew
    rw [hf0, sub_zero, sub_zero, map_smul, norm_smul, Real.norm_of_nonneg hε0.le] at hbo
    have hsub : ‖ε • (ε⁻¹ • f (ε • w) - A w)‖ = ε * ‖ε⁻¹ • f (ε • w) - A w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
    have hsmul_eq : f (ε • w) - ε • A w = ε • (ε⁻¹ • f (ε • w) - A w) := by
      rw [smul_sub, smul_inv_smul₀ hε0.ne']
    rw [hsmul_eq, hsub] at hbo
    have hbo' : ‖ε⁻¹ • f (ε • w) - A w‖ ≤ (c / 2) * ‖w‖ :=
      (mul_le_mul_iff_right₀ hε0).mp (by linear_combination hbo)
    have hAw := hA_low w
    have htri : ‖A w‖ - ‖ε⁻¹ • f (ε • w) - A w‖ ≤ ‖ε⁻¹ • f (ε • w)‖ := by
      have := norm_sub_norm_le (A w) (A w - ε⁻¹ • f (ε • w))
      rw [sub_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  have hev_lt : ∀ᶠ n in atTop, ε_seq n < δ₁ :=
    hε_lim.eventually (gt_mem_nhds hδ₁_pos)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B_dom) ?_ ?_ ?_ ?_
  · refine hev_lt.mono fun n hn => ?_
    have hcont : ContinuousOn (H (ε_seq n)) (Metric.ball 0 2) := by
      intro w hw
      apply ContinuousAt.continuousWithinAt
      by_cases hw1 : ‖w‖ < 1
      · have heq : H (ε_seq n) =ᶠ[𝓝 w] (fun _ => 0) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw1)] with z hz
          rw [mem_ball_zero_iff] at hz
          rcases px_py_eta1_eq_zero_of_out (Or.inl hz) with ⟨hx, hy⟩
          simp [H, hx, hy]
        exact continuousAt_const.congr heq.symm
      · have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hw1
        have hew_mem : ε_seq n • w ∈ Metric.ball (0 : ℂ) 4 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hε_pos n).le]
          rw [mem_ball_zero_iff] at hw
          have : δ₁ ≤ 1 := min_le_right _ _
          nlinarith
        have h_scale_cont : ContinuousAt (fun z : ℂ => ε_seq n • z) w := by fun_prop
        have hf_cont : ContinuousAt (fun z : ℂ => (ε_seq n)⁻¹ • f (ε_seq n • z)) w :=
          (continuousAt_const (y := (ε_seq n)⁻¹)).smul
            (ContinuousAt.comp (g := f) (f := fun z => ε_seq n • z)
              (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hew_mem)) h_scale_cont)
        have hpx_at : ContinuousAt (fun z : ℂ => px f (ε_seq n • z)) w :=
          (hpx_f_cont.continuousAt (isOpen_ball.mem_nhds hew_mem)).comp h_scale_cont
        have hpy_at : ContinuousAt (fun z : ℂ => py f (ε_seq n • z)) w :=
          (hpy_f_cont.continuousAt (isOpen_ball.mem_nhds hew_mem)).comp h_scale_cont
        have hdenom_ne : (ε_seq n)⁻¹ • f (ε_seq n • w) ≠ 0 := by
          have hpos : 0 < (c / 2) * ‖w‖ := mul_pos (by positivity) (norm_pos_iff.mpr hw_ne)
          exact norm_pos_iff.mp (lt_of_lt_of_le hpos (hlow_scaled (hε_pos n) hn hw))
        have hdiv1 : ContinuousAt (fun z => (py f (ε_seq n • z) / ((ε_seq n)⁻¹ • f (ε_seq n • z))).im) w :=
          Complex.imCLM.continuous.continuousAt.comp (hpy_at.div hf_cont hdenom_ne)
        have hdiv2 : ContinuousAt (fun z => (px f (ε_seq n • z) / ((ε_seq n)⁻¹ • f (ε_seq n • z))).im) w :=
          Complex.imCLM.continuous.continuousAt.comp (hpx_at.div hf_cont hdenom_ne)
        exact (((hpx_eta_cont.continuousAt.mul hdiv1).sub
          (hpy_eta_cont.continuousAt.mul hdiv2)).neg)
    exact hcont.aestronglyMeasurable measurableSet_ball
  · refine hev_lt.mono fun n hn => ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun w hw => ?_
    by_cases hout : ‖w‖ < 1 ∨ (3 / 2 : ℝ) < ‖w‖
    · rcases px_py_eta1_eq_zero_of_out hout with ⟨hx, hy⟩
      simp only [H, hx, hy, zero_mul, sub_self, neg_zero, Real.norm_eq_abs, abs_zero]
      dsimp only [B_dom]
      positivity
    · push Not at hout
      rcases hout with ⟨hw1, hw32⟩
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) 2 := ball_subset_closedBall hw
      have hew_cb : ε_seq n • w ∈ Metric.closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hε_pos n).le]
        have : δ₁ ≤ 1 := min_le_right _ _
        nlinarith
      have hden_ge : c / 2 ≤ ‖(ε_seq n)⁻¹ • f (ε_seq n • w)‖ :=
        le_trans (by nlinarith) (hlow_scaled (hε_pos n) hn hw)
      have hη_bd := hM_η w hw_cb
      dsimp only [Pi.add_apply] at hη_bd
      rw [Real.norm_of_nonneg (by positivity)] at hη_bd
      have hf_bd := hM_f (ε_seq n • w) hew_cb
      dsimp only [Pi.add_apply] at hf_bd
      rw [Real.norm_of_nonneg (by positivity)] at hf_bd
      have hpx_e_le : |px eta1 w| ≤ M_η := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hη_bd; linarith [abs_nonneg (py eta1 w)]
      have hpy_e_le : |py eta1 w| ≤ M_η := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hη_bd; linarith [abs_nonneg (px eta1 w)]
      have hpx_f_le : ‖px f (ε_seq n • w)‖ ≤ M_f := by linarith [norm_nonneg (py f (ε_seq n • w))]
      have hpy_f_le : ‖py f (ε_seq n • w)‖ ≤ M_f := by linarith [norm_nonneg (px f (ε_seq n • w))]
      have him1 : |(py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| ≤ M_f / (c / 2) := by
        calc |(py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im|
            ≤ ‖py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))‖ := Complex.abs_im_le_norm _
          _ = ‖py f (ε_seq n • w)‖ / ‖(ε_seq n)⁻¹ • f (ε_seq n • w)‖ := norm_div _ _
          _ ≤ M_f / (c / 2) := div_le_div₀ hMf_nonneg hpy_f_le (by positivity) hden_ge
      have him2 : |(px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| ≤ M_f / (c / 2) := by
        calc |(px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im|
            ≤ ‖px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))‖ := Complex.abs_im_le_norm _
          _ = ‖px f (ε_seq n • w)‖ / ‖(ε_seq n)⁻¹ • f (ε_seq n • w)‖ := norm_div _ _
          _ ≤ M_f / (c / 2) := div_le_div₀ hMf_nonneg hpx_f_le (by positivity) hden_ge
      dsimp only [H, B_dom]
      rw [Real.norm_eq_abs, abs_neg]
      calc |px eta1 w * (py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im -
              py eta1 w * (px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im|
          ≤ |px eta1 w * (py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| +
              |py eta1 w * (px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| := abs_sub _ _
        _ = |px eta1 w| * |(py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| +
              |py eta1 w| * |(px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ M_η * (M_f / (c / 2)) + M_η * (M_f / (c / 2)) :=
            add_le_add (mul_le_mul hpx_e_le him1 (abs_nonneg _) hMη_nonneg)
              (mul_le_mul hpy_e_le him2 (abs_nonneg _) hMη_nonneg)
        _ = 2 * (M_η * M_f / (c / 2)) := by ring
  · exact MeasureTheory.integrableOn_const
  · refine ae_restrict_of_forall_mem measurableSet_ball fun w hw => ?_
    by_cases hout : ‖w‖ < 1 ∨ (3 / 2 : ℝ) < ‖w‖
    · rcases px_py_eta1_eq_zero_of_out hout with ⟨hx, hy⟩
      simp [H, hx, hy]
    · push Not at hout
      have hw_ne : w ≠ 0 := by intro h0; simp [h0] at hout; norm_num at hout
      have hAw_ne : A w ≠ 0 := fun h0 => hw_ne (clm_eq_zero_of_det_ne_zero hdet h0)
      have hew_lim : Tendsto (fun n => ε_seq n • w) atTop (𝓝 0) := by
        simpa using hε_lim.smul_const w
      have hpx_lim : Tendsto (fun n => px f (ε_seq n • w)) atTop (𝓝 (px A w)) := by
        have hpxA : px A w = px f 0 := by unfold px; rw [A.fderiv]
        rw [hpxA]
        exact (hpx_f_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).tendsto.comp hew_lim
      have hpy_lim : Tendsto (fun n => py f (ε_seq n • w)) atTop (𝓝 (py A w)) := by
        have hpyA : py A w = py f 0 := by unfold py; rw [A.fderiv]
        rw [hpyA]
        exact (hpy_f_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).tendsto.comp hew_lim
      have hf_lim : Tendsto (fun n => (ε_seq n)⁻¹ • f (ε_seq n • w)) atTop (𝓝 (A w)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        have hη' : 0 < η / (‖w‖ + 1) := div_pos hη (by positivity)
        obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp
          (hf_diff0.hasFDerivAt.isLittleO.bound hη')
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim (r / 2) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have hεn_lt : ε_seq n < r / 2 := by
          have := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at this
          exact this
        have hdist_ew : dist (ε_seq n • w) 0 < r := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hε_pos n).le]
          rw [mem_ball_zero_iff] at hw
          nlinarith
        have hbo := hr_ball hdist_ew
        rw [hf0, sub_zero, sub_zero, map_smul, norm_smul, Real.norm_of_nonneg (hε_pos n).le] at hbo
        have hsmul_eq : f (ε_seq n • w) - ε_seq n • A w =
            ε_seq n • ((ε_seq n)⁻¹ • f (ε_seq n • w) - A w) := by
          rw [smul_sub, smul_inv_smul₀ (hε_pos n).ne']
        rw [hsmul_eq, norm_smul, Real.norm_of_nonneg (hε_pos n).le] at hbo
        rw [dist_eq_norm]
        have hle1 : ‖(ε_seq n)⁻¹ • f (ε_seq n • w) - A w‖ ≤ η / (‖w‖ + 1) * ‖w‖ :=
          (mul_le_mul_iff_right₀ (hε_pos n)).mp (by linear_combination hbo)
        have hlt2 : η / (‖w‖ + 1) * ‖w‖ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        exact lt_of_le_of_lt hle1 hlt2
      have hdiv1 : Tendsto (fun n => (py f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im)
          atTop (𝓝 (formAlphaQ A w)) :=
        Complex.imCLM.continuous.tendsto _ |>.comp (hpy_lim.div hf_lim hAw_ne)
      have hdiv2 : Tendsto (fun n => (px f (ε_seq n • w) / ((ε_seq n)⁻¹ • f (ε_seq n • w))).im)
          atTop (𝓝 (formAlphaP A w)) :=
        Complex.imCLM.continuous.tendsto _ |>.comp (hpx_lim.div hf_lim hAw_ne)
      exact (((hdiv1.const_mul (px eta1 w)).sub (hdiv2.const_mul (py eta1 w))).neg)

lemma px_mul_real {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    px (fun w => f w * g w) z = px f z * g z + f z * px g z := by
  change fderiv ℝ (f * g) z 1 = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [px, mul_comm, add_comm]

lemma py_mul_real {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    py (fun w => f w * g w) z = py f z * g z + f z * py g z := by
  change fderiv ℝ (f * g) z Complex.I = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [py, mul_comm, add_comm]

lemma contDiffOn_laplacian_of_isOpen {f : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Δ f) U := by
  have hpx : ContDiffOn ℝ ∞ (px f) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by simp))
  have hpy : ContDiffOn ℝ ∞ (py f) U :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by simp))
  have hpxx : ContDiffOn ℝ ∞ (px (px f)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn
      (hpx.fderiv_of_isOpen hU (by simp))
  have hpyy : ContDiffOn ℝ ∞ (py (py f)) U :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn
      (hpy.fderiv_of_isOpen hU (by simp))
  refine (hpxx.add hpyy).congr fun z hz => ?_
  exact (px_px_add_py_py_eq_laplacian f z
    (differentiableAt_fderiv_of_contDiffAt_two
      ((hf.contDiffAt (hU.mem_nhds hz)).of_le (by decide)))).symm

lemma intX_pos_of_pos {X : Type*} [TopologicalSpace X] [Nonempty X]
    {B : RiemannBundle X} (C : AtlasCover B) (F : X → ℂ → ℝ)
    (hcont : ∀ q, ContinuousOn (F q) (Metric.ball 0 4))
    (hpos : ∀ q z, z ∈ Metric.ball 0 4 → 0 < F q z) :
    0 < intX C F := by
  unfold intX
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hsum1 := C.ρ_sum x₀
  obtain ⟨k₀, _, hk₀⟩ : ∃ k ∈ Finset.univ, 0 < C.ρ k x₀ := by
    by_contra hall
    push Not at hall
    have hle : ∑ k ∈ Finset.univ, C.ρ k x₀ ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    exact smul_nonneg (C.ρ_nonneg k _) (hpos (C.pts k) z (ball_subset_ball (by norm_num) hz)).le
  · let g : ℂ → ℝ := fun z => C.ρ k₀ ((B.chart (C.pts k₀)).symm z) • F (C.pts k₀) z
    have hg_int : IntegrableOn g (Metric.ball 0 3) :=
      integrableOn_ball3_of_continuousOn C k₀ (hcont (C.pts k₀))
    have hg_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℂ) 3)] g :=
      ae_restrict_of_forall_mem measurableSet_ball fun z hz =>
        smul_nonneg (C.ρ_nonneg k₀ _) (hpos (C.pts k₀) z (ball_subset_ball (by norm_num) hz)).le
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
    have hx₀_mem : x₀ ∈ (B.chart (C.pts k₀)).symm '' Metric.closedBall 0 2 := by
      by_contra hnot
      linarith [C.ρ_supp k₀ x₀ hnot]
    obtain ⟨z₀, hz₀_cb, hz₀_eq⟩ := hx₀_mem
    have hz₀_b3 : z₀ ∈ Metric.ball (0 : ℂ) 3 := closedBall_subset_ball (by norm_num) hz₀_cb
    have hz₀_b4 : z₀ ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz₀_b3
    have hg_pos_z₀ : 0 < g z₀ := by
      dsimp only [g]
      rw [hz₀_eq, smul_eq_mul]
      exact mul_pos hk₀ (hpos (C.pts k₀) z₀ hz₀_b4)
    have hg_cont : ContinuousOn g (Metric.ball 0 3) :=
      (((C.ρ_smooth k₀ (C.pts k₀)).continuousOn.smul (hcont (C.pts k₀))).mono
        (ball_subset_ball (by norm_num)))
    have hg_at : ContinuousAt g z₀ := hg_cont.continuousAt (isOpen_ball.mem_nhds hz₀_b3)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp
      (hg_at.eventually (lt_mem_nhds hg_pos_z₀))
    set W := Metric.ball z₀ r ∩ Metric.ball (0 : ℂ) 3
    have hW_open : IsOpen W := isOpen_ball.inter isOpen_ball
    have hW_ne : W.Nonempty := ⟨z₀, mem_ball_self hr_pos, hz₀_b3⟩
    have hW_sub : W ⊆ Function.support g ∩ Metric.ball (0 : ℂ) 3 := by
      intro z ⟨hz1, hz2⟩
      exact ⟨Function.mem_support.mpr (hr_ball (mem_ball.mp hz1)).ne', hz2⟩
    exact lt_of_lt_of_le (hW_open.measure_pos volume hW_ne) (measure_mono hW_sub)

def chartBump {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p : X) (ε : ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ (B.chart p).source then etaEps ε (B.chart p x) else 0

lemma chartBump_eq_of_mem_source {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p : X) (ε : ℝ) {x : X} (hx : x ∈ (B.chart p).source) :
    chartBump B p ε x = etaEps ε (B.chart p x) := by
  unfold chartBump
  split_ifs
  rfl

lemma chartBump_eq_zero_of_notMem {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    {p : X} {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε < 4) {x : X}
    (hx : x ∉ (B.chart p).symm '' Metric.closedBall 0 (2 * ε)) :
    chartBump B p ε x = 0 := by
  unfold chartBump
  split_ifs with hxs
  · apply etaEps_eq_zero hε
    have hgt : 2 * ε < ‖B.chart p x‖ := by
      by_contra hle
      exact hx ((mem_chart_symm_closedBall_iff B p hε2 x).mpr
        ⟨hxs, mem_closedBall_zero_iff.mpr (le_of_not_gt hle)⟩)
    linarith
  · rfl

lemma chartBump_eq_one_of_mem_ball {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    {p : X} {ε : ℝ} (hε : 0 < ε) {x : X}
    (hxs : x ∈ (B.chart p).source) (hxb : B.chart p x ∈ Metric.ball 0 ε) :
    chartBump B p ε x = 1 := by
  rw [chartBump_eq_of_mem_source B p ε hxs]
  exact etaEps_eq_one hε (mem_ball_zero_iff.mp hxb).le

lemma chartBump_comp_symm_contDiffOn {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p q : X) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε < 4) :
    ContDiffOn ℝ ∞ (chartBump B p ε ∘ (B.chart q).symm) (Metric.ball 0 4) := by
  intro z₀ hz₀
  apply ContDiffAt.contDiffWithinAt
  have hzt : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
  by_cases hxs : (B.chart q).symm z₀ ∈ (B.chart p).source
  · have heq : (chartBump B p ε ∘ (B.chart q).symm) =ᶠ[𝓝 z₀]
        (etaEps ε ∘ (B.chart p ∘ (B.chart q).symm)) := by
      filter_upwards [(B.isOpen_overlap p q).mem_nhds ⟨hzt, hxs⟩] with z hz
      simp only [Function.comp_apply]
      exact chartBump_eq_of_mem_source B p ε hz.2
    have hw : AnalyticAt ℂ (B.chart p ∘ (B.chart q).symm) z₀ := B.coord_holo p q z₀ ⟨hzt, hxs⟩
    exact ((etaEps_contDiff ε).contDiffAt.comp z₀ (hw.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq heq
  · set K := (B.chart p).symm '' Metric.closedBall 0 (2 * ε)
    have hK_closed : IsClosed K := (chart_symm_closedBall_isCompact B p hε2).isClosed
    have hxK : (B.chart q).symm z₀ ∉ K := by
      intro hm
      exact hxs ((mem_chart_symm_closedBall_iff B p hε2 _).mp hm).1
    have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
      (B.chart q).isOpen_inter_preimage_symm hK_closed.isOpen_compl
    have heq : (chartBump B p ε ∘ (B.chart q).symm) =ᶠ[𝓝 z₀] (fun _ => 0) := by
      filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with z hz
      exact chartBump_eq_zero_of_notMem B hε hε2 hz.2
    exact contDiffAt_const.congr_of_eventuallyEq heq

lemma finset_exists_pos_le {ι : Type*} (S : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ S, 0 < r i) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ i ∈ S, ε₀ ≤ r i := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1 / 2, by norm_num, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨e, he0, he1, hes⟩ := ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    refine ⟨min e (r a), lt_min he0 (hr a (Finset.mem_insert_self a s)),
      (min_le_left _ _).trans he1, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hes i his)

theorem chern_weil_lower_bound {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] {B : RiemannBundle X} (C : AtlasCover B) :
    4 * Real.pi ≤ intX C (fun p => Δ (B.φ p)) := by
  classical
  obtain ⟨σ, hnondeg⟩ := exists_nondeg_smooth_section B C
  set Z : Set X := {p : X | σ.val p 0 = 0}
  have hZ_fin : Z.Finite := finite_zeros_of_nondeg B σ hnondeg
  let Z_fin : Finset X := hZ_fin.toFinset
  have hmem_Zfin (x : X) : x ∈ Z_fin ↔ σ.val x 0 = 0 := hZ_fin.mem_toFinset
  have hiso_each : ∀ p ∈ Z_fin, ∃ r > 0,
      ∀ z ∈ Metric.ball (0 : ℂ) r, σ.val p z = 0 → z = 0 := by
    intro p hp
    have hdf : DifferentiableAt ℝ (σ.val p) 0 :=
      ((σ.property.1 p).differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    exact isolated_zero_of_det_ne_zero hdf ((hmem_Zfin p).mp hp) (hnondeg p ((hmem_Zfin p).mp hp))
  let pairs := (Z_fin ×ˢ Z_fin).filter (fun pq : X × X => pq.1 ≠ pq.2)
  have hsep_pair : ∀ pq ∈ pairs, ∃ r > 0, r ≤ 1 ∧
      Disjoint ((B.chart pq.1).symm '' Metric.closedBall 0 (2 * r))
        ((B.chart pq.2).symm '' Metric.closedBall 0 (2 * r)) := by
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
    obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hdisj⟩ := t2_separation hne
    have hc₁ : ContinuousAt (B.chart pq.1).symm 0 :=
      (B.chart pq.1).continuousOn_symm.continuousAt
        ((B.chart pq.1).open_target.mem_nhds (by rw [B.target_eq]; exact mem_ball_self (by norm_num)))
    have h0₁ : (B.chart pq.1).symm 0 = pq.1 := by
      simpa [B.center_eq pq.1] using (B.chart pq.1).left_inv (B.mem_source pq.1)
    have hc₂ : ContinuousAt (B.chart pq.2).symm 0 :=
      (B.chart pq.2).continuousOn_symm.continuousAt
        ((B.chart pq.2).open_target.mem_nhds (by rw [B.target_eq]; exact mem_ball_self (by norm_num)))
    have h0₂ : (B.chart pq.2).symm 0 = pq.2 := by
      simpa [B.center_eq pq.2] using (B.chart pq.2).left_inv (B.mem_source pq.2)
    have hp₁' : (B.chart pq.1).symm 0 ∈ U₁ := by rwa [h0₁]
    have hp₂' : (B.chart pq.2).symm 0 ∈ U₂ := by rwa [h0₂]
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp (hc₁.eventually (hU₁.mem_nhds hp₁'))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp (hc₂.eventually (hU₂.mem_nhds hp₂'))
    let r := min 1 (min (δ₁ / 3) (δ₂ / 3))
    have hr_pos : 0 < r := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    refine ⟨r, hr_pos, min_le_left _ _, Disjoint.mono ?_ ?_ hdisj⟩
    · rintro _ ⟨z, hz, rfl⟩
      apply hb₁
      rw [dist_zero_right]
      rw [mem_closedBall_zero_iff] at hz
      have : r ≤ δ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · rintro _ ⟨z, hz, rfl⟩
      apply hb₂
      rw [dist_zero_right]
      rw [mem_closedBall_zero_iff] at hz
      have : r ≤ δ₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  let r_iso_fn (p : X) : ℝ := if hp : p ∈ Z_fin then Classical.choose (hiso_each p hp) / 3 else 1
  have hr_iso_pos : ∀ p ∈ Z_fin, 0 < r_iso_fn p := by
    intro p hp; simp only [r_iso_fn, dif_pos hp]; linarith [(Classical.choose_spec (hiso_each p hp)).1]
  let r_pair_fn (pq : X × X) : ℝ := if hpq : pq ∈ pairs then Classical.choose (hsep_pair pq hpq) else 1
  have hr_pair_pos : ∀ pq ∈ pairs, 0 < r_pair_fn pq := by
    intro pq hpq; simp only [r_pair_fn, dif_pos hpq]; exact (Classical.choose_spec (hsep_pair pq hpq)).1
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hε₁_iso⟩ := finset_exists_pos_le Z_fin r_iso_fn hr_iso_pos
  obtain ⟨ε₂, hε₂_pos, _, hε₂_pair⟩ := finset_exists_pos_le pairs r_pair_fn hr_pair_pos
  let ε₀ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
  have hε₀_half : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans hε₁_half
  have hdisj_balls : ∀ p ∈ Z_fin, ∀ q ∈ Z_fin, p ≠ q →
      Disjoint ((B.chart p).symm '' Metric.closedBall 0 (2 * ε₀))
        ((B.chart q).symm '' Metric.closedBall 0 (2 * ε₀)) := by
    intro p hp q hq hpq
    have hpq_mem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    have hle : ε₀ ≤ Classical.choose (hsep_pair (p, q) hpq_mem) := by
      have h1 := (min_le_right ε₁ ε₂).trans (hε₂_pair (p, q) hpq_mem)
      dsimp only [r_pair_fn] at h1
      rw [dif_pos hpq_mem] at h1
      exact h1
    exact Disjoint.mono
      (Set.image_mono (closedBall_subset_closedBall (by linarith)))
      (Set.image_mono (closedBall_subset_closedBall (by linarith)))
      (Classical.choose_spec (hsep_pair (p, q) hpq_mem)).2.2
  have hiso_balls : ∀ p ∈ Z_fin, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * ε₀),
      σ.val p z = 0 → z = 0 := by
    intro p hp z hz hσ0
    have hle : ε₀ ≤ Classical.choose (hiso_each p hp) / 3 := by
      have h1 := (min_le_left ε₁ ε₂).trans (hε₁_iso p hp)
      dsimp only [r_iso_fn] at h1
      rw [dif_pos hp] at h1
      exact h1
    have hrp := (Classical.choose_spec (hiso_each p hp)).1
    have hzb : z ∈ Metric.ball 0 (Classical.choose (hiso_each p hp)) := by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      linarith
    exact (Classical.choose_spec (hiso_each p hp)).2 z hzb hσ0
  let g_cut (ε : ℝ) (x : X) : ℝ := 1 - ∑ p ∈ Z_fin, chartBump B p ε x
  let P_cut (ε : ℝ) (q : X) (z : ℂ) : ℝ :=
    g_cut ε ((B.chart q).symm z) * (formBetaP B q z - formAlphaP (σ.val q) z)
  let Q_cut (ε : ℝ) (q : X) (z : ℂ) : ℝ :=
    g_cut ε ((B.chart q).symm z) * (formBetaQ B q z - formAlphaQ (σ.val q) z)
  let R_loc (p : X) (ε : ℝ) (q : X) (z : ℂ) : ℝ :=
    chartBump B p ε ((B.chart q).symm z) * ((2 : ℝ)⁻¹ * (Δ (B.φ q)) z) +
      px (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaQ B q z - formAlphaQ (σ.val q) z) -
      py (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaP B q z - formAlphaP (σ.val q) z)
  have hzero_nhds {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε₀) (p₀ : X) (hp₀ : p₀ ∈ Z_fin)
      (q : X) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 4)
      (hx₀ : (B.chart q).symm z₀ = p₀) :
      (chartBump B p₀ ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 1) ∧
        (∀ p ∈ Z_fin, p ≠ p₀ → (chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 0)) ∧
        (g_cut ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 0) := by
    have hzt : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
    set V := (B.chart p₀).source ∩ B.chart p₀ ⁻¹' Metric.ball 0 ε
    have hV_open : IsOpen V := (B.chart p₀).isOpen_inter_preimage isOpen_ball
    have hp₀V : (B.chart q).symm z₀ ∈ V := by
      rw [hx₀]; exact ⟨B.mem_source p₀, by simp [B.center_eq p₀, hε]⟩
    have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' V) :=
      (B.chart q).isOpen_inter_preimage_symm hV_open
    have hev1 : chartBump B p₀ ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 1 := by
      filter_upwards [hU.mem_nhds ⟨hzt, hp₀V⟩] with z hz
      exact chartBump_eq_one_of_mem_ball B hε hz.2.1 hz.2.2
    have hev0 : ∀ p ∈ Z_fin, p ≠ p₀ → (chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 0) := by
      intro p hp hp_ne
      filter_upwards [hU.mem_nhds ⟨hzt, hp₀V⟩] with z hz
      apply chartBump_eq_zero_of_notMem B hε (by linarith)
      intro hm
      have hm₀ : (B.chart q).symm z ∈ (B.chart p₀).symm '' Metric.closedBall 0 (2 * ε₀) :=
        ⟨B.chart p₀ ((B.chart q).symm z),
          closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz.2.2),
          (B.chart p₀).left_inv hz.2.1⟩
      have hm_p : (B.chart q).symm z ∈ (B.chart p).symm '' Metric.closedBall 0 (2 * ε₀) :=
        Set.image_mono (closedBall_subset_closedBall (by linarith)) hm
      exact Set.disjoint_left.mp (hdisj_balls p₀ hp₀ p hp hp_ne.symm) hm₀ hm_p
    refine ⟨hev1, hev0, ?_⟩
    filter_upwards [hU.mem_nhds ⟨hzt, hp₀V⟩] with z hz
    simp only [Function.comp_apply, g_cut]
    have h1 : chartBump B p₀ ε ((B.chart q).symm z) = 1 :=
      chartBump_eq_one_of_mem_ball B hε hz.2.1 hz.2.2
    have hsum : ∑ p ∈ Z_fin, chartBump B p ε ((B.chart q).symm z) = 1 := by
      rw [← Finset.add_sum_erase _ _ hp₀, h1]
      have hrest : ∑ p ∈ Z_fin.erase p₀, chartBump B p ε ((B.chart q).symm z) = 0 := by
        refine Finset.sum_eq_zero fun p hp_er => ?_
        rcases Finset.mem_erase.mp hp_er with ⟨hp_ne, hp_in⟩
        apply chartBump_eq_zero_of_notMem B hε (by linarith)
        intro hm
        have hm₀ : (B.chart q).symm z ∈ (B.chart p₀).symm '' Metric.closedBall 0 (2 * ε₀) :=
          ⟨B.chart p₀ ((B.chart q).symm z),
            closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz.2.2),
            (B.chart p₀).left_inv hz.2.1⟩
        exact Set.disjoint_left.mp (hdisj_balls p₀ hp₀ p hp_in hp_ne.symm) hm₀
          (Set.image_mono (closedBall_subset_closedBall (by linarith)) hm)
      linarith
    linarith
  have hσ_zero_iff (q : X) {z : ℂ} (hz : z ∈ Metric.ball 0 4) :
      σ.val q z = 0 ↔ (B.chart q).symm z ∈ Z_fin := by
    rw [hmem_Zfin]
    have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
    have hxq : (B.chart q).symm z ∈ (B.chart q).source := (B.chart q).map_target hzt
    set x := (B.chart q).symm z
    have htr := σ.property.2 q x x hxq (B.mem_source x)
    rw [B.center_eq x, (B.chart q).right_inv hzt] at htr
    rw [htr, mul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (B.g_ne q x x hxq (B.mem_source x))⟩
  have hformAlpha_cd (q : X) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 4) (hnz : σ.val q z₀ ≠ 0) :
      ContDiffAt ℝ ∞ (formAlphaP (σ.val q)) z₀ ∧ ContDiffAt ℝ ∞ (formAlphaQ (σ.val q)) z₀ := by
    have hσ_cd : ContDiffAt ℝ ∞ (σ.val q) z₀ :=
      (σ.property.1 q).contDiffAt (isOpen_ball.mem_nhds hz₀)
    have hinv_cd : ContDiffAt ℝ ∞ (fun z => (σ.val q z)⁻¹) z₀ := by
      have hc : ContDiffAt ℂ ∞ (fun u : ℂ => u⁻¹) (σ.val q z₀) := (analyticAt_inv hnz).contDiffAt
      exact (hc.restrict_scalars ℝ).comp z₀ hσ_cd
    have hpx_cd : ContDiffAt ℝ ∞ (px (σ.val q)) z₀ := by
      unfold px
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffAt.comp z₀
        (hσ_cd.fderiv_right (by simp))
    have hpy_cd : ContDiffAt ℝ ∞ (py (σ.val q)) z₀ := by
      unfold py
      exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffAt.comp z₀
        (hσ_cd.fderiv_right (by simp))
    have heqP : formAlphaP (σ.val q) = fun z => Complex.imCLM (px (σ.val q) z * (σ.val q z)⁻¹) := by
      ext z; simp [formAlphaP, div_eq_mul_inv]
    have heqQ : formAlphaQ (σ.val q) = fun z => Complex.imCLM (py (σ.val q) z * (σ.val q z)⁻¹) := by
      ext z; simp [formAlphaQ, div_eq_mul_inv]
    rw [heqP, heqQ]
    exact ⟨Complex.imCLM.contDiff.contDiffAt.comp z₀ (hpx_cd.mul hinv_cd),
      Complex.imCLM.contDiff.contDiffAt.comp z₀ (hpy_cd.mul hinv_cd)⟩
  have hformBeta_cd (q : X) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 4) :
      ContDiffAt ℝ ∞ (formBetaP B q) z₀ ∧ ContDiffAt ℝ ∞ (formBetaQ B q) z₀ := by
    have hφ_cd : ContDiffAt ℝ ∞ (B.φ q) z₀ :=
      (B.φ_smooth q).contDiffAt (isOpen_ball.mem_nhds hz₀)
    have hpx_cd : ContDiffAt ℝ ∞ (px (B.φ q)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z₀
        (hφ_cd.fderiv_right (by simp))
    have hpy_cd : ContDiffAt ℝ ∞ (py (B.φ q)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z₀
        (hφ_cd.fderiv_right (by simp))
    exact ⟨contDiffAt_const.mul hpy_cd, contDiffAt_const.mul hpx_cd⟩
  have hident_eps {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
      (2 : ℝ)⁻¹ * intX C (fun q => Δ (B.φ q)) =
        ∑ p ∈ Z_fin, ∫ z in Metric.ball (0 : ℂ) 3,
          -(px (etaEps ε) z * formAlphaQ (σ.val p) z -
            py (etaEps ε) z * formAlphaP (σ.val p) z) := by
    have hε2 : 2 * ε < 4 := by linarith
    have hg_cd (q : X) : ContDiffOn ℝ ∞ (g_cut ε ∘ (B.chart q).symm) (Metric.ball 0 4) := by
      have heq : g_cut ε ∘ (B.chart q).symm =
          fun z => (1 : ℝ) - ∑ p ∈ Z_fin, (chartBump B p ε ∘ (B.chart q).symm) z := by
        ext z; simp [g_cut]
      rw [heq]
      exact contDiffOn_const.sub
        (ContDiffOn.sum fun p _ => chartBump_comp_symm_contDiffOn B p q hε hε2)
    have hPQ_smooth : IsSmoothOneForm B (P_cut ε) (Q_cut ε) := by
      refine ⟨fun q => ⟨?_, ?_⟩, ?_⟩
      · intro z₀ hz₀
        apply ContDiffAt.contDiffWithinAt
        by_cases hnz : σ.val q z₀ = 0
        · have hp₀ := (hσ_zero_iff q hz₀).mp hnz
          rcases hzero_nhds hε hε_le _ hp₀ q hz₀ rfl with ⟨_, _, hg0⟩
          have heq : P_cut ε q =ᶠ[𝓝 z₀] fun _ => 0 := by
            filter_upwards [hg0] with z hz
            dsimp only [P_cut]; rw [Function.comp_apply] at hz; simp [hz]
          exact contDiffAt_const.congr_of_eventuallyEq heq
        · rcases hformAlpha_cd q hz₀ hnz with ⟨haP, _⟩
          rcases hformBeta_cd q hz₀ with ⟨hbP, _⟩
          exact (((hg_cd q).contDiffAt (isOpen_ball.mem_nhds hz₀)).of_le (by decide)).mul
            ((hbP.sub haP).of_le (by decide))
      · intro z₀ hz₀
        apply ContDiffAt.contDiffWithinAt
        by_cases hnz : σ.val q z₀ = 0
        · have hp₀ := (hσ_zero_iff q hz₀).mp hnz
          rcases hzero_nhds hε hε_le _ hp₀ q hz₀ rfl with ⟨_, _, hg0⟩
          have heq : Q_cut ε q =ᶠ[𝓝 z₀] fun _ => 0 := by
            filter_upwards [hg0] with z hz
            dsimp only [Q_cut]; rw [Function.comp_apply] at hz; simp [hz]
          exact contDiffAt_const.congr_of_eventuallyEq heq
        · rcases hformAlpha_cd q hz₀ hnz with ⟨_, haQ⟩
          rcases hformBeta_cd q hz₀ with ⟨_, hbQ⟩
          exact (((hg_cd q).contDiffAt (isOpen_ball.mem_nhds hz₀)).of_le (by decide)).mul
            ((hbQ.sub haQ).of_le (by decide))
      · intro p q z hz hxp
        have hleft : (B.chart p).symm (B.chart p ((B.chart q).symm z)) = (B.chart q).symm z :=
          (B.chart p).left_inv hxp
        by_cases hnz : σ.val q z = 0
        · have hp₀ := (hσ_zero_iff q hz).mp hnz
          rcases hzero_nhds hε hε_le _ hp₀ q hz rfl with ⟨_, _, hg0⟩
          have hg0_at : g_cut ε ((B.chart q).symm z) = 0 := hg0.self_of_nhds
          dsimp only [P_cut, Q_cut]
          rw [hleft, hg0_at]
          simp
        · rcases connection_form_trans B σ p q z hz hxp hnz with ⟨htP, htQ⟩
          dsimp only [P_cut, Q_cut, smul_eq_mul]
          rw [hleft, htP, htQ]
          dsimp only [Function.comp_apply]
          exact ⟨by ring, by ring⟩
    have hcurl_zero := intX_curl_eq_zero C hPQ_smooth
    have hpointwise (q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4) :
        curlForm (P_cut ε) (Q_cut ε) q z =
          (2 : ℝ)⁻¹ * (Δ (B.φ q)) z - ∑ p ∈ Z_fin, R_loc p ε q z := by
      by_cases hnz : σ.val q z = 0
      · have hp₀ := (hσ_zero_iff q hz).mp hnz
        rcases hzero_nhds hε hε_le _ hp₀ q hz rfl with ⟨hev1, hev0, hg0⟩
        have hP0 : P_cut ε q =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hg0] with ζ hζ; dsimp only [P_cut]; rw [Function.comp_apply] at hζ; simp [hζ]
        have hQ0 : Q_cut ε q =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hg0] with ζ hζ; dsimp only [Q_cut]; rw [Function.comp_apply] at hζ; simp [hζ]
        have hcurl0 : curlForm (P_cut ε) (Q_cut ε) q z = 0 := by
          unfold curlForm; rw [px_congr_nhds hQ0, py_congr_nhds hP0]; simp [px, py]
        have hR_p0 : R_loc ((B.chart q).symm z) ε q z = (2 : ℝ)⁻¹ * (Δ (B.φ q)) z := by
          dsimp only [R_loc]
          have h1 : chartBump B ((B.chart q).symm z) ε ((B.chart q).symm z) = 1 := hev1.self_of_nhds
          rw [h1, px_congr_nhds hev1, py_congr_nhds hev1]
          simp [px, py]
        have hR_other : ∀ p ∈ Z_fin.erase ((B.chart q).symm z), R_loc p ε q z = 0 := by
          intro p hp_er
          rcases Finset.mem_erase.mp hp_er with ⟨hp_ne, hp_in⟩
          have hevp := hev0 p hp_in hp_ne
          have h0 : chartBump B p ε ((B.chart q).symm z) = 0 := hevp.self_of_nhds
          dsimp only [R_loc]
          rw [h0, px_congr_nhds hevp, py_congr_nhds hevp]
          simp [px, py]
        rw [hcurl0, ← Finset.add_sum_erase _ _ hp₀, hR_p0, Finset.sum_eq_zero hR_other]
        ring
      · rcases hformAlpha_cd q hz hnz with ⟨haP, haQ⟩
        rcases hformBeta_cd q hz with ⟨hbP, hbQ⟩
        have hg_diff : DifferentiableAt ℝ (g_cut ε ∘ (B.chart q).symm) z :=
          ((hg_cd q).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
        have hΩP_diff : DifferentiableAt ℝ (fun ζ => formBetaP B q ζ - formAlphaP (σ.val q) ζ) z :=
          (hbP.sub haP).differentiableAt (by simp)
        have hΩQ_diff : DifferentiableAt ℝ (fun ζ => formBetaQ B q ζ - formAlphaQ (σ.val q) ζ) z :=
          (hbQ.sub haQ).differentiableAt (by simp)
        unfold curlForm
        change px (fun ζ => (g_cut ε ∘ (B.chart q).symm) ζ *
            (formBetaQ B q ζ - formAlphaQ (σ.val q) ζ)) z -
          py (fun ζ => (g_cut ε ∘ (B.chart q).symm) ζ *
            (formBetaP B q ζ - formAlphaP (σ.val q) ζ)) z = _
        rw [px_mul_real hg_diff hΩQ_diff, py_mul_real hg_diff hΩP_diff]
        have hpx_ΩQ : px (fun ζ => formBetaQ B q ζ - formAlphaQ (σ.val q) ζ) z =
            px (formBetaQ B q) z - px (formAlphaQ (σ.val q)) z := by
          unfold px
          change fderiv ℝ (formBetaQ B q - formAlphaQ (σ.val q)) z 1 = _
          rw [fderiv_sub (hbQ.differentiableAt (by simp)) (haQ.differentiableAt (by simp))]
          rfl
        have hpy_ΩP : py (fun ζ => formBetaP B q ζ - formAlphaP (σ.val q) ζ) z =
            py (formBetaP B q) z - py (formAlphaP (σ.val q)) z := by
          unfold py
          change fderiv ℝ (formBetaP B q - formAlphaP (σ.val q)) z Complex.I = _
          rw [fderiv_sub (hbP.differentiableAt (by simp)) (haP.differentiableAt (by simp))]
          rfl
        rw [hpx_ΩQ, hpy_ΩP]
        have hcb := curl_formBeta B q hz
        have hca := curl_formAlpha_eq_zero
          (((σ.property.1 q).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)) hnz
        have hbump_diff (p : X) : DifferentiableAt ℝ (chartBump B p ε ∘ (B.chart q).symm) z :=
          ((chartBump_comp_symm_contDiffOn B p q hε hε2).differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds hz)
        have hg_eq : g_cut ε ∘ (B.chart q).symm =
            (fun _ => (1 : ℝ)) - ∑ p ∈ Z_fin, (chartBump B p ε ∘ (B.chart q).symm) := by
          ext ζ; simp [g_cut]
        have hpx_g : px (g_cut ε ∘ (B.chart q).symm) z =
            -∑ p ∈ Z_fin, px (chartBump B p ε ∘ (B.chart q).symm) z := by
          rw [hg_eq]
          unfold px
          rw [fderiv_sub (differentiableAt_const _) (DifferentiableAt.sum fun p _ => hbump_diff p),
            fderiv_const_apply, fderiv_sum (fun p _ => hbump_diff p)]
          simp
        have hpy_g : py (g_cut ε ∘ (B.chart q).symm) z =
            -∑ p ∈ Z_fin, py (chartBump B p ε ∘ (B.chart q).symm) z := by
          rw [hg_eq]
          unfold py
          rw [fderiv_sub (differentiableAt_const _) (DifferentiableAt.sum fun p _ => hbump_diff p),
            fderiv_const_apply, fderiv_sum (fun p _ => hbump_diff p)]
          simp
        rw [hpx_g, hpy_g]
        dsimp only [Function.comp_apply, g_cut, R_loc]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        linear_combination (1 - ∑ p ∈ Z_fin, chartBump B p ε ((B.chart q).symm z)) * (hcb - hca)
    have hR_cont (p : X) (hp : p ∈ Z_fin) (q : X) : ContinuousOn (R_loc p ε q) (Metric.ball 0 4) := by
      intro z₀ hz₀
      apply ContinuousAt.continuousWithinAt
      have hφ2_cont : ContinuousOn (Δ (B.φ q)) (Metric.ball 0 4) :=
        (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn
      by_cases hnz : σ.val q z₀ = 0
      · have hp₀ := (hσ_zero_iff q hz₀).mp hnz
        rcases hzero_nhds hε hε_le _ hp₀ q hz₀ rfl with ⟨hev1, hev0, _⟩
        by_cases hpp : p = (B.chart q).symm z₀
        · have hev1' : chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z₀] fun _ => 1 := hpp ▸ hev1
          obtain ⟨δ, hδ, hball_one⟩ := Metric.eventually_nhds_iff.mp hev1'
          have heq : R_loc p ε q =ᶠ[𝓝 z₀] fun z => (2 : ℝ)⁻¹ * (Δ (B.φ q)) z := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz_b
            have hz_ev : chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z] fun _ => 1 := by
              filter_upwards [isOpen_ball.mem_nhds hz_b] with ζ hζ
              exact hball_one (mem_ball.mp hζ)
            dsimp only [R_loc]
            have h1 : chartBump B p ε ((B.chart q).symm z) = 1 := hz_ev.self_of_nhds
            rw [h1, px_congr_nhds hz_ev, py_congr_nhds hz_ev]
            simp [px, py]
          exact (continuousAt_const.mul (hφ2_cont.continuousAt (isOpen_ball.mem_nhds hz₀))).congr heq.symm
        · have hevp := hev0 p hp hpp
          obtain ⟨δ, hδ, hball_zero⟩ := Metric.eventually_nhds_iff.mp hevp
          have heq : R_loc p ε q =ᶠ[𝓝 z₀] fun _ => 0 := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz_b
            have hz_ev : chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [isOpen_ball.mem_nhds hz_b] with ζ hζ
              exact hball_zero (mem_ball.mp hζ)
            dsimp only [R_loc]
            have h0 : chartBump B p ε ((B.chart q).symm z) = 0 := hz_ev.self_of_nhds
            rw [h0, px_congr_nhds hz_ev, py_congr_nhds hz_ev]
            simp [px, py]
          exact continuousAt_const.congr heq.symm
      · rcases hformAlpha_cd q hz₀ hnz with ⟨haP, haQ⟩
        rcases hformBeta_cd q hz₀ with ⟨hbP, hbQ⟩
        have hb_cd := (chartBump_comp_symm_contDiffOn B p q hε hε2).contDiffAt (isOpen_ball.mem_nhds hz₀)
        have hpx_b : ContinuousAt (px (chartBump B p ε ∘ (B.chart q).symm)) z₀ :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z₀
            (hb_cd.fderiv_right (m := ∞) (by simp))).continuousAt
        have hpy_b : ContinuousAt (py (chartBump B p ε ∘ (B.chart q).symm)) z₀ :=
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z₀
            (hb_cd.fderiv_right (m := ∞) (by simp))).continuousAt
        exact ((hb_cd.continuousAt.mul
            (continuousAt_const.mul (hφ2_cont.continuousAt (isOpen_ball.mem_nhds hz₀)))).add
          (hpx_b.mul (hbQ.continuousAt.sub haQ.continuousAt))).sub
          (hpy_b.mul (hbP.continuousAt.sub haP.continuousAt))
    have hR_trans (p : X) (hp : p ∈ Z_fin) (q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
        (hxp : (B.chart q).symm z ∈ (B.chart p).source) :
        R_loc p ε q z = ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 •
          R_loc p ε p (B.chart p ((B.chart q).symm z)) := by
      set w := B.chart p ∘ (B.chart q).symm
      have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
      have hw_ana : AnalyticAt ℂ w z := B.coord_holo p q z ⟨hzt, hxp⟩
      have hleft : (B.chart p).symm (w z) = (B.chart q).symm z := (B.chart p).left_inv hxp
      have hwz_b4 : w z ∈ Metric.ball 0 4 := by
        rw [← B.target_eq p]; exact (B.chart p).map_source hxp
      have hlap := B.φ_lap_trans p q z hz hxp
      by_cases hnz : σ.val q z = 0
      · have hp₀ := (hσ_zero_iff q hz).mp hnz
        rcases hzero_nhds hε hε_le _ hp₀ q hz rfl with ⟨hev1, hev0, _⟩
        have hnz_p : σ.val p (w z) = 0 := by
          rw [hσ_zero_iff p hwz_b4, hleft]; exact hp₀
        rcases hzero_nhds hε hε_le _ (by rwa [hleft]) p hwz_b4 rfl with ⟨hev1_p, hev0_p, _⟩
        by_cases hpp : p = (B.chart q).symm z
        · have hevp1 : chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z] fun _ => 1 := hpp ▸ hev1
          have heq_p : (B.chart p).symm (w z) = p := hleft.trans hpp.symm
          rcases hzero_nhds hε hε_le p hp p hwz_b4 heq_p with ⟨hevp2, _, _⟩
          have h1_q : chartBump B p ε ((B.chart q).symm z) = 1 := hevp1.self_of_nhds
          have h1_p : chartBump B p ε ((B.chart p).symm (w z)) = 1 := hevp2.self_of_nhds
          dsimp only [R_loc, smul_eq_mul]
          change chartBump B p ε ((B.chart q).symm z) * (2⁻¹ * (Δ (B.φ q)) z) +
              px (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaQ B q z - formAlphaQ (σ.val q) z) -
              py (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaP B q z - formAlphaP (σ.val q) z) =
            ‖deriv w z‖ ^ 2 *
              (chartBump B p ε ((B.chart p).symm (w z)) * (2⁻¹ * (Δ (B.φ p)) (w z)) +
                px (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                  (formBetaQ B p (w z) - formAlphaQ (σ.val p) (w z)) -
                py (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                  (formBetaP B p (w z) - formAlphaP (σ.val p) (w z)))
          rw [h1_q, h1_p, px_congr_nhds hevp1, py_congr_nhds hevp1,
            px_congr_nhds hevp2, py_congr_nhds hevp2]
          simp only [px, py, fderiv_const_apply, zero_apply, zero_mul, add_zero, sub_zero]
          dsimp only [w, Function.comp_apply] at hlap ⊢
          rw [hlap]; ring
        · have hevp1 := hev0 p hp hpp
          have hevp2 := hev0_p p hp (by rwa [hleft])
          have h0_q : chartBump B p ε ((B.chart q).symm z) = 0 := hevp1.self_of_nhds
          have h0_p : chartBump B p ε ((B.chart p).symm (w z)) = 0 := hevp2.self_of_nhds
          dsimp only [R_loc, smul_eq_mul]
          change chartBump B p ε ((B.chart q).symm z) * (2⁻¹ * (Δ (B.φ q)) z) +
              px (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaQ B q z - formAlphaQ (σ.val q) z) -
              py (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaP B q z - formAlphaP (σ.val q) z) =
            ‖deriv w z‖ ^ 2 *
              (chartBump B p ε ((B.chart p).symm (w z)) * (2⁻¹ * (Δ (B.φ p)) (w z)) +
                px (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                  (formBetaQ B p (w z) - formAlphaQ (σ.val p) (w z)) -
                py (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                  (formBetaP B p (w z) - formAlphaP (σ.val p) (w z)))
          rw [h0_q, h0_p, px_congr_nhds hevp1, py_congr_nhds hevp1,
            px_congr_nhds hevp2, py_congr_nhds hevp2]
          simp [px, py]
      · rcases connection_form_trans B σ p q z hz hxp hnz with ⟨htP, htQ⟩
        have hcomp_eq : (chartBump B p ε ∘ (B.chart q).symm) =ᶠ[𝓝 z]
            ((chartBump B p ε ∘ (B.chart p).symm) ∘ w) := by
          filter_upwards [(B.isOpen_overlap p q).mem_nhds ⟨hzt, hxp⟩] with ζ hζ
          simp only [Function.comp_apply, w, (B.chart p).left_inv hζ.2]
        have hb_p_diff : DifferentiableAt ℝ (chartBump B p ε ∘ (B.chart p).symm) (w z) :=
          ((chartBump_comp_symm_contDiffOn B p p hε hε2).differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds hwz_b4)
        have hpx_c : px (chartBump B p ε ∘ (B.chart q).symm) z =
            (deriv w z).re * px (chartBump B p ε ∘ (B.chart p).symm) (w z) +
              (deriv w z).im * py (chartBump B p ε ∘ (B.chart p).symm) (w z) := by
          rw [px_congr_nhds hcomp_eq, px_comp_holomorphic hb_p_diff hw_ana.differentiableAt,
            smul_eq_mul, smul_eq_mul]
        have hpy_c : py (chartBump B p ε ∘ (B.chart q).symm) z =
            -(deriv w z).im * px (chartBump B p ε ∘ (B.chart p).symm) (w z) +
              (deriv w z).re * py (chartBump B p ε ∘ (B.chart p).symm) (w z) := by
          rw [py_congr_nhds hcomp_eq, py_comp_holomorphic hb_p_diff hw_ana.differentiableAt,
            smul_eq_mul, smul_eq_mul]
        have hnsq : ‖deriv w z‖ ^ 2 = (deriv w z).re ^ 2 + (deriv w z).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        dsimp only [R_loc, smul_eq_mul]
        change chartBump B p ε ((B.chart q).symm z) * (2⁻¹ * (Δ (B.φ q)) z) +
            px (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaQ B q z - formAlphaQ (σ.val q) z) -
            py (chartBump B p ε ∘ (B.chart q).symm) z * (formBetaP B q z - formAlphaP (σ.val q) z) =
          ‖deriv w z‖ ^ 2 *
            (chartBump B p ε ((B.chart p).symm (w z)) * (2⁻¹ * (Δ (B.φ p)) (w z)) +
              px (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                (formBetaQ B p (w z) - formAlphaQ (σ.val p) (w z)) -
              py (chartBump B p ε ∘ (B.chart p).symm) (w z) *
                (formBetaP B p (w z) - formAlphaP (σ.val p) (w z)))
        rw [hleft, hlap, hpx_c, hpy_c, htP, htQ, hnsq]
        change chartBump B p ε ((B.chart q).symm z) *
              (2⁻¹ * (((deriv w z).re ^ 2 + (deriv w z).im ^ 2) * (Δ (B.φ p)) (w z))) + _ - _ = _
        ring
    have hR_supp (p : X) (q : X) (z : ℂ) (hz : z ∈ Metric.ball 0 4)
        (hnot : (B.chart q).symm z ∉ (B.chart p).symm '' Metric.closedBall 0 (5 / 2)) :
        R_loc p ε q z = 0 := by
      have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
      set K := (B.chart p).symm '' Metric.closedBall 0 (2 * ε)
      have hK_closed : IsClosed K := (chart_symm_closedBall_isCompact B p hε2).isClosed
      have hxK : (B.chart q).symm z ∉ K := by
        intro hm
        exact hnot (Set.image_mono (closedBall_subset_closedBall (by linarith)) hm)
      have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
        (B.chart q).isOpen_inter_preimage_symm hK_closed.isOpen_compl
      have heq0 : chartBump B p ε ∘ (B.chart q).symm =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with ζ hζ
        exact chartBump_eq_zero_of_notMem B hε hε2 hζ.2
      dsimp only [R_loc]
      rw [chartBump_eq_zero_of_notMem B hε hε2 hxK, px_congr_nhds heq0, py_congr_nhds heq0]
      simp [px, py]
    have hintX_split : intX C (curlForm (P_cut ε) (Q_cut ε)) =
        (2 : ℝ)⁻¹ * intX C (fun q => Δ (B.φ q)) - ∑ p ∈ Z_fin, intX C (R_loc p ε) := by
      unfold intX
      rw [Finset.mul_sum, Finset.sum_comm (s := Z_fin), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlap_cont : ContinuousOn (Δ (B.φ (C.pts k))) (Metric.ball 0 4) :=
        (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth (C.pts k))).continuousOn
      have hint_lap : IntegrableOn
          (fun z => C.ρ k ((B.chart (C.pts k)).symm z) • (Δ (B.φ (C.pts k))) z) (Metric.ball 0 3) :=
        integrableOn_ball3_of_continuousOn C k hlap_cont
      have hint_R (p : X) (hp : p ∈ Z_fin) : IntegrableOn
          (fun z => C.ρ k ((B.chart (C.pts k)).symm z) • R_loc p ε (C.pts k) z) (Metric.ball 0 3) :=
        integrableOn_ball3_of_continuousOn C k (hR_cont p hp (C.pts k))
      rw [← integral_const_mul, ← integral_finsetSum Z_fin (fun p hp => hint_R p hp),
        ← integral_sub (hint_lap.const_mul _) (integrable_finsetSum Z_fin fun p hp => hint_R p hp)]
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      rw [hpointwise (C.pts k) z (ball_subset_ball (by norm_num) hz)]
      simp only [smul_eq_mul]
      rw [ mul_sub, Finset.mul_sum ]
      ring
    have hsum_eq : (2 : ℝ)⁻¹ * intX C (fun q => Δ (B.φ q)) = ∑ p ∈ Z_fin, intX C (R_loc p ε) := by
      linarith [hcurl_zero, hintX_split]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [intX_eq_chart_integral C p (R_loc p ε) (hR_cont p hp) (hR_trans p hp) (hR_supp p)]
    let P_beta (z : ℂ) : ℝ := etaEps ε z * formBetaP B p z
    let Q_beta (z : ℂ) : ℝ := etaEps ε z * formBetaQ B p z
    have hPbeta_cd : ContDiffOn ℝ 1 P_beta (Metric.ball 0 4) :=
      ((etaEps_contDiff ε).contDiffOn.of_le (by decide)).mul
        (fun z hz => ((hformBeta_cd p hz).1.of_le (by decide)).contDiffWithinAt)
    have hQbeta_cd : ContDiffOn ℝ 1 Q_beta (Metric.ball 0 4) :=
      ((etaEps_contDiff ε).contDiffOn.of_le (by decide)).mul
        (fun z hz => ((hformBeta_cd p hz).2.of_le (by decide)).contDiffWithinAt)
    have hbeta_int_zero : ∫ z in Metric.ball (0 : ℂ) 3, (px Q_beta z - py P_beta z) = 0 := by
      apply integral_ball3_curl_eq_zero hPbeta_cd hQbeta_cd
      intro z _ hnb
      have hz_gt : (3 / 2) * ε ≤ ‖z‖ := by
        have hgt : 5 / 2 < ‖z‖ := lt_of_not_ge (fun hle => hnb (mem_closedBall_zero_iff.mpr hle))
        linarith
      simp [P_beta, Q_beta, etaEps_eq_zero hε hz_gt]
    let F_alpha (z : ℂ) : ℝ :=
      -(px (etaEps ε) z * formAlphaQ (σ.val p) z - py (etaEps ε) z * formAlphaP (σ.val p) z)
    have hsplit_p (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 3) :
        R_loc p ε p z = (px Q_beta z - py P_beta z) + F_alpha z := by
      have hz4 : z ∈ Metric.ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz
      have hb_eq : chartBump B p ε ∘ (B.chart p).symm =ᶠ[𝓝 z] etaEps ε := by
        filter_upwards [isOpen_ball.mem_nhds hz4] with ζ hζ
        have hζt : ζ ∈ (B.chart p).target := by rwa [B.target_eq p]
        simp only [Function.comp_apply]
        rw [chartBump_eq_of_mem_source B p ε ((B.chart p).map_target hζt),
          (B.chart p).right_inv hζt]
      rcases hformBeta_cd p hz4 with ⟨hbP, hbQ⟩
      have heta_d : DifferentiableAt ℝ (etaEps ε) z :=
        (etaEps_contDiff ε).differentiable (by simp) z
      have hcurl_b : px Q_beta z - py P_beta z =
          etaEps ε z * ((2 : ℝ)⁻¹ * (Δ (B.φ p)) z) +
            px (etaEps ε) z * formBetaQ B p z - py (etaEps ε) z * formBetaP B p z := by
        dsimp only [P_beta, Q_beta]
        rw [px_mul_real heta_d (hbQ.differentiableAt (by simp)),
          py_mul_real heta_d (hbP.differentiableAt (by simp))]
        linear_combination etaEps ε z * curl_formBeta B p hz4
      dsimp only [R_loc, F_alpha]
      have hb_at : chartBump B p ε ((B.chart p).symm z) = etaEps ε z := hb_eq.self_of_nhds
      rw [hb_at, px_congr_nhds hb_eq, py_congr_nhds hb_eq, hcurl_b]
      ring
    have hRb_cont : ContinuousOn (fun z => px Q_beta z - py P_beta z) (Metric.ball 0 3) := by
      have h1 : ContinuousOn (px Q_beta) (Metric.ball 0 4) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
          (hQbeta_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      have h2 : ContinuousOn (py P_beta) (Metric.ball 0 4) :=
        (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
          (hPbeta_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      exact (h1.sub h2).mono (ball_subset_ball (by norm_num))
    have hRb_supp : ∀ z ∈ Metric.ball (0 : ℂ) 3, z ∉ Metric.closedBall (0 : ℂ) 2 →
        px Q_beta z - py P_beta z = 0 := by
      intro z _ hnb
      have hgt : 2 < ‖z‖ := lt_of_not_ge (fun hle => hnb (mem_closedBall_zero_iff.mpr hle))
      have heqP : P_beta =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ hζ
        change 2 < ‖ζ‖ at hζ
        simp [P_beta, etaEps_eq_zero (z := ζ) hε (by linarith)]
      have heqQ : Q_beta =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with ζ hζ
        change 2 < ‖ζ‖ at hζ
        simp [Q_beta, etaEps_eq_zero (z := ζ) hε (by linarith)]
      rw [px_congr_nhds heqQ, py_congr_nhds heqP]
      simp [px, py]
    have hRb_int : IntegrableOn (fun z => px Q_beta z - py P_beta z) (Metric.ball 0 3) := by
      let g0 : ℂ → ℝ := fun z => if z ∈ Metric.ball (0 : ℂ) 3 then px Q_beta z - py P_beta z else 0
      have hg0_cont : Continuous g0 := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz3 : z ∈ Metric.ball (0 : ℂ) 3
        · refine (hRb_cont.continuousAt (isOpen_ball.mem_nhds hz3)).congr ?_
          filter_upwards [isOpen_ball.mem_nhds hz3] with ζ hζ
          dsimp only [g0]; exact (if_pos hζ).symm
        · have hz2 : z ∉ Metric.closedBall (0 : ℂ) 2 :=
            fun hm => hz3 (closedBall_subset_ball (by norm_num) hm)
          have heq : g0 =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz2] with ζ hζ
            dsimp only [g0]; split_ifs with hζ3
            · exact hRb_supp ζ hζ3 hζ
            · rfl
          exact continuousAt_const.congr heq.symm
      have hg0_supp : HasCompactSupport g0 := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun z hz => ?_
        rw [Function.mem_support] at hz
        by_contra hnb
        dsimp only [g0] at hz
        split_ifs at hz with hz3
        · exact hz (hRb_supp z hz3 hnb)
        · exact hz rfl
      exact (hg0_cont.integrable_of_hasCompactSupport hg0_supp).integrableOn.congr_fun
        (fun z hz => by dsimp only [g0]; exact if_pos hz) measurableSet_ball
    have hRloc_int : IntegrableOn (R_loc p ε p) (Metric.ball 0 3) := by
      let g0 : ℂ → ℝ := fun z => if z ∈ Metric.ball (0 : ℂ) 3 then R_loc p ε p z else 0
      have hR_zero_out : ∀ z ∈ Metric.ball (0 : ℂ) 3, z ∉ Metric.closedBall (0 : ℂ) (5 / 2) →
          R_loc p ε p z = 0 := by
        intro z hz3 hnb
        apply hR_supp p p z (ball_subset_ball (by norm_num) hz3)
        intro ⟨w, hw, heq⟩
        have hzt : z ∈ (B.chart p).target := by
          rw [B.target_eq]; exact ball_subset_ball (by norm_num) hz3
        have hwt : w ∈ (B.chart p).target := by
          rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hw
        exact hnb (((B.chart p).symm.injOn hwt hzt heq) ▸ hw)
      have hg0_cont : Continuous g0 := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz3 : z ∈ Metric.ball (0 : ℂ) 3
        · refine ((hR_cont p hp p).continuousAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz3))).congr ?_
          filter_upwards [isOpen_ball.mem_nhds hz3] with ζ hζ
          dsimp only [g0]; exact (if_pos hζ).symm
        · have hz25 : z ∉ Metric.closedBall (0 : ℂ) (5 / 2) :=
            fun hm => hz3 (closedBall_subset_ball (by norm_num) hm)
          have heq : g0 =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz25] with ζ hζ
            dsimp only [g0]; split_ifs with hζ3
            · exact hR_zero_out ζ hζ3 hζ
            · rfl
          exact continuousAt_const.congr heq.symm
      have hg0_supp : HasCompactSupport g0 := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5 / 2)) fun z hz => ?_
        rw [Function.mem_support] at hz
        by_contra hnb
        dsimp only [g0] at hz
        split_ifs at hz with hz3
        · exact hz (hR_zero_out z hz3 hnb)
        · exact hz rfl
      exact (hg0_cont.integrable_of_hasCompactSupport hg0_supp).integrableOn.congr_fun
        (fun z hz => by dsimp only [g0]; exact if_pos hz) measurableSet_ball
    have hFalpha_int : IntegrableOn F_alpha (Metric.ball 0 3) := by
      have heq : F_alpha =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 3)]
          fun z => R_loc p ε p z - (px Q_beta z - py P_beta z) :=
        ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
          dsimp only
          rw [hsplit_p z hz]; ring
      exact (hRloc_int.sub hRb_int).congr_fun_ae heq.symm
    rw [setIntegral_congr_fun measurableSet_ball hsplit_p,
      integral_add hRb_int hFalpha_int, hbeta_int_zero, zero_add]
  let ε_seq (n : ℕ) : ℝ := ε₀ / ((n : ℝ) + 2)
  have hε_seq_pos (n : ℕ) : 0 < ε_seq n := div_pos hε₀_pos (by positivity)
  have hε_seq_le0 (n : ℕ) : ε_seq n ≤ ε₀ :=
    div_le_self hε₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_seq_le1 (n : ℕ) : ε_seq n ≤ 1 := (hε_seq_le0 n).trans (by linarith)
  have hε_seq_lim : Tendsto ε_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε_seq, div_eq_mul_inv] using h1.const_mul ε₀
  have hterm_lim : ∀ p ∈ Z_fin, ∃ k : ℤ,
      Tendsto (fun n => ∫ z in Metric.ball (0 : ℂ) 3,
        -(px (etaEps (ε_seq n)) z * formAlphaQ (σ.val p) z -
          py (etaEps (ε_seq n)) z * formAlphaP (σ.val p) z))
        atTop (𝓝 ((k : ℝ) * (2 * Real.pi))) := by
    intro p hp
    exact cutoff_nondeg_zero_tendsto (σ.property.1 p) ((hmem_Zfin p).mp hp)
      (hnondeg p ((hmem_Zfin p).mp hp)) hε_seq_pos hε_seq_le1 hε_seq_lim
  let k_fn (p : X) : ℤ := if hp : p ∈ Z_fin then Classical.choose (hterm_lim p hp) else 0
  have hsum_lim : Tendsto (fun n => ∑ p ∈ Z_fin, ∫ z in Metric.ball (0 : ℂ) 3,
      -(px (etaEps (ε_seq n)) z * formAlphaQ (σ.val p) z -
        py (etaEps (ε_seq n)) z * formAlphaP (σ.val p) z))
      atTop (𝓝 (∑ p ∈ Z_fin, (k_fn p : ℝ) * (2 * Real.pi))) := by
    refine tendsto_finsetSum Z_fin fun p hp => ?_
    simpa [k_fn, dif_pos hp] using Classical.choose_spec (hterm_lim p hp)
  have hconst_lim : Tendsto (fun n => ∑ p ∈ Z_fin, ∫ z in Metric.ball (0 : ℂ) 3,
      -(px (etaEps (ε_seq n)) z * formAlphaQ (σ.val p) z -
        py (etaEps (ε_seq n)) z * formAlphaP (σ.val p) z))
      atTop (𝓝 ((2 : ℝ)⁻¹ * intX C (fun q => Δ (B.φ q)))) := by
    have heq : (fun n => ∑ p ∈ Z_fin, ∫ z in Metric.ball (0 : ℂ) 3,
        -(px (etaEps (ε_seq n)) z * formAlphaQ (σ.val p) z -
          py (etaEps (ε_seq n)) z * formAlphaP (σ.val p) z)) =
        fun _ => (2 : ℝ)⁻¹ * intX C (fun q => Δ (B.φ q)) := by
      ext n; exact (hident_eps (hε_seq_pos n) (hε_seq_le0 n)).symm
    rw [heq]
    exact tendsto_const_nhds
  have heq_val := tendsto_nhds_unique hconst_lim hsum_lim
  set K_int : ℤ := ∑ p ∈ Z_fin, k_fn p
  have hint_eq : intX C (fun q => Δ (B.φ q)) = (K_int : ℝ) * (4 * Real.pi) := by
    have hsum_cast : ∑ p ∈ Z_fin, (k_fn p : ℝ) * (2 * Real.pi) = (K_int : ℝ) * (2 * Real.pi) := by
      rw [← Finset.sum_mul, Int.cast_sum]
    rw [hsum_cast] at heq_val
    linarith
  have hint_pos : 0 < intX C (fun q => Δ (B.φ q)) :=
    intX_pos_of_pos C (fun q => Δ (B.φ q))
      (fun q => (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn) B.φ_lap_pos
  rw [hint_eq] at hint_pos
  have hK_real_pos : (0 : ℝ) < (K_int : ℝ) :=
    pos_of_mul_pos_left hint_pos (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
  have hK_pos : (0 : ℤ) < K_int := Int.cast_pos.mp hK_real_pos
  have hK_ge1 : (1 : ℝ) ≤ (K_int : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hK_pos
  nlinarith [Real.pi_pos, hint_eq, hK_ge1]

end
end FujitaR2H1



namespace FujitaR2H1

open OMA.S_wp_fujita_conjecture
open scoped Manifold ContDiff Topology ComplexConjugate
open MeasureTheory Metric Set Filter Complex Laplacian InnerProductSpace

noncomputable section

/-! ### Part 2A: Radial Calculus in `‖z - q‖^2` and Radial Mollifier Potential -/

lemma contDiff_antideriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => ∫ t in a..s, f t) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => ∫ t in a..u, f t) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable a s)
      (hf.continuous.stronglyMeasurableAtFilter _ _)
      hf.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hd s).differentiableAt, ?_⟩
  simpa [funext fun s => (hd s).deriv] using hf

lemma hasDerivAt_antideriv {f : ℝ → ℝ} (hf : Continuous f) (a s : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in a..u, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a s)
    (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt

lemma norm_sub_sq_eq (q z : ℂ) :
    ‖z - q‖ ^ 2 = (Complex.reCLM z - q.re) ^ 2 + (Complex.imCLM z - q.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

lemma contDiff_norm_sub_sq (q : ℂ) : ContDiff ℝ ∞ (fun z : ℂ => ‖z - q‖ ^ 2) := by
  have h := funext (norm_sub_sq_eq q)
  rw [h]
  exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
    ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)

lemma px_py_radial_sq {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (q w : ℂ) :
    px (fun z => G (‖z - q‖ ^ 2)) w = 2 * (w.re - q.re) * deriv G (‖w - q‖ ^ 2) ∧
      py (fun z => G (‖z - q‖ ^ 2)) w = 2 * (w.im - q.im) * deriv G (‖w - q‖ ^ 2) := by
  have hd_nsq : HasFDerivAt (fun z : ℂ => ‖z - q‖ ^ 2)
      (((2 : ℕ) • (w.re - q.re) ^ (2 - 1)) • (Complex.reCLM : ℂ →L[ℝ] ℝ) +
        ((2 : ℕ) • (w.im - q.im) ^ (2 - 1)) • (Complex.imCLM : ℂ →L[ℝ] ℝ)) w := by
    simp_rw [norm_sub_sq_eq q]
    have h1 : HasFDerivAt (fun z : ℂ => Complex.reCLM z - q.re) Complex.reCLM w :=
      (Complex.reCLM.hasFDerivAt (x := w)).sub_const q.re
    have h2 : HasFDerivAt (fun z : ℂ => Complex.imCLM z - q.im) Complex.imCLM w :=
      (Complex.imCLM.hasFDerivAt (x := w)).sub_const q.im
    exact (h1.pow 2).add (h2.pow 2)
  have hd_G : HasFDerivAt (fun z => G (‖z - q‖ ^ 2))
      (deriv G (‖w - q‖ ^ 2) •
        (((2 : ℕ) • (w.re - q.re) ^ (2 - 1)) • (Complex.reCLM : ℂ →L[ℝ] ℝ) +
          ((2 : ℕ) • (w.im - q.im) ^ (2 - 1)) • (Complex.imCLM : ℂ →L[ℝ] ℝ))) w :=
    (hG.differentiable (by simp) (‖w - q‖ ^ 2)).hasDerivAt.comp_hasFDerivAt w hd_nsq
  unfold px py
  rw [hd_G.fderiv]
  simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨by ring, by ring⟩

lemma laplacian_radial_sq {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (q w : ℂ) :
    (Δ (fun z => G (‖z - q‖ ^ 2))) w =
      4 * deriv (fun s => s * deriv G s) (‖w - q‖ ^ 2) := by
  let F : ℂ → ℝ := fun z => G (‖z - q‖ ^ 2)
  have hF_cd : ContDiff ℝ ∞ F := hG.comp (contDiff_norm_sub_sq q)
  have hdf := differentiableAt_fderiv_of_contDiffAt_two ((hF_cd.contDiffAt (x := w)).of_le (by decide))
  rw [← px_px_add_py_py_eq_laplacian F w hdf]
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hpx_eq : px F = fun z => (2 * (z.re - q.re)) * deriv G (‖z - q‖ ^ 2) := by
    ext z; exact (px_py_radial_sq hG q z).1
  have hpy_eq : py F = fun z => (2 * (z.im - q.im)) * deriv G (‖z - q‖ ^ 2) := by
    ext z; exact (px_py_radial_sq hG q z).2
  have hd_re : DifferentiableAt ℝ (fun z : ℂ => 2 * (z.re - q.re)) w := by
    change DifferentiableAt ℝ (fun z : ℂ => 2 * (Complex.reCLM z - q.re)) w
    fun_prop
  have hd_im : DifferentiableAt ℝ (fun z : ℂ => 2 * (z.im - q.im)) w := by
    change DifferentiableAt ℝ (fun z : ℂ => 2 * (Complex.imCLM z - q.im)) w
    fun_prop
  have hd_dG : DifferentiableAt ℝ (fun z : ℂ => deriv G (‖z - q‖ ^ 2)) w :=
    (hG'.comp (contDiff_norm_sub_sq q)).differentiable (by simp) w
  have hpx_re : px (fun z : ℂ => 2 * (z.re - q.re)) w = 2 := by
    have hd : HasFDerivAt (fun z : ℂ => 2 * (Complex.reCLM z - q.re))
        ((2 : ℝ) • (Complex.reCLM : ℂ →L[ℝ] ℝ)) w := by
      simpa [sub_zero] using ((Complex.reCLM.hasFDerivAt (x := w)).sub
        (hasFDerivAt_const q.re w)).const_mul (2 : ℝ)
    unfold px
    change (fderiv ℝ (fun z : ℂ => 2 * (Complex.reCLM z - q.re)) w) 1 = 2
    rw [hd.fderiv]
    simp
  have hpy_im : py (fun z : ℂ => 2 * (z.im - q.im)) w = 2 := by
    have hd : HasFDerivAt (fun z : ℂ => 2 * (Complex.imCLM z - q.im))
        ((2 : ℝ) • (Complex.imCLM : ℂ →L[ℝ] ℝ)) w := by
      simpa [sub_zero] using ((Complex.imCLM.hasFDerivAt (x := w)).sub
        (hasFDerivAt_const q.im w)).const_mul (2 : ℝ)
    unfold py
    change (fderiv ℝ (fun z : ℂ => 2 * (Complex.imCLM z - q.im)) w) Complex.I = 2
    rw [hd.fderiv]
    simp
  rcases px_py_radial_sq hG' q w with ⟨hpx_dG, hpy_dG⟩
  rw [hpx_eq, hpy_eq, px_mul_real hd_re hd_dG, py_mul_real hd_im hd_dG,
    hpx_re, hpy_im, hpx_dG, hpy_dG]
  set s := ‖w - q‖ ^ 2
  have hs_eq : (w.re - q.re) ^ 2 + (w.im - q.im) ^ 2 = s := by
    simpa [s] using (norm_sub_sq_eq q w).symm
  have hd_prod : HasDerivAt (fun t => t * deriv G t)
      (1 * deriv G s + s * deriv (deriv G) s) s :=
    (hasDerivAt_id s).mul ((hG'.differentiable (by simp) s).hasDerivAt)
  rw [hd_prod.deriv]
  linear_combination 4 * deriv (deriv G) s * hs_eq

def chiInt : ℝ := ∫ s in (0 : ℝ)..2, chiRad s

lemma chiRad_nonneg (s : ℝ) : 0 ≤ chiRad s := Real.smoothTransition.nonneg _

lemma chiInt_pos : 0 < chiInt := by
  unfold chiInt
  have hcont : Continuous chiRad := chiRad_contDiff.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 2)
  rw [← hsplit]
  have h1 : ∫ s in (0 : ℝ)..1, chiRad s = 1 := by
    have heq : ∫ s in (0 : ℝ)..1, chiRad s = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact chiRad_eq_one hs.2
    rw [heq]; simp
  have h2 : 0 ≤ ∫ s in (1 : ℝ)..2, chiRad s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => chiRad_nonneg s
  linarith

def mollConst : ℝ := Real.pi * chiInt

lemma mollConst_pos : 0 < mollConst := mul_pos Real.pi_pos chiInt_pos

def rhoEps (ε : ℝ) (w : ℂ) : ℝ :=
  mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * ‖w‖ ^ 2)

lemma rhoEps_contDiff (ε : ℝ) : ContDiff ℝ ∞ (rhoEps ε) := by
  unfold rhoEps
  have hnsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    simpa using contDiff_norm_sub_sq 0
  exact contDiff_const.mul (chiRad_contDiff.comp (contDiff_const.mul hnsq))

lemma rhoEps_nonneg (ε : ℝ) (w : ℂ) : 0 ≤ rhoEps ε w := by
  unfold rhoEps
  have := mollConst_pos.le
  have := chiRad_nonneg (ε⁻¹ ^ 2 * ‖w‖ ^ 2)
  positivity

lemma rhoEps_pos {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ ε) : 0 < rhoEps ε w := by
  unfold rhoEps
  have hs : ε⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ 1 := by
    have h1 : ε⁻¹ * ‖w‖ ≤ 1 := (inv_mul_le_iff₀ hε).mpr (by linarith)
    have h0 : 0 ≤ ε⁻¹ * ‖w‖ := by positivity
    nlinarith
  rw [chiRad_eq_one hs, mul_one]
  have := mollConst_pos
  positivity

lemma rhoEps_eq_zero {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : (3 / 2) * ε ≤ ‖w‖) :
    rhoEps ε w = 0 := by
  unfold rhoEps
  have hs : 2 ≤ ε⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    have h1 : 3 / 2 ≤ ε⁻¹ * ‖w‖ := (le_inv_mul_iff₀ hε).mpr (by linarith)
    nlinarith
  rw [chiRad_eq_zero hs, mul_zero]

lemma rhoEps_neg (ε : ℝ) (w : ℂ) : rhoEps ε (-w) = rhoEps ε w := by
  simp [rhoEps]

lemma scaled_chiRad_integral {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 2 * ε ^ 2 ≤ s) :
    (∫ t in (0 : ℝ)..s, ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * t)) = chiInt := by
  have hcont : Continuous (fun t : ℝ => ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * t)) :=
    continuous_const.mul (chiRad_contDiff.continuous.comp (continuous_const.mul continuous_id))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (2 * ε ^ 2))
    (hcont.intervalIntegrable (μ := volume) (2 * ε ^ 2) s)
  have htail : ∫ t in (2 * ε ^ 2)..s, ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * t) = 0 := by
    have heq : (∫ t in (2 * ε ^ 2)..s, ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * t)) =
        ∫ _ in (2 * ε ^ 2)..s, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs] at ht
      have hge2 : 2 ≤ ε⁻¹ ^ 2 * t := by
        have hpos2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        rw [inv_pow]
        exact (le_inv_mul_iff₀ hpos2).mpr (by linarith [ht.1])
      rw [chiRad_eq_zero hge2, mul_zero]
    rw [heq]; simp
  rw [← hsplit, htail, add_zero]
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..(ε ^ 2 * u), ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * t)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt F (chiRad u) u := by
    intro u _
    have hd_inner : HasDerivAt (fun v : ℝ => ε ^ 2 * v) (ε ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (ε ^ 2)
    have hd_outer := hasDerivAt_antideriv hcont 0 (ε ^ 2 * u)
    have hcomp := hd_outer.comp u hd_inner
    refine hcomp.congr_deriv ?_
    have hne : ε ≠ 0 := hε.ne'
    have hcancel : ε⁻¹ ^ 2 * (ε ^ 2 * u) = u := by field_simp [hne]
    rw [hcancel]
    field_simp [hne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (chiRad_contDiff.continuous.intervalIntegrable 0 2)
  unfold chiInt
  rw [hftc, hF0, sub_zero]
  dsimp only [F]
  congr 1
  ring

lemma integral_rhoEps {ε : ℝ} (hε : 0 < ε) : ∫ w : ℂ, rhoEps ε w = 1 := by
  rw [← Complex.integral_comp_polarCoord_symm (rhoEps ε)]
  have hpolar (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • rhoEps ε (Complex.polarCoord.symm p) =
        (p.1 * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * p.1 ^ 2)) * (1 : ℝ) := by
    have hr : 0 < p.1 := hp.1
    dsimp only [rhoEps]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul]
    ring
  change ∫ p in polarCoord.target, p.1 • rhoEps ε (Complex.polarCoord.symm p) = 1
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun r : ℝ => r * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * r ^ 2))
      (g := fun _ : ℝ => (1 : ℝ))]
  have hθ : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simp; ring
  have hr_ioc : (∫ r in Set.Ioi (0 : ℝ), r * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * r ^ 2)) =
      ∫ r in Set.Ioc (0 : ℝ) (2 * ε), r * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * r ^ 2) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun r ⟨hr0, hr2⟩ => ?_)
    have hgt : 2 * ε < r := lt_of_not_ge fun hle => hr2 ⟨hr0, hle⟩
    have hge2 : 2 ≤ ε⁻¹ ^ 2 * r ^ 2 := by
      have h1 : 2 < ε⁻¹ * r := (lt_inv_mul_iff₀ hε).mpr (by linarith)
      nlinarith
    rw [chiRad_eq_zero hge2, mul_zero]
  rw [hr_ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * ε)]
  let G_r : ℝ → ℝ := fun r =>
    (2 : ℝ)⁻¹ * mollConst⁻¹ * ∫ s in (0 : ℝ)..r ^ 2, ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * s)
  have hGr0 : G_r 0 = 0 := by simp [G_r]
  have hcont_in : Continuous (fun s : ℝ => ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * s)) :=
    continuous_const.mul (chiRad_contDiff.continuous.comp (continuous_const.mul continuous_id))
  have hGr_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * ε),
      HasDerivAt G_r (r * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * r ^ 2)) r := by
    intro r _
    have hd_sq : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    have hd_int := (hasDerivAt_antideriv hcont_in 0 (r ^ 2)).comp r hd_sq
    have hd_mul := hd_int.const_mul ((2 : ℝ)⁻¹ * mollConst⁻¹)
    refine hd_mul.congr_deriv ?_
    simp; ring
  have hcont_r : Continuous (fun r : ℝ => r * mollConst⁻¹ * ε⁻¹ ^ 2 * chiRad (ε⁻¹ ^ 2 * r ^ 2)) := by
    have hc : Continuous chiRad := chiRad_contDiff.continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGr_deriv (hcont_r.intervalIntegrable _ _),
    hGr0, sub_zero, hθ]
  dsimp only [G_r]
  rw [scaled_chiRad_integral hε (by nlinarith : 2 * ε ^ 2 ≤ (2 * ε) ^ 2)]
  have hm_ne : mollConst ≠ 0 := mollConst_pos.ne'
  unfold mollConst at hm_ne ⊢
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hchi_ne : chiInt ≠ 0 := chiInt_pos.ne'
  field_simp [hpi_ne, hchi_ne]

lemma diff_mollifier_eq_laplacian {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (z : ℂ) :
    ∃ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ ∧
      (∀ w, 2 * ε₂ ≤ ‖w - z‖ → ζ w = 0) ∧
      (∀ w, (Δ ζ) w = rhoEps ε₁ (z - w) - rhoEps ε₂ (z - w)) := by
  classical
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hε₁₂
  let d : ℝ → ℝ := fun s =>
    mollConst⁻¹ * (ε₁⁻¹ ^ 2 * chiRad (ε₁⁻¹ ^ 2 * s) - ε₂⁻¹ ^ 2 * chiRad (ε₂⁻¹ ^ 2 * s))
  have hd_cd : ContDiff ℝ ∞ d :=
    contDiff_const.mul ((contDiff_const.mul (chiRad_contDiff.comp (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul (chiRad_contDiff.comp (contDiff_const.mul contDiff_id))))
  let c₀ : ℝ := mollConst⁻¹ * (ε₁⁻¹ ^ 2 - ε₂⁻¹ ^ 2)
  have hd_const {s : ℝ} (hs : s ≤ ε₁ ^ 2) : d s = c₀ := by
    have hs1 : ε₁⁻¹ ^ 2 * s ≤ 1 := by
      have hp : 0 < ε₁ ^ 2 := sq_pos_of_pos hε₁
      rw [inv_pow]
      exact (inv_mul_le_iff₀ hp).mpr (by linarith)
    have hs2 : ε₂⁻¹ ^ 2 * s ≤ 1 := by
      have hp : 0 < ε₂ ^ 2 := sq_pos_of_pos hε₂
      have hle_sq : ε₁ ^ 2 ≤ ε₂ ^ 2 := by nlinarith
      rw [inv_pow]
      exact (inv_mul_le_iff₀ hp).mpr (by linarith)
    dsimp only [d, c₀]
    rw [chiRad_eq_one hs1, chiRad_eq_one hs2]
    ring
  let H : ℝ → ℝ := fun s => (4 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..s, d t
  have hH_cd : ContDiff ℝ ∞ H := contDiff_const.mul (contDiff_antideriv hd_cd 0)
  have hH_linear {s : ℝ} (hs : s ≤ ε₁ ^ 2) : H s = (4 : ℝ)⁻¹ * c₀ * s := by
    have heq : (∫ t in (0 : ℝ)..s, d t) = ∫ _ in (0 : ℝ)..s, c₀ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      apply hd_const
      rcases le_total 0 s with h0s | hs0
      · rw [Set.uIcc_of_le h0s] at ht; exact ht.2.trans hs
      · rw [Set.uIcc_of_ge hs0] at ht; exact ht.2.trans (by positivity)
    dsimp only [H]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hH_zero {s : ℝ} (hs : 2 * ε₂ ^ 2 ≤ s) : H s = 0 := by
    have hs1 : 2 * ε₁ ^ 2 ≤ s := by nlinarith
    have hc1 : Continuous (fun t => ε₁⁻¹ ^ 2 * chiRad (ε₁⁻¹ ^ 2 * t)) :=
      continuous_const.mul (chiRad_contDiff.continuous.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun t => ε₂⁻¹ ^ 2 * chiRad (ε₂⁻¹ ^ 2 * t)) :=
      continuous_const.mul (chiRad_contDiff.continuous.comp (continuous_const.mul continuous_id))
    dsimp only [H, d]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 s) (hc2.intervalIntegrable 0 s),
      scaled_chiRad_integral hε₁ hs1, scaled_chiRad_integral hε₂ hs, sub_self, mul_zero, mul_zero]
  let g_rad : ℝ → ℝ := fun s => if s ≤ ε₁ ^ 2 / 2 then (4 : ℝ)⁻¹ * c₀ else H s / s
  have hg_cd : ContDiff ℝ ∞ g_rad := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    by_cases hs₀ : s₀ < ε₁ ^ 2
    · have heq : g_rad =ᶠ[𝓝 s₀] fun _ => (4 : ℝ)⁻¹ * c₀ := by
        filter_upwards [(isOpen_gt' (ε₁ ^ 2)).mem_nhds hs₀] with s hs
        change s < ε₁ ^ 2 at hs
        dsimp only [g_rad]
        split_ifs with hle
        · rfl
        · have hs_pos : 0 < s := by nlinarith [sq_pos_of_pos hε₁]
          rw [hH_linear hs.le, mul_div_cancel_right₀ _ hs_pos.ne']
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hs₀_pos : 0 < s₀ :=
        lt_of_lt_of_le (by positivity : 0 < ε₁ ^ 2 / 2)
          (by linarith [not_lt.mp hs₀, sq_pos_of_pos hε₁])
      have hgt : ε₁ ^ 2 / 2 < s₀ := by linarith [not_lt.mp hs₀, sq_pos_of_pos hε₁]
      have heq : g_rad =ᶠ[𝓝 s₀] fun s => H s / s := by
        filter_upwards [(isOpen_lt' (ε₁ ^ 2 / 2)).mem_nhds hgt] with s hs
        change ε₁ ^ 2 / 2 < s at hs
        dsimp only [g_rad]
        exact if_neg (not_le.mpr hs)
      exact (hH_cd.contDiffAt.div contDiffAt_id hs₀_pos.ne').congr_of_eventuallyEq heq
  have hsg_eq (s : ℝ) : s * g_rad s = H s := by
    dsimp only [g_rad]
    split_ifs with hle
    · rw [hH_linear (by linarith [sq_pos_of_pos hε₁])]; ring
    · have hs_pos : 0 < s := by nlinarith [sq_pos_of_pos hε₁]
      exact mul_div_cancel₀ _ hs_pos.ne'
  let G_rad : ℝ → ℝ := fun s => ∫ u in (2 * ε₂ ^ 2)..s, g_rad u
  have hG_cd : ContDiff ℝ ∞ G_rad := contDiff_antideriv hg_cd (2 * ε₂ ^ 2)
  have hG_deriv (s : ℝ) : deriv G_rad s = g_rad s :=
    (hasDerivAt_antideriv hg_cd.continuous (2 * ε₂ ^ 2) s).deriv
  have hG_zero {s : ℝ} (hs : 2 * ε₂ ^ 2 ≤ s) : G_rad s = 0 := by
    dsimp only [G_rad]
    have heq : (∫ u in (2 * ε₂ ^ 2)..s, g_rad u) = ∫ _ in (2 * ε₂ ^ 2)..s, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs] at hu
      have hu_pos : ¬ u ≤ ε₁ ^ 2 / 2 := by nlinarith [hu.1, sq_pos_of_pos hε₁]
      dsimp only [g_rad]
      rw [if_neg hu_pos, hH_zero hu.1, zero_div]
    rw [heq]; simp
  refine ⟨fun w => G_rad (‖w - z‖ ^ 2), hG_cd.comp (contDiff_norm_sub_sq z), ?_, ?_⟩
  · intro w hw
    exact hG_zero (by nlinarith)
  · intro w
    rw [laplacian_radial_sq hG_cd z w]
    have hprod_eq : (fun s => s * deriv G_rad s) = H := by
      ext s; rw [hG_deriv s, hsg_eq s]
    rw [hprod_eq]
    have hdH : HasDerivAt H ((4 : ℝ)⁻¹ * d (‖w - z‖ ^ 2)) (‖w - z‖ ^ 2) :=
      (hasDerivAt_antideriv hd_cd.continuous 0 (‖w - z‖ ^ 2)).const_mul (4 : ℝ)⁻¹
    rw [hdH.deriv]
    have hnorm_symm : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
    dsimp only [d, rhoEps]
    rw [hnorm_symm]
    ring

lemma tendsto_uniform_mollifier {ψ : ℂ → ℝ} {R : ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) R → ψ w = 0) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ w : ℂ, |(∫ z : ℂ, ψ z * rhoEps ε (z - w)) - ψ w| ≤ δ := by
  have hsupp_cpt : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun w hw => ?_
    rw [Function.mem_support] at hw
    by_contra hnb
    exact hw (hψ_supp w hnb)
  have hunif : UniformContinuous ψ := hsupp_cpt.uniformContinuous_of_continuous hψ_cont
  intro δ hδ
  obtain ⟨r, hr_pos, hr_unif⟩ := Metric.uniformContinuous_iff.mp hunif δ hδ
  refine ⟨r / 2, by positivity, fun ε hε hε_lt w => ?_⟩
  have hrho_int : Integrable (fun z : ℂ => rhoEps ε (z - w)) volume := by
    have h1 : Integrable (rhoEps ε) volume := by
      refine (rhoEps_contDiff ε).continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ε)) fun z hz => ?_
      rw [Function.mem_support] at hz
      by_contra hnb
      rw [mem_closedBall_zero_iff, not_le] at hnb
      exact hz (rhoEps_eq_zero hε (by linarith))
    exact h1.comp_sub_right w
  have hint_one : ∫ z : ℂ, rhoEps ε (z - w) = 1 := by
    rw [MeasureTheory.integral_sub_right_eq_self (rhoEps ε) w, integral_rhoEps hε]
  have hψ_int : Integrable (fun z : ℂ => ψ z * rhoEps ε (z - w)) volume :=
    (hψ_cont.mul ((rhoEps_contDiff ε).continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (hsupp_cpt.mul_right)
  have hdiff_eq : (∫ z : ℂ, ψ z * rhoEps ε (z - w)) - ψ w =
      ∫ z : ℂ, (ψ z - ψ w) * rhoEps ε (z - w) := by
    have h2 : Integrable (fun z : ℂ => ψ w * rhoEps ε (z - w)) volume := hrho_int.const_mul (ψ w)
    have hconst : ∫ z : ℂ, ψ w * rhoEps ε (z - w) = ψ w := by
      rw [integral_const_mul, hint_one, mul_one]
    calc (∫ z : ℂ, ψ z * rhoEps ε (z - w)) - ψ w
        = (∫ z : ℂ, ψ z * rhoEps ε (z - w)) - ∫ z : ℂ, ψ w * rhoEps ε (z - w) := by rw [hconst]
      _ = ∫ z : ℂ, (ψ z * rhoEps ε (z - w) - ψ w * rhoEps ε (z - w)) := (integral_sub hψ_int h2).symm
      _ = ∫ z : ℂ, (ψ z - ψ w) * rhoEps ε (z - w) :=
          integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  rw [hdiff_eq]
  have hpwise (z : ℂ) : ‖(ψ z - ψ w) * rhoEps ε (z - w)‖ ≤ δ * rhoEps ε (z - w) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoEps_nonneg ε (z - w))]
    by_cases hzw : ‖z - w‖ < (3 / 2) * ε
    · have hdist : dist z w < r := by rw [dist_eq_norm]; linarith
      have hlt := hr_unif hdist
      rw [Real.dist_eq] at hlt
      exact mul_le_mul_of_nonneg_right hlt.le (rhoEps_nonneg ε (z - w))
    · rw [rhoEps_eq_zero hε (not_lt.mp hzw), mul_zero, mul_zero]
  calc |(∫ z : ℂ, (ψ z - ψ w) * rhoEps ε (z - w))|
      = ‖∫ z : ℂ, (ψ z - ψ w) * rhoEps ε (z - w)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : ℂ, ‖(ψ z - ψ w) * rhoEps ε (z - w)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℂ, δ * rhoEps ε (z - w) :=
        integral_mono ((hψ_int.sub (hrho_int.const_mul (ψ w))).congr
          (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)).norm
          (hrho_int.const_mul δ) hpwise
    _ = δ * ∫ z : ℂ, rhoEps ε (z - w) := integral_const_mul _ _
    _ = δ := by rw [hint_one, mul_one]

/-! ### Part 2B: Global Density Positivity via Hahn-Banach, Radial Mollifier, and Maximum Principle -/

abbrev SmoothFunc {X : Type*} [TopologicalSpace X] (B : RiemannBundle X) :=
  {u : X → ℝ // ∀ q, ContDiffOn ℝ ∞ (u ∘ (B.chart q).symm) (Metric.ball 0 4)}

def lapFunc {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (u : SmoothFunc B) (q : X) (z : ℂ) : ℝ :=
  (Δ (u.val ∘ (B.chart q).symm)) z

lemma laplacian_smul_at (c : ℝ) {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    (Δ (fun y => c • f y)) z = c * (Δ f) z := by
  have h : (fun y => c • f y) = c • f := rfl
  rw [h, InnerProductSpace.laplacian_smul c hf, smul_eq_mul]

def IsSmoothDensity {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (F : X → ℂ → ℝ) : Prop :=
  (∀ q, ContDiffOn ℝ ∞ (F q) (Metric.ball 0 4)) ∧
  (∀ p q z, z ∈ Metric.ball 0 4 → (B.chart q).symm z ∈ (B.chart p).source →
    F q z = ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 *
      F p (B.chart p ((B.chart q).symm z)))

lemma isSmoothDensity_lapFunc {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (u : SmoothFunc B) : IsSmoothDensity B (lapFunc B u) := by
  refine ⟨fun q => contDiffOn_laplacian_of_isOpen isOpen_ball (u.property q), ?_⟩
  intro p q z hz hxp
  set w := B.chart p ∘ (B.chart q).symm
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  have hw_ana : AnalyticAt ℂ w z := B.coord_holo p q z ⟨hzt, hxp⟩
  have hwz_b4 : w z ∈ Metric.ball 0 4 := by
    rw [← B.target_eq p]; exact (B.chart p).map_source hxp
  have hup2 : ContDiffAt ℝ 2 (u.val ∘ (B.chart p).symm) (w z) :=
    ((u.property p).contDiffAt (isOpen_ball.mem_nhds hwz_b4)).of_le (by decide)
  have heq : (u.val ∘ (B.chart q).symm) =ᶠ[𝓝 z] ((u.val ∘ (B.chart p).symm) ∘ w) := by
    filter_upwards [(B.isOpen_overlap p q).mem_nhds ⟨hzt, hxp⟩] with ζ hζ
    simp only [Function.comp_apply, w, (B.chart p).left_inv hζ.2]
  unfold lapFunc
  rw [laplacian_congr_nhds heq, laplacian_comp_holomorphic hup2 hw_ana]
  rfl

def pushChart {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (q : X) (ζ : ℂ → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ (B.chart q).source then ζ (B.chart q x) else 0

lemma pushChart_eq_of_mem_source {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (q : X) (ζ : ℂ → ℝ) {x : X} (hx : x ∈ (B.chart q).source) :
    pushChart B q ζ x = ζ (B.chart q x) := by
  unfold pushChart; split_ifs; rfl

lemma pushChart_eq_zero_of_notMem {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (q : X) {ζ : ℂ → ℝ} {R : ℝ} (hR : R < 4)
    (hsupp : ∀ w ∈ Metric.ball 0 4, w ∉ Metric.closedBall 0 R → ζ w = 0)
    {x : X} (hx : x ∉ (B.chart q).symm '' Metric.closedBall 0 R) :
    pushChart B q ζ x = 0 := by
  unfold pushChart
  split_ifs with hxs
  · have hzb : B.chart q x ∈ Metric.ball 0 4 := by
      rw [← B.target_eq q]; exact (B.chart q).map_source hxs
    apply hsupp (B.chart q x) hzb
    intro hcb
    exact hx ((mem_chart_symm_closedBall_iff B q hR x).mpr ⟨hxs, hcb⟩)
  · rfl

lemma pushChart_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (q : X) {ζ : ℂ → ℝ} {R : ℝ} (hR : R < 4)
    (hcont : ContinuousOn ζ (Metric.ball 0 4))
    (hsupp : ∀ w ∈ Metric.ball 0 4, w ∉ Metric.closedBall 0 R → ζ w = 0) :
    Continuous (pushChart B q ζ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hxs : x₀ ∈ (B.chart q).source
  · have hzb : B.chart q x₀ ∈ Metric.ball 0 4 := by
      rw [← B.target_eq q]; exact (B.chart q).map_source hxs
    have hchart_at : ContinuousAt (B.chart q) x₀ :=
      (B.chart q).continuousOn.continuousAt ((B.chart q).open_source.mem_nhds hxs)
    have h1 : ContinuousAt (ζ ∘ B.chart q) x₀ :=
      (hcont.continuousAt (isOpen_ball.mem_nhds hzb)).comp hchart_at
    refine h1.congr ?_
    filter_upwards [(B.chart q).open_source.mem_nhds hxs] with x hx
    exact (pushChart_eq_of_mem_source B q ζ hx).symm
  · set K := (B.chart q).symm '' Metric.closedBall 0 R
    have hK_closed : IsClosed K := (chart_symm_closedBall_isCompact B q hR).isClosed
    have hxK : x₀ ∉ K := fun hm => hxs ((mem_chart_symm_closedBall_iff B q hR x₀).mp hm).1
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with x hx
    exact (pushChart_eq_zero_of_notMem B q hR hsupp hx).symm

def pushChartSmooth {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (q : X) {ζ : ℂ → ℝ} {R : ℝ} (hR : R < 4)
    (hcd : ContDiffOn ℝ ∞ ζ (Metric.ball 0 4))
    (hsupp : ∀ w ∈ Metric.ball 0 4, w ∉ Metric.closedBall 0 R → ζ w = 0) :
    SmoothFunc B :=
  ⟨pushChart B q ζ, fun p z₀ hz₀ => by
    apply ContDiffAt.contDiffWithinAt
    have hzt : z₀ ∈ (B.chart p).target := by rwa [B.target_eq p]
    by_cases hxs : (B.chart p).symm z₀ ∈ (B.chart q).source
    · have heq : (pushChart B q ζ ∘ (B.chart p).symm) =ᶠ[𝓝 z₀]
          (ζ ∘ (B.chart q ∘ (B.chart p).symm)) := by
        filter_upwards [(B.isOpen_overlap q p).mem_nhds ⟨hzt, hxs⟩] with z hz
        exact pushChart_eq_of_mem_source B q ζ hz.2
      have hw : AnalyticAt ℂ (B.chart q ∘ (B.chart p).symm) z₀ := B.coord_holo q p z₀ ⟨hzt, hxs⟩
      have hwz : B.chart q ((B.chart p).symm z₀) ∈ Metric.ball 0 4 := by
        rw [← B.target_eq q]; exact (B.chart q).map_source hxs
      exact ((hcd.contDiffAt (isOpen_ball.mem_nhds hwz)).comp z₀
        (hw.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq heq
    · set K := (B.chart q).symm '' Metric.closedBall 0 R
      have hK_closed : IsClosed K := (chart_symm_closedBall_isCompact B q hR).isClosed
      have hxK : (B.chart p).symm z₀ ∉ K :=
        fun hm => hxs ((mem_chart_symm_closedBall_iff B q hR _).mp hm).1
      have hU : IsOpen ((B.chart p).target ∩ (B.chart p).symm ⁻¹' Kᶜ) :=
        (B.chart p).isOpen_inter_preimage_symm hK_closed.isOpen_compl
      have heq : (pushChart B q ζ ∘ (B.chart p).symm) =ᶠ[𝓝 z₀] fun _ => 0 := by
        filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with z hz
        exact pushChart_eq_zero_of_notMem B q hR hsupp hz.2
      exact contDiffAt_const.congr_of_eventuallyEq heq⟩

def densityCM {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (F : X → ℂ → ℝ) (hF : IsSmoothDensity B F) : C(X, ℝ) where
  toFun x := F x 0 / (Δ (B.φ x)) 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro q
    have heq : (fun x => F x 0 / (Δ (B.φ x)) 0) =ᶠ[𝓝 q]
        (fun x => F q (B.chart q x) / (Δ (B.φ q)) (B.chart q x)) := by
      filter_upwards [(B.chart q).open_source.mem_nhds (B.mem_source q)] with x hx
      have hzx : B.chart q x ∈ Metric.ball 0 4 := by
        rw [← B.target_eq q]; exact (B.chart q).map_source hx
      have h0_b4 : (0 : ℂ) ∈ Metric.ball 0 4 := mem_ball_self (by norm_num)
      have hx0 : (B.chart x).symm 0 = x := by
        simpa [B.center_eq x] using (B.chart x).left_inv (B.mem_source x)
      have hxs : (B.chart x).symm 0 ∈ (B.chart q).source := by rwa [hx0]
      have htF := hF.2 q x 0 h0_b4 hxs
      have htφ := B.φ_lap_trans q x 0 h0_b4 hxs
      rw [hx0] at htF htφ
      have hne : ‖deriv (B.chart q ∘ (B.chart x).symm) 0‖ ^ 2 ≠ 0 := by
        have h0c : (0 : ℂ) = B.chart x x := (B.center_eq x).symm
        rw [h0c]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (B.deriv_coord_ne_zero q x x hx (B.mem_source x)))
      rw [htF, htφ, mul_div_mul_left _ _ hne]
    refine ContinuousAt.congr ?_ heq.symm
    have h0_b4 : B.chart q q ∈ Metric.ball 0 4 := by
      rw [B.center_eq q]; exact mem_ball_self (by norm_num)
    have hF_at : ContinuousAt (F q) (B.chart q q) :=
      (hF.1 q).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_b4)
    have hφ_at : ContinuousAt (Δ (B.φ q)) (B.chart q q) :=
      (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds h0_b4)
    have hchart_at : ContinuousAt (B.chart q) q :=
      (B.chart q).continuousOn.continuousAt ((B.chart q).open_source.mem_nhds (B.mem_source q))
    exact (hF_at.comp hchart_at).div (hφ_at.comp hchart_at) (B.φ_lap_pos q _ h0_b4).ne'

lemma densityCM_mul_lap {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (F : X → ℂ → ℝ) (hF : IsSmoothDensity B F) (q : X) {z : ℂ} (hz : z ∈ Metric.ball 0 4) :
    densityCM B F hF ((B.chart q).symm z) * (Δ (B.φ q)) z = F q z := by
  set x := (B.chart q).symm z
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  have hxq : x ∈ (B.chart q).source := (B.chart q).map_target hzt
  have htF := hF.2 x q z hz (B.mem_source x)
  have htφ := B.φ_lap_trans x q z hz (B.mem_source x)
  rw [B.center_eq x] at htF htφ
  have hφ0_ne : (Δ (B.φ x)) 0 ≠ 0 := (B.φ_lap_pos x 0 (mem_ball_self (by norm_num))).ne'
  change (F x 0 / (Δ (B.φ x)) 0) * (Δ (B.φ q)) z = F q z
  rw [htF, htφ]
  field_simp [hφ0_ne]

lemma densityCM_pushChartSmooth {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (q : X) {ζ : ℂ → ℝ} {R : ℝ} (hR : R < 4)
    (hcd : ContDiffOn ℝ ∞ ζ (Metric.ball 0 4))
    (hsupp : ∀ w ∈ Metric.ball 0 4, w ∉ Metric.closedBall 0 R → ζ w = 0) (x : X) :
    densityCM B (lapFunc B (pushChartSmooth B q hR hcd hsupp))
      (isSmoothDensity_lapFunc B _) x =
      pushChart B q (fun w => (Δ ζ) w / (Δ (B.φ q)) w) x := by
  let u := pushChartSmooth B q hR hcd hsupp
  by_cases hxs : x ∈ (B.chart q).source
  · have hzx : B.chart q x ∈ Metric.ball 0 4 := by
      rw [← B.target_eq q]; exact (B.chart q).map_source hxs
    have hmul := densityCM_mul_lap B (lapFunc B u) (isSmoothDensity_lapFunc B u) q hzx
    have hleft : (B.chart q).symm (B.chart q x) = x := (B.chart q).left_inv hxs
    rw [hleft] at hmul
    have heq : (u.val ∘ (B.chart q).symm) =ᶠ[𝓝 (B.chart q x)] ζ := by
      filter_upwards [isOpen_ball.mem_nhds hzx] with w hw
      have hwt : w ∈ (B.chart q).target := by rwa [B.target_eq q]
      change pushChart B q ζ ((B.chart q).symm w) = ζ w
      rw [pushChart_eq_of_mem_source B q ζ ((B.chart q).map_target hwt), (B.chart q).right_inv hwt]
    have hlap_eq : lapFunc B u q (B.chart q x) = (Δ ζ) (B.chart q x) :=
      laplacian_congr_nhds heq
    rw [hlap_eq] at hmul
    rw [pushChart_eq_of_mem_source B q _ hxs,
      eq_div_iff (B.φ_lap_pos q _ hzx).ne']
    exact hmul
  · set K := (B.chart q).symm '' Metric.closedBall 0 R
    have hK_closed : IsClosed K := (chart_symm_closedBall_isCompact B q hR).isClosed
    have hxK : x ∉ K := fun hm => hxs ((mem_chart_symm_closedBall_iff B q hR x).mp hm).1
    have h0_t : (0 : ℂ) ∈ (B.chart x).target := by
      rw [B.target_eq x]; exact mem_ball_self (by norm_num)
    have hx0 : (B.chart x).symm 0 = x := by
      simpa [B.center_eq x] using (B.chart x).left_inv (B.mem_source x)
    have hU : IsOpen ((B.chart x).target ∩ (B.chart x).symm ⁻¹' Kᶜ) :=
      (B.chart x).isOpen_inter_preimage_symm hK_closed.isOpen_compl
    have heq : (u.val ∘ (B.chart x).symm) =ᶠ[𝓝 0] fun _ => 0 := by
      have h0_mem : (0 : ℂ) ∈ (B.chart x).target ∩ (B.chart x).symm ⁻¹' Kᶜ :=
        ⟨h0_t, show (B.chart x).symm 0 ∉ K by rwa [hx0]⟩
      filter_upwards [hU.mem_nhds h0_mem] with w hw
      exact pushChart_eq_zero_of_notMem B q hR hsupp hw.2
    have hlap0 : lapFunc B u x 0 = 0 := by
      unfold lapFunc
      rw [laplacian_congr_nhds heq]
      simp
    have hrhs0 : pushChart B q (fun w => (Δ ζ) w / (Δ (B.φ q)) w) x = 0 := by
      unfold pushChart; exact if_neg hxs
    change lapFunc B u x 0 / (Δ (B.φ x)) 0 = _
    rw [hlap0, zero_div, hrhs0]

lemma continuousOn_div_phi_lap {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (q : X) {ψ : ℂ → ℝ} (hψ : Continuous ψ) :
    ContinuousOn (fun w => ψ w / (Δ (B.φ q)) w) (Metric.ball 0 4) :=
  ContinuousOn.div hψ.continuousOn
    (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn
    fun w hw => (B.φ_lap_pos q w hw).ne'

def mkTestCM {X : Type*} [TopologicalSpace X] [T2Space X] (B : RiemannBundle X)
    (q : X) (ψ : ℂ → ℝ) (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (9 / 4) → ψ w = 0) : C(X, ℝ) :=
  ⟨pushChart B q (fun w => ψ w / (Δ (B.φ q)) w),
    pushChart_continuous B q (by norm_num : (11 / 4 : ℝ) < 4)
      (continuousOn_div_phi_lap B q hψ_cont)
      fun w _ hnb => by
        rw [hψ_supp w fun hm => hnb (closedBall_subset_closedBall (by norm_num) hm), zero_div]⟩

set_option maxHeartbeats 1500000 in
theorem exists_potential_making_density_pos {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    {B : RiemannBundle X} (C : AtlasCover B)
    (F : X → ℂ → ℝ) (hF : IsSmoothDensity B F) (hF_int_pos : 0 < intX C F) :
    ∃ u : SmoothFunc B, ∀ q z, z ∈ Metric.ball 0 4 → 0 < F q z + lapFunc B u q z := by
  classical
  by_contra hno
  let f_CM : C(X, ℝ) := densityCM B F hF
  let L_map (u : SmoothFunc B) : C(X, ℝ) :=
    densityCM B (lapFunc B u) (isSmoothDensity_lapFunc B u)
  set Ω_pos : Set C(X, ℝ) := {g | ∀ x : X, 0 < g x}
  set T_aff : Set C(X, ℝ) := {g | ∃ u : SmoothFunc B, g = f_CM + L_map u}
  have hΩ_conv : Convex ℝ Ω_pos := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab x
    change 0 < a * g₁ x + b * g₂ x
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hg₂ x]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hg₁ x)) (mul_nonneg hb (hg₂ x).le)
  have hΩ_open : IsOpen Ω_pos := by
    rw [Metric.isOpen_iff]
    intro g hg
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
    have hm_pos : 0 < g x₀ := hg x₀
    refine ⟨g x₀ / 2, by positivity, fun g' hg' x => ?_⟩
    rw [mem_ball, dist_eq_norm] at hg'
    have hle : |g' x - g x| ≤ ‖g' - g‖ := ContinuousMap.norm_coe_le_norm (g' - g) x
    have hmin : g x₀ ≤ g x := hx₀ (Set.mem_univ x)
    linarith [(abs_le.mp hle).1]
  have hu_lin (a b : ℝ) (u₁ u₂ : SmoothFunc B) :
      ∃ u₃ : SmoothFunc B, L_map u₃ = a • L_map u₁ + b • L_map u₂ := by
    let u₃ : SmoothFunc B := ⟨fun x => a * u₁.val x + b * u₂.val x, fun q =>
      ((u₁.property q).const_smul a).add ((u₂.property q).const_smul b)⟩
    refine ⟨u₃, ?_⟩
    ext x
    change lapFunc B u₃ x 0 / (Δ (B.φ x)) 0 =
      a * (lapFunc B u₁ x 0 / (Δ (B.φ x)) 0) + b * (lapFunc B u₂ x 0 / (Δ (B.φ x)) 0)
    have h0_b4 : (0 : ℂ) ∈ Metric.ball 0 4 := mem_ball_self (by norm_num)
    have hc1 : ContDiffAt ℝ 2 (u₁.val ∘ (B.chart x).symm) 0 :=
      ((u₁.property x).contDiffAt (isOpen_ball.mem_nhds h0_b4)).of_le (by decide)
    have hc2 : ContDiffAt ℝ 2 (u₂.val ∘ (B.chart x).symm) 0 :=
      ((u₂.property x).contDiffAt (isOpen_ball.mem_nhds h0_b4)).of_le (by decide)
    have hlap3 : lapFunc B u₃ x 0 = a * lapFunc B u₁ x 0 + b * lapFunc B u₂ x 0 := by
      have h_eq : (u₃.val ∘ (B.chart x).symm) =
          (fun w => a • (u₁.val ∘ (B.chart x).symm) w + b • (u₂.val ∘ (B.chart x).symm) w) := rfl
      unfold lapFunc
      rw [h_eq, laplacian_add_at (hc1.const_smul a) (hc2.const_smul b),
        laplacian_smul_at a hc1, laplacian_smul_at b hc2]
    rw [hlap3]
    ring
  have hT_conv : Convex ℝ T_aff := by
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ a b _ _ hab
    obtain ⟨u₃, hu₃⟩ := hu_lin a b u₁ u₂
    refine ⟨u₃, ?_⟩
    rw [hu₃]
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linear_combination f_CM x * hab
  have hdisj : Disjoint Ω_pos T_aff := by
    rw [Set.disjoint_left]
    rintro g hgΩ ⟨u, rfl⟩
    apply hno
    refine ⟨u, fun q z hz => ?_⟩
    have hpos := mul_pos (hgΩ ((B.chart q).symm z)) (B.φ_lap_pos q z hz)
    rw [ContinuousMap.add_apply, add_mul,
      densityCM_mul_lap B F hF q hz,
      densityCM_mul_lap B (lapFunc B u) (isSmoothDensity_lapFunc B u) q hz] at hpos
    exact hpos
  obtain ⟨f_hb, u_hb, hsep_lt, hsep_le⟩ := geometric_hahn_banach_open hΩ_conv hΩ_open hT_conv hdisj
  let ℓ : C(X, ℝ) →L[ℝ] ℝ := -f_hb
  let c_hb : ℝ := -u_hb
  have hℓ_gt : ∀ g ∈ Ω_pos, c_hb < ℓ g := fun g hg => neg_lt_neg (hsep_lt g hg)
  have hℓ_le : ∀ g ∈ T_aff, ℓ g ≤ c_hb := fun g hg => neg_le_neg (hsep_le g hg)
  let one_CM : C(X, ℝ) := ContinuousMap.const X 1
  have hone_mem : one_CM ∈ Ω_pos := fun _ => zero_lt_one
  have hf_mem : f_CM ∈ T_aff := by
    let u₀ : SmoothFunc B := ⟨fun _ => 0, fun _ => contDiffOn_const⟩
    have hL0 : L_map u₀ = 0 := by
      ext x
      change (Δ (fun _ : ℂ => (0 : ℝ))) 0 / (Δ (B.φ x)) 0 = 0
      simp [laplacian_eq_iteratedFDeriv_complexPlane]
    exact ⟨u₀, by rw [hL0, add_zero]⟩
  have hc_nonpos : c_hb ≤ 0 := by
    by_contra hc_pos
    replace hc_pos : 0 < c_hb := lt_of_not_ge hc_pos
    by_cases h1 : ℓ one_CM ≤ 0
    · linarith [hℓ_gt one_CM hone_mem]
    · replace h1 : 0 < ℓ one_CM := lt_of_not_ge h1
      let e := c_hb / (2 * ℓ one_CM)
      have he_pos : 0 < e := div_pos hc_pos (by positivity)
      have hmem : e • one_CM ∈ Ω_pos := fun _ => by simp [one_CM, he_pos]
      have hgt := hℓ_gt (e • one_CM) hmem
      rw [map_smul, smul_eq_mul] at hgt
      have hcalc : e * ℓ one_CM = c_hb / 2 := by
        dsimp only [e]; field_simp [h1.ne']
      linarith
  have hℓ_nonneg : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ ℓ g := by
    intro g hg
    by_contra hneg
    replace hneg : ℓ g < 0 := lt_of_not_ge hneg
    let t : ℝ := (|ℓ one_CM| - c_hb + 1) / (-ℓ g)
    have ht_pos : 0 < t := div_pos (by linarith [abs_nonneg (ℓ one_CM)]) (by linarith)
    have hmem : t • g + one_CM ∈ Ω_pos := fun x => by
      change 0 < t * g x + 1
      nlinarith [hg x]
    have hgt := hℓ_gt (t • g + one_CM) hmem
    rw [map_add, map_smul, smul_eq_mul] at hgt
    have hcalc : t * ℓ g = -(|ℓ one_CM| - c_hb + 1) := by
      dsimp only [t]; field_simp [hneg.ne]
    linarith [le_abs_self (ℓ one_CM)]
  have hℓ_one_pos : 0 < ℓ one_CM := by
    have hnn := hℓ_nonneg one_CM (fun _ => zero_le_one)
    rcases eq_or_lt_of_le hnn with heq0 | hpos
    · exfalso
      have hf0 : ℓ f_CM = 0 := by
        have h1 : 0 ≤ ℓ (‖f_CM‖ • one_CM - f_CM) := hℓ_nonneg _ fun x => by
          change 0 ≤ ‖f_CM‖ * 1 - f_CM x
          linarith [(abs_le.mp (ContinuousMap.norm_coe_le_norm f_CM x)).2]
        have h2 : 0 ≤ ℓ (‖f_CM‖ • one_CM + f_CM) := hℓ_nonneg _ fun x => by
          change 0 ≤ ‖f_CM‖ * 1 + f_CM x
          linarith [(abs_le.mp (ContinuousMap.norm_coe_le_norm f_CM x)).1]
        rw [map_sub, map_smul, smul_eq_mul, ← heq0, mul_zero, zero_sub] at h1
        rw [map_add, map_smul, smul_eq_mul, ← heq0, mul_zero, zero_add] at h2
        linarith
      have hlt : ℓ f_CM < ℓ one_CM := lt_of_le_of_lt (hℓ_le f_CM hf_mem) (hℓ_gt one_CM hone_mem)
      linarith
    · exact hpos
  have hℓ_lap_zero (u : SmoothFunc B) : ℓ (L_map u) = 0 := by
    by_contra hne
    let t : ℝ := (c_hb - ℓ f_CM + 1) / ℓ (L_map u)
    obtain ⟨u_t, hu_t⟩ := hu_lin t 0 u u
    rw [zero_smul, add_zero] at hu_t
    have hmem : f_CM + t • L_map u ∈ T_aff := ⟨u_t, by rw [hu_t]⟩
    have hle := hℓ_le _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hle
    have hcalc : t * ℓ (L_map u) = c_hb - ℓ f_CM + 1 := by
      dsimp only [t]; field_simp [hne]
    linarith
  have hℓ_f_nonpos : ℓ f_CM ≤ 0 := (hℓ_le f_CM hf_mem).trans hc_nonpos
  let mollCM (q : X) (ε : ℝ) (z : ℂ) : C(X, ℝ) :=
    if h : 0 < ε ∧ ε ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) then
      ⟨pushChart B q (fun w => rhoEps ε (z - w) / (Δ (B.φ q)) w),
        pushChart_continuous B q (by norm_num : (11 / 4 : ℝ) < 4)
          (continuousOn_div_phi_lap B q
            ((rhoEps_contDiff ε).continuous.comp (continuous_const.sub continuous_id)))
          fun w hw hnb => by
            rw [mem_ball_zero_iff] at h
            rw [mem_closedBall_zero_iff, not_le] at hnb
            have htri : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le w z
            rw [rhoEps_eq_zero h.1 (by linarith [h.2.1, h.2.2]), zero_div]⟩
    else 0
  let h_chart (q : X) (z : ℂ) : ℝ := ℓ (mollCM q (1 / 8) z)
  have hmoll_indep (q : X) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
      {z : ℂ} (hz : z ∈ Metric.ball 0 (5 / 2)) :
      ℓ (mollCM q ε z) = h_chart q z := by
    obtain ⟨ζ, hζ_cd, hζ_supp, hζ_lap⟩ := diff_mollifier_eq_laplacian hε0 hε8 z
    have hζ_out : ∀ w ∈ Metric.ball (0 : ℂ) 4, w ∉ Metric.closedBall 0 (11 / 4) → ζ w = 0 := by
      intro w _ hnb
      rw [mem_ball_zero_iff] at hz
      rw [mem_closedBall_zero_iff, not_le] at hnb
      have htri : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      exact hζ_supp w (by linarith)
    let u_ζ := pushChartSmooth B q (by norm_num : (11 / 4 : ℝ) < 4) hζ_cd.contDiffOn hζ_out
    have hL_eq : L_map u_ζ = mollCM q ε z - mollCM q (1 / 8) z := by
      ext x
      have hd := densityCM_pushChartSmooth B q (by norm_num : (11 / 4 : ℝ) < 4)
        hζ_cd.contDiffOn hζ_out x
      change L_map u_ζ x = _ at hd
      rw [hd]
      have h1 : 0 < ε ∧ ε ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) := ⟨hε0, hε8, hz⟩
      have h2 : (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) :=
        ⟨by norm_num, le_rfl, hz⟩
      simp only [ContinuousMap.sub_apply, mollCM, dif_pos h1, dif_pos h2, ContinuousMap.coe_mk]
      unfold pushChart
      split_ifs with hxs
      · dsimp only
        rw [hζ_lap (B.chart q x), sub_div]
      · simp
    have h0 := hℓ_lap_zero u_ζ
    rw [hL_eq, map_sub] at h0
    dsimp only [h_chart]
    linarith
  have hmoll_contOn (q : X) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) :
      ContinuousOn (mollCM q ε) (Metric.ball 0 (5 / 2)) := by
    intro z₀ hz₀
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hcb_sub : Metric.closedBall (0 : ℂ) (11 / 4) ⊆ Metric.ball 0 4 :=
      closedBall_subset_ball (by norm_num)
    have hinv_cont : ContinuousOn (fun w => ((Δ (B.φ q)) w)⁻¹) (Metric.closedBall 0 (11 / 4)) :=
      ((contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.mono hcb_sub).inv₀
        fun w hw => (B.φ_lap_pos q w (hcb_sub hw)).ne'
    obtain ⟨M_ω, hM_ω⟩ := (isCompact_closedBall (0 : ℂ) (11 / 4)).exists_bound_of_continuousOn hinv_cont
    have hMω_pos : 0 < M_ω + 1 := by
      have h0 := hM_ω 0 (mem_closedBall_self (by norm_num))
      have hpos : 0 ≤ ‖((Δ (B.φ q)) 0)⁻¹‖ := norm_nonneg _
      linarith
    have hrho_supp : HasCompactSupport (rhoEps ε) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ε)) fun w hw => ?_
      rw [Function.mem_support] at hw
      by_contra hnb
      rw [mem_closedBall_zero_iff, not_le] at hnb
      exact hw (rhoEps_eq_zero hε0 (by linarith))
    have hunif : UniformContinuous (rhoEps ε) :=
      hrho_supp.uniformContinuous_of_continuous (rhoEps_contDiff ε).continuous
    obtain ⟨r_u, hru_pos, hru⟩ := Metric.uniformContinuous_iff.mp hunif
      (δ / (2 * (M_ω + 1))) (by positivity)
    obtain ⟨r_b, hrb_pos, hrb⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
    refine ⟨min r_u r_b, lt_min hru_pos hrb_pos, fun z hz_dist => ?_⟩
    have hz_b : z ∈ Metric.ball 0 (5 / 2) := hrb (lt_of_lt_of_le hz_dist (min_le_right _ _))
    have hz_ru : dist z z₀ < r_u := lt_of_lt_of_le hz_dist (min_le_left _ _)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ δ / 2)).mpr ?_) ?_
    · intro x
      have h1 : 0 < ε ∧ ε ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) := ⟨hε0, hε8, hz_b⟩
      have h2 : 0 < ε ∧ ε ≤ 1 / 8 ∧ z₀ ∈ Metric.ball 0 (5 / 2) := ⟨hε0, hε8, hz₀⟩
      simp only [ContinuousMap.sub_apply, mollCM, dif_pos h1, dif_pos h2, ContinuousMap.coe_mk]
      by_cases hxK : x ∈ (B.chart q).symm '' Metric.closedBall 0 (11 / 4)
      · rcases (mem_chart_symm_closedBall_iff B q (by norm_num) x).mp hxK with ⟨hxs, hw_cb⟩
        rw [pushChart_eq_of_mem_source B q _ hxs, pushChart_eq_of_mem_source B q _ hxs, ← sub_div]
        set w := B.chart q x
        have hdist_zw : dist (z - w) (z₀ - w) < r_u := by simpa [dist_eq_norm] using hz_ru
        have hrho_lt := hru hdist_zw
        rw [Real.dist_eq] at hrho_lt
        have hw_b4 : w ∈ Metric.ball 0 4 := hcb_sub hw_cb
        have hinv_le : ((Δ (B.φ q)) w)⁻¹ ≤ M_ω + 1 := by
          have hb := hM_ω w hw_cb
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le)] at hb
          linarith
        rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le)]
        calc |rhoEps ε (z - w) - rhoEps ε (z₀ - w)| * ((Δ (B.φ q)) w)⁻¹
            ≤ (δ / (2 * (M_ω + 1))) * (M_ω + 1) :=
              mul_le_mul hrho_lt.le hinv_le
                (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le) (by positivity)
          _ = δ / 2 := by field_simp [hMω_pos.ne']
      · have h0_z : pushChart B q (fun w => rhoEps ε (z - w) / (Δ (B.φ q)) w) x = 0 := by
          apply pushChart_eq_zero_of_notMem B q (by norm_num : (11 / 4 : ℝ) < 4) _ hxK
          intro w _ hnb
          rw [mem_ball_zero_iff] at hz_b
          rw [mem_closedBall_zero_iff, not_le] at hnb
          have htri : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w z
          rw [rhoEps_eq_zero hε0 (by linarith), zero_div]
        have h0_z0 : pushChart B q (fun w => rhoEps ε (z₀ - w) / (Δ (B.φ q)) w) x = 0 := by
          apply pushChart_eq_zero_of_notMem B q (by norm_num : (11 / 4 : ℝ) < 4) _ hxK
          intro w _ hnb
          rw [mem_ball_zero_iff] at hz₀
          rw [mem_closedBall_zero_iff, not_le] at hnb
          have htri : ‖w‖ - ‖z₀‖ ≤ ‖z₀ - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w z₀
          rw [rhoEps_eq_zero hε0 (by linarith), zero_div]
        rw [h0_z, h0_z0, sub_self, norm_zero]
        positivity
    · linarith
  have hh_contOn (q : X) : ContinuousOn (h_chart q) (Metric.ball 0 (5 / 2)) :=
    ℓ.continuous.comp_continuousOn (hmoll_contOn q (by norm_num) le_rfl)
  have hint_rep (q : X) (ψ : ℂ → ℝ) (hψ_cont : Continuous ψ)
      (hψ_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (9 / 4) → ψ w = 0) :
      ℓ (mkTestCM B q ψ hψ_cont hψ_supp) =
        ∫ z in Metric.ball (0 : ℂ) (5 / 2), ψ z * h_chart q z := by
    let targetCM : C(X, ℝ) := mkTestCM B q ψ hψ_cont hψ_supp
    apply Classical.byContradiction
    intro hne_rep
    set gap := |ℓ targetCM - ∫ z in Metric.ball (0 : ℂ) (5 / 2), ψ z * h_chart q z|
    have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne_rep)
    have hcb_sub : Metric.closedBall (0 : ℂ) (11 / 4) ⊆ Metric.ball 0 4 :=
      closedBall_subset_ball (by norm_num)
    have hinv_cont : ContinuousOn (fun w => ((Δ (B.φ q)) w)⁻¹) (Metric.closedBall 0 (11 / 4)) :=
      ((contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.mono hcb_sub).inv₀
        fun w hw => (B.φ_lap_pos q w (hcb_sub hw)).ne'
    obtain ⟨M_ω, hM_ω⟩ := (isCompact_closedBall (0 : ℂ) (11 / 4)).exists_bound_of_continuousOn hinv_cont
    have hMω_pos : 0 < M_ω + 1 := by
      have h0 := hM_ω 0 (mem_closedBall_self (by norm_num))
      linarith [norm_nonneg (((Δ (B.φ q)) 0)⁻¹)]
    let δ := gap / (2 * (‖ℓ‖ + 1) * (M_ω + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨ε₀, hε₀_pos, hε₀_unif⟩ := tendsto_uniform_mollifier hψ_cont hψ_supp δ hδ_pos
    let ε := min (ε₀ / 2) (1 / 8)
    have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le8 : ε ≤ 1 / 8 := min_le_right _ _
    let Ψ_vec : ℂ → C(X, ℝ) := fun z => ψ z • mollCM q ε z
    have hΨ_cont : Continuous Ψ_vec := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hz₀ : z₀ ∈ Metric.ball 0 (5 / 2)
      · exact hψ_cont.continuousAt.smul
          ((hmoll_contOn q hε_pos hε_le8).continuousAt (isOpen_ball.mem_nhds hz₀))
      · have hnb : z₀ ∉ Metric.closedBall (0 : ℂ) (9 / 4) :=
          fun hm => hz₀ (closedBall_subset_ball (by norm_num) hm)
        refine (continuousAt_const (y := (0 : C(X, ℝ)))).congr ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnb] with z hz
        simp [Ψ_vec, hψ_supp z hz]
    have hΨ_supp : HasCompactSupport Ψ_vec := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (9 / 4)) fun z hz => ?_
      rw [Function.mem_support] at hz
      by_contra hnb
      exact hz (by simp [Ψ_vec, hψ_supp z hnb])
    have hΨ_int : Integrable Ψ_vec volume := hΨ_cont.integrable_of_hasCompactSupport hΨ_supp
    have hℓ_int : ℓ (∫ z : ℂ, Ψ_vec z) = ∫ z in Metric.ball (0 : ℂ) (5 / 2), ψ z * h_chart q z := by
      rw [← ℓ.integral_comp_comm hΨ_int]
      conv_lhs => rw [← setIntegral_univ]
      have hsdiff : ∫ z in Set.univ, ℓ (Ψ_vec z) =
          ∫ z in Metric.ball (0 : ℂ) (5 / 2), ℓ (Ψ_vec z) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
          (subset_univ _) (Filter.Eventually.of_forall fun z ⟨_, hz⟩ => ?_)
        have hnb : z ∉ Metric.closedBall (0 : ℂ) (9 / 4) :=
          fun hm => hz (closedBall_subset_ball (by norm_num) hm)
        simp [Ψ_vec, hψ_supp z hnb]
      rw [hsdiff]
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      dsimp only [Ψ_vec]
      rw [map_smul, smul_eq_mul, hmoll_indep q hε_pos hε_le8 hz]
    have hnorm_diff : ‖(∫ z : ℂ, Ψ_vec z) - targetCM‖ ≤ (M_ω + 1) * δ := by
      refine ContinuousMap.norm_le _ (by positivity) |>.mpr fun x => ?_
      have heval : (∫ z : ℂ, Ψ_vec z) x = ∫ z : ℂ, (Ψ_vec z) x :=
        ((ContinuousMap.evalCLM ℝ x).integral_comp_comm hΨ_int).symm
      rw [ContinuousMap.sub_apply, heval]
      change ‖(∫ z : ℂ, (Ψ_vec z) x) - targetCM x‖ ≤ (M_ω + 1) * δ
      by_cases hxK : x ∈ (B.chart q).symm '' Metric.closedBall 0 (11 / 4)
      · rcases (mem_chart_symm_closedBall_iff B q (by norm_num) x).mp hxK with ⟨hxs, hw_cb⟩
        set w := B.chart q x
        have hw_b4 : w ∈ Metric.ball 0 4 := hcb_sub hw_cb
        have hpt (z : ℂ) : (Ψ_vec z) x = (ψ z * rhoEps ε (z - w)) * ((Δ (B.φ q)) w)⁻¹ := by
          by_cases hz52 : z ∈ Metric.ball 0 (5 / 2)
          · have h1 : 0 < ε ∧ ε ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) := ⟨hε_pos, hε_le8, hz52⟩
            simp only [Ψ_vec, ContinuousMap.smul_apply, smul_eq_mul, mollCM, dif_pos h1,
              ContinuousMap.coe_mk, pushChart_eq_of_mem_source B q _ hxs]
            ring
          · have hnb : z ∉ Metric.closedBall (0 : ℂ) (9 / 4) :=
              fun hm => hz52 (closedBall_subset_ball (by norm_num) hm)
            simp [Ψ_vec, hψ_supp z hnb]
        simp_rw [hpt]
        rw [integral_mul_const]
        have htar : targetCM x = ψ w * ((Δ (B.φ q)) w)⁻¹ := by
          simp only [targetCM, mkTestCM, ContinuousMap.coe_mk, pushChart_eq_of_mem_source B q _ hxs,
            div_eq_mul_inv]
          rfl
        rw [htar, ← sub_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le)]
        have hinv_le : ((Δ (B.φ q)) w)⁻¹ ≤ M_ω + 1 := by
          have hb := hM_ω w hw_cb
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le)] at hb
          linarith
        have hunif_w := hε₀_unif ε hε_pos hε_lt₀ w
        calc |(∫ z : ℂ, ψ z * rhoEps ε (z - w)) - ψ w| * ((Δ (B.φ q)) w)⁻¹
            ≤ δ * (M_ω + 1) :=
              mul_le_mul hunif_w hinv_le (inv_nonneg.mpr (B.φ_lap_pos q w hw_b4).le) hδ_pos.le
          _ = (M_ω + 1) * δ := mul_comm _ _
      · have hpt0 (z : ℂ) : (Ψ_vec z) x = 0 := by
          by_cases hz52 : z ∈ Metric.ball 0 (5 / 2)
          · have h1 : 0 < ε ∧ ε ≤ 1 / 8 ∧ z ∈ Metric.ball 0 (5 / 2) := ⟨hε_pos, hε_le8, hz52⟩
            simp only [Ψ_vec, ContinuousMap.smul_apply, smul_eq_mul, mollCM, dif_pos h1,
              ContinuousMap.coe_mk]
            have hz0 : pushChart B q (fun w => rhoEps ε (z - w) / (Δ (B.φ q)) w) x = 0 := by
              apply pushChart_eq_zero_of_notMem B q (by norm_num : (11 / 4 : ℝ) < 4) _ hxK
              intro w _ hnb
              rw [mem_ball_zero_iff] at hz52
              rw [mem_closedBall_zero_iff, not_le] at hnb
              have htri : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le w z
              rw [rhoEps_eq_zero hε_pos (by linarith), zero_div]
            rw [hz0, mul_zero]
          · have hnb : z ∉ Metric.closedBall (0 : ℂ) (9 / 4) :=
              fun hm => hz52 (closedBall_subset_ball (by norm_num) hm)
            simp [Ψ_vec, hψ_supp z hnb]
        have htar0 : targetCM x = 0 := by
          simp only [targetCM, mkTestCM, ContinuousMap.coe_mk]
          apply pushChart_eq_zero_of_notMem B q (by norm_num : (11 / 4 : ℝ) < 4) _ hxK
          intro w _ hnb
          rw [hψ_supp w fun hm => hnb (closedBall_subset_closedBall (by norm_num) hm), zero_div]
        simp_rw [hpt0]
        rw [integral_zero, htar0, sub_self, norm_zero]
        positivity
    have hℓ_bound : gap ≤ ‖ℓ‖ * ((M_ω + 1) * δ) := by
      have h1 : gap = ‖ℓ ((∫ z : ℂ, Ψ_vec z) - targetCM)‖ := by
        rw [map_sub, hℓ_int, Real.norm_eq_abs, abs_sub_comm]
      rw [h1]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg ℓ))
    have hstrict : ‖ℓ‖ * ((M_ω + 1) * δ) < gap := by
      dsimp only [δ]
      have hpos1 : 0 < ‖ℓ‖ + 1 := by linarith [norm_nonneg ℓ]
      calc ‖ℓ‖ * ((M_ω + 1) * (gap / (2 * (‖ℓ‖ + 1) * (M_ω + 1))))
          ≤ (‖ℓ‖ + 1) * ((M_ω + 1) * (gap / (2 * (‖ℓ‖ + 1) * (M_ω + 1)))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = gap / 2 := by field_simp [hpos1.ne', hMω_pos.ne']
        _ < gap := by linarith
    linarith
  have hℓ_on_supp (q : X) (g : C(X, ℝ))
      (hg_supp : ∀ x, x ∉ (B.chart q).symm '' Metric.closedBall 0 2 → g x = 0) :
      ℓ g = ∫ z in Metric.ball (0 : ℂ) (5 / 2),
        g ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z := by
    let cut (z : ℂ) : ℝ := Real.smoothTransition (5 - ‖z‖ ^ 2)
    have hcut_cd : ContDiff ℝ ∞ cut := by
      have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
      exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hnsq)
    have hcut_one {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 2) : cut z = 1 := by
      rw [mem_closedBall_zero_iff] at hz
      exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])
    have hcut_zero {z : ℂ} (hz : z ∉ Metric.closedBall (0 : ℂ) (9 / 4)) : cut z = 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
    let ψ_g (z : ℂ) : ℝ := cut z * (g ((B.chart q).symm z) * (Δ (B.φ q)) z)
    have hψg_cont : Continuous ψ_g := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hz4 : z₀ ∈ Metric.ball (0 : ℂ) 4
      · have hzt : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
        have hsymm_at : ContinuousAt (B.chart q).symm z₀ :=
          (B.chart q).continuousOn_symm.continuousAt ((B.chart q).open_target.mem_nhds hzt)
        have hlap_at : ContinuousAt (Δ (B.φ q)) z₀ :=
          (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.continuousAt
            (isOpen_ball.mem_nhds hz4)
        exact hcut_cd.continuous.continuousAt.mul
          ((g.continuous.continuousAt.comp hsymm_at).mul hlap_at)
      · have hnb : z₀ ∉ Metric.closedBall (0 : ℂ) (9 / 4) :=
          fun hm => hz4 (closedBall_subset_ball (by norm_num) hm)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnb] with z hz
        simp [ψ_g, hcut_zero hz]
    have hψg_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (9 / 4) → ψ_g w = 0 :=
      fun w hw => by simp [ψ_g, hcut_zero hw]
    have hrep := hint_rep q ψ_g hψg_cont hψg_supp
    have hcm_eq : mkTestCM B q ψ_g hψg_cont hψg_supp = g := by
      ext x
      simp only [mkTestCM, ContinuousMap.coe_mk]
      by_cases hxK : x ∈ (B.chart q).symm '' Metric.closedBall 0 2
      · rcases (mem_chart_symm_closedBall_iff B q (by norm_num) x).mp hxK with ⟨hxs, hw_cb⟩
        rw [pushChart_eq_of_mem_source B q _ hxs]
        have hw_b4 : B.chart q x ∈ Metric.ball 0 4 := closedBall_subset_ball (by norm_num) hw_cb
        dsimp only [ψ_g]
        rw [hcut_one hw_cb, one_mul, (B.chart q).left_inv hxs,
          mul_div_cancel_right₀ _ (B.φ_lap_pos q _ hw_b4).ne']
      · rw [hg_supp x hxK]
        unfold pushChart
        split_ifs with hxs
        · have hleft : (B.chart q).symm (B.chart q x) = x := (B.chart q).left_inv hxs
          dsimp only [ψ_g]
          rw [hleft, hg_supp x hxK, zero_mul, mul_zero, zero_div]
        · rfl
    rw [hcm_eq] at hrep
    rw [hrep]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    by_cases hz2 : z ∈ Metric.closedBall (0 : ℂ) 2
    · dsimp only [ψ_g]; rw [hcut_one hz2]; ring
    · have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) hz
      have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
      have hx_not : (B.chart q).symm z ∉ (B.chart q).symm '' Metric.closedBall 0 2 := by
        intro ⟨w, hw, heq⟩
        have hwt : w ∈ (B.chart q).target := by
          rw [B.target_eq q]; exact closedBall_subset_ball (by norm_num) hw
        exact hz2 (((B.chart q).symm.injOn hwt hzt heq) ▸ hw)
      dsimp only [ψ_g]
      rw [hg_supp _ hx_not]
      ring
  have hh_overlap (q : X) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 2) :
      h_chart q z₀ = h_chart ((B.chart q).symm z₀) 0 := by
    set x₀ := (B.chart q).symm z₀
    by_contra hne_ov
    have hz₀_b4 : z₀ ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) hz₀
    have hz₀_t : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
    set w := B.chart x₀ ∘ (B.chart q).symm
    have hw_z₀ : w z₀ = 0 := B.center_eq x₀
    have hw_ana : AnalyticAt ℂ w z₀ := B.coord_holo x₀ q z₀ ⟨hz₀_t, B.mem_source x₀⟩
    let diff_h (z : ℂ) : ℝ := h_chart q z - h_chart x₀ (w z)
    have hdiff_at : ContinuousAt diff_h z₀ := by
      have h1 : ContinuousAt (h_chart q) z₀ :=
        (hh_contOn q).continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz₀))
      have h2 : ContinuousAt (h_chart x₀) (w z₀) := by
        rw [hw_z₀]
        exact (hh_contOn x₀).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
      exact h1.sub (h2.comp hw_ana.continuousAt)
    have hdiff_ne : diff_h z₀ ≠ 0 := by
      dsimp only [diff_h]; rw [hw_z₀]; exact sub_ne_zero.mpr hne_ov
    let sgn : ℝ := if 0 < diff_h z₀ then 1 else -1
    have hsgn_pos : 0 < sgn * diff_h z₀ := by
      dsimp only [sgn]
      split_ifs with hp
      · linarith
      · have hn : diff_h z₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) hdiff_ne
        linarith
    have hev_pos : ∀ᶠ z in 𝓝 z₀, 0 < sgn * diff_h z₀ ∧ 0 < sgn * diff_h z := by
      filter_upwards [(continuousAt_const.mul hdiff_at).eventually (lt_mem_nhds hsgn_pos)] with z hz
      exact ⟨hsgn_pos, hz⟩
    have hev_in_q : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball (0 : ℂ) 2 := isOpen_ball.mem_nhds hz₀
    have hev_in_x0 : ∀ᶠ z in 𝓝 z₀, (B.chart q).symm z ∈ (B.chart x₀).source ∧
        w z ∈ Metric.ball (0 : ℂ) 1 := by
      have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ (B.chart q).target ∩ (B.chart q).symm ⁻¹' (B.chart x₀).source :=
        (B.isOpen_overlap x₀ q).mem_nhds ⟨hz₀_t, B.mem_source x₀⟩
      have h2 : ∀ᶠ z in 𝓝 z₀, w z ∈ Metric.ball (0 : ℂ) 1 :=
        hw_ana.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hw_z₀]; exact mem_ball_self zero_lt_one))
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨hz1.2, hz2⟩
    obtain ⟨r_ov, hrov_pos, hrov_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hev_pos.and (hev_in_q.and hev_in_x0))
    let r := min (r_ov / 3) (1 / 8)
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    let bump_z0 (z : ℂ) : ℝ := etaEps r (z - z₀)
    have hbump_supp2 : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 2 → bump_z0 z = 0 := by
      intro z hnb
      by_cases hlt : ‖z - z₀‖ < 2 * r
      · exfalso
        have hdist : dist z z₀ < r_ov := by rw [dist_eq_norm]; linarith [min_le_left (r_ov / 3) (1 / 8)]
        exact hnb (ball_subset_closedBall (hrov_ball hdist).2.1)
      · exact etaEps_eq_zero hr_pos (by linarith [not_lt.mp hlt])
    let g_ov : C(X, ℝ) := ⟨pushChart B q bump_z0,
      pushChart_continuous B q (by norm_num : (2 : ℝ) < 4)
        (((etaEps_contDiff r).continuous.comp (continuous_id.sub continuous_const)).continuousOn)
        fun z _ hnb => hbump_supp2 z hnb⟩
    have hg_supp_q : ∀ x, x ∉ (B.chart q).symm '' Metric.closedBall 0 2 → g_ov x = 0 :=
      fun x hx => pushChart_eq_zero_of_notMem B q (by norm_num : (2 : ℝ) < 4)
        (fun z _ hnb => hbump_supp2 z hnb) hx
    have hg_supp_x0 : ∀ x, x ∉ (B.chart x₀).symm '' Metric.closedBall 0 2 → g_ov x = 0 := by
      intro x hx
      dsimp only [g_ov, ContinuousMap.coe_mk]
      unfold pushChart
      split_ifs with hxs
      · by_cases hlt : ‖B.chart q x - z₀‖ < 2 * r
        · exfalso
          have hdist : dist (B.chart q x) z₀ < r_ov := by
            rw [dist_eq_norm]; linarith [min_le_left (r_ov / 3) (1 / 8)]
          rcases (hrov_ball hdist).2.2 with ⟨hx_x0, hw_b1⟩
          have hleft_q : (B.chart q).symm (B.chart q x) = x := (B.chart q).left_inv hxs
          rw [hleft_q] at hx_x0
          have hw_cb2 : B.chart x₀ x ∈ Metric.closedBall 0 2 := by
            dsimp only [w, Function.comp_apply] at hw_b1
            rw [hleft_q] at hw_b1
            exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw_b1)
          exact hx ((mem_chart_symm_closedBall_iff B x₀ (by norm_num) x).mpr ⟨hx_x0, hw_cb2⟩)
        · exact etaEps_eq_zero hr_pos (by linarith [not_lt.mp hlt])
      · rfl
    have h1 := hℓ_on_supp q g_ov hg_supp_q
    have h2 := hℓ_on_supp x₀ g_ov hg_supp_x0
    set U_ov := Metric.ball z₀ (2 * r)
    have hU_sub52 : U_ov ⊆ Metric.ball (0 : ℂ) (5 / 2) := by
      intro z hz
      have hdist : dist z z₀ < r_ov := by
        rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
      exact ball_subset_ball (by norm_num) (hrov_ball hdist).2.1
    have hq_U : ∫ z in Metric.ball (0 : ℂ) (5 / 2),
        g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z =
        ∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet hU_sub52
        (Filter.Eventually.of_forall fun z ⟨hz52, hz_not⟩ => ?_)
      have hzt : z ∈ (B.chart q).target := by
        rw [B.target_eq q]; exact ball_subset_ball (by norm_num) hz52
      have hb0 : bump_z0 z = 0 := by
        rw [mem_ball, dist_eq_norm, not_lt] at hz_not
        exact etaEps_eq_zero hr_pos (by linarith)
      have hg0 : g_ov ((B.chart q).symm z) = 0 := by
        simp only [g_ov, ContinuousMap.coe_mk,
          pushChart_eq_of_mem_source B q _ ((B.chart q).map_target hzt),
          (B.chart q).right_inv hzt, hb0]
      rw [hg0, zero_mul, zero_mul]
    have hw_sub52 : w '' U_ov ⊆ Metric.ball (0 : ℂ) (5 / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      have hdist : dist z z₀ < r_ov := by
        rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
      exact ball_subset_ball (by norm_num) (hrov_ball hdist).2.2.2
    have hx0_U : ∫ ζ in Metric.ball (0 : ℂ) (5 / 2),
        g_ov ((B.chart x₀).symm ζ) * (Δ (B.φ x₀)) ζ * h_chart x₀ ζ =
        ∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z) := by
      have hsdiff : ∫ ζ in Metric.ball (0 : ℂ) (5 / 2),
          g_ov ((B.chart x₀).symm ζ) * (Δ (B.φ x₀)) ζ * h_chart x₀ ζ =
          ∫ ζ in w '' U_ov,
            g_ov ((B.chart x₀).symm ζ) * (Δ (B.φ x₀)) ζ * h_chart x₀ ζ := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet hw_sub52
          (Filter.Eventually.of_forall fun ζ ⟨hζ52, hζ_not⟩ => ?_)
        have hζt : ζ ∈ (B.chart x₀).target := by
          rw [B.target_eq x₀]; exact ball_subset_ball (by norm_num) hζ52
        have hg0 : g_ov ((B.chart x₀).symm ζ) = 0 := by
          simp only [g_ov, ContinuousMap.coe_mk]
          unfold pushChart
          split_ifs with hxs
          · by_cases hlt : ‖B.chart q ((B.chart x₀).symm ζ) - z₀‖ < 2 * r
            · exfalso
              apply hζ_not
              refine ⟨B.chart q ((B.chart x₀).symm ζ), ?_, ?_⟩
              · rwa [mem_ball, dist_eq_norm]
              · dsimp only [w, Function.comp_apply]
                rw [(B.chart q).left_inv hxs, (B.chart x₀).right_inv hζt]
            · exact etaEps_eq_zero hr_pos (by linarith [not_lt.mp hlt])
          · rfl
        rw [hg0, zero_mul, zero_mul]
      have hw_deriv : ∀ z ∈ U_ov, HasFDerivWithinAt w (fderiv ℝ w z) U_ov z := by
        intro z hz
        have hdist : dist z z₀ < r_ov := by
          rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
        have hzt : z ∈ (B.chart q).target := by
          rw [B.target_eq q]; exact ball_subset_ball (by norm_num) (hrov_ball hdist).2.1
        exact (B.coord_holo x₀ q z ⟨hzt, (hrov_ball hdist).2.2.1⟩).differentiableAt.real_of_complex.hasFDerivAt.hasFDerivWithinAt
      have hw_inj : Set.InjOn w U_ov := by
        intro z₁ hz₁ z₂ hz₂ heq
        have hd₁ : dist z₁ z₀ < r_ov := by rw [mem_ball] at hz₁; linarith [min_le_left (r_ov / 3) (1 / 8)]
        have hd₂ : dist z₂ z₀ < r_ov := by rw [mem_ball] at hz₂; linarith [min_le_left (r_ov / 3) (1 / 8)]
        have ht₁ : z₁ ∈ (B.chart q).target := by
          rw [B.target_eq q]; exact ball_subset_ball (by norm_num) (hrov_ball hd₁).2.1
        have ht₂ : z₂ ∈ (B.chart q).target := by
          rw [B.target_eq q]; exact ball_subset_ball (by norm_num) (hrov_ball hd₂).2.1
        have hinj_x := (B.chart x₀).injOn (hrov_ball hd₁).2.2.1 (hrov_ball hd₂).2.2.1 heq
        exact (B.chart q).symm.injOn ht₁ ht₂ hinj_x
      rw [hsdiff,
        integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_ball.measurableSet hw_deriv hw_inj]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz => ?_
      have hd : dist z z₀ < r_ov := by rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
      have hzt : z ∈ (B.chart q).target := by
        rw [B.target_eq q]; exact ball_subset_ball (by norm_num) (hrov_ball hd).2.1
      have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) (hrov_ball hd).2.1
      have hxs : (B.chart q).symm z ∈ (B.chart x₀).source := (hrov_ball hd).2.2.1
      have hana := B.coord_holo x₀ q z ⟨hzt, hxs⟩
      rw [det_fderiv_real_of_differentiableAt hana.differentiableAt, abs_of_nonneg (sq_nonneg _),
        smul_eq_mul]
      have hleft_x0 : (B.chart x₀).symm (w z) = (B.chart q).symm z := (B.chart x₀).left_inv hxs
      have hlap_tr := B.φ_lap_trans x₀ q z hz4 hxs
      dsimp only [w, Function.comp_apply] at hleft_x0 hlap_tr ⊢
      rw [hleft_x0, hlap_tr]
      ring
    have heq_int : ∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z =
        ∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z) := by
      rw [← hq_U, ← hx0_U, ← h1, ← h2]
    let ig (z : ℂ) : ℝ := sgn * (g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * diff_h z)
    have hig_cont : ContinuousOn ig U_ov := by
      intro z hz
      apply ContinuousAt.continuousWithinAt
      have hd : dist z z₀ < r_ov := by rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
      have hz2 : z ∈ Metric.ball 0 2 := (hrov_ball hd).2.1
      have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) hz2
      have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
      have hxs : (B.chart q).symm z ∈ (B.chart x₀).source := (hrov_ball hd).2.2.1
      have hsymm_at : ContinuousAt (B.chart q).symm z :=
        (B.chart q).continuousOn_symm.continuousAt ((B.chart q).open_target.mem_nhds hzt)
      have hlap_at : ContinuousAt (Δ (B.φ q)) z :=
        (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hz4)
      have hhq_at : ContinuousAt (h_chart q) z :=
        (hh_contOn q).continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz2))
      have hw_at : ContinuousAt w z := (B.coord_holo x₀ q z ⟨hzt, hxs⟩).continuousAt
      have hhx0_at : ContinuousAt (h_chart x₀) (w z) :=
        (hh_contOn x₀).continuousAt (isOpen_ball.mem_nhds
          (ball_subset_ball (by norm_num) (hrov_ball hd).2.2.2))
      exact continuousAt_const.mul
        (((g_ov.continuous.continuousAt.comp hsymm_at).mul hlap_at).mul
          (hhq_at.sub (hhx0_at.comp hw_at)))
    have hig_int : IntegrableOn ig U_ov := by
      let g_ext (z : ℂ) : ℝ := if z ∈ U_ov then ig z else 0
      have hgext_cont : Continuous g_ext := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ U_ov
        · refine (hig_cont.continuousAt (isOpen_ball.mem_nhds hz)).congr ?_
          filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
          dsimp only [g_ext]; exact (if_pos hζ).symm
        · have hz_out : z ∉ Metric.closedBall z₀ ((3 / 2) * r) :=
            fun hm => hz (closedBall_subset_ball (by linarith) hm)
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with ζ hζ
          dsimp only [g_ext]
          split_ifs with hζU
          · have hd : dist ζ z₀ < r_ov := by
              rw [mem_ball] at hζU; linarith [min_le_left (r_ov / 3) (1 / 8)]
            have hzt : ζ ∈ (B.chart q).target := by
              rw [B.target_eq q]; exact ball_subset_ball (by norm_num) (hrov_ball hd).2.1
            rw [Set.mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hζ
            have hb0 : bump_z0 ζ = 0 := etaEps_eq_zero hr_pos hζ.le
            have hg0 : g_ov ((B.chart q).symm ζ) = 0 := by
              simp only [g_ov, ContinuousMap.coe_mk,
                pushChart_eq_of_mem_source B q _ ((B.chart q).map_target hzt),
                (B.chart q).right_inv hzt, hb0]
            simp [ig, hg0]
          · rfl
      have hgext_supp : HasCompactSupport g_ext := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * r)) fun z hz => ?_
        rw [Function.mem_support] at hz
        by_contra hnb
        have hz_not : z ∉ U_ov := fun hm => hnb (ball_subset_closedBall hm)
        exact hz (by simp [g_ext, hz_not])
      exact (hgext_cont.integrable_of_hasCompactSupport hgext_supp).integrableOn.congr_fun
        (fun z hz => by dsimp only [g_ext]; exact if_pos hz) isOpen_ball.measurableSet
    have hig_int_zero : ∫ z in U_ov, ig z = 0 := by
      have hsub_int : IntegrableOn (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z) U_ov ∧
          IntegrableOn (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z)) U_ov := by
        -- Even simpler: compute via hq_U and hx0_U from ball 0 (5/2) where both are bounded continuous on ball 0 (5/2)!
        have hc1 : ContinuousOn (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z)
            (Metric.closedBall 0 2) := by
          intro z hz
          apply ContinuousAt.continuousWithinAt
          have hz4 : z ∈ Metric.ball 0 4 := closedBall_subset_ball (by norm_num) hz
          have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
          exact ((g_ov.continuous.continuousAt.comp
              ((B.chart q).continuousOn_symm.continuousAt ((B.chart q).open_target.mem_nhds hzt))).mul
            ((contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn.continuousAt
              (isOpen_ball.mem_nhds hz4))).mul
            ((hh_contOn q).continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz)))
        have hi1 : IntegrableOn (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z) U_ov :=
          (hc1.integrableOn_compact (isCompact_closedBall 0 2)).mono_set fun z hz => by
            have hd : dist z z₀ < r_ov := by rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
            exact ball_subset_closedBall (hrov_ball hd).2.1
        have hi2 : IntegrableOn (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z)) U_ov := by
          have heq_s : (fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z)) =
              fun z => g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z - sgn⁻¹ * ig z := by
            ext z
            dsimp only [ig, diff_h]
            have hsgn_sq : sgn⁻¹ * sgn = 1 := by
              dsimp only [sgn]; split_ifs <;> norm_num
            linear_combination g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * diff_h z * hsgn_sq
          rw [heq_s]
          exact hi1.sub (hig_int.const_mul _)
        exact ⟨hi1, hi2⟩
      have heq_ig : ∫ z in U_ov, ig z =
          sgn * ((∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart q z) -
            ∫ z in U_ov, g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z * h_chart x₀ (w z)) := by
        rw [← integral_sub hsub_int.1 hsub_int.2, ← integral_const_mul]
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_
        dsimp only [ig, diff_h]; ring
      rw [heq_ig, heq_int, sub_self, mul_zero]
    have hig_nn : 0 ≤ᵐ[volume.restrict U_ov] ig := by
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz => ?_
      have hd : dist z z₀ < r_ov := by rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
      have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) (hrov_ball hd).2.1
      have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
      have hg_nn : 0 ≤ g_ov ((B.chart q).symm z) := by
        simp only [g_ov, ContinuousMap.coe_mk,
          pushChart_eq_of_mem_source B q _ ((B.chart q).map_target hzt),
          (B.chart q).right_inv hzt]
        exact Real.smoothTransition.nonneg _
      have hlap_pos := (B.φ_lap_pos q z hz4).le
      have hsd_pos := ((hrov_ball hd).1.2).le
      change 0 ≤ ig z
      have hig_eq : ig z = (g_ov ((B.chart q).symm z) * (Δ (B.φ q)) z) * (sgn * diff_h z) := by
        dsimp only [ig]; ring
      rw [hig_eq]
      exact mul_nonneg (mul_nonneg hg_nn hlap_pos) hsd_pos
    have hig_pos : 0 < ∫ z in U_ov, ig z := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hig_nn hig_int]
      have hsub_r : Metric.ball z₀ r ⊆ Function.support ig ∩ U_ov := by
        intro z hz
        have hzU : z ∈ U_ov := ball_subset_ball (by linarith) hz
        refine ⟨Function.mem_support.mpr ?_, hzU⟩
        have hd : dist z z₀ < r_ov := by rw [mem_ball] at hz; linarith [min_le_left (r_ov / 3) (1 / 8)]
        have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) (hrov_ball hd).2.1
        have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
        have hb1 : bump_z0 z = 1 := by
          rw [mem_ball, dist_eq_norm] at hz
          exact etaEps_eq_one hr_pos hz.le
        have hg1 : g_ov ((B.chart q).symm z) = 1 := by
          simp only [g_ov, ContinuousMap.coe_mk,
            pushChart_eq_of_mem_source B q _ ((B.chart q).map_target hzt),
            (B.chart q).right_inv hzt, hb1]
        dsimp only [ig]
        rw [hg1, one_mul]
        have hsd := (hrov_ball hd).1.2
        have hlap := B.φ_lap_pos q z hz4
        exact (show 0 < sgn * ((Δ (B.φ q)) z * diff_h z) by
          have : sgn * ((Δ (B.φ q)) z * diff_h z) = (Δ (B.φ q)) z * (sgn * diff_h z) := by ring
          rw [this]; exact mul_pos hlap hsd).ne'
      exact lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self hr_pos⟩)
        (measure_mono hsub_r)
    linarith
  let H_glob (x : X) : ℝ := h_chart x 0
  have hH_eq_chart (q : X) {z : ℂ} (hz : z ∈ Metric.ball 0 2) :
      H_glob ((B.chart q).symm z) = h_chart q z := (hh_overlap q hz).symm
  have hH_cont : Continuous H_glob := by
    rw [continuous_iff_continuousAt]
    intro q
    have heq : H_glob =ᶠ[𝓝 q] (h_chart q ∘ B.chart q) := by
      have hopen : IsOpen ((B.chart q).source ∩ B.chart q ⁻¹' Metric.ball 0 2) :=
        (B.chart q).isOpen_inter_preimage isOpen_ball
      have hmem : q ∈ (B.chart q).source ∩ B.chart q ⁻¹' Metric.ball 0 2 :=
        ⟨B.mem_source q, by rw [mem_preimage, B.center_eq q]; exact mem_ball_self (by norm_num)⟩
      filter_upwards [hopen.mem_nhds hmem] with x ⟨hxs, hxb⟩
      simp only [Function.comp_apply]
      have h := hH_eq_chart q hxb
      rwa [(B.chart q).left_inv hxs] at h
    refine ContinuousAt.congr ?_ heq.symm
    have h1 : ContinuousAt (h_chart q) (B.chart q q) := by
      rw [B.center_eq q]
      exact (hh_contOn q).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    exact h1.comp ((B.chart q).continuousOn.continuousAt
      ((B.chart q).open_source.mem_nhds (B.mem_source q)))
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hH_cont.continuousOn
  set M_max := H_glob x_max
  have hH_le (x : X) : H_glob x ≤ M_max := hx_max (Set.mem_univ x)
  set S_max : Set X := {x : X | H_glob x = M_max}
  have hS_closed : IsClosed S_max := isClosed_eq hH_cont continuous_const
  have hS_open : IsOpen S_max := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hq_eq : h_chart q 0 = M_max := hq
    have hmvp : h_chart q 0 =
        ∫ w in Metric.ball (0 : ℂ) (5 / 2), rhoEps (1 / 8) (-w) * h_chart q w := by
      have hrho_neg_cont : Continuous (fun w : ℂ => rhoEps (1 / 8) (-w)) :=
        (rhoEps_contDiff (1 / 8)).continuous.comp (continuous_neg (G := ℂ))
      have hrho_neg_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (9 / 4) → rhoEps (1 / 8) (-w) = 0 := by
        intro w hw
        rw [mem_closedBall_zero_iff, not_le] at hw
        rw [rhoEps_neg]
        exact rhoEps_eq_zero (by norm_num) (by linarith)
      have hrep := hint_rep q (fun w => rhoEps (1 / 8) (-w)) hrho_neg_cont hrho_neg_supp
      have hm_eq : mollCM q (1 / 8) 0 =
          mkTestCM B q (fun w => rhoEps (1 / 8) (-w)) hrho_neg_cont hrho_neg_supp := by
        have hcond : (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 / 8 ∧ (0 : ℂ) ∈ Metric.ball 0 (5 / 2) :=
          ⟨by norm_num, le_rfl, mem_ball_self (by norm_num)⟩
        ext x
        dsimp only [mollCM, mkTestCM]
        split_ifs
        simp only [ContinuousMap.coe_mk, zero_sub]
      dsimp only [h_chart]
      rw [hm_eq, hrep]
    have hrho_ball : ∫ w in Metric.ball (0 : ℂ) (5 / 2), rhoEps (1 / 8) (-w) = 1 := by
      have hsdiff : ∫ w : ℂ, rhoEps (1 / 8) (-w) =
          ∫ w in Metric.ball (0 : ℂ) (5 / 2), rhoEps (1 / 8) (-w) := by
        rw [← setIntegral_univ]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
          (subset_univ _) (Filter.Eventually.of_forall fun w ⟨_, hw⟩ => ?_)
        rw [mem_ball_zero_iff, not_lt] at hw
        rw [rhoEps_neg]
        exact rhoEps_eq_zero (by norm_num) (by linarith)
      rw [← hsdiff]
      simp_rw [rhoEps_neg]
      exact integral_rhoEps (by norm_num)
    let gap_fn (w : ℂ) : ℝ := rhoEps (1 / 8) (-w) * (M_max - h_chart q w)
    have hgap_supp (w : ℂ) (hw : w ∉ Metric.closedBall 0 1) : gap_fn w = 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hw
      dsimp only [gap_fn]
      rw [rhoEps_neg, rhoEps_eq_zero (by norm_num) (by linarith), zero_mul]
    have hgap_cont : ContinuousOn gap_fn (Metric.ball 0 (5 / 2)) :=
      (((rhoEps_contDiff (1 / 8)).continuous.comp continuous_neg).continuousOn).mul
        (continuousOn_const.sub (hh_contOn q))
    have hrho_intOn : IntegrableOn (fun w : ℂ => rhoEps (1 / 8) (-w)) (Metric.ball 0 (5 / 2)) := by
      refine (Continuous.integrable_of_hasCompactSupport
        (((rhoEps_contDiff (1 / 8)).continuous.comp continuous_neg)) ?_).integrableOn
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw => ?_
      rw [Function.mem_support] at hw
      by_contra hnb
      rw [mem_closedBall_zero_iff, not_le] at hnb
      exact hw (by dsimp only [Function.comp_apply]; rw [rhoEps_neg]; exact rhoEps_eq_zero (by norm_num) (by linarith))
    have hprod_intOn : IntegrableOn (fun w : ℂ => rhoEps (1 / 8) (-w) * h_chart q w)
        (Metric.ball 0 (5 / 2)) := by
      let g_ext (w : ℂ) : ℝ := if w ∈ Metric.ball 0 (5 / 2) then rhoEps (1 / 8) (-w) * h_chart q w else 0
      have hg_c : Continuous g_ext := by
        rw [continuous_iff_continuousAt]
        intro w
        by_cases hw52 : w ∈ Metric.ball 0 (5 / 2)
        · refine ((((rhoEps_contDiff (1 / 8)).continuous.comp continuous_neg).continuousAt.mul
            ((hh_contOn q).continuousAt (isOpen_ball.mem_nhds hw52)))).congr ?_
          filter_upwards [isOpen_ball.mem_nhds hw52] with ζ hζ
          dsimp only [g_ext]; exact (if_pos hζ).symm
        · have hnb : w ∉ Metric.closedBall 0 1 :=
            fun hm => hw52 (closedBall_subset_ball (by norm_num) hm)
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnb] with ζ hζ
          rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hζ
          dsimp only [g_ext]
          split_ifs
          · rw [rhoEps_neg, rhoEps_eq_zero (by norm_num) (by linarith), zero_mul]
          · rfl
      have hg_s : HasCompactSupport g_ext := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw => ?_
        rw [Function.mem_support] at hw
        by_contra hnb
        rw [mem_closedBall_zero_iff, not_le] at hnb
        dsimp only [g_ext] at hw
        split_ifs at hw with hw52
        · exact hw (by rw [rhoEps_neg, rhoEps_eq_zero (by norm_num) (by linarith), zero_mul])
        · exact hw rfl
      exact (hg_c.integrable_of_hasCompactSupport hg_s).integrableOn.congr_fun
        (fun w hw => by dsimp only [g_ext]; exact if_pos hw) isOpen_ball.measurableSet
    have hgap_intOn : IntegrableOn gap_fn (Metric.ball 0 (5 / 2)) := by
      have heq : gap_fn = fun w => M_max * rhoEps (1 / 8) (-w) - rhoEps (1 / 8) (-w) * h_chart q w := by
        ext w; dsimp only [gap_fn]; ring
      rw [heq]
      exact (hrho_intOn.const_mul M_max).sub hprod_intOn
    have hgap_int_zero : ∫ w in Metric.ball (0 : ℂ) (5 / 2), gap_fn w = 0 := by
      have heq : gap_fn = fun w => M_max * rhoEps (1 / 8) (-w) - rhoEps (1 / 8) (-w) * h_chart q w := by
        ext w; dsimp only [gap_fn]; ring
      rw [heq, integral_sub (hrho_intOn.const_mul M_max) hprod_intOn,
        integral_const_mul, hrho_ball, mul_one, ← hmvp, hq_eq, sub_self]
    have hgap_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : ℂ) (5 / 2))] gap_fn := by
      refine ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w _ => ?_
      by_cases hw2 : w ∈ Metric.ball 0 2
      · dsimp only [gap_fn]
        rw [← hH_eq_chart q hw2]
        exact mul_nonneg (rhoEps_nonneg _ _) (sub_nonneg.mpr (hH_le _))
      · rw [mem_ball_zero_iff, not_lt] at hw2
        dsimp only [Pi.zero_apply]
        rw [hgap_supp w (by rw [mem_closedBall_zero_iff]; linarith)]
    set V_q := (B.chart q).source ∩ B.chart q ⁻¹' Metric.ball 0 (1 / 8)
    have hVq_open : IsOpen V_q := (B.chart q).isOpen_inter_preimage isOpen_ball
    have hq_Vq : q ∈ V_q := ⟨B.mem_source q, by rw [mem_preimage, B.center_eq q]; exact mem_ball_self (by norm_num)⟩
    refine Filter.mem_of_superset (hVq_open.mem_nhds hq_Vq) fun x ⟨hxs, hxb⟩ => ?_
    change H_glob x = M_max
    by_contra hx_ne
    have hx_lt : H_glob x < M_max := lt_of_le_of_ne (hH_le x) hx_ne
    set w₀ := B.chart q x
    have hw₀_b8 : w₀ ∈ Metric.ball (0 : ℂ) (1 / 8) := hxb
    have hw₀_b2 : w₀ ∈ Metric.ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hw₀_b8
    have hw₀_b52 : w₀ ∈ Metric.ball (0 : ℂ) (5 / 2) := ball_subset_ball (by norm_num) hw₀_b2
    have hgap_w₀_pos : 0 < gap_fn w₀ := by
      dsimp only [gap_fn]
      have hrh : 0 < rhoEps (1 / 8) (-w₀) := by
        rw [rhoEps_neg]
        exact rhoEps_pos (by norm_num) (mem_ball_zero_iff.mp hw₀_b8).le
      have hhq_w₀ : h_chart q w₀ = H_glob x := by
        rw [← hH_eq_chart q hw₀_b2, (B.chart q).left_inv hxs]
      rw [hhq_w₀]
      exact mul_pos hrh (sub_pos.mpr hx_lt)
    have hgap_at : ContinuousAt gap_fn w₀ := hgap_cont.continuousAt (isOpen_ball.mem_nhds hw₀_b52)
    obtain ⟨δ_g, hδg_pos, hδg_ball⟩ := Metric.eventually_nhds_iff.mp
      (hgap_at.eventually (lt_mem_nhds hgap_w₀_pos))
    set W_g := Metric.ball w₀ δ_g ∩ Metric.ball (0 : ℂ) (5 / 2)
    have hWg_sub : W_g ⊆ Function.support gap_fn ∩ Metric.ball (0 : ℂ) (5 / 2) := by
      intro w ⟨hw1, hw2⟩
      exact ⟨Function.mem_support.mpr (hδg_ball (mem_ball.mp hw1)).ne', hw2⟩
    have hpos_int : 0 < ∫ w in Metric.ball (0 : ℂ) (5 / 2), gap_fn w := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hgap_nn hgap_intOn]
      exact lt_of_lt_of_le ((isOpen_ball.inter isOpen_ball).measure_pos volume
        ⟨w₀, mem_ball_self hδg_pos, hw₀_b52⟩) (measure_mono hWg_sub)
    linarith
  have hS_univ : S_max = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x_max, rfl⟩
  have hH_const (x : X) : H_glob x = M_max := Set.eq_univ_iff_forall.mp hS_univ x
  have hρ_cont (k : Fin C.N) : Continuous (C.ρ k) := by
    have heq : C.ρ k = pushChart B (C.pts k) (C.ρ k ∘ (B.chart (C.pts k)).symm) := by
      ext x
      by_cases hxs : x ∈ (B.chart (C.pts k)).source
      · rw [pushChart_eq_of_mem_source B _ _ hxs, Function.comp_apply,
          (B.chart (C.pts k)).left_inv hxs]
      · have hxK : x ∉ (B.chart (C.pts k)).symm '' Metric.closedBall 0 2 :=
          fun hm => hxs ((mem_chart_symm_closedBall_iff B (C.pts k) (by norm_num) x).mp hm).1
        rw [C.ρ_supp k x hxK]
        unfold pushChart
        exact (if_neg hxs).symm
    rw [heq]
    exact pushChart_continuous B (C.pts k) (by norm_num : (2 : ℝ) < 4)
      (C.ρ_smooth k (C.pts k)).continuousOn
      fun w hw_b4 hnb => by
        apply C.ρ_supp k ((B.chart (C.pts k)).symm w)
        intro ⟨ζ, hζ, heq_ζ⟩
        have hwt : w ∈ (B.chart (C.pts k)).target := by rwa [B.target_eq]
        have hζt : ζ ∈ (B.chart (C.pts k)).target := by
          rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hζ
        exact hnb (((B.chart (C.pts k)).symm.injOn hζt hwt heq_ζ) ▸ hζ)
  have hℓ_formula (g : C(X, ℝ)) :
      ℓ g = M_max * intX C (fun q z => g ((B.chart q).symm z) * (Δ (B.φ q)) z) := by
    let gk (k : Fin C.N) : C(X, ℝ) := ⟨fun x => C.ρ k x * g x, (hρ_cont k).mul g.continuous⟩
    have hg_sum : g = ∑ k : Fin C.N, gk k := by
      ext x
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, gk, ContinuousMap.coe_mk,
        ← Finset.sum_mul, C.ρ_sum x, one_mul]
    conv_lhs => rw [hg_sum]
    rw [map_sum]
    unfold intX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hgk_supp : ∀ x, x ∉ (B.chart (C.pts k)).symm '' Metric.closedBall 0 2 → gk k x = 0 := by
      intro x hx; simp [gk, C.ρ_supp k x hx]
    rw [hℓ_on_supp (C.pts k) (gk k) hgk_supp]
    have h3_eq_52 : ∫ z in Metric.ball (0 : ℂ) 3,
        C.ρ k ((B.chart (C.pts k)).symm z) •
          (g ((B.chart (C.pts k)).symm z) * (Δ (B.φ (C.pts k))) z) =
        ∫ z in Metric.ball (0 : ℂ) (5 / 2),
          C.ρ k ((B.chart (C.pts k)).symm z) *
            g ((B.chart (C.pts k)).symm z) * (Δ (B.φ (C.pts k))) z := by
      have hs1 : ∫ z in Metric.ball (0 : ℂ) 3,
          C.ρ k ((B.chart (C.pts k)).symm z) •
            (g ((B.chart (C.pts k)).symm z) * (Δ (B.φ (C.pts k))) z) =
          ∫ z in Metric.ball (0 : ℂ) (5 / 2),
            C.ρ k ((B.chart (C.pts k)).symm z) •
              (g ((B.chart (C.pts k)).symm z) * (Δ (B.φ (C.pts k))) z) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet
          (ball_subset_ball (by norm_num : (5 / 2 : ℝ) ≤ 3))
          (Filter.Eventually.of_forall fun z ⟨hz3, hz52⟩ => ?_)
        have hzt : z ∈ (B.chart (C.pts k)).target := by
          rw [B.target_eq]; exact ball_subset_ball (by norm_num) hz3
        have hx_not : (B.chart (C.pts k)).symm z ∉
            (B.chart (C.pts k)).symm '' Metric.closedBall 0 2 := by
          intro ⟨w, hw, heq⟩
          have hwt : w ∈ (B.chart (C.pts k)).target := by
            rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hw
          exact hz52 (closedBall_subset_ball (by norm_num)
            (((B.chart (C.pts k)).symm.injOn hwt hzt heq) ▸ hw))
        simp [C.ρ_supp k _ hx_not]
      rw [hs1]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_
      simp only [smul_eq_mul]; ring
    rw [h3_eq_52, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz => ?_
    by_cases hz2 : z ∈ Metric.ball (0 : ℂ) 2
    · rw [← hH_eq_chart (C.pts k) hz2, hH_const]
      simp only [gk, ContinuousMap.coe_mk]
      ring
    · have hz4 : z ∈ Metric.ball 0 4 := ball_subset_ball (by norm_num) hz
      have hzt : z ∈ (B.chart (C.pts k)).target := by rwa [B.target_eq]
      by_cases hz_cb : z ∈ Metric.closedBall (0 : ℂ) 2
      · have hcl : z ∈ closure (Metric.ball (0 : ℂ) 2) := by
          rwa [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
        have : Filter.NeBot (𝓝[Metric.ball 0 2] z) := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hc_lhs : ContinuousWithinAt (h_chart (C.pts k)) (Metric.ball 0 2) z :=
          ((hh_contOn (C.pts k)).continuousAt (isOpen_ball.mem_nhds hz)).continuousWithinAt
        have hc_rhs : ContinuousWithinAt (fun _ : ℂ => M_max) (Metric.ball 0 2) z :=
          continuousWithinAt_const
        have heq_on : Set.EqOn (h_chart (C.pts k)) (fun _ => M_max) (Metric.ball 0 2) :=
          fun ζ hζ => by rw [← hH_eq_chart (C.pts k) hζ, hH_const]
        have h_eq_cb : h_chart (C.pts k) z = M_max :=
          tendsto_nhds_unique_of_eventuallyEq hc_lhs hc_rhs
            (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 2, self_mem_nhdsWithin, heq_on⟩)
        rw [h_eq_cb]
        simp only [gk, ContinuousMap.coe_mk]
        ring
      · have hx_not : (B.chart (C.pts k)).symm z ∉
            (B.chart (C.pts k)).symm '' Metric.closedBall 0 2 := by
          intro ⟨w, hw, heq⟩
          have hwt : w ∈ (B.chart (C.pts k)).target := by
            rw [B.target_eq]; exact closedBall_subset_ball (by norm_num) hw
          exact hz_cb (((B.chart (C.pts k)).symm.injOn hwt hzt heq) ▸ hw)
        simp [gk, C.ρ_supp k _ hx_not]
  have h1_val := hℓ_formula one_CM
  have h1_int : intX C (fun q z => one_CM ((B.chart q).symm z) * (Δ (B.φ q)) z) =
      intX C (fun q => Δ (B.φ q)) := by
    simp [one_CM]
  rw [h1_int] at h1_val
  have hφ_int_pos : 0 < intX C (fun q => Δ (B.φ q)) :=
    intX_pos_of_pos C (fun q => Δ (B.φ q))
      (fun q => (contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q)).continuousOn)
      B.φ_lap_pos
  have hM_pos : 0 < M_max := by
    by_contra hle
    have : M_max * intX C (fun q => Δ (B.φ q)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hφ_int_pos.le
    linarith [hℓ_one_pos]
  have hf_val := hℓ_formula f_CM
  have hf_int : intX C (fun q z => f_CM ((B.chart q).symm z) * (Δ (B.φ q)) z) = intX C F := by
    unfold intX
    refine Finset.sum_congr rfl fun k _ => ?_
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    dsimp only
    rw [densityCM_mul_lap B F hF (C.pts k) (ball_subset_ball (by norm_num) hz)]
  rw [hf_int] at hf_val
  have hpos_prod : 0 < M_max * intX C F := mul_pos hM_pos hF_int_pos
  linarith [hℓ_f_nonpos]

/-! ### Part 2C: Singular Weights via Local Log Poles and Balayage -/

def hPole (s : ℝ) : ℝ := Real.smoothTransition (2 * (1 - s))

lemma hPole_contDiff : ContDiff ℝ ∞ hPole :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

lemma hPole_eq_one {s : ℝ} (hs : s ≤ 1 / 2) : hPole s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma hPole_eq_zero {s : ℝ} (hs : 1 ≤ s) : hPole s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def qRem (s : ℝ) : ℝ := if s ≤ 1 / 4 then 0 else (hPole s - 1) / s

lemma qRem_contDiff : ContDiff ℝ ∞ qRem := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hs₀ : s₀ < 3 / 8
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hs₀] with s hs
    rw [Set.mem_Iio] at hs
    unfold qRem
    split_ifs
    · rfl
    · rw [hPole_eq_one (by linarith), sub_self, zero_div]
  · have hgt : 1 / 4 < s₀ := by linarith
    refine ((hPole_contDiff.contDiffAt.sub (contDiffAt_const (c := (1 : ℝ)))).div
      contDiffAt_id (by simp; linarith)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
    rw [Set.mem_Ioi] at hs
    unfold qRem
    exact if_neg (not_le.mpr hs)

lemma mul_qRem (s : ℝ) : s * qRem s = hPole s - 1 := by
  unfold qRem
  split_ifs with hs
  · rw [mul_zero, hPole_eq_one (by linarith), sub_self]
  · exact mul_div_cancel₀ _ (by linarith)

lemma qRem_of_one_le {s : ℝ} (hs : 1 ≤ s) : qRem s = -s⁻¹ := by
  unfold qRem
  rw [if_neg (by linarith), hPole_eq_zero hs]
  ring

def rReg (s : ℝ) : ℝ := ∫ t in (1 : ℝ)..s, qRem t

lemma rReg_contDiff : ContDiff ℝ ∞ rReg := contDiff_antideriv qRem_contDiff 1

lemma rReg_of_one_le {s : ℝ} (hs : 1 ≤ s) : rReg s = -Real.log s := by
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) s, HasDerivAt (fun u => -Real.log u) (qRem t) t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    rw [qRem_of_one_le ht.1]
    exact (Real.hasDerivAt_log (by linarith [ht.1])).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (qRem_contDiff.continuous.intervalIntegrable 1 s)
  unfold rReg
  rw [hftc, Real.log_one, neg_zero, sub_zero]

def poleScaled (r : ℝ) (w : ℂ) : ℝ :=
  if w = 0 then 0 else 2 * Real.log ‖w‖ - 2 * Real.log r + rReg (r⁻¹ ^ 2 * ‖w‖ ^ 2)

def dScaled (r : ℝ) (w : ℂ) : ℝ :=
  4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * ‖w‖ ^ 2)

lemma dScaled_contDiff (r : ℝ) : ContDiff ℝ ∞ (dScaled r) := by
  have hd : ContDiff ℝ ∞ (deriv hPole) := (contDiff_infty_iff_deriv.mp hPole_contDiff).2
  have hnsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
  exact contDiff_const.mul (hd.comp (contDiff_const.mul hnsq))

lemma deriv_hPole_eq_zero {s : ℝ} (hs : 1 < s) : deriv hPole s = 0 := by
  have heq : hPole =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact hPole_eq_zero (le_of_lt ht)
  rw [heq.deriv_eq, deriv_const]

lemma dScaled_eq_zero {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : (5 / 4) * r ≤ ‖w‖) :
    dScaled r w = 0 := by
  have hgt : 1 < r⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    have h1 : 5 / 4 ≤ r⁻¹ * ‖w‖ := (le_inv_mul_iff₀ hr).mpr (by linarith)
    nlinarith
  unfold dScaled
  rw [deriv_hPole_eq_zero hgt, mul_zero]

lemma poleScaled_eq_zero {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : r ≤ ‖w‖) :
    poleScaled r w = 0 := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr hw
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hge1 : 1 ≤ r⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    have h1 : 1 ≤ r⁻¹ * ‖w‖ := (le_inv_mul_iff₀ hr).mpr (by linarith)
    nlinarith
  unfold poleScaled
  rw [if_neg hw_ne, rReg_of_one_le hge1,
    show r⁻¹ ^ 2 * ‖w‖ ^ 2 = (r⁻¹ * ‖w‖) ^ 2 by ring,
    Real.log_pow, Nat.cast_ofNat, Real.log_mul (inv_ne_zero hr.ne') hw_pos.ne', Real.log_inv]
  ring

lemma poleScaled_contDiffAt (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (poleScaled r) w := by
  have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
  have heq : poleScaled r =ᶠ[𝓝 w]
      (fun z : ℂ => Real.log (‖z‖ ^ 2) - 2 * Real.log r + rReg (r⁻¹ ^ 2 * ‖z‖ ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    unfold poleScaled
    rw [if_neg hz, Real.log_pow, Nat.cast_ofNat]
  refine (((Real.contDiffAt_log.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))).comp w
      hnsq.contDiffAt).sub contDiffAt_const |>.add
    ((rReg_contDiff.comp (contDiff_const.mul hnsq)).contDiffAt)).congr_of_eventuallyEq heq

lemma laplacian_poleScaled {r : ℝ} {w : ℂ} (hw : w ≠ 0) :
    (Δ (poleScaled r)) w = dScaled r w := by
  let G_r : ℝ → ℝ := fun s => -2 * Real.log r + rReg (r⁻¹ ^ 2 * s)
  have hGr_cd : ContDiff ℝ ∞ G_r :=
    contDiff_const.add (rReg_contDiff.comp (contDiff_const.mul contDiff_id))
  have heq : poleScaled r =ᶠ[𝓝 w]
      (fun z : ℂ => (2 : ℝ) • Real.log ‖z‖ + G_r (‖z - 0‖ ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    unfold poleScaled
    rw [if_neg hz, sub_zero, smul_eq_mul]
    ring
  have hlog_harm := analyticAt_id.harmonicAt_log_norm hw
  have hlog1 : ContDiffAt ℝ 2 (fun z : ℂ => Real.log ‖z‖) w := hlog_harm.1
  have hlog2 : (Δ (fun z : ℂ => Real.log ‖z‖)) w = 0 := hlog_harm.2.self_of_nhds
  have hG2 : ContDiffAt ℝ 2 (fun z : ℂ => G_r (‖z - 0‖ ^ 2)) w :=
    ((hGr_cd.comp (contDiff_norm_sub_sq 0)).contDiffAt).of_le (by decide)
  rw [laplacian_congr_nhds heq, laplacian_add_at (hlog1.const_smul 2) hG2,
    laplacian_smul_at 2 hlog1, hlog2,
    mul_zero, zero_add, laplacian_radial_sq hGr_cd 0 w]
  have hs_eq : (fun s : ℝ => s * deriv G_r s) = (fun s : ℝ => hPole (r⁻¹ ^ 2 * s) - 1) := by
    ext s
    have hd_G : HasDerivAt G_r (r⁻¹ ^ 2 * qRem (r⁻¹ ^ 2 * s)) s := by
      have hd1 : HasDerivAt (fun t : ℝ => r⁻¹ ^ 2 * t) (r⁻¹ ^ 2) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (r⁻¹ ^ 2)
      have hd2 := (hasDerivAt_antideriv qRem_contDiff.continuous 1 (r⁻¹ ^ 2 * s)).comp s hd1
      exact ((hasDerivAt_const s (-2 * Real.log r)).add hd2).congr_deriv (by ring)
    rw [hd_G.deriv, show s * (r⁻¹ ^ 2 * qRem (r⁻¹ ^ 2 * s)) =
      (r⁻¹ ^ 2 * s) * qRem (r⁻¹ ^ 2 * s) by ring, mul_qRem]
  have hd_hp (s : ℝ) : deriv (fun t : ℝ => hPole (r⁻¹ ^ 2 * t) - 1) s =
      r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * s) := by
    have hd1 : HasDerivAt (fun t : ℝ => r⁻¹ ^ 2 * t) (r⁻¹ ^ 2) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (r⁻¹ ^ 2)
    have hd2 := ((hPole_contDiff.differentiable (by simp) _).hasDerivAt.comp s hd1).sub_const 1
    exact (hd2.congr_deriv (mul_comm _ _)).deriv
  rw [hs_eq, hd_hp, sub_zero]
  unfold dScaled
  ring

lemma integral_dScaled {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫ w in Metric.ball (0 : ℂ) 3, dScaled r w = -4 * Real.pi := by
  have huniv : ∫ w in Metric.ball (0 : ℂ) 3, dScaled r w = ∫ w : ℂ, dScaled r w := by
    conv_rhs => rw [← setIntegral_univ]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Filter.Eventually.of_forall fun w ⟨_, hw⟩ => ?_)
    rw [mem_ball_zero_iff, not_lt] at hw
    exact dScaled_eq_zero hr (by linarith)
  rw [huniv, ← Complex.integral_comp_polarCoord_symm (dScaled r)]
  have hpolar (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • dScaled r (Complex.polarCoord.symm p) =
        (p.1 * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * p.1 ^ 2)) * (1 : ℝ) := by
    have hrp : 0 < p.1 := hp.1
    dsimp only [dScaled]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hrp, smul_eq_mul]
    ring
  change ∫ p in polarCoord.target, p.1 • dScaled r (Complex.polarCoord.symm p) = -4 * Real.pi
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (f := fun t : ℝ => t * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * t ^ 2))
      (g := fun _ : ℝ => (1 : ℝ))]
  have hθ : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    simp; ring
  have hr_ioc : (∫ t in Set.Ioi (0 : ℝ), t * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * t ^ 2)) =
      ∫ t in Set.Ioc (0 : ℝ) (2 * r), t * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * t ^ 2) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun t ⟨ht0, ht2⟩ => ?_)
    have hgt : 2 * r < t := lt_of_not_ge fun hle => ht2 ⟨ht0, hle⟩
    have h1 : 1 < r⁻¹ ^ 2 * t ^ 2 := by
      have h2 : 2 < r⁻¹ * t := (lt_inv_mul_iff₀ hr).mpr (by linarith)
      nlinarith
    rw [deriv_hPole_eq_zero h1, mul_zero]
  rw [hr_ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * r)]
  let G_p : ℝ → ℝ := fun t => 2 * hPole (r⁻¹ ^ 2 * t ^ 2)
  have hGp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * r),
      HasDerivAt G_p (t * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * t ^ 2)) t := by
    intro t _
    have hd_sq : HasDerivAt (fun u : ℝ => r⁻¹ ^ 2 * u ^ 2) (r⁻¹ ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (r⁻¹ ^ 2)
    have hd := ((hPole_contDiff.differentiable (by simp) _).hasDerivAt.comp t hd_sq).const_mul 2
    refine hd.congr_deriv ?_
    simp; ring
  have hcont_t : Continuous (fun t : ℝ => t * 4 * r⁻¹ ^ 2 * deriv hPole (r⁻¹ ^ 2 * t ^ 2)) := by
    have hd : ContDiff ℝ ∞ (deriv hPole) := (contDiff_infty_iff_deriv.mp hPole_contDiff).2
    exact ((continuous_id.mul continuous_const).mul continuous_const).mul
      (hd.continuous.comp (continuous_const.mul (continuous_id.pow 2)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGp_deriv (hcont_t.intervalIntegrable 0 (2 * r))]
  have hGp0 : G_p 0 = 2 := by
    dsimp only [G_p]; rw [ zero_pow two_ne_zero, mul_zero, hPole_eq_one (by norm_num), mul_one]
  have hGp2 : G_p (2 * r) = 0 := by
    dsimp only [G_p]
    have h4 : r⁻¹ ^ 2 * (2 * r) ^ 2 = 4 := by field_simp [hr.ne']; ring
    rw [h4, hPole_eq_zero (by norm_num), mul_zero]
  rw [hGp2, hGp0, hθ]
  ring

def pushDensity {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p₀ : X) (D : ℂ → ℝ) (q : X) (z : ℂ) : ℝ := by
  classical
  exact if (B.chart q).symm z ∈ (B.chart p₀).source then
    ‖deriv (B.chart p₀ ∘ (B.chart q).symm) z‖ ^ 2 * D (B.chart p₀ ((B.chart q).symm z))
  else 0

lemma pushDensity_self {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (p₀ : X) (D : ℂ → ℝ) {z : ℂ} (hz : z ∈ Metric.ball 0 4) :
    pushDensity B p₀ D p₀ z = D z := by
  have hzt : z ∈ (B.chart p₀).target := by rwa [B.target_eq p₀]
  have hxs : (B.chart p₀).symm z ∈ (B.chart p₀).source := (B.chart p₀).map_target hzt
  unfold pushDensity
  rw [if_pos hxs, (B.chart p₀).right_inv hzt]
  have h1 := B.deriv_coord_self p₀ ((B.chart p₀).symm z) hxs
  rw [(B.chart p₀).right_inv hzt] at h1
  rw [h1, norm_one, one_pow, one_mul]

lemma isSmoothDensity_pushDensity {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p₀ : X) {D : ℂ → ℝ} (hD : ContDiff ℝ ∞ D)
    (hsupp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) 2 → D w = 0) :
    IsSmoothDensity B (pushDensity B p₀ D) := by
  refine ⟨fun q z₀ hz₀ => ?_, fun p q z hz hxp => ?_⟩
  · apply ContDiffAt.contDiffWithinAt
    have hzt : z₀ ∈ (B.chart q).target := by rwa [B.target_eq q]
    by_cases hxs : (B.chart q).symm z₀ ∈ (B.chart p₀).source
    · set w := B.chart p₀ ∘ (B.chart q).symm
      have hw : AnalyticAt ℂ w z₀ := B.coord_holo p₀ q z₀ ⟨hzt, hxs⟩
      have hnsq : ContDiff ℝ ∞ (fun ζ : ℂ => ‖ζ‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
      have heq : pushDensity B p₀ D q =ᶠ[𝓝 z₀] (fun ζ => ‖deriv w ζ‖ ^ 2 * D (w ζ)) := by
        filter_upwards [(B.isOpen_overlap p₀ q).mem_nhds ⟨hzt, hxs⟩] with ζ hζ
        unfold pushDensity
        exact if_pos hζ.2
      exact ((hnsq.contDiffAt.comp z₀ (hw.deriv.contDiffAt.restrict_scalars ℝ)).mul
        (hD.contDiffAt.comp z₀ (hw.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq heq
    · set K := (B.chart p₀).symm '' Metric.closedBall 0 2
      have hK : IsClosed K := (chart_symm_closedBall_isCompact B p₀ (by norm_num)).isClosed
      have hxK : (B.chart q).symm z₀ ∉ K :=
        fun hm => hxs ((mem_chart_symm_closedBall_iff B p₀ (by norm_num) _).mp hm).1
      have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
        (B.chart q).isOpen_inter_preimage_symm hK.isOpen_compl
      have heq : pushDensity B p₀ D q =ᶠ[𝓝 z₀] (fun _ => 0) := by
        filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with ζ hζ
        unfold pushDensity
        split_ifs with hζs
        · have hnot_cb : B.chart p₀ ((B.chart q).symm ζ) ∉ Metric.closedBall (0 : ℂ) 2 :=
            fun hcb => hζ.2 ((mem_chart_symm_closedBall_iff B p₀ (by norm_num) _).mpr ⟨hζs, hcb⟩)
          rw [hsupp _ hnot_cb, mul_zero]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · classical
    set x := (B.chart q).symm z
    have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
    have hxq : x ∈ (B.chart q).source := (B.chart q).map_target hzt
    have hleft_p : (B.chart p).symm (B.chart p x) = x := (B.chart p).left_inv hxp
    unfold pushDensity
    change (if x ∈ (B.chart p₀).source then _ else 0) =
      ‖deriv (B.chart p ∘ (B.chart q).symm) z‖ ^ 2 *
        (if (B.chart p).symm (B.chart p x) ∈ (B.chart p₀).source then _ else 0)
    rw [hleft_p]
    split_ifs with hxp0
    · have hcomp := B.deriv_coord_comp p₀ p q x hxp0 hxp hxq
      rw [(B.chart q).right_inv hzt] at hcomp
      rw [hcomp, norm_mul, mul_pow]
      ring
    · ring

lemma intX_pushDensity {X : Type*} [TopologicalSpace X] [T2Space X]
    {B : RiemannBundle X} (C : AtlasCover B) (p₀ : X) {D : ℂ → ℝ}
    (hD : ContDiff ℝ ∞ D) (hsupp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) 2 → D w = 0) :
    intX C (pushDensity B p₀ D) = ∫ w in Metric.ball (0 : ℂ) 3, D w := by
  have hd := isSmoothDensity_pushDensity B p₀ hD hsupp
  rw [intX_eq_chart_integral C p₀ (pushDensity B p₀ D)
    (fun q => (hd.1 q).continuousOn)
    (fun q z hz hxp => hd.2 p₀ q z hz hxp)
    (fun q z _ hnot => by
      unfold pushDensity
      split_ifs with hxs
      · have hnot_cb : B.chart p₀ ((B.chart q).symm z) ∉ Metric.closedBall (0 : ℂ) 2 := by
          intro hcb
          exact hnot ((mem_chart_symm_closedBall_iff B p₀ (by norm_num) _).mpr
            ⟨hxs, closedBall_subset_closedBall (by norm_num) hcb⟩)
        rw [hsupp _ hnot_cb, mul_zero]
      · rfl)]
  refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
  exact pushDensity_self B p₀ D (ball_subset_ball (by norm_num) hw)

lemma contDiffAt_pushChart_poleScaled {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p₀ : X) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (q : X) {z : ℂ} (hz : z ∈ Metric.ball 0 4) (hne : (B.chart q).symm z ≠ p₀) :
    ContDiffAt ℝ ∞ (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm) z := by
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  by_cases hxs : (B.chart q).symm z ∈ (B.chart p₀).source
  · set w := B.chart p₀ ∘ (B.chart q).symm
    have hw : AnalyticAt ℂ w z := B.coord_holo p₀ q z ⟨hzt, hxs⟩
    have hw_ne : w z ≠ 0 := by
      intro hw0
      apply hne
      have h0 : B.chart p₀ p₀ = 0 := B.center_eq p₀
      exact (B.chart p₀).injOn hxs (B.mem_source p₀) (hw0.trans h0.symm)
    have heq : (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm) =ᶠ[𝓝 z]
        (poleScaled r ∘ w) := by
      filter_upwards [(B.isOpen_overlap p₀ q).mem_nhds ⟨hzt, hxs⟩] with ζ hζ
      exact pushChart_eq_of_mem_source B p₀ _ hζ.2
    exact ((poleScaled_contDiffAt r hw_ne).comp z
      (hw.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq heq
  · set K := (B.chart p₀).symm '' Metric.closedBall 0 r
    have hK : IsClosed K := (chart_symm_closedBall_isCompact B p₀ (by linarith)).isClosed
    have hxK : (B.chart q).symm z ∉ K :=
      fun hm => hxs ((mem_chart_symm_closedBall_iff B p₀ (by linarith) _).mp hm).1
    have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
      (B.chart q).isOpen_inter_preimage_symm hK.isOpen_compl
    have heq : (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with ζ hζ
      apply pushChart_eq_zero_of_notMem B p₀ (by linarith : r < 4) _ hζ.2
      intro u _ hnb
      rw [mem_closedBall_zero_iff, not_le] at hnb
      exact poleScaled_eq_zero hr hnb.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

lemma laplacian_pushChart_poleScaled {X : Type*} [TopologicalSpace X] [T2Space X]
    (B : RiemannBundle X) (p₀ : X) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (q : X) {z : ℂ} (hz : z ∈ Metric.ball 0 4) (hne : (B.chart q).symm z ≠ p₀) :
    (Δ (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm)) z =
      pushDensity B p₀ (dScaled r) q z := by
  have hzt : z ∈ (B.chart q).target := by rwa [B.target_eq q]
  by_cases hxs : (B.chart q).symm z ∈ (B.chart p₀).source
  · set w := B.chart p₀ ∘ (B.chart q).symm
    have hw : AnalyticAt ℂ w z := B.coord_holo p₀ q z ⟨hzt, hxs⟩
    have hw_ne : w z ≠ 0 := by
      intro hw0
      apply hne
      exact (B.chart p₀).injOn hxs (B.mem_source p₀) (hw0.trans (B.center_eq p₀).symm)
    have heq : (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm) =ᶠ[𝓝 z]
        (poleScaled r ∘ w) := by
      filter_upwards [(B.isOpen_overlap p₀ q).mem_nhds ⟨hzt, hxs⟩] with ζ hζ
      exact pushChart_eq_of_mem_source B p₀ _ hζ.2
    rw [laplacian_congr_nhds heq,
      laplacian_comp_holomorphic ((poleScaled_contDiffAt r hw_ne).of_le (by decide)) hw,
      laplacian_poleScaled hw_ne]
    unfold pushDensity
    exact (if_pos hxs).symm
  · set K := (B.chart p₀).symm '' Metric.closedBall 0 (3 / 2 * r)
    have hK : IsClosed K := (chart_symm_closedBall_isCompact B p₀ (by linarith)).isClosed
    have hxK : (B.chart q).symm z ∉ K :=
      fun hm => hxs ((mem_chart_symm_closedBall_iff B p₀ (by linarith) _).mp hm).1
    have hU : IsOpen ((B.chart q).target ∩ (B.chart q).symm ⁻¹' Kᶜ) :=
      (B.chart q).isOpen_inter_preimage_symm hK.isOpen_compl
    have heq : (pushChart B p₀ (poleScaled r) ∘ (B.chart q).symm) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [hU.mem_nhds ⟨hzt, hxK⟩] with ζ hζ
      apply pushChart_eq_zero_of_notMem B p₀ (by linarith : 3 / 2 * r < 4) _ hζ.2
      intro u _ hnb
      rw [mem_closedBall_zero_iff, not_le] at hnb
      exact poleScaled_eq_zero hr (by linarith)
    rw [laplacian_congr_nhds heq]
    unfold pushDensity
    rw [if_neg hxs]
    simp

structure SingularWeight {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (m : ℕ) (S : Set X) where
  hS_closed : IsClosed S
  poleOrd : X → ℕ
  ψ : X → ℝ
  Θ : X → ℂ → ℝ
  hΘ : IsSmoothDensity B Θ
  hΘ_pos : ∀ q z, z ∈ Metric.ball 0 4 → 0 < Θ q z
  ψ_smooth_away : ∀ q z, z ∈ Metric.ball 0 4 → (B.chart q).symm z ∉ S →
    ContDiffAt ℝ ∞ (ψ ∘ (B.chart q).symm) z
  curv_eq_away : ∀ q z, z ∈ Metric.ball 0 4 → (B.chart q).symm z ∉ S →
    (Δ (fun w => (m : ℝ) * B.φ q w + ψ ((B.chart q).symm w))) z = Θ q z
  r_pole : ℝ
  hr_pole_pos : 0 < r_pole
  hr_pole_le_one : r_pole ≤ 1
  isol : ∀ p ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) r_pole,
    (B.chart p).symm z ∈ S → z = 0
  local_decomp : ∀ p ∈ S, ∃ u_loc : ℂ → ℝ,
    ContDiffOn ℝ ∞ u_loc (Metric.ball 0 r_pole) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r_pole, z ≠ 0 →
      ψ ((B.chart p).symm z) = 2 * (poleOrd p : ℝ) * Real.log ‖z‖ + u_loc z

lemma isSmoothDensity_add {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    {F₁ F₂ : X → ℂ → ℝ} (h₁ : IsSmoothDensity B F₁) (h₂ : IsSmoothDensity B F₂) :
    IsSmoothDensity B (fun q z => F₁ q z + F₂ q z) :=
  ⟨fun q => (h₁.1 q).add (h₂.1 q), fun p q z hz hxp => by
    dsimp only; rw [h₁.2 p q z hz hxp, h₂.2 p q z hz hxp]; ring⟩

lemma isSmoothDensity_const_mul {X : Type*} [TopologicalSpace X] (B : RiemannBundle X)
    (c : ℝ) {F : X → ℂ → ℝ} (hF : IsSmoothDensity B F) :
    IsSmoothDensity B (fun q z => c * F q z) :=
  ⟨fun q => contDiffOn_const.mul (hF.1 q), fun p q z hz hxp => by
    dsimp only; rw [hF.2 p q z hz hxp]; ring⟩

lemma intX_add_real {X : Type*} [TopologicalSpace X] {B : RiemannBundle X}
    (C : AtlasCover B) {F₁ F₂ : X → ℂ → ℝ}
    (h₁ : ∀ q, ContinuousOn (F₁ q) (Metric.ball 0 4))
    (h₂ : ∀ q, ContinuousOn (F₂ q) (Metric.ball 0 4)) :
    intX C (fun q z => F₁ q z + F₂ q z) = intX C F₁ + intX C F₂ := by
  unfold intX
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hi1 := integrableOn_ball3_of_continuousOn C k (h₁ (C.pts k))
  have hi2 := integrableOn_ball3_of_continuousOn C k (h₂ (C.pts k))
  rw [← integral_add hi1 hi2]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp [smul_eq_mul, mul_add]

lemma intX_const_mul_real {X : Type*} [TopologicalSpace X] {B : RiemannBundle X}
    (C : AtlasCover B) (c : ℝ) (F : X → ℂ → ℝ) :
    intX C (fun q z => c * F q z) = c * intX C F := by
  unfold intX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp only [smul_eq_mul]; ring

theorem exists_singularWeight_one {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    {B : RiemannBundle X} (C : AtlasCover B)
    (m k : ℕ) (hkm : k + 1 ≤ m) (x₀ : X) :
    ∃ W : SingularWeight B m {x₀}, W.poleOrd x₀ = k := by
  classical
  have hd_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) 2 → dScaled 1 w = 0 := by
    intro w hw; rw [mem_closedBall_zero_iff, not_le] at hw
    exact dScaled_eq_zero zero_lt_one (by linarith)
  have hF_φ : IsSmoothDensity B (fun q => Δ (B.φ q)) :=
    ⟨fun q => contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q),
      fun p q z hz hxp => B.φ_lap_trans p q z hz hxp⟩
  have hF_p : IsSmoothDensity B (pushDensity B x₀ (dScaled 1)) :=
    isSmoothDensity_pushDensity B x₀ (dScaled_contDiff 1) hd_supp
  let F : X → ℂ → ℝ := fun q z => (m : ℝ) * (Δ (B.φ q)) z + (k : ℝ) * pushDensity B x₀ (dScaled 1) q z
  have hF : IsSmoothDensity B F :=
    isSmoothDensity_add B (isSmoothDensity_const_mul B (m : ℝ) hF_φ)
      (isSmoothDensity_const_mul B (k : ℝ) hF_p)
  have hF_int_pos : 0 < intX C F := by
    rw [intX_add_real C (fun q => (isSmoothDensity_const_mul B (m : ℝ) hF_φ).1 q |>.continuousOn)
        (fun q => (isSmoothDensity_const_mul B (k : ℝ) hF_p).1 q |>.continuousOn),
      intX_const_mul_real, intX_const_mul_real,
      intX_pushDensity C x₀ (dScaled_contDiff 1) hd_supp,
      integral_dScaled zero_lt_one le_rfl]
    have hcw := chern_weil_lower_bound C
    have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  obtain ⟨u, hu_pos⟩ := exists_potential_making_density_pos C F hF hF_int_pos
  let ψ : X → ℝ := fun x => (k : ℝ) * pushChart B x₀ (poleScaled 1) x + u.val x
  refine ⟨{
    hS_closed := isClosed_singleton
    poleOrd := fun _ => k
    ψ := ψ
    Θ := fun q z => F q z + lapFunc B u q z
    hΘ := isSmoothDensity_add B hF (isSmoothDensity_lapFunc B u)
    hΘ_pos := hu_pos
    ψ_smooth_away := fun q z hz hxS => by
      have hne : (B.chart q).symm z ≠ x₀ := Set.mem_singleton_iff.not.mp hxS
      exact (contDiffAt_const.mul
        (contDiffAt_pushChart_poleScaled B x₀ zero_lt_one le_rfl q hz hne)).add
        ((u.property q).contDiffAt (isOpen_ball.mem_nhds hz))
    curv_eq_away := fun q z hz hxS => by
      have hne : (B.chart q).symm z ≠ x₀ := Set.mem_singleton_iff.not.mp hxS
      have hcφ : ContDiffAt ℝ 2 (B.φ q) z :=
        ((B.φ_smooth q).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)
      have hcp : ContDiffAt ℝ 2 (pushChart B x₀ (poleScaled 1) ∘ (B.chart q).symm) z :=
        (contDiffAt_pushChart_poleScaled B x₀ zero_lt_one le_rfl q hz hne).of_le (by decide)
      have hcu : ContDiffAt ℝ 2 (u.val ∘ (B.chart q).symm) z :=
        ((u.property q).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)
      have heq : (fun w => (m : ℝ) * B.φ q w + ψ ((B.chart q).symm w)) =
          (fun w => ((m : ℝ) • B.φ q w +
            (k : ℝ) • (pushChart B x₀ (poleScaled 1) ∘ (B.chart q).symm) w) +
            (u.val ∘ (B.chart q).symm) w) := by
        ext w; dsimp only [ψ, Function.comp_apply, smul_eq_mul]; ring
      rw [heq, laplacian_add_at ((hcφ.const_smul _).add (hcp.const_smul _)) hcu,
        laplacian_add_at (hcφ.const_smul _) (hcp.const_smul _),
        laplacian_smul_at (m : ℝ) hcφ,
        laplacian_smul_at (k : ℝ) hcp,
        laplacian_pushChart_poleScaled B x₀ zero_lt_one le_rfl q hz hne]
      dsimp only [F, lapFunc]
    r_pole := 1
    hr_pole_pos := zero_lt_one
    hr_pole_le_one := le_rfl
    isol := fun p hp z hzb hzS => by
      have hp_eq : p = x₀ := Set.mem_singleton_iff.mp hp
      subst hp_eq
      have hxs : (B.chart p).symm z = p := Set.mem_singleton_iff.mp hzS
      have hzt : z ∈ (B.chart p).target := by
        rw [B.target_eq p]; exact closedBall_subset_ball (by norm_num) hzb
      have h0t : (0 : ℂ) ∈ (B.chart p).target := by
        rw [B.target_eq p]; exact mem_ball_self (by norm_num)
      have hp0 : (B.chart p).symm 0 = p := by
        simpa [B.center_eq p] using (B.chart p).left_inv (B.mem_source p)
      exact (B.chart p).symm.injOn hzt h0t (hxs.trans hp0.symm)
    local_decomp := fun p hp => by
      have hp_eq : p = x₀ := Set.mem_singleton_iff.mp hp
      subst hp_eq
      have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
      refine ⟨fun z => (k : ℝ) * (-2 * Real.log 1 + rReg (1⁻¹ ^ 2 * ‖z‖ ^ 2)) +
          u.val ((B.chart p).symm z),
        (contDiff_const.mul (contDiff_const.add (rReg_contDiff.comp (contDiff_const.mul hnsq)))).contDiffOn.add
          ((u.property p).mono (ball_subset_ball (by norm_num))),
        fun z hzb hzne => ?_⟩
      have hzt : z ∈ (B.chart p).target := by
        rw [B.target_eq p]; exact ball_subset_ball (by norm_num) hzb
      dsimp only [ψ]
      rw [pushChart_eq_of_mem_source B p _ ((B.chart p).map_target hzt),
        (B.chart p).right_inv hzt]
      unfold poleScaled
      rw [if_neg hzne]
      ring
  }, rfl⟩

theorem exists_singularWeight_two {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    {B : RiemannBundle X} (C : AtlasCover B)
    (m : ℕ) (hm : 3 ≤ m) (x₀ y₀ : X) (hxy : x₀ ≠ y₀) :
    ∃ W : SingularWeight B m {x₀, y₀}, W.poleOrd x₀ = 1 ∧ W.poleOrd y₀ = 1 := by
  classical
  obtain ⟨U_x, U_y, hUx_open, hUy_open, hxU, hyU, hdisj⟩ := t2_separation hxy
  have hx0_symm : (B.chart x₀).symm 0 = x₀ := by
    simpa [B.center_eq x₀] using (B.chart x₀).left_inv (B.mem_source x₀)
  have hy0_symm : (B.chart y₀).symm 0 = y₀ := by
    simpa [B.center_eq y₀] using (B.chart y₀).left_inv (B.mem_source y₀)
  have h0t_x : (0 : ℂ) ∈ (B.chart x₀).target := by
    rw [B.target_eq x₀]; exact mem_ball_self (by norm_num)
  have h0t_y : (0 : ℂ) ∈ (B.chart y₀).target := by
    rw [B.target_eq y₀]; exact mem_ball_self (by norm_num)
  have hev_x : ∀ᶠ z in 𝓝 (0 : ℂ), (B.chart x₀).symm z ∈ U_x :=
    ((B.chart x₀).continuousOn_symm.continuousAt
      ((B.chart x₀).open_target.mem_nhds h0t_x)).eventually (hUx_open.mem_nhds (by rwa [hx0_symm]))
  have hev_y : ∀ᶠ z in 𝓝 (0 : ℂ), (B.chart y₀).symm z ∈ U_y :=
    ((B.chart y₀).continuousOn_symm.continuousAt
      ((B.chart y₀).open_target.mem_nhds h0t_y)).eventually (hUy_open.mem_nhds (by rwa [hy0_symm]))
  obtain ⟨r_x, hrx_pos, hrx_ball⟩ := Metric.eventually_nhds_iff.mp hev_x
  obtain ⟨r_y, hry_pos, hry_ball⟩ := Metric.eventually_nhds_iff.mp hev_y
  let r := min (min (r_x / 2) (r_y / 2)) 1
  have hr_pos : 0 < r := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right _ _
  have hKx_sub : (B.chart x₀).symm '' Metric.closedBall 0 r ⊆ U_x := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact hrx_ball (by rw [dist_zero_right]; linarith [min_le_left (r_x / 2) (r_y / 2), min_le_left (min (r_x / 2) (r_y / 2)) 1])
  have hKy_sub : (B.chart y₀).symm '' Metric.closedBall 0 r ⊆ U_y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    exact hry_ball (by rw [dist_zero_right]; linarith [min_le_right (r_x / 2) (r_y / 2), min_le_left (min (r_x / 2) (r_y / 2)) 1])
  have hd_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) 2 → dScaled r w = 0 := by
    intro w hw; rw [mem_closedBall_zero_iff, not_le] at hw
    exact dScaled_eq_zero hr_pos (by linarith)
  have hF_φ : IsSmoothDensity B (fun q => Δ (B.φ q)) :=
    ⟨fun q => contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth q),
      fun p q z hz hxp => B.φ_lap_trans p q z hz hxp⟩
  have hF_x : IsSmoothDensity B (pushDensity B x₀ (dScaled r)) :=
    isSmoothDensity_pushDensity B x₀ (dScaled_contDiff r) hd_supp
  have hF_y : IsSmoothDensity B (pushDensity B y₀ (dScaled r)) :=
    isSmoothDensity_pushDensity B y₀ (dScaled_contDiff r) hd_supp
  let F : X → ℂ → ℝ := fun q z =>
    ((m : ℝ) * (Δ (B.φ q)) z + pushDensity B x₀ (dScaled r) q z) + pushDensity B y₀ (dScaled r) q z
  have hF : IsSmoothDensity B F :=
    isSmoothDensity_add B (isSmoothDensity_add B (isSmoothDensity_const_mul B (m : ℝ) hF_φ) hF_x) hF_y
  have hF_int_pos : 0 < intX C F := by
    have h1 := isSmoothDensity_add B (isSmoothDensity_const_mul B (m : ℝ) hF_φ) hF_x
    rw [intX_add_real C (fun q => (h1.1 q).continuousOn) (fun q => (hF_y.1 q).continuousOn),
      intX_add_real C (fun q => (isSmoothDensity_const_mul B (m : ℝ) hF_φ).1 q |>.continuousOn)
        (fun q => (hF_x.1 q).continuousOn),
      intX_const_mul_real,
      intX_pushDensity C x₀ (dScaled_contDiff r) hd_supp,
      intX_pushDensity C y₀ (dScaled_contDiff r) hd_supp,
      integral_dScaled hr_pos hr_le1]
    have hcw := chern_weil_lower_bound C
    have hm_ge : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  obtain ⟨u, hu_pos⟩ := exists_potential_making_density_pos C F hF hF_int_pos
  let ψ : X → ℝ := fun x =>
    (pushChart B x₀ (poleScaled r) x + pushChart B y₀ (poleScaled r) x) + u.val x
  refine ⟨{
    hS_closed := (Set.finite_singleton y₀ |>.insert x₀).isClosed
    poleOrd := fun _ => 1
    ψ := ψ
    Θ := fun q z => F q z + lapFunc B u q z
    hΘ := isSmoothDensity_add B hF (isSmoothDensity_lapFunc B u)
    hΘ_pos := hu_pos
    ψ_smooth_away := fun q z hz hxS => by
      have hnex : (B.chart q).symm z ≠ x₀ := fun h => hxS (Set.mem_insert_iff.mpr (Or.inl h))
      have hney : (B.chart q).symm z ≠ y₀ := fun h => hxS (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
      exact ((contDiffAt_pushChart_poleScaled B x₀ hr_pos hr_le1 q hz hnex).add
        (contDiffAt_pushChart_poleScaled B y₀ hr_pos hr_le1 q hz hney)).add
        ((u.property q).contDiffAt (isOpen_ball.mem_nhds hz))
    curv_eq_away := fun q z hz hxS => by
      have hnex : (B.chart q).symm z ≠ x₀ := fun h => hxS (Set.mem_insert_iff.mpr (Or.inl h))
      have hney : (B.chart q).symm z ≠ y₀ := fun h => hxS (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
      have hcφ : ContDiffAt ℝ 2 (B.φ q) z :=
        ((B.φ_smooth q).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)
      have hcx : ContDiffAt ℝ 2 (pushChart B x₀ (poleScaled r) ∘ (B.chart q).symm) z :=
        (contDiffAt_pushChart_poleScaled B x₀ hr_pos hr_le1 q hz hnex).of_le (by decide)
      have hcy : ContDiffAt ℝ 2 (pushChart B y₀ (poleScaled r) ∘ (B.chart q).symm) z :=
        (contDiffAt_pushChart_poleScaled B y₀ hr_pos hr_le1 q hz hney).of_le (by decide)
      have hcu : ContDiffAt ℝ 2 (u.val ∘ (B.chart q).symm) z :=
        ((u.property q).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)
      have heq : (fun w => (m : ℝ) * B.φ q w + ψ ((B.chart q).symm w)) =
          (fun w => (((m : ℝ) • B.φ q w +
            (pushChart B x₀ (poleScaled r) ∘ (B.chart q).symm) w) +
            (pushChart B y₀ (poleScaled r) ∘ (B.chart q).symm) w) +
            (u.val ∘ (B.chart q).symm) w) := by
        ext w; dsimp only [ψ, Function.comp_apply, smul_eq_mul]; ring
      rw [heq, laplacian_add_at (((hcφ.const_smul _).add hcx).add hcy) hcu,
        laplacian_add_at ((hcφ.const_smul _).add hcx) hcy,
        laplacian_add_at (hcφ.const_smul _) hcx,
        laplacian_smul_at (m : ℝ) hcφ,
        laplacian_pushChart_poleScaled B x₀ hr_pos hr_le1 q hz hnex,
        laplacian_pushChart_poleScaled B y₀ hr_pos hr_le1 q hz hney]
      dsimp only [F, lapFunc]
    r_pole := r
    hr_pole_pos := hr_pos
    hr_pole_le_one := hr_le1
    isol := fun p hp z hzb hzS => by
      rcases Set.mem_insert_iff.mp hp with rfl | hp_y
      · have hx_in_Ux : (B.chart p).symm z ∈ U_x := hKx_sub ⟨z, hzb, rfl⟩
        rcases Set.mem_insert_iff.mp hzS with hzp | hzy_s
        · have hzt : z ∈ (B.chart p).target := by
            rw [B.target_eq p]; exact closedBall_subset_ball (by linarith) hzb
          exact (B.chart p).symm.injOn hzt h0t_x (hzp.trans hx0_symm.symm)
        · rw [Set.mem_singleton_iff.mp hzy_s] at hx_in_Ux
          exact (Set.disjoint_left.mp hdisj hx_in_Ux hyU).elim
      · have hp_eq : p = y₀ := Set.mem_singleton_iff.mp hp_y
        subst hp_eq
        have hy_in_Uy : (B.chart p).symm z ∈ U_y := hKy_sub ⟨z, hzb, rfl⟩
        rcases Set.mem_insert_iff.mp hzS with hzx | hzp_s
        · rw [hzx] at hy_in_Uy
          exact (Set.disjoint_left.mp hdisj hxU hy_in_Uy).elim
        · have hzp : (B.chart p).symm z = p := Set.mem_singleton_iff.mp hzp_s
          have hzt : z ∈ (B.chart p).target := by
            rw [B.target_eq p]; exact closedBall_subset_ball (by linarith) hzb
          exact (B.chart p).symm.injOn hzt h0t_y (hzp.trans hy0_symm.symm)
    local_decomp := fun p hp => by
      have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by simpa using contDiff_norm_sub_sq 0
      refine ⟨fun z => (-2 * Real.log r + rReg (r⁻¹ ^ 2 * ‖z‖ ^ 2)) +
          u.val ((B.chart p).symm z),
        (contDiff_const.add (rReg_contDiff.comp (contDiff_const.mul hnsq))).contDiffOn.add
          ((u.property p).mono (ball_subset_ball (by linarith))),
        fun z hzb hzne => ?_⟩
      have hzt : z ∈ (B.chart p).target := by
        rw [B.target_eq p]; exact ball_subset_ball (by linarith) hzb
      rcases Set.mem_insert_iff.mp hp with rfl | hp_y
      · have hx_in_Ux : (B.chart p).symm z ∈ U_x := hKx_sub ⟨z, ball_subset_closedBall hzb, rfl⟩
        have hnot_Ky : (B.chart p).symm z ∉ (B.chart y₀).symm '' Metric.closedBall 0 r :=
          fun hm => Set.disjoint_left.mp hdisj hx_in_Ux (hKy_sub hm)
        have hy0_zero : pushChart B y₀ (poleScaled r) ((B.chart p).symm z) = 0 :=
          pushChart_eq_zero_of_notMem B y₀ (by linarith : r < 4)
            (fun u _ hnb => poleScaled_eq_zero hr_pos (not_le.mp (mem_closedBall_zero_iff.not.mp hnb)).le)
            hnot_Ky
        dsimp only [ψ]
        rw [hy0_zero, add_zero, pushChart_eq_of_mem_source B p _ ((B.chart p).map_target hzt),
          (B.chart p).right_inv hzt]
        unfold poleScaled
        rw [if_neg hzne, Nat.cast_one]
        ring
      · have hp_eq : p = y₀ := Set.mem_singleton_iff.mp hp_y
        subst hp_eq
        have hy_in_Uy : (B.chart p).symm z ∈ U_y := hKy_sub ⟨z, ball_subset_closedBall hzb, rfl⟩
        have hnot_Kx : (B.chart p).symm z ∉ (B.chart x₀).symm '' Metric.closedBall 0 r :=
          fun hm => Set.disjoint_left.mp hdisj (hKx_sub hm) hy_in_Uy
        have hx0_zero : pushChart B x₀ (poleScaled r) ((B.chart p).symm z) = 0 :=
          pushChart_eq_zero_of_notMem B x₀ (by linarith : r < 4)
            (fun u _ hnb => poleScaled_eq_zero hr_pos (not_le.mp (mem_closedBall_zero_iff.not.mp hnb)).le)
            hnot_Kx
        dsimp only [ψ]
        rw [hx0_zero, zero_add, pushChart_eq_of_mem_source B p _ ((B.chart p).map_target hzt),
          (B.chart p).right_inv hzt]
        unfold poleScaled
        rw [if_neg hzne, Nat.cast_one]
        ring
  }, rfl, rfl⟩

end
end FujitaR2H1


namespace FujitaPoleBound

open FujitaR2H1 Metric Set Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

lemma secondDeriv_nonpos_at_localMax {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousAt f a) (hm : IsLocalMax f a) : iteratedDeriv 2 f a ≤ 0 := by
  by_contra! h
  have hp : 0 < deriv (deriv f) a := by simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hl := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] fun _ => f a := (hm.and hl).mono fun _ hh => le_antisymm hh.1 hh.2
  have hz := he.iteratedDeriv_eq 2
  rw [hz] at h
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using h

lemma laplacian_nonpos_at_localMax {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hm : IsLocalMax f z) : (Δ f) z ≤ 0 := by
  have line (g : ℝ → ℂ) (h0 : g 0 = z) (hg : ContinuousAt g 0) :
      iteratedDeriv 2 (f ∘ g) 0 ≤ 0 :=
    secondDeriv_nonpos_at_localMax ((h0 ▸ hf.continuousAt).comp hg) ((h0 ▸ hm).comp_continuous hg)
  have hr := line (fun t => z + (t : ℂ)) (by simp) (by fun_prop)
  have hi := line (fun t => z + (t : ℂ) * Complex.I) (by simp) (by fun_prop)
  change iteratedDeriv 2 (fun t : ℝ => f (z + t)) 0 ≤ 0 at hr
  change iteratedDeriv 2 (fun t : ℝ => f (z + t * Complex.I)) 0 ≤ 0 at hi
  rw [iteratedDeriv_two_line_one hf] at hr
  rw [iteratedDeriv_two_line_I hf] at hi
  rw [← px_px_add_py_py_eq_laplacian _ _ (differentiableAt_fderiv_of_contDiffAt_two hf)]
  exact add_nonpos hr hi

/-- A positive logarithmic curvature precludes a positive local maximum of a
holomorphic coefficient's weighted norm. The coefficient may have zeros elsewhere. -/
lemma not_max_weighted_norm {s : ℂ → ℂ} {φ : ℂ → ℝ} {z : ℂ}
    (hs : AnalyticAt ℂ s z) (hsz : s z ≠ 0) (hφ : ContDiffAt ℝ 2 φ z)
    (hpos : 0 < (Δ φ) z) :
    ¬ IsLocalMax (fun w => Real.exp (φ w) * ‖s w‖ ^ 2) z := by
  intro hm
  let L : ℂ → ℝ := fun w => Real.log ‖s w‖
  have hh : HarmonicAt L z := hs.harmonicAt_log_norm hsz
  have hnon : ∀ᶠ w in 𝓝 z, s w ≠ 0 := hs.continuousAt.eventually_ne hsz
  have maxlog : IsLocalMax (fun w => φ w + (2 : ℝ) * L w) z := by
    filter_upwards [hm, hnon] with w hw hn
    have hc := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr hn) 2)) hw
    simpa [L, Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)),
      Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hsz)), Real.log_pow] using hc
  have h2L : ContDiffAt ℝ 2 (fun w => (2 : ℝ) * L w) z := contDiffAt_const.mul hh.1
  have hneg := laplacian_nonpos_at_localMax (hφ.add h2L) maxlog
  rw [laplacian_add_at hφ h2L] at hneg
  have he : (Δ (fun w => (2 : ℝ) * L w)) z = 2 * (Δ L) z := laplacian_smul_at 2 hh.1
  rw [he, hh.2.self_of_nhds] at hneg
  simp at hneg
  linarith

section Curve

variable {X : Type*} [TopologicalSpace X] {B : RiemannBundle X} {m : ℕ} {S : Set X}

lemma regularWeightAt (W : SingularWeight B m S) (p : X) (k : ℕ)
    (hk : (p ∈ S → W.poleOrd p = k) ∧ (p ∉ S → k = 0)) :
    ∃ φ : ℂ → ℝ, ContDiffAt ℝ ∞ φ 0 ∧ 0 < (Δ φ) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (B.chart p).symm z ∉ S →
        Real.exp (φ z) * ‖z ^ k‖ ^ 2 =
          Real.exp ((m : ℝ) * B.φ p z + W.ψ ((B.chart p).symm z)) := by
  classical
  have h0 : (0 : ℂ) ∈ ball 0 4 := mem_ball_self (by norm_num)
  have hc : (B.chart p).symm 0 = p := by
    rw [← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
  have hφ := (B.φ_smooth p).contDiffAt (isOpen_ball.mem_nhds h0)
  by_cases hp : p ∈ S
  · have hk := hk.1 hp
    obtain ⟨u, hu, he⟩ := W.local_decomp p hp
    let V := ball (0 : ℂ) W.r_pole
    have hV : V ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ W.hr_pole_pos
    have hV4 : V ⊆ ball (0 : ℂ) 4 := ball_subset_ball (by linarith [W.hr_pole_le_one])
    let φ := fun z => (m : ℝ) * B.φ p z + u z
    have hφs : ContDiffOn ℝ ∞ φ V :=
      (contDiffOn_const.mul ((B.φ_smooth p).mono hV4)).add hu
    refine ⟨φ, hφs.contDiffAt hV, ?_, ?_⟩
    · have heq : Δ φ =ᶠ[𝓝[≠] (0 : ℂ)] W.Θ p := by
        filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with z hz hn
        have hne : z ≠ 0 := hn
        have hout : (B.chart p).symm z ∉ S := fun hs =>
          hne (W.isol p hp z (ball_subset_closedBall hz) hs)
        let logTerm := fun w : ℂ => (2 * (k : ℝ)) * Real.log ‖w‖
        have hlog := (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hne
        have hlogc : ContDiffAt ℝ 2 logTerm z := contDiffAt_const.mul hlog.1
        have hconst : (Δ logTerm) z = 0 := by
          have hmul := laplacian_smul_at (2 * (k : ℝ)) hlog.1
          have hz0 : (Δ (fun w : ℂ => Real.log ‖w‖)) z = 0 := hlog.2.self_of_nhds
          calc
            (Δ logTerm) z = (2 * (k : ℝ)) * (Δ (fun w : ℂ => Real.log ‖w‖)) z := hmul
            _ = 0 := by rw [hz0, mul_zero]
        have localEq : (fun w => (m : ℝ) * B.φ p w + W.ψ ((B.chart p).symm w)) =ᶠ[𝓝 z]
            (fun w => φ w + logTerm w) := by
          filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hne] with w hw hnw
          rw [he w hw hnw, hk]
          dsimp [φ, logTerm]
          ring
        rw [← W.curv_eq_away p z (hV4 hz) hout, FujitaR2H1.laplacian_congr_nhds localEq,
          laplacian_add_at ((hφs.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide)) hlogc,
          hconst, add_zero]
      have hΔ : ContinuousAt (Δ φ) 0 :=
        (contDiffOn_laplacian_of_isOpen isOpen_ball hφs).continuousOn.continuousAt hV
      have hΘ : ContinuousAt (W.Θ p) 0 := (W.hΘ.1 p).continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
      have := tendsto_nhds_unique_of_eventuallyEq
        (hΔ.continuousWithinAt (s := ({0} : Set ℂ)ᶜ))
        (hΘ.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)) heq
      rw [this]
      exact W.hΘ_pos p 0 h0
    · filter_upwards [hV] with z hz hout
      have hn : z ≠ 0 := by rintro rfl; exact hout (by simpa only [hc] using hp)
      rw [he z hz hn, hk]
      have hh : Real.exp ((2 * (k : ℝ)) * Real.log ‖z‖) = ‖z ^ k‖ ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm 2 (k : ℝ), ← Nat.cast_two, ← Nat.cast_mul,
          Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hn)]
      dsimp [φ]
      rw [← hh, ← Real.exp_add]
      congr 1
      ring
  · have hk := hk.2 hp
    subst k
    refine ⟨fun z => (m : ℝ) * B.φ p z + W.ψ ((B.chart p).symm z),
      (contDiffAt_const.mul hφ).add (W.ψ_smooth_away p 0 h0 (by simpa only [hc] using hp)), ?_, ?_⟩
    · rw [W.curv_eq_away p 0 h0 (by simpa only [hc] using hp)]
      exact W.hΘ_pos p 0 h0
    · filter_upwards with z
      simp

lemma inverse_norm_compatible (W : SingularWeight B m S)
    (u : X → ℂ → ℂ) (p q x : X) (hp : x ∈ (B.chart p).source) (hq : x ∈ (B.chart q).source)
    (h : u q (B.chart q x) = (B.g p q x ^ m)⁻¹ * u p (B.chart p x)) :
    Real.exp ((m : ℝ) * B.φ p (B.chart p x) + W.ψ x) * ‖u p (B.chart p x)‖ ^ 2 =
      Real.exp ((m : ℝ) * B.φ q (B.chart q x) + W.ψ x) * ‖u q (B.chart q x)‖ ^ 2 := by
  let t := ‖B.g p q x‖
  have ht : 0 < t := norm_pos_iff.mpr (B.g_ne p q x hp hq)
  have he : (m : ℝ) * B.φ q (B.chart q x) + W.ψ x =
      ((m : ℝ) * B.φ p (B.chart p x) + W.ψ x) + ((m * 2 : ℕ) : ℝ) * Real.log t := by
    have hg := B.φ_trans p q x hp hq
    push_cast
    dsimp [t]
    linear_combination -(m : ℝ) * hg
  have hexp : Real.exp ((m : ℝ) * B.φ q (B.chart q x) + W.ψ x) =
      Real.exp ((m : ℝ) * B.φ p (B.chart p x) + W.ψ x) * t ^ (m * 2) := by
    rw [he, Real.exp_add _ (((m * 2 : ℕ) : ℝ) * Real.log t), Real.exp_nat_mul, Real.exp_log ht]
  rw [h, hexp, norm_mul, norm_inv, norm_pow]
  change _ = _ * t ^ (m * 2) * ((t ^ m)⁻¹ * _) ^ 2
  rw [pow_mul]
  field_simp [ht.ne']

/-- The diagonal coefficients on overlapping frames determine a continuous weighted
norm, including at the removable poles. A positive maximum contradicts curvature. -/
lemma no_weighted_poles [T2Space X] [CompactSpace X]
    (W : SingularWeight B m S) (k : X → ℕ)
    (hk : ∀ p, (p ∈ S → W.poleOrd p = k p) ∧ (p ∉ S → k p = 0))
    (u : X → ℂ → ℂ)
    (ht : ∀ p q x, x ∉ S → x ∈ (B.chart p).source → x ∈ (B.chart q).source →
      u q (B.chart q x) = (B.g p q x ^ m)⁻¹ * u p (B.chart p x))
    (ha : ∀ p, ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (B.chart p).symm z ∉ S → a z = z ^ k p * u p z)
    (hdiscrete : ∀ p, ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → (B.chart p).symm z ∉ S)
    (hw : ∃ x ∉ S, u x 0 ≠ 0) : False := by
  classical
  choose φ hφ hc hφeq using fun p => regularWeightAt W p (k p) (hk p)
  choose a ah ae using ha
  have center (p : X) : (B.chart p).symm 0 = p := by
    rw [← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
  let N := fun p => Real.exp (φ p 0) * ‖a p 0‖ ^ 2
  have off (p : X) (hp : p ∉ S) : N p =
      Real.exp ((m : ℝ) * B.φ p 0 + W.ψ p) * ‖u p 0‖ ^ 2 := by
    have hn : (B.chart p).symm 0 ∉ S := by simpa only [center] using hp
    have ha0 := (ae p).self_of_nhds hn
    have hw0 := (hφeq p).self_of_nhds hn
    simp only [(hk p).2 hp, pow_zero, norm_one, one_pow, mul_one, one_mul, center] at ha0 hw0
    simp only [N, ha0, hw0]
  have localN (p : X) : (N ∘ (B.chart p).symm) =ᶠ[𝓝 (0 : ℂ)]
      fun z => Real.exp (φ p z) * ‖a p z‖ ^ 2 := by
    have htarg : (B.chart p).target ∈ 𝓝 (0 : ℂ) := by
      rw [B.target_eq]; exact ball_mem_nhds _ (by norm_num)
    filter_upwards [htarg, hdiscrete p, ae p, hφeq p] with z hz hdisc haze hwe
    by_cases hz0 : z = 0
    · subst z; simp [N, center]
    · let q := (B.chart p).symm z
      have hq : q ∉ S := hdisc hz0
      have hpq : q ∈ (B.chart p).source := (B.chart p).map_target hz
      have hqz : B.chart p q = z := (B.chart p).right_inv hz
      have hcoc := inverse_norm_compatible W u p q q hpq (B.mem_source q) (ht p q q hq hpq (B.mem_source q))
      rw [B.center_eq, hqz] at hcoc
      change N q = _
      rw [off q hq, ← hcoc, haze hq, norm_mul, mul_pow, ← mul_assoc, hwe hq]
  have hN : Continuous N := continuous_iff_continuousAt.mpr fun p => by
    have hcont : ContinuousAt (N ∘ (B.chart p).symm) 0 :=
      (continuousAt_congr (localN p)).mpr
        ((Real.continuous_exp.continuousAt.comp (hφ p).continuousAt).mul (((ah p).continuousAt.norm).pow 2))
    have hc' : ContinuousAt (B.chart p) p := (B.chart p).continuousAt (B.mem_source p)
    have hcomp := (show ContinuousAt (N ∘ (B.chart p).symm) (B.chart p p) by
      rwa [B.center_eq]).comp hc'
    apply (continuousAt_congr _).mp hcomp
    filter_upwards [(B.chart p).open_source.mem_nhds (B.mem_source p)] with x hx
    simp [(B.chart p).left_inv hx]
  obtain ⟨x, hx, hux⟩ := hw
  obtain ⟨p, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ hN.continuousOn
  have hnx : 0 < N x := by rw [off x hx]; positivity
  have hnp : 0 < N p := hnx.trans_le (hmax (mem_univ x))
  have hap : a p 0 ≠ 0 := by intro h; simp [N, h] at hnp
  have hmax0 : IsLocalMax (N ∘ (B.chart p).symm) (0 : ℂ) := by
    apply Filter.Eventually.of_forall
    intro z
    simpa [center] using hmax (mem_univ ((B.chart p).symm z))
  exact not_max_weighted_norm (ah p) hap ((hφ p).of_le (by decide)) (hc p) (hmax0.congr (localN p))

lemma punctured_avoids_poles (W : SingularWeight B m S) (p : X) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → (B.chart p).symm z ∉ S := by
  by_cases hp : p ∈ S
  · filter_upwards [ball_mem_nhds (0 : ℂ) W.hr_pole_pos] with z hz hn hs
    exact hn (W.isol p hp z (ball_subset_closedBall hz) hs)
  · have hc : (B.chart p).symm 0 = p := by
      rw [← B.center_eq p, (B.chart p).left_inv (B.mem_source p)]
    have ht : (0 : ℂ) ∈ (B.chart p).target := by rw [B.target_eq]; exact mem_ball_self (by norm_num)
    have hcont := (B.chart p).continuousAt_symm ht
    have hnb : Sᶜ ∈ 𝓝 ((B.chart p).symm 0) := by
      rw [hc]; exact W.hS_closed.isOpen_compl.mem_nhds hp
    filter_upwards [hcont hnb] with z hz _
    exact hz

lemma weights_for_divisor [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    [DecidableEq X] (P : Multiset X) (hlen : P.card ≤ 2) (hm : P.card < m) :
    ∃ (S : Set X) (W : SingularWeight B m S),
      (∀ p, p ∈ S ↔ p ∈ P) ∧ (∀ p ∈ S, W.poleOrd p = P.count p) := by
  classical
  obtain ⟨C⟩ := exists_atlasCover B
  by_cases empty : P.card = 0
  · have he := Multiset.card_eq_zero.mp empty
    subst P
    let W : SingularWeight B m ∅ :=
      { hS_closed := isClosed_empty
        poleOrd := fun _ => 0
        ψ := fun _ => 0
        Θ := fun p z => (m : ℝ) * (Δ (B.φ p)) z
        hΘ := isSmoothDensity_const_mul B (F := fun p => Δ (B.φ p)) m ⟨fun p =>
          contDiffOn_laplacian_of_isOpen isOpen_ball (B.φ_smooth p), fun p q z hz hx =>
          B.φ_lap_trans p q z hz hx⟩
        hΘ_pos := fun p z hz => mul_pos (by exact_mod_cast hm) (B.φ_lap_pos p z hz)
        ψ_smooth_away := fun _ _ _ _ => contDiffAt_const
        curv_eq_away := by
          intro p z hz _
          simp only [add_zero]
          exact laplacian_smul_at _ (((B.φ_smooth p).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by decide))
        r_pole := 1
        hr_pole_pos := zero_lt_one
        hr_pole_le_one := le_rfl
        isol := fun p hp => hp.elim
        local_decomp := fun p hp => hp.elim }
    exact ⟨∅, W, by simp, by simp⟩
  by_cases one : P.card = 1
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp one
    obtain ⟨W, hw⟩ := exists_singularWeight_one C m 1 (by omega) x
    exact ⟨{x}, W, by simp, by simpa using hw⟩
  have two : P.card = 2 := by omega
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp two
  have hm' : 3 ≤ m := by omega
  by_cases hxy : x = y
  · subst y
    obtain ⟨W, hw⟩ := exists_singularWeight_one C m 2 hm' x
    exact ⟨{x}, W, by simp, by simpa using hw⟩
  · obtain ⟨W, hx, hy⟩ := exists_singularWeight_two C m hm' x y hxy
    refine ⟨{x,y}, W, by simp, ?_⟩
    intro p hp
    rcases hp with rfl | hp
    · simpa [hxy, Ne.symm hxy] using hx
    · obtain rfl : p = y := hp
      simpa [hxy, Ne.symm hxy] using hy

end Curve
/-- Restrict the divisor to an arbitrary subset. Keeping multiplicities matters
when both jets lie at the same point. -/
lemma restrict_divisor {M : Type*} (C : Set M) (P : Multiset M) [DecidableEq M] [DecidableEq C] :
    ∃ Q : Multiset C, Q.card ≤ P.card ∧ ∀ x : C, Q.count x = P.count x.val := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons y P ih =>
    obtain ⟨Q, hQ, hc⟩ := ih
    by_cases h : y ∈ C
    · refine ⟨(⟨y,h⟩ : C) ::ₘ Q, by simpa using hQ, ?_⟩
      intro x
      by_cases he : x.val = y
      · have hx : x = (⟨y,h⟩ : C) := Subtype.ext he
        simp [Multiset.count_cons, he, hx, hc]
      · have hx : x ≠ (⟨y,h⟩ : C) := fun e => he (congrArg Subtype.val e)
        simp [Multiset.count_cons, he, hx, hc]
    · refine ⟨Q, by simp; omega, ?_⟩
      intro x
      have he : x.val ≠ y := fun e => h (e ▸ x.property)
      simp [Multiset.count_cons, he, hc]

open OMA.S_wp_fujita_conjecture
open scoped Manifold

theorem degree_bound : OMA.R_wp_fujita_conjecture_R2_H1_R1.H2 := by
  classical
  intro M _ _ _ _ _ L m D hmass hpos du
  by_contra! hsmall
  obtain ⟨u, ⟨x₀, hxD, hx⟩, htrans, hlocal⟩ := du
  obtain ⟨h, hsm, hgt, htr, hcurv⟩ := hpos
  let C := connectedComponent x₀
  have hC := isClopen_connectedComponent_of_charted L x₀
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.1.isCompact
  letI : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  letI : Nonempty C := ⟨⟨x₀, mem_connectedComponent⟩⟩
  let B := mkRiemannBundle L h hsm hgt htr hcurv x₀
  obtain ⟨P, hP, hcount⟩ := restrict_divisor C D.toMultiset
  have counts (x : C) : P.count x = D x.1 := (hcount x).trans (Finsupp.count_toMultiset _ _)
  have size : D.toMultiset.card = D.sum (fun _ k => k) := Finsupp.card_toMultiset _
  obtain ⟨S, W, hS, hOrd⟩ := weights_for_divisor (B := B) P (by omega) (by omega : P.card < m)
  have noMark (x : C) (hx : x ∉ S) : D x.1 = 0 := by
    rw [← counts x]
    exact Multiset.count_eq_zero.mpr (fun hm => hx ((hS x).mpr hm))
  let shift (p : C) (z : ℂ) : Coordinates 1 :=
    e1CLE.symm (e1CLE (L.chart p.1 p.1) + (diskRad L x₀ p : ℂ) * z)
  have shift0 (p : C) : shift p 0 = L.chart p.1 p.1 := by simp [shift]
  have inverse (p q : C) : shift p (B.chart p q) = L.chart p.1 q.1 := by
    apply e1CLE.injective
    change e1CLE (e1CLE.symm _) = _
    rw [e1CLE.apply_symm_apply]
    change _ + (diskRad L x₀ p : ℂ) *
      ((e1CLE (L.chart p.1 q.1) - e1CLE (L.chart p.1 p.1)) / (diskRad L x₀ p : ℂ)) = _
    have hr := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    field_simp [hr]
    ring
  let U := fun p : C => fun w : ℂ => u p.1 (shift p w)
  apply no_weighted_poles W (fun p => D p.1)
    (fun p => ⟨fun hp => (hOrd p hp).trans (counts p), noMark p⟩) U _ _ (punctured_avoids_poles W)
  · let x : C := ⟨x₀, mem_connectedComponent⟩
    refine ⟨x, ?_, ?_⟩
    · intro hm
      have hzero : P.count x = 0 := (counts x).trans hxD
      exact (Multiset.count_eq_zero.mp hzero) ((hS x).mp hm)
    · simpa only [U, shift0, x] using hx
  · intro p q x hx hp hq
    simp only [U, inverse]
    exact htrans p.1 q.1 x.1 (noMark x hx) hp.1 hq.1
  · intro p
    obtain ⟨a, ha, he⟩ := hlocal p.1 p.1 (L.mem_source p.1)
    let r : ℂ := diskRad L x₀ p
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (diskRad_pos L x₀ p).ne'
    have hshift : AnalyticAt ℂ (shift p) 0 :=
      (e1CLE.symm.analyticAt _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    have cont : Tendsto (shift p) (𝓝 0) (𝓝 (L.chart p.1 p.1)) := by
      rw [← shift0 p]
      exact hshift.continuousAt
    refine ⟨fun w => (r ^ D p.1)⁻¹ * a (shift p w),
      analyticAt_const.mul ((show AnalyticAt ℂ a (shift p 0) by rwa [shift0]).comp hshift), ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 4), cont.eventually he] with w hw hew hS'
    have hD' := noMark ((B.chart p).symm w) hS'
    change D ((mkDiskChart L x₀ p).symm w).1 = 0 at hD'
    rw [mkDiskChart_symm_val L x₀ p hw] at hD'
    rw [hew (diskRad_mem L x₀ p hw).1 hD']
    have hdelta : shift p w 0 - (L.chart p.1 p.1) 0 = r * w := by
      simp [shift, e1CLE_apply, e1CLE_symm_apply, r]
    rw [hdelta, mul_pow]
    dsimp only [U]
    field_simp [hr]

end FujitaPoleBound

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1.H2 := FujitaPoleBound.degree_bound

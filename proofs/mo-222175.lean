import OMAStatements.S_mo_222175

open OMA.S_mo_222175
open scoped BigOperators ContDiff Topology Matrix ComplexOrder

namespace OMA.P_mo_222175

section MixedHessian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

noncomputable def mixedForm (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : ℂ :=
  (((H v w + H (Complex.I • v) (Complex.I • w) : ℝ) : ℂ) +
    Complex.I * ((H (Complex.I • v) w - H v (Complex.I • w) : ℝ) : ℂ)) / 4

lemma mixedForm_add_left (H : E →L[ℝ] E →L[ℝ] ℝ) (v₁ v₂ w : E) :
    mixedForm H (v₁ + v₂) w = mixedForm H v₁ w + mixedForm H v₂ w := by
  simp only [mixedForm, smul_add, map_add, ContinuousLinearMap.add_apply]
  push_cast
  ring

lemma mixedForm_add_right (H : E →L[ℝ] E →L[ℝ] ℝ) (v w₁ w₂ : E) :
    mixedForm H v (w₁ + w₂) = mixedForm H v w₁ + mixedForm H v w₂ := by
  simp only [mixedForm, smul_add, map_add]
  push_cast
  ring

lemma mixedForm_zero_left (H : E →L[ℝ] E →L[ℝ] ℝ) (w : E) :
    mixedForm H 0 w = 0 := by
  simp [mixedForm]

lemma mixedForm_zero_right (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    mixedForm H v 0 = 0 := by
  simp [mixedForm]

lemma mixedForm_smul_right (H : E →L[ℝ] E →L[ℝ] ℝ) (c : ℂ) (v w : E) :
    mixedForm H v (c • w) = c * mixedForm H v w := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hcw : c • w = c.re • w + c.im • (Complex.I • w) := by
    calc c • w = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • w := by rw [← hc]
      _ = (c.re : ℂ) • w + ((c.im : ℂ) * Complex.I) • w := add_smul _ _ _
      _ = c.re • w + c.im • (Complex.I • w) := by
        rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  have hicw : Complex.I • (c • w) = (-c.im) • w + c.re • (Complex.I • w) := by
    calc Complex.I • (c • w) = (Complex.I * c) • w := (mul_smul _ _ _).symm
      _ = ((-(c.im : ℂ)) + (c.re : ℂ) * Complex.I) • w := by
        congr 1; apply Complex.ext <;> simp
      _ = (-(c.im : ℂ)) • w + ((c.re : ℂ) * Complex.I) • w := add_smul _ _ _
      _ = (-c.im) • w + c.re • (Complex.I • w) := by
        rw [← Complex.ofReal_neg, Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [mixedForm, mixedForm, hicw, hcw]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

lemma mixedForm_smul_left (H : E →L[ℝ] E →L[ℝ] ℝ) (c : ℂ) (v w : E) :
    mixedForm H (c • v) w = star c * mixedForm H v w := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hsc : star c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hcv : c • v = c.re • v + c.im • (Complex.I • v) := by
    calc c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v := by rw [← hc]
      _ = (c.re : ℂ) • v + ((c.im : ℂ) * Complex.I) • v := add_smul _ _ _
      _ = c.re • v + c.im • (Complex.I • v) := by
        rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
  have hicv : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
    calc Complex.I • (c • v) = (Complex.I * c) • v := (mul_smul _ _ _).symm
      _ = ((-(c.im : ℂ)) + (c.re : ℂ) * Complex.I) • v := by
        congr 1; apply Complex.ext <;> simp
      _ = (-(c.im : ℂ)) • v + ((c.re : ℂ) * Complex.I) • v := add_smul _ _ _
      _ = (-c.im) • v + c.re • (Complex.I • v) := by
        rw [← Complex.ofReal_neg, Complex.coe_smul, mul_smul, Complex.coe_smul]
  rw [mixedForm, mixedForm, hicv, hcv]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

lemma mixedForm_sum_left {ι : Type*} (s : Finset ι) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (v : ι → E) (w : E) :
    mixedForm H (∑ i ∈ s, v i) w = ∑ i ∈ s, mixedForm H (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedForm_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, mixedForm_add_left, ih, Finset.sum_insert ha]

lemma mixedForm_sum_right {ι : Type*} (s : Finset ι) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (v : E) (w : ι → E) :
    mixedForm H v (∑ i ∈ s, w i) = ∑ i ∈ s, mixedForm H v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedForm_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, mixedForm_add_right, ih, Finset.sum_insert ha]

lemma mixedHessian_eq_mixedForm {d : ℕ} (f : Coordinates d → ℝ) (z : Coordinates d)
    (i j : Fin d) :
    mixedHessian f z i j =
      mixedForm (fderiv ℝ (fderiv ℝ f) z) (Pi.single i 1) (Pi.single j 1) := by
  simp only [mixedHessian, mixedForm, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

lemma mixedHessian_isHermitian {d : ℕ} {f : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) : (mixedHessian f z).IsHermitian := by
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ f) z v w = fderiv ℝ (fderiv ℝ f) z w v :=
    hf.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.conjTranspose_apply, mixedHessian_eq_mixedForm, mixedForm, RCLike.star_def]
  rw [hsymm (Pi.single j 1) (Pi.single i 1),
    hsymm (Complex.I • Pi.single j 1) (Complex.I • Pi.single i 1),
    hsymm (Complex.I • Pi.single j 1) (Pi.single i 1),
    hsymm (Pi.single j 1) (Complex.I • Pi.single i 1)]
  rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast
  ring

lemma mixedHessian_congr_nhds {d : ℕ} {f g : Coordinates d → ℝ} {z : Coordinates d}
    (h : f =ᶠ[𝓝 z] g) : mixedHessian f z = mixedHessian g z := by
  ext i j
  simp only [mixedHessian, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

lemma mixedHessian_add {d : ℕ} {f g : Coordinates d → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    mixedHessian (fun x => f x + g x) z = mixedHessian f z + mixedHessian g z := by
  have h1 : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 z] fun x => fderiv ℝ f x + fderiv ℝ g x := by
    have hf1 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
      (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
    have hg1 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ g x :=
      (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
    filter_upwards [hf1, hg1] with x hfx hgx
    exact fderiv_add hfx hgx
  have h2 : fderiv ℝ (fderiv ℝ (fun x => f x + g x)) z =
      fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
    rw [h1.fderiv_eq]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hgd : DifferentiableAt ℝ (fderiv ℝ g) z :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact fderiv_add hfd hgd
  ext i j
  simp only [Matrix.add_apply, mixedHessian_eq_mixedForm, mixedForm, h2,
    ContinuousLinearMap.add_apply]
  push_cast
  ring

lemma mixedHessian_neg {d : ℕ} (f : Coordinates d → ℝ) (z : Coordinates d) :
    mixedHessian (fun x => -f x) z = -mixedHessian f z := by
  have h1 : fderiv ℝ (fun x => -f x) = fun x => -fderiv ℝ f x := by
    ext x v
    exact congrArg (fun L => L v) (fderiv_neg (𝕜 := ℝ) (f := f) (x := x))
  have h2 : fderiv ℝ (fderiv ℝ (fun x => -f x)) z = -fderiv ℝ (fderiv ℝ f) z := by
    rw [h1]
    exact fderiv_neg
  ext i j
  simp only [Matrix.neg_apply, mixedHessian_eq_mixedForm, mixedForm, h2,
    ContinuousLinearMap.neg_apply]
  push_cast
  ring

lemma fderiv_apply_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {A : G → G →L[𝕜] H} {z : G} (hA : DifferentiableAt 𝕜 A z) (v w : G) :
    fderiv 𝕜 (fun y => A y w) z v = fderiv 𝕜 A z v w := by
  have h := ((ContinuousLinearMap.apply 𝕜 H w).hasFDerivAt.comp z hA.hasFDerivAt).fderiv
  change fderiv 𝕜 ((ContinuousLinearMap.apply 𝕜 H w) ∘ A) z v = fderiv 𝕜 A z v w
  simpa using congrArg (fun L => L v) h

lemma fderiv_fderiv_comp_holomorphic {g : E → F} {u : F → ℝ} {z : E}
    (hg : ContDiffAt ℂ 2 g z) (hu : ContDiffAt ℝ 2 u (g z)) (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ g)) z v w =
      fderiv ℝ (fderiv ℝ u) (g z) (fderiv ℂ g z v) (fderiv ℂ g z w) +
        fderiv ℝ u (g z) (fderiv ℂ (fderiv ℂ g) z v w) := by
  have hgR : ContDiffAt ℝ 2 g z := hg.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (u ∘ g) z := hu.comp z hgR
  have hdiff_comp : DifferentiableAt ℝ (fderiv ℝ (u ∘ g)) z :=
    (hcomp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← fderiv_apply_eq hdiff_comp v w]
  have hev : (fun y => fderiv ℝ (u ∘ g) y w) =ᶠ[𝓝 z]
      fun y => fderiv ℝ u (g y) (fderiv ℂ g y w) := by
    have hg_ev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ g y :=
      (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
    have hu_ev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u (g y) :=
      (hg.continuousAt.eventually (hu.eventually (by simp))).mono
        fun y hy => hy.differentiableAt two_ne_zero
    filter_upwards [hg_ev, hu_ev] with y hgy huy
    have hgyR : DifferentiableAt ℝ g y := hgy.restrictScalars ℝ
    rw [fderiv_comp y huy hgyR, ContinuousLinearMap.comp_apply,
      hgy.fderiv_restrictScalars ℝ]
    rfl
  rw [hev.fderiv_eq]
  have hA_diff : DifferentiableAt ℝ (fderiv ℝ u) (g z) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_diffC : DifferentiableAt ℂ g z := hg.differentiableAt two_ne_zero
  have hg_diffR : DifferentiableAt ℝ g z := hg_diffC.restrictScalars ℝ
  have hA : HasFDerivAt (fun y => fderiv ℝ u (g y))
      ((fderiv ℝ (fderiv ℝ u) (g z)).comp (fderiv ℝ g z)) z :=
    hA_diff.hasFDerivAt.comp z hg_diffR.hasFDerivAt
  have hfg_diffC : DifferentiableAt ℂ (fderiv ℂ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbC : HasFDerivAt (fun y => fderiv ℂ g y w)
      ((ContinuousLinearMap.apply ℂ F w).comp (fderiv ℂ (fderiv ℂ g) z)) z :=
    (ContinuousLinearMap.apply ℂ F w).hasFDerivAt.comp z hfg_diffC.hasFDerivAt
  have hb : HasFDerivAt (fun y => fderiv ℂ g y w)
      (((ContinuousLinearMap.apply ℂ F w).comp (fderiv ℂ (fderiv ℂ g) z)).restrictScalars ℝ) z :=
    hbC.restrictScalars ℝ
  have hclm := (hA.clm_apply hb).fderiv
  have happ := congrArg (fun L => L v) hclm
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, hg_diffC.fderiv_restrictScalars ℝ] at happ
  rw [happ, add_comm]

lemma mixedForm_comp_holomorphic {g : E → F} {u : F → ℝ} {z : E}
    (hg : ContDiffAt ℂ 2 g z) (hu : ContDiffAt ℝ 2 u (g z)) (v w : E) :
    mixedForm (fderiv ℝ (fderiv ℝ (u ∘ g)) z) v w =
      mixedForm (fderiv ℝ (fderiv ℝ u) (g z)) (fderiv ℂ g z v) (fderiv ℂ g z w) := by
  have h1 := fderiv_fderiv_comp_holomorphic hg hu v w
  have h2 := fderiv_fderiv_comp_holomorphic hg hu (Complex.I • v) (Complex.I • w)
  have h3 := fderiv_fderiv_comp_holomorphic hg hu (Complex.I • v) w
  have h4 := fderiv_fderiv_comp_holomorphic hg hu v (Complex.I • w)
  have hb1 : fderiv ℂ (fderiv ℂ g) z (Complex.I • v) (Complex.I • w) =
      -(fderiv ℂ (fderiv ℂ g) z v w) := by
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hb2 : fderiv ℂ (fderiv ℂ g) z (Complex.I • v) w =
      fderiv ℂ (fderiv ℂ g) z v (Complex.I • w) := by
    rw [map_smul, ContinuousLinearMap.smul_apply, map_smul]
  rw [mixedForm, mixedForm, h1, h2, h3, h4, hb1, hb2, map_neg]
  simp only [map_smul]
  push_cast
  ring

lemma fderiv_eq_jacobian_mulVec {d : ℕ} (F : Coordinates d → Coordinates d) (z v : Coordinates d) :
    fderiv ℂ F z v = (jacobian F z).mulVec v := by
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  ext i
  simp [Finset.sum_apply, map_smul, Matrix.mulVec, dotProduct, jacobian, mul_comm]

lemma mixedHessian_comp_holomorphic {d : ℕ} {F : Coordinates d → Coordinates d}
    {u : Coordinates d → ℝ} {z : Coordinates d}
    (hF : ContDiffAt ℂ 2 F z) (hu : ContDiffAt ℝ 2 u (F z)) :
    mixedHessian (u ∘ F) z =
      (jacobian F z).conjTranspose * mixedHessian u (F z) * jacobian F z := by
  ext i j
  rw [mixedHessian_eq_mixedForm, mixedForm_comp_holomorphic hF hu]
  have hFi : fderiv ℂ F z (Pi.single i 1) =
      ∑ k : Fin d, jacobian F z k i • Pi.single k (1 : ℂ) := by
    ext m
    simp [jacobian, Finset.sum_apply, Pi.single_apply]
  have hFj : fderiv ℂ F z (Pi.single j 1) =
      ∑ l : Fin d, jacobian F z l j • Pi.single l (1 : ℂ) := by
    ext m
    simp [jacobian, Finset.sum_apply, Pi.single_apply]
  rw [hFi, hFj, mixedForm_sum_left]
  simp only [mixedForm_sum_right, mixedForm_smul_left, mixedForm_smul_right,
    ← mixedHessian_eq_mixedForm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma hasFDerivAt_log_normSq (w : ℂ) (hw : w ≠ 0) :
    HasFDerivAt (fun z : ℂ => Real.log (Complex.normSq z))
      ((2 : ℝ) • Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ)) w := by
  have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hns : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
        (w.im • Complex.imCLM + w.im • Complex.imCLM)) w := by
    have heq : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := by
      ext z; simp [Complex.normSq_apply]
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hns_ne : Complex.normSq w ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hw)
  have hlog := hns.log hns_ne
  have heq_clm :
      ((2 : ℝ) • Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ)) =
      (Complex.normSq w)⁻¹ •
        ((w.re • Complex.reCLM + w.re • Complex.reCLM) +
          (w.im • Complex.imCLM + w.im • Complex.imCLM)) := by
    ext u
    change 2 * (w⁻¹ * u).re =
      (Complex.normSq w)⁻¹ * ((w.re * u.re + w.re * u.re) + (w.im * u.im + w.im * u.im))
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    field_simp [hns_ne]
    ring
  rw [heq_clm]
  exact hlog

lemma contDiffAt_log_normSq (w : ℂ) (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (fun z : ℂ => Real.log (Complex.normSq z)) w := by
  have heq : (fun z : ℂ => Real.log (Complex.normSq z)) =
      fun z => Real.log (z.re * z.re + z.im * z.im) := by
    ext z; simp [Complex.normSq_apply]
  rw [heq]
  exact (((Complex.reCLM.contDiff.contDiffAt.mul Complex.reCLM.contDiff.contDiffAt).add
    (Complex.imCLM.contDiff.contDiffAt.mul Complex.imCLM.contDiff.contDiffAt)).log
    (by simpa [Complex.normSq_apply] using ne_of_gt (Complex.normSq_pos.mpr hw)))

lemma fderiv_fderiv_log_normSq (w : ℂ) (hw : w ≠ 0) (v u : ℂ) :
    fderiv ℝ (fderiv ℝ (fun z : ℂ => Real.log (Complex.normSq z))) w v u =
      -2 * (u * v / w ^ 2).re := by
  have hcd : ContDiffAt ℝ 2 (fun z : ℂ => Real.log (Complex.normSq z)) w :=
    contDiffAt_log_normSq w hw
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z : ℂ => Real.log (Complex.normSq z))) w :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← fderiv_apply_eq hdiff v u]
  have hev : (fun z : ℂ => fderiv ℝ (fun y : ℂ => Real.log (Complex.normSq y)) z u) =ᶠ[𝓝 w]
      fun z => 2 * (u * z⁻¹).re := by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    rw [(hasFDerivAt_log_normSq z hz).fderiv]
    simp [mul_comm]
  rw [hev.fderiv_eq]
  have hinv : HasDerivAt (fun z : ℂ => z⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw
  have hmul : HasDerivAt (fun z : ℂ => u * z⁻¹) (u * -(w ^ 2)⁻¹) w := hinv.const_mul u
  have hfre : HasFDerivAt (fun z : ℂ => 2 * (u * z⁻¹).re)
      (((2 : ℝ) • Complex.reCLM).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (u * -(w ^ 2)⁻¹)).restrictScalars ℝ)) w :=
    ((2 : ℝ) • Complex.reCLM).hasFDerivAt.comp w (hmul.hasFDerivAt.restrictScalars ℝ)
  rw [hfre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.reCLM_apply, smul_eq_mul, div_eq_mul_inv]
  change 2 * (v * (u * -(w ^ 2)⁻¹)).re = -2 * (u * v * (w ^ 2)⁻¹).re
  have : v * (u * -(w ^ 2)⁻¹) = -(u * v * (w ^ 2)⁻¹) := by ring
  rw [this, Complex.neg_re]
  ring

lemma mixedHessian_log_normSq_holomorphic {d : ℕ} {h : Coordinates d → ℂ} {z : Coordinates d}
    (hh : ContDiffAt ℂ 2 h z) (hz : h z ≠ 0) :
    mixedHessian (fun x => Real.log (Complex.normSq (h x))) z = 0 := by
  have hu : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (Complex.normSq w)) (h z) :=
    contDiffAt_log_normSq (h z) hz
  ext i j
  change mixedHessian ((fun w : ℂ => Real.log (Complex.normSq w)) ∘ h) z i j = 0
  rw [mixedHessian_eq_mixedForm, mixedForm_comp_holomorphic hh hu]
  set a := fderiv ℂ h z (Pi.single i 1)
  set b := fderiv ℂ h z (Pi.single j 1)
  simp only [mixedForm, smul_eq_mul, fderiv_fderiv_log_normSq (h z) hz]
  have h1 : (Complex.I * b) * (Complex.I * a) / h z ^ 2 = -(b * a / h z ^ 2) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (Complex.I * b) * (Complex.I * a) / h z ^ 2
        = (Complex.I * Complex.I) * (b * a / h z ^ 2) := by ring
      _ = -(b * a / h z ^ 2) := by rw [hI]; ring
  have h2 : b * (Complex.I * a) / h z ^ 2 = (Complex.I * b) * a / h z ^ 2 := by ring
  rw [h1, h2, Complex.neg_re]
  simp

end MixedHessian

section Geometry

lemma posDef_of_positive {d : ℕ} {g : Matrix (Fin d) (Fin d) ℂ}
    (hg : g.IsHermitian ∧ ∀ v : Coordinates d, v ≠ 0 → 0 < (star v ⬝ᵥ g.mulVec v).re) :
    g.PosDef := by
  rw [hg.1.posDef_iff_eigenvalues_pos]
  intro i
  set v : Coordinates d := ⇑(hg.1.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hg.1.eigenvectorBasis.orthonormal.1 i
    have hv0 : hg.1.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hpos := hg.2 v hv_ne
  have heig : g.mulVec v = (hg.1.eigenvalues i : ℂ) • v := by
    simpa [v, RCLike.ofReal_real_eq_id] using hg.1.mulVec_eigenvectorBasis i
  have hdot : star v ⬝ᵥ v = 1 := by
    have hinner := hg.1.eigenvectorBasis.orthonormal.1 i
    have h1 : @inner ℂ (EuclideanSpace ℂ (Fin d)) _ (hg.1.eigenvectorBasis i)
        (hg.1.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hinner]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [v, dotProduct, mul_comm] using h1
  rw [heig, dotProduct_smul, hdot, smul_eq_mul, mul_one, Complex.ofReal_re] at hpos
  exact hpos

lemma det_re_pos_of_posDef {d : ℕ} {g : Matrix (Fin d) (Fin d) ℂ} (hg : g.PosDef) :
    0 < g.det.re ∧ (g.det.re : ℂ) = g.det := by
  have hdet : g.det = ((∏ i : Fin d, hg.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hg.1.det_eq_prod_eigenvalues]
    simp
  have hpos : 0 < ∏ i : Fin d, hg.1.eigenvalues i :=
    Finset.prod_pos fun i _ => hg.eigenvalues_pos i
  rw [hdet, Complex.ofReal_re]
  exact ⟨hpos, rfl⟩

lemma contDiffOn_fubiniStudyPotential {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) :
    ContDiffOn ℝ ∞ (fubiniStudyPotential a.lift) a.param.source := by
  have hliftC : ContDiffOn ℂ ∞ a.lift a.param.source :=
    a.analytic_lift.contDiffOn a.param.open_source.uniqueDiffOn
  have hliftR : ContDiffOn ℝ ∞ a.lift a.param.source :=
    hliftC.restrict_scalars ℝ
  have hsum : ContDiffOn ℝ ∞ (fun z => ∑ k : Fin (N + 1), Complex.normSq (a.lift z k))
      a.param.source := by
    refine ContDiffOn.sum fun k _ => ?_
    have hk : ContDiffOn ℝ ∞ (fun z => a.lift z k) a.param.source :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℂ) k).contDiff.comp_contDiffOn
        hliftR
    have hre : ContDiffOn ℝ ∞ (fun z => (a.lift z k).re) a.param.source :=
      Complex.reCLM.contDiff.comp_contDiffOn hk
    have him : ContDiffOn ℝ ∞ (fun z => (a.lift z k).im) a.param.source :=
      Complex.imCLM.contDiff.comp_contDiffOn hk
    have heq : (fun z => Complex.normSq (a.lift z k)) =
        fun z => (a.lift z k).re * (a.lift z k).re + (a.lift z k).im * (a.lift z k).im := by
      ext z; simp [Complex.normSq_apply]
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  refine hsum.log fun z hz => ?_
  have hne : a.lift z ≠ 0 := a.lift_ne_zero z hz
  have hex : ∃ k : Fin (N + 1), a.lift z k ≠ 0 := Function.ne_iff.mp hne
  rcases hex with ⟨k, hk⟩
  have hpos : 0 < ∑ j : Fin (N + 1), Complex.normSq (a.lift z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨k, Finset.mem_univ k, Complex.normSq_pos.mpr hk⟩
  exact ne_of_gt hpos

lemma contDiffOn_metric_entry {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => metric a z i j) a.param.source := by
  have hφ : ContDiffOn ℝ ∞ (fubiniStudyPotential a.lift) a.param.source :=
    contDiffOn_fubiniStudyPotential a
  have heval : ∀ v w : Coordinates d,
      ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z ![v, w])
        a.param.source := by
    intro v w
    intro z hz
    have hφz : ContDiffAt ℝ ∞ (fubiniStudyPotential a.lift) z :=
      hφ.contDiffAt (a.param.open_source.mem_nhds hz)
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (fubiniStudyPotential a.lift)) z :=
      hφz.fderiv_right (m := ∞) (by simp)
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (fubiniStudyPotential a.lift))) z :=
      h1.fderiv_right (m := ∞) (by simp)
    have h3 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ (fubiniStudyPotential a.lift)) y v) z :=
      h2.clm_apply contDiffAt_const
    have h4 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ (fubiniStudyPotential a.lift)) y v w) z :=
      h3.clm_apply contDiffAt_const
    have heq : (fun y => iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) y ![v, w]) =
        fun y => fderiv ℝ (fderiv ℝ (fubiniStudyPotential a.lift)) y v w := by
      ext y; simp [iteratedFDeriv_two_apply]
    rw [heq]
    exact h4.contDiffWithinAt
  have hx : ContDiffOn ℝ ∞
      (fun z => iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z ![Pi.single i 1, Pi.single j 1] +
        iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
          ![Complex.I • Pi.single i 1, Complex.I • Pi.single j 1]) a.param.source :=
    (heval _ _).add (heval _ _)
  have hy : ContDiffOn ℝ ∞
      (fun z => iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
          ![Complex.I • Pi.single i 1, Pi.single j 1] -
        iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
          ![Pi.single i 1, Complex.I • Pi.single j 1]) a.param.source :=
    (heval _ _).sub (heval _ _)
  have hxC : ContDiffOn ℝ ∞ (fun z => ((iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
      ![Pi.single i 1, Pi.single j 1] +
      iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
        ![Complex.I • Pi.single i 1, Complex.I • Pi.single j 1] : ℝ) : ℂ)) a.param.source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hx
  have hyC : ContDiffOn ℝ ∞ (fun z => ((iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
      ![Complex.I • Pi.single i 1, Pi.single j 1] -
      iteratedFDeriv ℝ 2 (fubiniStudyPotential a.lift) z
        ![Pi.single i 1, Complex.I • Pi.single j 1] : ℝ) : ℂ)) a.param.source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hy
  exact (hxC.add (contDiffOn_const.mul hyC)).div_const 4

lemma contDiffOn_neg_log_det {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) :
    ContDiffOn ℝ ∞ (fun z => -Real.log (metric a z).det.re) a.param.source := by
  have hdet : ContDiffOn ℝ ∞ (fun z => (metric a z).det) a.param.source := by
    have heq : (fun z => (metric a z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, metric a z (σ i) i := by
      ext z
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    have hprod : ∀ s : Finset (Fin d),
        ContDiffOn ℝ ∞ (fun z => ∏ i ∈ s, metric a z (σ i) i) a.param.source := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert k s hk ih =>
        have heq' : (fun z => ∏ i ∈ insert k s, metric a z (σ i) i) =
            fun z => metric a z (σ k) k * ∏ i ∈ s, metric a z (σ i) i := by
          ext z; exact Finset.prod_insert hk
        rw [heq']
        exact (contDiffOn_metric_entry a (σ k) k).mul ih
    exact hprod Finset.univ
  have hre : ContDiffOn ℝ ∞ (fun z => (metric a z).det.re) a.param.source :=
    Complex.reCLM.contDiff.comp_contDiffOn hdet
  refine (hre.log fun z hz => ?_).neg
  exact ne_of_gt (det_re_pos_of_posDef (posDef_of_positive (a.positive z hz))).1

lemma isOpen_coordinateDomain {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a b : ProjectiveChart X d) (f : Equiv.Perm X) (hf : Continuous f) :
    IsOpen (coordinateDomain a b f) := by
  have hcont : ContinuousOn (fun z => f (a.param z)) a.param.source :=
    hf.comp_continuousOn a.param.continuousOn
  exact hcont.isOpen_inter_preimage a.param.open_source b.param.open_target

lemma contDiffAt_jacobian_det {N d : ℕ} {X : Set (AmbientMatrix N)}
    {A : Set (ProjectiveChart X d)} {f : Equiv.Perm X}
    (hf : IsHolomorphicIsometry A f) {a b : ProjectiveChart X d}
    (ha : a ∈ A) (hb : b ∈ A) {z : Coordinates d} (hz : z ∈ coordinateDomain a b f) :
    ContDiffAt ℂ 2 (fun w => (jacobian (coordinateMap a b f) w).det) z ∧
      (jacobian (coordinateMap a b f) z).det ≠ 0 := by
  have hdom : IsOpen (coordinateDomain a b f) := isOpen_coordinateDomain a b f hf.1
  have han : AnalyticAt ℂ (coordinateMap a b f) z := (hf.2.2 a ha b hb).1 z hz
  have hcd : ContDiffAt ℂ ∞ (coordinateMap a b f) z := han.contDiffAt
  have hfd : ContDiffAt ℂ ∞ (fderiv ℂ (coordinateMap a b f)) z :=
    hcd.fderiv_right (m := ∞) (by simp)
  have hentry : ∀ i j : Fin d, ContDiffAt ℂ ∞ (fun w => jacobian (coordinateMap a b f) w i j) z := by
    intro i j
    have h1 : ContDiffAt ℂ ∞ (fun w => fderiv ℂ (coordinateMap a b f) w (Pi.single j 1)) z :=
      (ContinuousLinearMap.apply ℂ (Coordinates d) (Pi.single j 1 : Coordinates d)).contDiff.contDiffAt.comp z hfd
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).contDiff.contDiffAt.comp z h1
  have hdet_inf : ContDiffAt ℂ ∞ (fun w => (jacobian (coordinateMap a b f) w).det) z := by
    have heq : (fun w => (jacobian (coordinateMap a b f) w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin d, jacobian (coordinateMap a b f) w (σ i) i := by
      ext w
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    have hprod : ∀ s : Finset (Fin d),
        ContDiffAt ℂ ∞ (fun w => ∏ i ∈ s, jacobian (coordinateMap a b f) w (σ i) i) z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | insert k s hk ih =>
        have heq' : (fun w => ∏ i ∈ insert k s, jacobian (coordinateMap a b f) w (σ i) i) =
            fun w => jacobian (coordinateMap a b f) w (σ k) k *
              ∏ i ∈ s, jacobian (coordinateMap a b f) w (σ i) i := by
          ext w; exact Finset.prod_insert hk
        rw [heq']
        exact (hentry (σ k) k).mul ih
    exact hprod Finset.univ
  have hdet_ne : (jacobian (coordinateMap a b f) z).det ≠ 0 := by
    have hiso := (hf.2.2 a ha b hb).2 z hz
    have hdet_a : (metric a z).det ≠ 0 := by
      have hpos : 0 < (metric a z).det.re :=
        (det_re_pos_of_posDef (posDef_of_positive (a.positive z hz.1))).1
      intro h0
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    intro hJ0
    apply hdet_a
    rw [hiso, Matrix.det_mul, Matrix.det_mul, hJ0, mul_zero]
  exact ⟨hdet_inf.of_le (WithTop.coe_le_coe.mpr le_top), hdet_ne⟩

lemma ricci_pullback {N d : ℕ} {X : Set (AmbientMatrix N)}
    {A : Set (ProjectiveChart X d)} {f : Equiv.Perm X}
    (hf : IsHolomorphicIsometry A f) {a b : ProjectiveChart X d}
    (ha : a ∈ A) (hb : b ∈ A) {z : Coordinates d} (hz : z ∈ coordinateDomain a b f) :
    ricci a z =
      (jacobian (coordinateMap a b f) z).conjTranspose *
        ricci b (coordinateMap a b f z) * jacobian (coordinateMap a b f) z := by
  set F := coordinateMap a b f
  set U := coordinateDomain a b f
  have hU : IsOpen U := isOpen_coordinateDomain a b f hf.1
  have hF_an : AnalyticAt ℂ F z := (hf.2.2 a ha b hb).1 z hz
  have hF_cd : ContDiffAt ℂ 2 F z := hF_an.contDiffAt.of_le le_top
  have hFz_mem : F z ∈ b.param.source := b.param.map_target hz.2
  have hu_cd : ContDiffAt ℝ 2 (fun w => -Real.log (metric b w).det.re) (F z) :=
    ((contDiffOn_neg_log_det b).contDiffAt (b.param.open_source.mem_nhds hFz_mem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hdetJ := contDiffAt_jacobian_det hf ha hb hz
  have hlogJ_cd : ContDiffAt ℝ 2
      (fun w => Real.log (Complex.normSq (jacobian F w).det)) z := by
    have h1 : ContDiffAt ℝ 2 (fun w => (jacobian F w).det) z := hdetJ.1.restrict_scalars ℝ
    exact (contDiffAt_log_normSq (jacobian F z).det hdetJ.2).comp z h1
  have hev : (fun w => -Real.log (metric a w).det.re) =ᶠ[𝓝 z]
      fun w => (-Real.log (metric b (F w)).det.re) +
        (-(Real.log (Complex.normSq (jacobian F w).det))) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    have hiso := (hf.2.2 a ha b hb).2 w hw
    have hFw_mem : F w ∈ b.param.source := b.param.map_target hw.2
    have hpa := det_re_pos_of_posDef (posDef_of_positive (a.positive w hw.1))
    have hpb := det_re_pos_of_posDef (posDef_of_positive (b.positive (F w) hFw_mem))
    have hdet_eq : (metric a w).det =
        ((Complex.normSq (jacobian F w).det : ℝ) : ℂ) * (metric b (F w)).det := by
      rw [hiso, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      rw [mul_comm _ (metric b (F w)).det, mul_assoc, mul_comm (metric b (F w)).det]
      congr 1
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    have hre_eq : (metric a w).det.re =
        Complex.normSq (jacobian F w).det * (metric b (F w)).det.re := by
      have := congrArg Complex.re hdet_eq
      simpa [← hpb.2] using this
    have hns_pos : 0 < Complex.normSq (jacobian F w).det := by
      have hne : (jacobian F w).det ≠ 0 := (contDiffAt_jacobian_det hf ha hb hw).2
      exact Complex.normSq_pos.mpr hne
    have hpb1 : 0 < (metric b (F w)).det.re := hpb.1
    rw [hre_eq, Real.log_mul (ne_of_gt hns_pos) (ne_of_gt hpb1)]
    ring
  have hcomp : ContDiffAt ℝ 2 (fun w => -Real.log (metric b (F w)).det.re) z :=
    hu_cd.comp z (hF_cd.restrict_scalars ℝ)
  have hzero : mixedHessian (fun x => -Real.log (Complex.normSq (jacobian F x).det)) z = 0 := by
    rw [mixedHessian_neg, mixedHessian_log_normSq_holomorphic hdetJ.1 hdetJ.2, neg_zero]
  rw [ricci, mixedHessian_congr_nhds hev, mixedHessian_add hcomp hlogJ_cd.neg, hzero, add_zero]
  change mixedHessian ((fun w => -Real.log (metric b w).det.re) ∘ F) z =
    (jacobian F z)ᴴ * mixedHessian (fun w => -Real.log (metric b w).det.re) (F z) * jacobian F z
  exact mixedHessian_comp_holomorphic hF_cd hu_cd

end Geometry

section Schur

lemma exists_real_eigenvalue_pair {d : ℕ} (hd : 0 < d)
    {G R : Matrix (Fin d) (Fin d) ℂ} (hG : G.PosDef) (hR : R.IsHermitian) :
    ∃ c : ℝ, ∃ v : Coordinates d, v ≠ 0 ∧ R.mulVec v = (c : ℂ) • G.mulVec v := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hG.1.eigenvectorUnitary.2).2
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hG.1.eigenvectorUnitary.2).1
  set D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hG.1.eigenvalues i) : ℝ) : ℂ))
  set Dinv : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => (((Real.sqrt (hG.1.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, Matrix.diagonal_apply_ne, h, Ne.symm h]
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Dinv]
    · simp [Dinv, Matrix.diagonal_apply_ne, h, Ne.symm h]
  have hD_sq : D * D = Matrix.diagonal (fun i => (hG.1.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hG.eigenvalues_pos i))]
  have hD_inv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hsq : Real.sqrt (hG.1.eigenvalues i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hG.eigenvalues_pos i))
      simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsq)]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
  have hDinv_D : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      have hsq : Real.sqrt (hG.1.eigenvalues i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hG.eigenvalues_pos i))
      simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsq)]
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]
  set P : Matrix (Fin d) (Fin d) ℂ := U * D
  set Pinv : Matrix (Fin d) (Fin d) ℂ := Dinv * Uᴴ
  have hP_Pinv : P * Pinv = 1 := by
    calc P * Pinv = U * (D * Dinv) * Uᴴ := by simp [P, Pinv, Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hD_inv, Matrix.mul_one]
      _ = 1 := hU_mul
  have hPinv_P : Pinv * P = 1 := by
    calc Pinv * P = Dinv * (Uᴴ * U) * D := by simp [P, Pinv, Matrix.mul_assoc]
      _ = Dinv * D := by rw [hU_mul', Matrix.mul_one]
      _ = 1 := hDinv_D
  have hG_eq : G = P * Pᴴ := by
    have hspec := hG.1.spectral_theorem
    calc G = U * Matrix.diagonal (RCLike.ofReal ∘ hG.1.eigenvalues) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.mul_assoc] using hspec
      _ = U * (D * D) * Uᴴ := by
          congr 2; ext i j
          by_cases h : i = j
          · subst h; simp [hD_sq]
          · simp [hD_sq, Matrix.diagonal_apply_ne, h]
      _ = (U * D) * (Dᴴ * Uᴴ) := by rw [hD_herm]; simp [Matrix.mul_assoc]
      _ = P * Pᴴ := by simp [P, Matrix.conjTranspose_mul]
  set M : Matrix (Fin d) (Fin d) ℂ := Pinv * R * Pinvᴴ
  have hM : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq,
      Matrix.mul_assoc]
  set i0 : Fin d := ⟨0, hd⟩
  set c : ℝ := hM.eigenvalues i0
  set w₀ : Coordinates d := ⇑(hM.eigenvectorBasis i0)
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hnorm := hM.eigenvectorBasis.orthonormal.1 i0
    have hw0 : hM.eigenvectorBasis i0 = 0 := by
      ext j; exact congrFun h0 j
    rw [hw0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hMw₀ : M.mulVec w₀ = (c : ℂ) • w₀ := by
    simpa [w₀, c, RCLike.ofReal_real_eq_id] using hM.mulVec_eigenvectorBasis i0
  set v₀ : Coordinates d := Pinvᴴ.mulVec w₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    apply hw₀_ne
    have h1 : Pᴴ.mulVec v₀ = w₀ := by
      rw [show Pᴴ.mulVec v₀ = (Pᴴ * Pinvᴴ).mulVec w₀ from Matrix.mulVec_mulVec _ _ _,
        ← Matrix.conjTranspose_mul, hPinv_P, Matrix.conjTranspose_one, Matrix.one_mulVec]
    rw [← h1, hv0, Matrix.mulVec_zero]
  have hR_eq : R = P * M * Pᴴ := by
    symm
    calc P * M * Pᴴ = (P * Pinv) * R * (Pinvᴴ * Pᴴ) := by simp [M, Matrix.mul_assoc]
      _ = (P * Pinv) * R * (P * Pinv)ᴴ := by rw [← Matrix.conjTranspose_mul]
      _ = R := by rw [hP_Pinv, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  refine ⟨c, v₀, hv₀_ne, ?_⟩
  have hPv : Pᴴ.mulVec v₀ = w₀ := by
    rw [show Pᴴ.mulVec v₀ = (Pᴴ * Pinvᴴ).mulVec w₀ from Matrix.mulVec_mulVec _ _ _,
      ← Matrix.conjTranspose_mul, hPinv_P, Matrix.conjTranspose_one, Matrix.one_mulVec]
  calc R.mulVec v₀ = (P * M * Pᴴ).mulVec v₀ := by rw [hR_eq]
    _ = P.mulVec (M.mulVec (Pᴴ.mulVec v₀)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = P.mulVec ((c : ℂ) • w₀) := by rw [hPv, hMw₀]
    _ = (c : ℂ) • P.mulVec w₀ := Matrix.mulVec_smul P (c : ℂ) w₀
    _ = (c : ℂ) • (P * Pᴴ).mulVec v₀ := by rw [← hPv, Matrix.mulVec_mulVec]
    _ = (c : ℂ) • G.mulVec v₀ := by rw [← hG_eq]

lemma ricci_eq_smul_metric_at_base {N d : ℕ} {X : Set (AmbientMatrix N)}
    {A : Set (ProjectiveChart X d)} (hd : 0 < d) (pair : StandardPair A) :
    ∃ c : ℝ, ricci pair.baseChart pair.baseCoord =
      (c : ℂ) • metric pair.baseChart pair.baseCoord := by
  set a₀ := pair.baseChart
  set z₀ := pair.baseCoord
  set G₀ := metric a₀ z₀
  set R₀ := ricci a₀ z₀
  have hG₀ : G₀.PosDef := posDef_of_positive (a₀.positive z₀ pair.baseCoord_mem)
  have hR₀ : R₀.IsHermitian := by
    have hcd : ContDiffAt ℝ 2 (fun z => -Real.log (metric a₀ z).det.re) z₀ :=
      ((contDiffOn_neg_log_det a₀).contDiffAt
        (a₀.param.open_source.mem_nhds pair.baseCoord_mem)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact mixedHessian_isHermitian hcd
  obtain ⟨c, v₀, hv₀_ne, hv₀_eq⟩ := exists_real_eigenvalue_pair hd hG₀ hR₀
  let W : Submodule ℝ (Coordinates d) :=
    { carrier := {v : Coordinates d | R₀.mulVec v = (c : ℂ) • G₀.mulVec v}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy, smul_add]
      zero_mem' := by simp
      smul_mem' := fun r {x} hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [← Complex.coe_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, smul_comm] }
  have hW_inv : ∀ u, pair.action u (a₀.param z₀) = a₀.param z₀ →
      ∀ v ∈ W, fderiv ℂ (coordinateMap a₀ a₀ (pair.action u)) z₀ v ∈ W := by
    intro u hu v hv
    have hz_dom : z₀ ∈ coordinateDomain a₀ a₀ (pair.action u) := by
      refine ⟨pair.baseCoord_mem, ?_⟩
      rw [hu]
      exact a₀.param.map_source pair.baseCoord_mem
    have hmap : coordinateMap a₀ a₀ (pair.action u) z₀ = z₀ := by
      change a₀.param.symm (pair.action u (a₀.param z₀)) = z₀
      rw [hu]
      exact a₀.param.left_inv pair.baseCoord_mem
    set J := jacobian (coordinateMap a₀ a₀ (pair.action u)) z₀
    have hG_inv : G₀ = Jᴴ * G₀ * J := by
      have h := ((pair.isometric u).2.2 a₀ pair.baseChart_mem a₀ pair.baseChart_mem).2 z₀ hz_dom
      change G₀ = Jᴴ * metric a₀ (coordinateMap a₀ a₀ (pair.action u) z₀) * J at h
      rw [hmap] at h
      exact h
    have hR_inv : R₀ = Jᴴ * R₀ * J := by
      have h := ricci_pullback (pair.isometric u) pair.baseChart_mem pair.baseChart_mem hz_dom
      change R₀ = Jᴴ * ricci a₀ (coordinateMap a₀ a₀ (pair.action u) z₀) * J at h
      rw [hmap] at h
      exact h
    have hdetJ : J.det ≠ 0 :=
      (contDiffAt_jacobian_det (pair.isometric u) pair.baseChart_mem pair.baseChart_mem hz_dom).2
    have hdetJ_conj : IsUnit Jᴴ.det := by
      rw [Matrix.det_conjTranspose]
      exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdetJ)
    change R₀.mulVec (fderiv ℂ (coordinateMap a₀ a₀ (pair.action u)) z₀ v) =
      (c : ℂ) • G₀.mulVec (fderiv ℂ (coordinateMap a₀ a₀ (pair.action u)) z₀ v)
    rw [fderiv_eq_jacobian_mulVec]
    have hmul : Jᴴ.mulVec (R₀.mulVec (J.mulVec v)) =
        Jᴴ.mulVec ((c : ℂ) • G₀.mulVec (J.mulVec v)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hR_inv, ← hG_inv]
      exact hv
    have hcancel : (Jᴴ⁻¹ * Jᴴ).mulVec (R₀.mulVec (J.mulVec v)) =
        (Jᴴ⁻¹ * Jᴴ).mulVec ((c : ℂ) • G₀.mulVec (J.mulVec v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul]
    rw [Matrix.nonsing_inv_mul _ hdetJ_conj, Matrix.one_mulVec, Matrix.one_mulVec] at hcancel
    exact hcancel
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have : v₀ ∈ W := hv₀_eq
    rw [hbot, Submodule.mem_bot] at this
    exact hv₀_ne this
  have hW_top : W = ⊤ := (pair.irreducible_isotropy W hW_inv).resolve_left hW_ne_bot
  refine ⟨c, ?_⟩
  ext i j
  have hv : Pi.single j (1 : ℂ) ∈ W := by rw [hW_top]; trivial
  have hcol := congrFun hv i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.smul_apply] using hcol

end Schur

end OMA.P_mo_222175

open OMA.P_mo_222175

theorem OMA.solution : type_of% @OMA.S_mo_222175.main := by
  intro N d X A hd hX _ _ cover pair
  obtain ⟨c, hc⟩ := ricci_eq_smul_metric_at_base hd pair
  refine ⟨c, fun a ha => ?_⟩
  refine ⟨⟨fubiniStudyPotential a.lift, contDiffOn_fubiniStudyPotential a, fun z _ => rfl⟩, ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := pair.transitive (a.param z) (pair.baseChart.param pair.baseCoord)
  have hz_dom : z ∈ coordinateDomain a pair.baseChart (pair.action u) := by
    refine ⟨hz, ?_⟩
    rw [hu]
    exact pair.baseChart.param.map_source pair.baseCoord_mem
  have hmap : coordinateMap a pair.baseChart (pair.action u) z = pair.baseCoord := by
    simp only [coordinateMap, hu, pair.baseChart.param.left_inv pair.baseCoord_mem]
  have hG := ((pair.isometric u).2.2 a ha pair.baseChart pair.baseChart_mem).2 z hz_dom
  have hR := ricci_pullback (pair.isometric u) ha pair.baseChart_mem hz_dom
  rw [hmap] at hG hR
  rw [hR, hc, Matrix.mul_smul, Matrix.smul_mul, ← hG]

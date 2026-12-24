import OMAReductions.R_arxiv_2210_05851_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 (2D Carleson-Sjolin / Hormander Oscillatory Integral Theorem)

We prove `OMA.R_arxiv_2210_05851_R1.H1`: for every smooth phase `φ` and compactly
supported smooth amplitude `a` on `unitDomain 1` satisfying the mixed-rank condition
(H1) and nonvanishing curvature condition (H2) on `tsupport a`, and every `q > 4`,
there exists `C > 0` such that for all `N >= 1` and all measurable `f` with `‖f‖ <= 1`,
`‖oscillatory φ a N f‖_{L^q(R^2)} <= C * N^(-2/q)`.

Proof structure:
1. Measure-preserving Euclidean identifications for `Space 1` and rotated `Space 2`.
2. Elementary two-step Mean Value identity for 4-point phase differences.
3. Three-fold 1D integration by parts along a constant nonstationary direction.
4. Uniform cubic decay bound for the 2D squared oscillatory kernel `kernel2D`.
5. Bounded-interval 1D rational integrals and 4D dyadic kernel integral bounds.
6. Localized Carleson-Sjolin estimate via change of variables `(z1, z2) -> (zb, h)`,
   dyadic decomposition in `h`, `L^2` and `L^infty` estimates on each dyadic block,
   `L^2-L^infty` interpolation to `L^{q/2}`, and convergent geometric summation.
7. Extraction of local dual-basis charts from (H2) via Schwarz symmetry and
   globalization via a finite smooth partition of unity on compact `tsupport a`.
-/

namespace OMA.Proof_arxiv_2210_05851_R1_H1

open MeasureTheory Set
open scoped ContDiff ENNReal BigOperators
open OMA.S_arxiv_2210_05851
  (Space Domain unitDomain coordDeriv normal frequencyHessian along oscillatory)

/-! ## Section 1: Euclidean coordinate identifications and measure-preserving maps -/

noncomputable def toSpace1Equiv : ℝ ≃ₗᵢ[ℝ] Space 1 where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  invFun z := z 0
  map_add' x y := by
    ext i
    fin_cases i
    rfl
  map_smul' c x := by
    ext i
    fin_cases i
    rfl
  left_inv x := rfl
  right_inv z := by
    ext i
    fin_cases i
    rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

lemma measurePreserving_toSpace1 :
    MeasurePreserving (toSpace1Equiv : ℝ → Space 1) volume volume :=
  toSpace1Equiv.measurePreserving

lemma oscillatory_eq_real_integral (φ a : Domain 1 → ℝ) (N : ℝ)
    (f : Space 1 → ℂ) (x : Space 2) :
    oscillatory φ a N f x =
      ∫ t : ℝ, Complex.exp (Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv t) : ℂ)) *
        f (toSpace1Equiv t) * (a (x, toSpace1Equiv t) : ℂ) := by
  unfold oscillatory
  have hmp : MeasurePreserving toSpace1Equiv.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_toSpace1
  exact (hmp.integral_comp' (fun z =>
    Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ))).symm

noncomputable def perpVec (e : Space 2) : Space 2 :=
  WithLp.toLp 2 ![-(e 1), e 0]

lemma norm_sq_space2 (v : Space 2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_withLp2_prod (p : WithLp 2 (ℝ × ℝ)) :
    ‖p‖ ^ 2 = (WithLp.ofLp p).1 ^ 2 + (WithLp.ofLp p).2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp [sq]

noncomputable def orthoEquiv (e : Space 2) (he : ‖e‖ = 1) :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Space 2 where
  toFun p := (WithLp.ofLp p).1 • e + (WithLp.ofLp p).2 • perpVec e
  invFun x := WithLp.toLp 2 (inner ℝ e x, inner ℝ (perpVec e) x)
  map_add' p q := by
    ext i
    simp [add_smul]
    ring
  map_smul' c p := by
    ext i
    simp [mul_smul, smul_add]
  left_inv p := by
    have he2 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
      have h := norm_sq_space2 e
      rw [he, one_pow] at h
      exact h.symm
    apply WithLp.ofLp_injective
    ext
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      calc (p.ofLp.1 * e 0 + p.ofLp.2 * -e 1) * e 0 + (p.ofLp.1 * e 1 + p.ofLp.2 * e 0) * e 1
          = p.ofLp.1 * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
        _ = p.ofLp.1 := by rw [he2, mul_one]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      calc (p.ofLp.1 * e 0 + p.ofLp.2 * -e 1) * -e 1 + (p.ofLp.1 * e 1 + p.ofLp.2 * e 0) * e 0
          = p.ofLp.2 * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
        _ = p.ofLp.2 := by rw [he2, mul_one]
  right_inv x := by
    have he2 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
      have h := norm_sq_space2 e
      rw [he, one_pow] at h
      exact h.symm
    ext i
    fin_cases i
    · change (inner ℝ e x) * e 0 + (inner ℝ (perpVec e) x) * (perpVec e 0) = x 0
      simp only [PiLp.inner_apply, Fin.sum_univ_two, perpVec, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      calc (x 0 * e 0 + x 1 * e 1) * e 0 + (x 0 * -e 1 + x 1 * e 0) * -e 1
          = x 0 * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
        _ = x 0 := by rw [he2, mul_one]
    · change (inner ℝ e x) * e 1 + (inner ℝ (perpVec e) x) * (perpVec e 1) = x 1
      simp only [PiLp.inner_apply, Fin.sum_univ_two, perpVec, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      calc (x 0 * e 0 + x 1 * e 1) * e 1 + (x 0 * -e 1 + x 1 * e 0) * e 0
          = x 1 * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
        _ = x 1 := by rw [he2, mul_one]
  norm_map' p := by
    have he2 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
      have h := norm_sq_space2 e
      rw [he, one_pow] at h
      exact h.symm
    have hsq : ‖(WithLp.ofLp p).1 • e + (WithLp.ofLp p).2 • perpVec e‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_space2, norm_sq_withLp2_prod]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (p.ofLp.1 * e 0 + p.ofLp.2 * -e 1) ^ 2 + (p.ofLp.1 * e 1 + p.ofLp.2 * e 0) ^ 2
          = (p.ofLp.1 ^ 2 + p.ofLp.2 ^ 2) * ((e 0) ^ 2 + (e 1) ^ 2) := by ring
        _ = p.ofLp.1 ^ 2 + p.ofLp.2 ^ 2 := by rw [he2, mul_one]
    change ‖(WithLp.ofLp p).1 • e + (WithLp.ofLp p).2 • perpVec e‖ = ‖p‖
    nlinarith [norm_nonneg ((WithLp.ofLp p).1 • e + (WithLp.ofLp p).2 • perpVec e), norm_nonneg p]

lemma integral_space2_eq_iterated (x0 e : Space 2) (he : ‖e‖ = 1)
    {F : Space 2 → ℂ} (hF : Integrable F volume) :
    ∫ x : Space 2, F x =
      ∫ s : ℝ, ∫ t : ℝ, F (x0 + t • e + s • perpVec e) := by
  have h1 : ∫ x : Space 2, F x = ∫ x : Space 2, F (x0 + x) :=
    (integral_add_left_eq_self F x0).symm
  have hmp1 : MeasurePreserving (orthoEquiv e he).toHomeomorph.toMeasurableEquiv volume volume :=
    (orthoEquiv e he).measurePreserving
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (ℝ × ℝ)) volume volume :=
    WithLp.volume_preserving_toLp ℝ ℝ
  have hmp : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans (orthoEquiv e he).toHomeomorph.toMeasurableEquiv)
      volume volume :=
    hmp1.comp hmp2
  have hF_shift : Integrable (fun x : Space 2 => F (x0 + x)) volume :=
    hF.comp_add_left x0
  have hF_prod : Integrable (fun p : ℝ × ℝ => F (x0 + p.1 • e + p.2 • perpVec e))
      (volume.prod volume) := by
    have hcomp := (hmp.integrable_comp_emb
      ((MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans
        (orthoEquiv e he).toHomeomorph.toMeasurableEquiv).measurableEmbedding).mpr hF_shift
    refine hcomp.congr (ae_of_all _ fun p => ?_)
    simp [orthoEquiv, add_assoc]
  rw [h1, ← hmp.integral_comp' (fun x => F (x0 + x))]
  have hfun : (fun p : ℝ × ℝ => F (x0 + orthoEquiv e he (WithLp.toLp 2 p))) =
      fun p : ℝ × ℝ => F (x0 + p.1 • e + p.2 • perpVec e) := by
    funext p
    simp [orthoEquiv, add_assoc]
  change ∫ p : ℝ × ℝ, F (x0 + orthoEquiv e he (WithLp.toLp 2 p)) ∂(volume.prod volume) = _
  rw [hfun]
  exact integral_prod_symm _ hF_prod

/-! ## Section 2: Elementary 1D two-step Mean Value identity and phase bounds -/

lemma two_step_diff_identity {t0 δ : ℝ} (hδ : 0 < δ)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f' (f'' t) t)
    {zb wb hz hw : ℝ}
    (hzb : |zb - t0| ≤ δ) (hwb : |wb - t0| ≤ δ)
    (hhz0 : 0 ≤ hz) (hhz : hz ≤ δ) (hhw0 : 0 ≤ hw) (hhw : hw ≤ δ) :
    ∃ ξ ∈ Icc (t0 - δ) (t0 + δ), ∃ ζ ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
      f (zb + hz) + f (zb - hz) - f (wb + hw) - f (wb - hw) =
        (f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2) := by
  have hzb_mem : zb ∈ Icc (t0 - δ) (t0 + δ) := by
    rw [abs_le] at hzb
    exact ⟨by linarith, by linarith⟩
  have hwb_mem : wb ∈ Icc (t0 - δ) (t0 + δ) := by
    rw [abs_le] at hwb
    exact ⟨by linarith, by linarith⟩
  have hstep1 : ∃ ξ ∈ Icc (t0 - δ) (t0 + δ),
      (f (zb + hz) + f (zb - hz)) - (f (wb + hz) + f (wb - hz)) =
        (f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) := by
    by_cases heq : zb = wb
    · refine ⟨wb, hwb_mem, ?_⟩
      simp [heq]
    · set a := min wb zb
      set b := max wb zb
      have hab : a < b := min_lt_max.mpr (Ne.symm heq)
      have hsub : Icc a b ⊆ Icc (t0 - δ) (t0 + δ) := by
        intro u hu
        exact ⟨le_trans (le_min hwb_mem.1 hzb_mem.1) hu.1,
          le_trans hu.2 (max_le hwb_mem.2 hzb_mem.2)⟩
      have hderiv : ∀ u ∈ Icc a b,
          HasDerivAt (fun x => f (x + hz) + f (x - hz)) (f' (u + hz) + f' (u - hz)) u := by
        intro u hu
        have hu' := hsub hu
        have hplus : u + hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
          ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        have hminus : u - hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
          ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        have hd1 : HasDerivAt (fun x => f (x + hz)) (f' (u + hz)) u :=
          (hf (u + hz) hplus).comp_add_const u hz
        have hd2 : HasDerivAt (fun x => f (x - hz)) (f' (u - hz)) u :=
          (hf (u - hz) hminus).comp_sub_const u hz
        exact hd1.add hd2
      have hcont : ContinuousOn (fun x => f (x + hz) + f (x - hz)) (Icc a b) :=
        fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
        (fun x => f (x + hz) + f (x - hz)) (fun x => f' (x + hz) + f' (x - hz))
        hab hcont (fun u hu => hderiv u (Ioo_subset_Icc_self hu))
      refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ_mem), ?_⟩
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hmul : (f' (ξ + hz) + f' (ξ - hz)) * (b - a) =
          (f (b + hz) + f (b - hz)) - (f (a + hz) + f (a - hz)) := by
        rw [hξ_eq, div_mul_cancel₀ _ hne]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have ha : a = zb := min_eq_right hlt.le
        have hb : b = wb := max_eq_left hlt.le
        rw [ha, hb] at hmul
        linarith
      · have ha : a = wb := min_eq_left hgt.le
        have hb : b = zb := max_eq_right hgt.le
        rw [ha, hb] at hmul
        linarith
  have hstep2 : ∃ ζ ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
      (f (wb + hz) + f (wb - hz)) - (f (wb + hw) + f (wb - hw)) =
        f'' ζ * (hz ^ 2 - hw ^ 2) := by
    by_cases heq : hz = hw
    · refine ⟨wb, ⟨by linarith [hwb_mem.1], by linarith [hwb_mem.2]⟩, ?_⟩
      simp [heq]
    · set a := min hw hz
      set b := max hw hz
      have hab : a < b := min_lt_max.mpr (Ne.symm heq)
      have ha0 : 0 ≤ a := le_min hhw0 hhz0
      have hbδ : b ≤ δ := max_le hhw hhz
      have hF2_deriv : ∀ h ∈ Icc a b,
          HasDerivAt (fun x => f (wb + x) + f (wb - x)) (f' (wb + h) - f' (wb - h)) h := by
        intro h hh
        have hplus : wb + h ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
          ⟨by linarith [hwb_mem.1, hh.1], by linarith [hwb_mem.2, hh.2]⟩
        have hminus : wb - h ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
          ⟨by linarith [hwb_mem.1, hh.2], by linarith [hwb_mem.2, hh.1]⟩
        have hd1 : HasDerivAt (fun x => f (wb + x)) (f' (wb + h)) h :=
          (hf (wb + h) hplus).comp_const_add wb h
        have hd2 : HasDerivAt (fun x => f (wb - x)) (-(f' (wb - h))) h :=
          (hf (wb - h) hminus).comp_const_sub wb h
        exact (hd1.add hd2).congr_deriv (by ring)
      have hF2_cont : ContinuousOn (fun x => f (wb + x) + f (wb - x)) (Icc a b) :=
        fun h hh => (hF2_deriv h hh).continuousAt.continuousWithinAt
      have hG_deriv : ∀ h ∈ Icc a b, HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
        intro h _
        simpa using hasDerivAt_pow 2 h
      have hG_cont : ContinuousOn (fun x : ℝ => x ^ 2) (Icc a b) :=
        (continuous_pow 2).continuousOn
      obtain ⟨η, hη_mem, hη_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (fun x => f (wb + x) + f (wb - x)) (fun h => f' (wb + h) - f' (wb - h))
        hab hF2_cont (fun h hh => hF2_deriv h (Ioo_subset_Icc_self hh))
        (fun x : ℝ => x ^ 2) (fun h => 2 * h)
        hG_cont (fun h hh => hG_deriv h (Ioo_subset_Icc_self hh))
      have hη_pos : 0 < η := lt_of_le_of_lt ha0 hη_mem.1
      have hη_le : η ≤ δ := le_trans hη_mem.2.le hbδ
      have hlt_w : wb - η < wb + η := by linarith
      have hsub_w : Icc (wb - η) (wb + η) ⊆ Icc (t0 - 2 * δ) (t0 + 2 * δ) := by
        intro u hu
        exact ⟨by linarith [hwb_mem.1, hu.1], by linarith [hwb_mem.2, hu.2]⟩
      have hf'_cont : ContinuousOn f' (Icc (wb - η) (wb + η)) :=
        fun u hu => (hf' u (hsub_w hu)).continuousAt.continuousWithinAt
      obtain ⟨ζ, hζ_mem, hζ_eq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt_w hf'_cont
        (fun u hu => hf' u (hsub_w (Ioo_subset_Icc_self hu)))
      refine ⟨ζ, hsub_w (Ioo_subset_Icc_self hζ_mem), ?_⟩
      have h2η_ne : 2 * η ≠ 0 := by linarith
      have hdiff_f' : f' (wb + η) - f' (wb - η) = f'' ζ * (2 * η) := by
        have hlen : (wb + η) - (wb - η) = 2 * η := by ring
        rw [hlen] at hζ_eq
        rw [hζ_eq, div_mul_cancel₀ _ h2η_ne]
      rw [hdiff_f'] at hη_eq
      have hcancel : (f (wb + b) + f (wb - b)) - (f (wb + a) + f (wb - a)) =
          f'' ζ * (b ^ 2 - a ^ 2) := by
        apply mul_right_cancel₀ h2η_ne
        linarith
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have ha : a = hz := min_eq_right hlt.le
        have hb : b = hw := max_eq_left hlt.le
        rw [ha, hb] at hcancel
        linarith
      · have ha : a = hw := min_eq_left hgt.le
        have hb : b = hz := max_eq_right hgt.le
        rw [ha, hb] at hcancel
        linarith
  obtain ⟨ξ, hξ, h1⟩ := hstep1
  obtain ⟨ζ, hζ, h2⟩ := hstep2
  exact ⟨ξ, hξ, ζ, hζ, by linarith⟩

lemma two_step_diff_abs_le {t0 δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f' (f'' t) t)
    (h1 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), |f' t| ≤ M)
    (h2 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), |f'' t| ≤ M)
    {zb wb hz hw : ℝ}
    (hzb : |zb - t0| ≤ δ) (hwb : |wb - t0| ≤ δ)
    (hhz0 : 0 ≤ hz) (hhz : hz ≤ δ) (hhw0 : 0 ≤ hw) (hhw : hw ≤ δ) :
    |f (zb + hz) + f (zb - hz) - f (wb + hw) - f (wb - hw)| ≤
      2 * M * (|zb - wb| + |hz ^ 2 - hw ^ 2|) := by
  obtain ⟨ξ, hξ, ζ, hζ, heq⟩ :=
    two_step_diff_identity hδ hf hf' hzb hwb hhz0 hhz hhw0 hhw
  rw [heq]
  have hp : ξ + hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hm : ξ - hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hb1 : |f' (ξ + hz) + f' (ξ - hz)| ≤ 2 * M := by
    calc |f' (ξ + hz) + f' (ξ - hz)| ≤ |f' (ξ + hz)| + |f' (ξ - hz)| := abs_add_le _ _
      _ ≤ M + M := add_le_add (h1 _ hp) (h1 _ hm)
      _ = 2 * M := by ring
  have hb2 : |f'' ζ| ≤ M := h2 _ hζ
  calc |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2)|
      ≤ |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)| + |f'' ζ * (hz ^ 2 - hw ^ 2)| :=
        abs_add_le _ _
    _ = |f' (ξ + hz) + f' (ξ - hz)| * |zb - wb| + |f'' ζ| * |hz ^ 2 - hw ^ 2| := by
        rw [abs_mul, abs_mul]
    _ ≤ (2 * M) * |zb - wb| + M * |hz ^ 2 - hw ^ 2| := by
        gcongr
    _ ≤ 2 * M * (|zb - wb| + |hz ^ 2 - hw ^ 2|) := by
        nlinarith [abs_nonneg (hz ^ 2 - hw ^ 2)]

lemma two_step_diff_lower_case1 {t0 δ : ℝ} (hδ : 0 < δ)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f' (f'' t) t)
    (h1 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), (9 : ℝ) / 10 ≤ f' t)
    (h2 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), |f'' t| ≤ (1 : ℝ) / 10)
    {zb wb hz hw : ℝ}
    (hzb : |zb - t0| ≤ δ) (hwb : |wb - t0| ≤ δ)
    (hhz0 : 0 ≤ hz) (hhz : hz ≤ δ) (hhw0 : 0 ≤ hw) (hhw : hw ≤ δ)
    (hdom : (1 : ℝ) / 2 * |hz ^ 2 - hw ^ 2| ≤ |zb - wb|) :
    (1 : ℝ) / 2 * (|zb - wb| + |hz ^ 2 - hw ^ 2|) ≤
      |f (zb + hz) + f (zb - hz) - f (wb + hw) - f (wb - hw)| := by
  obtain ⟨ξ, hξ, ζ, hζ, heq⟩ :=
    two_step_diff_identity hδ hf hf' hzb hwb hhz0 hhz hhw0 hhw
  rw [heq]
  have hp : ξ + hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hm : ξ - hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have ha_ge : (18 : ℝ) / 10 ≤ f' (ξ + hz) + f' (ξ - hz) := by
    linarith [h1 _ hp, h1 _ hm]
  have ha_pos : 0 < f' (ξ + hz) + f' (ξ - hz) := by linarith
  have hterm1 : (18 : ℝ) / 10 * |zb - wb| ≤ |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)| := by
    rw [abs_mul, abs_of_pos ha_pos]
    exact mul_le_mul_of_nonneg_right ha_ge (abs_nonneg _)
  have hterm2 : |f'' ζ * (hz ^ 2 - hw ^ 2)| ≤ (1 : ℝ) / 10 * |hz ^ 2 - hw ^ 2| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h2 _ hζ) (abs_nonneg _)
  have hrev : |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)| - |f'' ζ * (hz ^ 2 - hw ^ 2)| ≤
      |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2)| := by
    have htri := abs_add_le
      ((f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2))
      (-(f'' ζ * (hz ^ 2 - hw ^ 2)))
    simp only [add_neg_cancel_right, abs_neg] at htri
    linarith
  linarith [abs_nonneg (zb - wb), abs_nonneg (hz ^ 2 - hw ^ 2)]

lemma two_step_diff_lower_case2 {t0 δ : ℝ} (hδ : 0 < δ)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), HasDerivAt f' (f'' t) t)
    (h1 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), |f' t| ≤ (1 : ℝ) / 10)
    (h2 : ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ), (9 : ℝ) / 10 ≤ f'' t)
    {zb wb hz hw : ℝ}
    (hzb : |zb - t0| ≤ δ) (hwb : |wb - t0| ≤ δ)
    (hhz0 : 0 ≤ hz) (hhz : hz ≤ δ) (hhw0 : 0 ≤ hw) (hhw : hw ≤ δ)
    (hdom : |zb - wb| ≤ (1 : ℝ) / 2 * |hz ^ 2 - hw ^ 2|) :
    (1 : ℝ) / 2 * (|zb - wb| + |hz ^ 2 - hw ^ 2|) ≤
      |f (zb + hz) + f (zb - hz) - f (wb + hw) - f (wb - hw)| := by
  obtain ⟨ξ, hξ, ζ, hζ, heq⟩ :=
    two_step_diff_identity hδ hf hf' hzb hwb hhz0 hhz hhw0 hhw
  rw [heq]
  have hp : ξ + hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hm : ξ - hz ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ) :=
    ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hterm1 : |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)| ≤ (2 : ℝ) / 10 * |zb - wb| := by
    rw [abs_mul]
    have hsum : |f' (ξ + hz) + f' (ξ - hz)| ≤ (2 : ℝ) / 10 := by
      calc |f' (ξ + hz) + f' (ξ - hz)| ≤ |f' (ξ + hz)| + |f' (ξ - hz)| := abs_add_le _ _
        _ ≤ 1 / 10 + 1 / 10 := add_le_add (h1 _ hp) (h1 _ hm)
        _ = 2 / 10 := by norm_num
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hζ_pos : 0 < f'' ζ := by linarith [h2 _ hζ]
  have hterm2 : (9 : ℝ) / 10 * |hz ^ 2 - hw ^ 2| ≤ |f'' ζ * (hz ^ 2 - hw ^ 2)| := by
    rw [abs_mul, abs_of_pos hζ_pos]
    exact mul_le_mul_of_nonneg_right (h2 _ hζ) (abs_nonneg _)
  have hrev : |f'' ζ * (hz ^ 2 - hw ^ 2)| - |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)| ≤
      |(f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2)| := by
    have htri := abs_add_le
      ((f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2))
      (-((f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)))
    have hsimp : (f' (ξ + hz) + f' (ξ - hz)) * (zb - wb) + f'' ζ * (hz ^ 2 - hw ^ 2) +
        -((f' (ξ + hz) + f' (ξ - hz)) * (zb - wb)) = f'' ζ * (hz ^ 2 - hw ^ 2) := by ring
    rw [hsimp, abs_neg] at htri
    linarith
  linarith [abs_nonneg (zb - wb), abs_nonneg (hz ^ 2 - hw ^ 2)]

/-! ## Section 3: 1D three-fold integration by parts and kernel decay algebra -/

lemma ibp_step {a b N : ℝ} (hN : 0 < N)
    {ψ ψ' h h' : ℝ → ℝ}
    (hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hψ'_ne : ∀ t ∈ Set.uIcc a b, ψ' t ≠ 0)
    (hh : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => h s / ψ' s) (h' t) t)
    (hψ'_cont : ContinuousOn ψ' (Set.uIcc a b))
    (hh'_cont : ContinuousOn h' (Set.uIcc a b))
    (ha0 : h a = 0) (hb0 : h b = 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h t : ℂ)‖ =
      N⁻¹ * ‖∫ t in a..b, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h' t : ℂ)‖ := by
  let u : ℝ → ℂ := fun t => Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ))
  let u' : ℝ → ℂ := fun t => u t * (Complex.I * (N : ℂ) * (ψ' t : ℂ))
  let v : ℝ → ℂ := fun t => ((h t / ψ' t : ℝ) : ℂ) / (Complex.I * (N : ℂ))
  let v' : ℝ → ℂ := fun t => (h' t : ℂ) / (Complex.I * (N : ℂ))
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hIN_ne : Complex.I * (N : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hN_ne
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (ψ s : ℂ)) (ψ' t : ℂ) t :=
      (hψ t ht).ofReal_comp
    have h2 : HasDerivAt (fun s => Complex.I * (N : ℂ) * (ψ s : ℂ))
        (Complex.I * (N : ℂ) * (ψ' t : ℂ)) t :=
      h1.const_mul (Complex.I * (N : ℂ))
    simpa [u, u'] using h2.cexp
  have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := by
    intro t ht
    exact ((hh t ht).ofReal_comp).div_const (Complex.I * (N : ℂ))
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) :=
    fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Set.uIcc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ_cont))
  have hu'_int : IntervalIntegrable u' volume a b :=
    (hu_cont.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hψ'_cont))).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hh'_cont).div_const _).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hva : v a = 0 := by simp [v, ha0]
  have hvb : v b = 0 := by simp [v, hb0]
  rw [hva, hvb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hcongr1 : ∫ t in a..b, u' t * v t =
      ∫ t in a..b, u t * (h t : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [u', v]
    have hne : (ψ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hψ'_ne t ht)
    push_cast
    field_simp [Complex.I_ne_zero, hN_ne, hIN_ne, hne]
  have hcongr2 : ∫ t in a..b, u t * v' t =
      (Complex.I * (N : ℂ))⁻¹ * ∫ t in a..b, u t * (h' t : ℂ) := by
    have hpt : ∀ t, u t * v' t = (Complex.I * (N : ℂ))⁻¹ * (u t * (h' t : ℂ)) := by
      intro t
      simp only [v', div_eq_mul_inv]
      ring
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul _ _
  have heq : ∫ t in a..b, u t * (h t : ℂ) =
      -((Complex.I * (N : ℂ))⁻¹ * ∫ t in a..b, u t * (h' t : ℂ)) := by
    rw [← hcongr1, ← hcongr2]
    exact (neg_eq_iff_eq_neg.mp hibp.symm)
  rw [show (∫ t in a..b, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h t : ℂ)) =
      ∫ t in a..b, u t * (h t : ℂ) from rfl, heq, norm_neg, norm_mul, norm_inv,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN]

lemma ibp_three {a b N α M B : ℝ} (hab : a ≤ b) (hN : 0 < N) (hα : 0 < α)
    (hM : 1 ≤ M) (hB : 0 ≤ B)
    {ψ ψ1 ψ2 ψ3 ψ4 g g1 g2 g3 : ℝ → ℝ}
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ1 t) t)
    (hψ1 : ∀ t ∈ Icc a b, HasDerivAt ψ1 (ψ2 t) t)
    (hψ2 : ∀ t ∈ Icc a b, HasDerivAt ψ2 (ψ3 t) t)
    (hψ3 : ∀ t ∈ Icc a b, HasDerivAt ψ3 (ψ4 t) t)
    (hψ4_cont : ContinuousOn ψ4 (Icc a b))
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t ∈ Icc a b, HasDerivAt g1 (g2 t) t)
    (hg2 : ∀ t ∈ Icc a b, HasDerivAt g2 (g3 t) t)
    (hg3_cont : ContinuousOn g3 (Icc a b))
    (hα_lb : ∀ t ∈ Icc a b, α ≤ |ψ1 t|)
    (hr2 : ∀ t ∈ Icc a b, |ψ2 t| ≤ M * |ψ1 t|)
    (hr3 : ∀ t ∈ Icc a b, |ψ3 t| ≤ M * |ψ1 t|)
    (hr4 : ∀ t ∈ Icc a b, |ψ4 t| ≤ M * |ψ1 t|)
    (hg0_le : ∀ t ∈ Icc a b, |g t| ≤ B)
    (hg1_le : ∀ t ∈ Icc a b, |g1 t| ≤ B)
    (hg2_le : ∀ t ∈ Icc a b, |g2 t| ≤ B)
    (hg3_le : ∀ t ∈ Icc a b, |g3 t| ≤ B)
    (hga0 : g a = 0) (hgb0 : g b = 0)
    (hg1a0 : g1 a = 0) (hg1b0 : g1 b = 0)
    (hg2a0 : g2 a = 0) (hg2b0 : g2 b = 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (g t : ℂ)‖ ≤
      (b - a) * (52 * B * M ^ 3) / (N * α) ^ 3 := by
  have huIcc : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hψ1_ne : ∀ t ∈ Icc a b, ψ1 t ≠ 0 := by
    intro t ht h0
    have := hα_lb t ht
    rw [h0, abs_zero] at this
    linarith
  have hψ1_cont : ContinuousOn ψ1 (Icc a b) :=
    fun t ht => (hψ1 t ht).continuousAt.continuousWithinAt
  have hψ2_cont : ContinuousOn ψ2 (Icc a b) :=
    fun t ht => (hψ2 t ht).continuousAt.continuousWithinAt
  have hψ3_cont : ContinuousOn ψ3 (Icc a b) :=
    fun t ht => (hψ3 t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hg1_cont : ContinuousOn g1 (Icc a b) :=
    fun t ht => (hg1 t ht).continuousAt.continuousWithinAt
  have hg2_cont : ContinuousOn g2 (Icc a b) :=
    fun t ht => (hg2 t ht).continuousAt.continuousWithinAt
  let r2 : ℝ → ℝ := fun t => ψ2 t / ψ1 t
  let r3 : ℝ → ℝ := fun t => ψ3 t / ψ1 t
  let r4 : ℝ → ℝ := fun t => ψ4 t / ψ1 t
  have hr2_deriv : ∀ t ∈ Icc a b, HasDerivAt r2 (r3 t - (r2 t) ^ 2) t := by
    intro t ht
    have hne := hψ1_ne t ht
    refine ((hψ2 t ht).div (hψ1 t ht) hne).congr_deriv ?_
    simp only [r2, r3]
    field_simp [hne]
  have hr3_deriv : ∀ t ∈ Icc a b, HasDerivAt r3 (r4 t - r3 t * r2 t) t := by
    intro t ht
    have hne := hψ1_ne t ht
    refine ((hψ3 t ht).div (hψ1 t ht) hne).congr_deriv ?_
    simp only [r2, r3, r4]
    field_simp [hne]
  have hr2_cont : ContinuousOn r2 (Icc a b) := hψ2_cont.div hψ1_cont hψ1_ne
  have hr3_cont : ContinuousOn r3 (Icc a b) := hψ3_cont.div hψ1_cont hψ1_ne
  have hr4_cont : ContinuousOn r4 (Icc a b) := hψ4_cont.div hψ1_cont hψ1_ne
  let p1 : ℝ → ℝ := fun t => g1 t - g t * r2 t
  let p2 : ℝ → ℝ := fun t => g2 t - 3 * g1 t * r2 t + g t * (3 * (r2 t) ^ 2 - r3 t)
  let p3 : ℝ → ℝ := fun t =>
    g3 t - 6 * g2 t * r2 t + g1 t * (15 * (r2 t) ^ 2 - 4 * r3 t) +
      g t * (-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t)
  let h1 : ℝ → ℝ := fun t => p1 t / ψ1 t
  let h2 : ℝ → ℝ := fun t => p2 t / (ψ1 t) ^ 2
  let h3 : ℝ → ℝ := fun t => p3 t / (ψ1 t) ^ 3
  have hh1_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun s => g s / ψ1 s) (h1 t) t := by
    intro t ht
    have hne := hψ1_ne t ht
    refine ((hg t ht).div (hψ1 t ht) hne).congr_deriv ?_
    simp only [h1, p1, r2]
    field_simp [hne]
  have hp1_deriv : ∀ t ∈ Icc a b,
      HasDerivAt p1 (g2 t - g1 t * r2 t - g t * (r3 t - (r2 t) ^ 2)) t := by
    intro t ht
    refine ((hg1 t ht).sub ((hg t ht).mul (hr2_deriv t ht))).congr_deriv ?_
    ring
  have hh2_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun s => h1 s / ψ1 s) (h2 t) t := by
    intro t ht
    have hne := hψ1_ne t ht
    have heq_fun : (fun s => h1 s / ψ1 s) = fun s => p1 s / (ψ1 s) ^ 2 := by
      funext s; simp only [h1, div_div, sq]
    rw [heq_fun]
    have hsq : HasDerivAt (fun s => (ψ1 s) ^ 2) (2 * ψ1 t * ψ2 t) t :=
      ((hψ1 t ht).pow 2).congr_deriv (by ring)
    refine ((hp1_deriv t ht).div hsq (pow_ne_zero 2 hne)).congr_deriv ?_
    simp only [h2, p2, p1, r2, r3]
    field_simp [hne]
    ring
  have hp2_deriv : ∀ t ∈ Icc a b,
      HasDerivAt p2
        (g3 t - 3 * g2 t * r2 t + g1 t * (6 * (r2 t) ^ 2 - 4 * r3 t) +
          g t * (-6 * (r2 t) ^ 3 + 7 * r2 t * r3 t - r4 t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => 3 * g1 s * r2 s)
        (3 * g2 t * r2 t + 3 * g1 t * (r3 t - (r2 t) ^ 2)) t :=
      (((hg1 t ht).const_mul 3).mul (hr2_deriv t ht)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => 3 * (r2 s) ^ 2 - r3 s)
        (6 * r2 t * (r3 t - (r2 t) ^ 2) - (r4 t - r3 t * r2 t)) t :=
      ((((hr2_deriv t ht).pow 2).const_mul 3).sub (hr3_deriv t ht)).congr_deriv (by ring)
    refine (((hg2 t ht).sub hd1).add ((hg t ht).mul hd2)).congr_deriv ?_
    ring
  have hh3_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun s => h2 s / ψ1 s) (h3 t) t := by
    intro t ht
    have hne := hψ1_ne t ht
    have heq_fun : (fun s => h2 s / ψ1 s) = fun s => p2 s / (ψ1 s) ^ 3 := by
      funext s; simp only [h2, div_div, pow_succ]
    rw [heq_fun]
    have hcube : HasDerivAt (fun s => (ψ1 s) ^ 3) (3 * (ψ1 t) ^ 2 * ψ2 t) t :=
      ((hψ1 t ht).pow 3).congr_deriv (by ring)
    refine ((hp2_deriv t ht).div hcube (pow_ne_zero 3 hne)).congr_deriv ?_
    simp only [h3, p3, p2, r2, r3, r4]
    field_simp [hne]
    ring
  have hp1_cont : ContinuousOn p1 (Icc a b) := hg1_cont.sub (hg_cont.mul hr2_cont)
  have hh1_cont : ContinuousOn h1 (Icc a b) := hp1_cont.div hψ1_cont hψ1_ne
  have hp2_cont : ContinuousOn p2 (Icc a b) :=
    (hg2_cont.sub ((continuousOn_const.mul hg1_cont).mul hr2_cont)).add
      (hg_cont.mul ((continuousOn_const.mul (hr2_cont.pow 2)).sub hr3_cont))
  have hh2_cont : ContinuousOn h2 (Icc a b) :=
    hp2_cont.div (hψ1_cont.pow 2) (fun t ht => pow_ne_zero 2 (hψ1_ne t ht))
  have hp3_cont : ContinuousOn p3 (Icc a b) :=
    ((hg3_cont.sub ((continuousOn_const.mul hg2_cont).mul hr2_cont)).add
      (hg1_cont.mul ((continuousOn_const.mul (hr2_cont.pow 2)).sub
        (continuousOn_const.mul hr3_cont)))).add
      (hg_cont.mul (((continuousOn_const.mul (hr2_cont.pow 3)).add
        ((continuousOn_const.mul hr2_cont).mul hr3_cont)).sub hr4_cont))
  have hh3_cont : ContinuousOn h3 (Icc a b) :=
    hp3_cont.div (hψ1_cont.pow 3) (fun t ht => pow_ne_zero 3 (hψ1_ne t ht))
  have hh1a : h1 a = 0 := by simp [h1, p1, hga0, hg1a0]
  have hh1b : h1 b = 0 := by simp [h1, p1, hgb0, hg1b0]
  have hh2a : h2 a = 0 := by simp [h2, p2, hga0, hg1a0, hg2a0]
  have hh2b : h2 b = 0 := by simp [h2, p2, hgb0, hg1b0, hg2b0]
  have hs1 := ibp_step hN (by simpa [huIcc] using hψ) (by simpa [huIcc] using hψ1_ne)
    (by simpa [huIcc] using hh1_deriv) (by simpa [huIcc] using hψ1_cont)
    (by simpa [huIcc] using hh1_cont) hga0 hgb0
  have hs2 := ibp_step hN (by simpa [huIcc] using hψ) (by simpa [huIcc] using hψ1_ne)
    (by simpa [huIcc] using hh2_deriv) (by simpa [huIcc] using hψ1_cont)
    (by simpa [huIcc] using hh2_cont) hh1a hh1b
  have hs3 := ibp_step hN (by simpa [huIcc] using hψ) (by simpa [huIcc] using hψ1_ne)
    (by simpa [huIcc] using hh3_deriv) (by simpa [huIcc] using hψ1_cont)
    (by simpa [huIcc] using hh3_cont) hh2a hh2b
  have h3_bound : ∀ t ∈ Icc a b, ‖Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h3 t : ℂ)‖ ≤
      (52 * B * M ^ 3) / α ^ 3 := by
    intro t ht
    rw [norm_mul, OMA.R_arxiv_2210_05851_R1.norm_exp_phase, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hψ1_pos : 0 < |ψ1 t| := lt_of_lt_of_le hα (hα_lb t ht)
    have hr2_le : |r2 t| ≤ M := by
      simp only [r2, abs_div]
      exact (div_le_iff₀ hψ1_pos).mpr (hr2 t ht)
    have hr3_le : |r3 t| ≤ M := by
      simp only [r3, abs_div]
      exact (div_le_iff₀ hψ1_pos).mpr (hr3 t ht)
    have hr4_le : |r4 t| ≤ M := by
      simp only [r4, abs_div]
      exact (div_le_iff₀ hψ1_pos).mpr (hr4 t ht)
    have hM_nonneg : 0 ≤ M := by linarith
    have hM1 : 1 ≤ M ^ 3 := one_le_pow₀ hM
    have hM2 : M ≤ M ^ 3 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * M ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM) hM_nonneg
        _ = M ^ 3 := by ring
    have hM3 : M ^ 2 ≤ M ^ 3 := by
      calc M ^ 2 = M ^ 2 * 1 := (mul_one _).symm
        _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM (sq_nonneg M)
        _ = M ^ 3 := by ring
    have hp3_le : |p3 t| ≤ 52 * B * M ^ 3 := by
      have ha1 : |g3 t| ≤ B := hg3_le t ht
      have ha2 : |6 * g2 t * r2 t| ≤ 6 * B * M := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have : |g2 t| * |r2 t| ≤ B * M := mul_le_mul (hg2_le t ht) hr2_le (abs_nonneg _) hB
        linarith
      have ha3 : |g1 t * (15 * (r2 t) ^ 2 - 4 * r3 t)| ≤ B * (15 * M ^ 2 + 4 * M) := by
        rw [abs_mul]
        refine mul_le_mul (hg1_le t ht) ?_ (abs_nonneg _) hB
        calc |15 * (r2 t) ^ 2 - 4 * r3 t|
            ≤ |15 * (r2 t) ^ 2| + |4 * r3 t| := abs_sub _ _
          _ = 15 * |r2 t| ^ 2 + 4 * |r3 t| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
                abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
          _ ≤ 15 * M ^ 2 + 4 * M := by
              have hsq : |r2 t| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr2_le 2
              linarith
      have ha4 : |g t * (-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t)| ≤
          B * (15 * M ^ 3 + 10 * M ^ 2 + M) := by
        rw [abs_mul]
        refine mul_le_mul (hg0_le t ht) ?_ (abs_nonneg _) hB
        calc |-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t|
            ≤ |-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t| + |r4 t| := abs_sub _ _
          _ ≤ |-15 * (r2 t) ^ 3| + |10 * r2 t * r3 t| + |r4 t| := by
              gcongr
              exact abs_add_le _ _
          _ = 15 * |r2 t| ^ 3 + 10 * |r2 t| * |r3 t| + |r4 t| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_pow,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
          _ ≤ 15 * M ^ 3 + 10 * M ^ 2 + M := by
              have hc : |r2 t| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hr2_le 3
              have hprod : |r2 t| * |r3 t| ≤ M * M :=
                mul_le_mul hr2_le hr3_le (abs_nonneg _) hM_nonneg
              have hsqM : M * M = M ^ 2 := (sq M).symm
              linarith
      have hsum_coef : 1 + 6 * M + (15 * M ^ 2 + 4 * M) + (15 * M ^ 3 + 10 * M ^ 2 + M) ≤
          52 * M ^ 3 := by linarith
      calc |p3 t|
          ≤ |g3 t - 6 * g2 t * r2 t + g1 t * (15 * (r2 t) ^ 2 - 4 * r3 t)| +
              |g t * (-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t)| := abs_add_le _ _
        _ ≤ |g3 t - 6 * g2 t * r2 t| + |g1 t * (15 * (r2 t) ^ 2 - 4 * r3 t)| +
              |g t * (-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t)| := by
            gcongr
            exact abs_add_le _ _
        _ ≤ |g3 t| + |6 * g2 t * r2 t| + |g1 t * (15 * (r2 t) ^ 2 - 4 * r3 t)| +
              |g t * (-15 * (r2 t) ^ 3 + 10 * r2 t * r3 t - r4 t)| := by
            linarith [abs_sub (g3 t) (6 * g2 t * r2 t)]
        _ ≤ B + 6 * B * M + B * (15 * M ^ 2 + 4 * M) + B * (15 * M ^ 3 + 10 * M ^ 2 + M) := by
            linarith
        _ = B * (1 + 6 * M + (15 * M ^ 2 + 4 * M) + (15 * M ^ 3 + 10 * M ^ 2 + M)) := by ring
        _ ≤ B * (52 * M ^ 3) := mul_le_mul_of_nonneg_left hsum_coef hB
        _ = 52 * B * M ^ 3 := by ring
    have hdenom : α ^ 3 ≤ |ψ1 t| ^ 3 := pow_le_pow_left₀ hα.le (hα_lb t ht) 3
    simp only [h3, abs_div, abs_pow]
    calc |p3 t| / |ψ1 t| ^ 3 ≤ (52 * B * M ^ 3) / |ψ1 t| ^ 3 :=
          div_le_div_of_nonneg_right hp3_le (by positivity)
      _ ≤ (52 * B * M ^ 3) / α ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  have hint_le : ‖∫ t in a..b, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h3 t : ℂ)‖ ≤
      ((52 * B * M ^ 3) / α ^ 3) * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := (52 * B * M ^ 3) / α ^ 3)
      (f := fun t => Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) * (h3 t : ℂ))
      (fun t ht => h3_bound t (by
        rw [Set.uIoc_of_le hab] at ht
        exact Set.Ioc_subset_Icc_self ht))
    simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
  rw [hs1, hs2, hs3]
  have hN3 : N⁻¹ * (N⁻¹ * (N⁻¹ * (((52 * B * M ^ 3) / α ^ 3) * (b - a)))) =
      (b - a) * (52 * B * M ^ 3) / (N * α) ^ 3 := by
    field_simp [hN.ne', hα.ne']
  rw [← hN3]
  have h1 : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le h1) h1) h1

lemma combine_trivial_and_cubic {y x A : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (htriv : y ≤ A) (hcub : 0 < x → y ≤ A / x ^ 3) :
    y ≤ 8 * A / (1 + x) ^ 3 := by
  have h1x : 0 < 1 + x := by linarith
  rw [le_div_iff₀ (pow_pos h1x 3)]
  have hpoly : (1 + x) ^ 3 ≤ 4 * (1 + x ^ 3) := by
    have : 4 * (1 + x ^ 3) - (1 + x) ^ 3 = 3 * (x - 1) ^ 2 * (x + 1) := by ring
    nlinarith [sq_nonneg (x - 1)]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · linarith
  · have hmul : y * x ^ 3 ≤ A := (le_div_iff₀ (pow_pos hxpos 3)).mp (hcub hxpos)
    calc y * (1 + x) ^ 3 ≤ y * (4 * (1 + x ^ 3)) := mul_le_mul_of_nonneg_left hpoly hy
      _ = 4 * y + 4 * (y * x ^ 3) := by ring
      _ ≤ 4 * A + 4 * A := by linarith
      _ = 8 * A := by ring

/-! ## Section 5: Elementary 1D rational integrals on bounded intervals -/

lemma integral_inv_cube_right {c d z lam N : ℝ} (hcd : c ≤ d) (hzc : z ≤ c)
    (hlam : 0 < lam) (hN : 0 < N) :
    ∫ w in c..d, ((lam + N * (w - z)) ^ 3)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun w => -(2 * N * (lam + N * (w - z)) ^ 2)⁻¹
  have hpos : ∀ w ∈ Set.uIcc c d, 0 < lam + N * (w - z) := by
    intro w hw
    rw [Set.uIcc_of_le hcd] at hw
    nlinarith [hw.1]
  have hderiv : ∀ w ∈ Set.uIcc c d, HasDerivAt F (((lam + N * (w - z)) ^ 3)⁻¹) w := by
    intro w hw
    have hp := (hpos w hw).ne'
    have hinner : HasDerivAt (fun x => lam + N * (x - z)) N w :=
      ((((hasDerivAt_id w).sub_const z).const_mul N).const_add lam).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x => 2 * N * (lam + N * (x - z)) ^ 2)
        (4 * N ^ 2 * (lam + N * (w - z))) w :=
      ((hinner.pow 2).const_mul (2 * N)).congr_deriv (by ring)
    have hne : 2 * N * (lam + N * (w - z)) ^ 2 ≠ 0 := by positivity
    refine (hsq.inv hne).neg.congr_deriv ?_
    field_simp [hN.ne', hp]
    ring
  have hcont : ContinuousOn (fun w => ((lam + N * (w - z)) ^ 3)⁻¹) (Set.uIcc c d) := by
    refine ContinuousOn.inv₀ ?_ (fun w hw => pow_ne_zero 3 (hpos w hw).ne')
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hc_pos : 0 < lam + N * (c - z) := hpos c Set.left_mem_uIcc
  have hd_pos : 0 < lam + N * (d - z) := hpos d Set.right_mem_uIcc
  have hge : lam ≤ lam + N * (c - z) := by nlinarith
  have hsq_le : lam ^ 2 ≤ (lam + N * (c - z)) ^ 2 := pow_le_pow_left₀ hlam.le hge 2
  have h1 : (2 * N * (lam + N * (c - z)) ^ 2)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have h2 : 0 ≤ (2 * N * (lam + N * (d - z)) ^ 2)⁻¹ := by positivity
  simp only [F]
  linarith

lemma integral_inv_cube_left {c d z lam N : ℝ} (hcd : c ≤ d) (hdz : d ≤ z)
    (hlam : 0 < lam) (hN : 0 < N) :
    ∫ w in c..d, ((lam + N * (z - w)) ^ 3)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun w => (2 * N * (lam + N * (z - w)) ^ 2)⁻¹
  have hpos : ∀ w ∈ Set.uIcc c d, 0 < lam + N * (z - w) := by
    intro w hw
    rw [Set.uIcc_of_le hcd] at hw
    nlinarith [hw.2]
  have hderiv : ∀ w ∈ Set.uIcc c d, HasDerivAt F (((lam + N * (z - w)) ^ 3)⁻¹) w := by
    intro w hw
    have hp := (hpos w hw).ne'
    have hinner : HasDerivAt (fun x => lam + N * (z - x)) (-N) w :=
      ((((hasDerivAt_id w).const_sub z).const_mul N).const_add lam).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x => 2 * N * (lam + N * (z - x)) ^ 2)
        (-(4 * N ^ 2 * (lam + N * (z - w)))) w :=
      ((hinner.pow 2).const_mul (2 * N)).congr_deriv (by ring)
    have hne : 2 * N * (lam + N * (z - w)) ^ 2 ≠ 0 := by positivity
    refine (hsq.inv hne).congr_deriv ?_
    field_simp [hN.ne', hp]
    ring
  have hcont : ContinuousOn (fun w => ((lam + N * (z - w)) ^ 3)⁻¹) (Set.uIcc c d) := by
    refine ContinuousOn.inv₀ ?_ (fun w hw => pow_ne_zero 3 (hpos w hw).ne')
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hc_pos : 0 < lam + N * (z - c) := hpos c Set.left_mem_uIcc
  have hd_pos : 0 < lam + N * (z - d) := hpos d Set.right_mem_uIcc
  have hge : lam ≤ lam + N * (z - d) := by nlinarith
  have hsq_le : lam ^ 2 ≤ (lam + N * (z - d)) ^ 2 := pow_le_pow_left₀ hlam.le hge 2
  have h1 : (2 * N * (lam + N * (z - d)) ^ 2)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity))
  have h2 : 0 ≤ (2 * N * (lam + N * (z - c)) ^ 2)⁻¹ := by positivity
  simp only [F]
  linarith

lemma integral_inv_cube_abs_le {a b z lam N : ℝ} (hab : a ≤ b) (hlam : 0 < lam) (hN : 0 < N) :
    ∫ w in a..b, ((lam + N * |z - w|) ^ 3)⁻¹ ≤ (N * lam ^ 2)⁻¹ := by
  have hcont : Continuous (fun w => ((lam + N * |z - w|) ^ 3)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun w => pow_ne_zero 3 (by positivity))
    fun_prop
  have hhalf : (2 * N * lam ^ 2)⁻¹ + (2 * N * lam ^ 2)⁻¹ = (N * lam ^ 2)⁻¹ := by
    field_simp [hN.ne', hlam.ne']
    ring
  by_cases h1 : z ≤ a
  · have hcongr : ∫ w in a..b, ((lam + N * |z - w|) ^ 3)⁻¹ =
        ∫ w in a..b, ((lam + N * (w - z)) ^ 3)⁻¹ := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hab] at hw
      rw [abs_of_nonpos (by linarith [hw.1]), neg_sub]
    rw [hcongr]
    have hle := integral_inv_cube_right hab h1 hlam hN
    linarith [show (0 : ℝ) ≤ (2 * N * lam ^ 2)⁻¹ by positivity]
  · by_cases h2 : b ≤ z
    · have hcongr : ∫ w in a..b, ((lam + N * |z - w|) ^ 3)⁻¹ =
          ∫ w in a..b, ((lam + N * (z - w)) ^ 3)⁻¹ := by
        refine intervalIntegral.integral_congr fun w hw => ?_
        rw [Set.uIcc_of_le hab] at hw
        rw [abs_of_nonneg (by linarith [hw.2])]
      rw [hcongr]
      have hle := integral_inv_cube_left hab h2 hlam hN
      linarith [show (0 : ℝ) ≤ (2 * N * lam ^ 2)⁻¹ by positivity]
    · have haz : a ≤ z := le_of_not_ge h1
      have hzb : z ≤ b := le_of_not_ge h2
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a z) (hcont.intervalIntegrable z b)]
      have hL : ∫ w in a..z, ((lam + N * |z - w|) ^ 3)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ := by
        have hcongr : ∫ w in a..z, ((lam + N * |z - w|) ^ 3)⁻¹ =
            ∫ w in a..z, ((lam + N * (z - w)) ^ 3)⁻¹ := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le haz] at hw
          rw [abs_of_nonneg (by linarith [hw.2])]
        rw [hcongr]
        exact integral_inv_cube_left haz le_rfl hlam hN
      have hR : ∫ w in z..b, ((lam + N * |z - w|) ^ 3)⁻¹ ≤ (2 * N * lam ^ 2)⁻¹ := by
        have hcongr : ∫ w in z..b, ((lam + N * |z - w|) ^ 3)⁻¹ =
            ∫ w in z..b, ((lam + N * (w - z)) ^ 3)⁻¹ := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le hzb] at hw
          rw [abs_of_nonpos (by linarith [hw.1]), neg_sub]
        rw [hcongr]
        exact integral_inv_cube_right hzb le_rfl hlam hN
      linarith

lemma integral_inv_sq_right {c d z alpha : ℝ} (hcd : c ≤ d) (hzc : z ≤ c) (hα : 0 < alpha) :
    ∫ w in c..d, ((1 + alpha * (w - z)) ^ 2)⁻¹ ≤ alpha⁻¹ := by
  let F : ℝ → ℝ := fun w => -(alpha * (1 + alpha * (w - z)))⁻¹
  have hpos : ∀ w ∈ Set.uIcc c d, 0 < 1 + alpha * (w - z) := by
    intro w hw
    rw [Set.uIcc_of_le hcd] at hw
    nlinarith [hw.1]
  have hderiv : ∀ w ∈ Set.uIcc c d, HasDerivAt F (((1 + alpha * (w - z)) ^ 2)⁻¹) w := by
    intro w hw
    have hp := (hpos w hw).ne'
    have hinner : HasDerivAt (fun x => alpha * (1 + alpha * (x - z))) (alpha ^ 2) w := by
      have h1 : HasDerivAt (fun x => 1 + alpha * (x - z)) alpha w :=
        ((((hasDerivAt_id w).sub_const z).const_mul alpha).const_add 1).congr_deriv (by ring)
      exact (h1.const_mul alpha).congr_deriv (by ring)
    have hne : alpha * (1 + alpha * (w - z)) ≠ 0 := by positivity
    refine (hinner.inv hne).neg.congr_deriv ?_
    field_simp [hα.ne', hp]
  have hcont : ContinuousOn (fun w => ((1 + alpha * (w - z)) ^ 2)⁻¹) (Set.uIcc c d) := by
    refine ContinuousOn.inv₀ ?_ (fun w hw => pow_ne_zero 2 (hpos w hw).ne')
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hc_pos : 0 < 1 + alpha * (c - z) := hpos c Set.left_mem_uIcc
  have hd_pos : 0 < 1 + alpha * (d - z) := hpos d Set.right_mem_uIcc
  have hge : 1 ≤ 1 + alpha * (c - z) := by nlinarith
  have h1 : (alpha * (1 + alpha * (c - z)))⁻¹ ≤ alpha⁻¹ :=
    inv_anti₀ hα (by simpa [mul_one] using mul_le_mul_of_nonneg_left hge hα.le)
  have h2 : 0 ≤ (alpha * (1 + alpha * (d - z)))⁻¹ := by positivity
  simp only [F]
  linarith

lemma integral_inv_sq_left {c d z alpha : ℝ} (hcd : c ≤ d) (hdz : d ≤ z) (hα : 0 < alpha) :
    ∫ w in c..d, ((1 + alpha * (z - w)) ^ 2)⁻¹ ≤ alpha⁻¹ := by
  let F : ℝ → ℝ := fun w => (alpha * (1 + alpha * (z - w)))⁻¹
  have hpos : ∀ w ∈ Set.uIcc c d, 0 < 1 + alpha * (z - w) := by
    intro w hw
    rw [Set.uIcc_of_le hcd] at hw
    nlinarith [hw.2]
  have hderiv : ∀ w ∈ Set.uIcc c d, HasDerivAt F (((1 + alpha * (z - w)) ^ 2)⁻¹) w := by
    intro w hw
    have hp := (hpos w hw).ne'
    have hinner : HasDerivAt (fun x => alpha * (1 + alpha * (z - x))) (-(alpha ^ 2)) w := by
      have h1 : HasDerivAt (fun x => 1 + alpha * (z - x)) (-alpha) w :=
        ((((hasDerivAt_id w).const_sub z).const_mul alpha).const_add 1).congr_deriv (by ring)
      exact (h1.const_mul alpha).congr_deriv (by ring)
    have hne : alpha * (1 + alpha * (z - w)) ≠ 0 := by positivity
    refine (hinner.inv hne).congr_deriv ?_
    field_simp [hα.ne', hp]
  have hcont : ContinuousOn (fun w => ((1 + alpha * (z - w)) ^ 2)⁻¹) (Set.uIcc c d) := by
    refine ContinuousOn.inv₀ ?_ (fun w hw => pow_ne_zero 2 (hpos w hw).ne')
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hc_pos : 0 < 1 + alpha * (z - c) := hpos c Set.left_mem_uIcc
  have hd_pos : 0 < 1 + alpha * (z - d) := hpos d Set.right_mem_uIcc
  have hge : 1 ≤ 1 + alpha * (z - d) := by nlinarith
  have h1 : (alpha * (1 + alpha * (z - d)))⁻¹ ≤ alpha⁻¹ :=
    inv_anti₀ hα (by simpa [mul_one] using mul_le_mul_of_nonneg_left hge hα.le)
  have h2 : 0 ≤ (alpha * (1 + alpha * (z - c)))⁻¹ := by positivity
  simp only [F]
  linarith

lemma integral_inv_sq_abs_le {a b z alpha : ℝ} (hab : a ≤ b) (hα : 0 < alpha) :
    ∫ w in a..b, ((1 + alpha * |z - w|) ^ 2)⁻¹ ≤ 2 * alpha⁻¹ := by
  have hcont : Continuous (fun w => ((1 + alpha * |z - w|) ^ 2)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun w => pow_ne_zero 2 (by positivity))
    fun_prop
  by_cases h1 : z ≤ a
  · have hcongr : ∫ w in a..b, ((1 + alpha * |z - w|) ^ 2)⁻¹ =
        ∫ w in a..b, ((1 + alpha * (w - z)) ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hab] at hw
      rw [abs_of_nonpos (by linarith [hw.1]), neg_sub]
    rw [hcongr]
    have hle := integral_inv_sq_right hab h1 hα
    linarith [inv_nonneg.mpr hα.le]
  · by_cases h2 : b ≤ z
    · have hcongr : ∫ w in a..b, ((1 + alpha * |z - w|) ^ 2)⁻¹ =
          ∫ w in a..b, ((1 + alpha * (z - w)) ^ 2)⁻¹ := by
        refine intervalIntegral.integral_congr fun w hw => ?_
        rw [Set.uIcc_of_le hab] at hw
        rw [abs_of_nonneg (by linarith [hw.2])]
      rw [hcongr]
      have hle := integral_inv_sq_left hab h2 hα
      linarith [inv_nonneg.mpr hα.le]
    · have haz : a ≤ z := le_of_not_ge h1
      have hzb : z ≤ b := le_of_not_ge h2
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a z) (hcont.intervalIntegrable z b)]
      have hL : ∫ w in a..z, ((1 + alpha * |z - w|) ^ 2)⁻¹ ≤ alpha⁻¹ := by
        have hcongr : ∫ w in a..z, ((1 + alpha * |z - w|) ^ 2)⁻¹ =
            ∫ w in a..z, ((1 + alpha * (z - w)) ^ 2)⁻¹ := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le haz] at hw
          rw [abs_of_nonneg (by linarith [hw.2])]
        rw [hcongr]
        exact integral_inv_sq_left haz le_rfl hα
      have hR : ∫ w in z..b, ((1 + alpha * |z - w|) ^ 2)⁻¹ ≤ alpha⁻¹ := by
        have hcongr : ∫ w in z..b, ((1 + alpha * |z - w|) ^ 2)⁻¹ =
            ∫ w in z..b, ((1 + alpha * (w - z)) ^ 2)⁻¹ := by
          refine intervalIntegral.integral_congr fun w hw => ?_
          rw [Set.uIcc_of_le hzb] at hw
          rw [abs_of_nonpos (by linarith [hw.1]), neg_sub]
        rw [hcongr]
        exact integral_inv_sq_right hzb le_rfl hα
      linarith

/-! ## Section 4: Smooth directional derivatives, Schwarz symmetry, and 2D kernel bound -/

noncomputable def dirDerivX (v : Space 2) (F : Space 2 × ℝ → ℝ) (p : Space 2 × ℝ) : ℝ :=
  fderiv ℝ (fun x => F (x, p.2)) p.1 v

noncomputable def derivT (F : Space 2 × ℝ → ℝ) (p : Space 2 × ℝ) : ℝ :=
  deriv (fun t => F (p.1, t)) p.2

def unitDomainR : Set (Space 2 × ℝ) :=
  Metric.ball (0 : Space 2) 1 ×ˢ Metric.ball (0 : ℝ) 1

lemma isOpen_unitDomainR : IsOpen unitDomainR :=
  Metric.isOpen_ball.prod Metric.isOpen_ball

lemma mem_unitDomainR_iff (p : Space 2 × ℝ) :
    p ∈ unitDomainR ↔ (p.1, toSpace1Equiv p.2) ∈ unitDomain 1 := by
  simp only [unitDomainR, unitDomain, Set.mem_prod, Metric.mem_ball, dist_zero_right,
    LinearIsometryEquiv.norm_map]

lemma contDiffOn_phiR {φ : Domain 1 → ℝ} (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) :
    ContDiffOn ℝ ∞ (fun p : Space 2 × ℝ => φ (p.1, toSpace1Equiv p.2)) unitDomainR := by
  have hmap : ContDiff ℝ ∞ (fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) :=
    contDiff_fst.prodMk (toSpace1Equiv.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  exact hφ.comp hmap.contDiffOn (fun p hp => (mem_unitDomainR_iff p).mp hp)

lemma dirDerivX_eq_fderiv_prod {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U) (v : Space 2)
    {p : Space 2 × ℝ} (hp : p ∈ U) :
    dirDerivX v F p = fderiv ℝ F p (v, 0) := by
  have hFd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hι : HasFDerivAt (fun x : Space 2 => (x, p.2))
      (ContinuousLinearMap.inl ℝ (Space 2) ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp : HasFDerivAt (fun x : Space 2 => F (x, p.2))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Space 2) ℝ)) p.1 :=
    hFd.comp p.1 hι
  simp only [dirDerivX, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

lemma derivT_eq_fderiv_prod {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {p : Space 2 × ℝ} (hp : p ∈ U) :
    derivT F p = fderiv ℝ F p (0, 1) := by
  have hFd : HasFDerivAt F (fderiv ℝ F p) p :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hκ : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : Space 2), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcomp : HasDerivAt (fun t : ℝ => F (p.1, t)) (fderiv ℝ F p (0, 1)) p.2 :=
    hFd.comp_hasDerivAt p.2 hκ
  exact hcomp.deriv

lemma contDiffOn_dirDerivX {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U) (v : Space 2) :
    ContDiffOn ℝ ∞ (dirDerivX v F) U := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have heval : ContDiffOn ℝ ∞ (fun p : Space 2 × ℝ => fderiv ℝ F p (v, 0)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).contDiff.comp_contDiffOn hfderiv
  exact heval.congr (fun p hp => dirDerivX_eq_fderiv_prod hU hF v hp)

lemma contDiffOn_derivT {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (derivT F) U := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have heval : ContDiffOn ℝ ∞ (fun p : Space 2 × ℝ => fderiv ℝ F p (0, 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Space 2), (1 : ℝ))).contDiff.comp_contDiffOn hfderiv
  exact heval.congr (fun p hp => derivT_eq_fderiv_prod hU hF hp)

lemma hasDerivAt_line_dirDerivX {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (x0 v : Space 2) (t s : ℝ) (hp : (x0 + t • v, s) ∈ U) :
    HasDerivAt (fun r : ℝ => F (x0 + r • v, s)) (dirDerivX v F (x0 + t • v, s)) t := by
  have hFd : HasFDerivAt F (fderiv ℝ F (x0 + t • v, s)) (x0 + t • v, s) :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => (x0 + r • v, s)) (v, (0 : ℝ)) t := by
    have h1 : HasDerivAt (fun r : ℝ => x0 + r • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x0
    exact h1.prodMk (hasDerivAt_const t s)
  rw [dirDerivX_eq_fderiv_prod hU hF v hp]
  exact hFd.comp_hasDerivAt t hline

lemma hasDerivAt_derivT {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (x : Space 2) (t : ℝ) (hp : (x, t) ∈ U) :
    HasDerivAt (fun s : ℝ => F (x, s)) (derivT F (x, t)) t := by
  have hFd : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
    ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hκ : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Space 2), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  rw [derivT_eq_fderiv_prod hU hF hp]
  exact hFd.comp_hasDerivAt t hκ

lemma dirDerivX_derivT_comm {U : Set (Space 2 × ℝ)} (hU : IsOpen U)
    {F : Space 2 × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F U) (v : Space 2)
    {p : Space 2 × ℝ} (hp : p ∈ U) :
    dirDerivX v (derivT F) p = derivT (dirDerivX v F) p := by
  have hFd2_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hFd2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    ((hFd2_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : dirDerivX v (derivT F) p = fderiv ℝ (fderiv ℝ F) p (v, 0) (0, 1) := by
    rw [dirDerivX_eq_fderiv_prod hU (contDiffOn_derivT hU hF) v hp]
    have hev : derivT F =ᶠ[nhds p] fun q => fderiv ℝ F q (0, 1) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact derivT_eq_fderiv_prod hU hF hq
    rw [hev.fderiv_eq]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : Space 2), (1 : ℝ))).hasFDerivAt).comp p hFd2
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((0 : Space 2), (1 : ℝ))) ∘ fderiv ℝ F) p)
      (v, 0) = _
    rw [hcomp.fderiv]
    rfl
  have h2 : derivT (dirDerivX v F) p = fderiv ℝ (fderiv ℝ F) p (0, 1) (v, 0) := by
    rw [derivT_eq_fderiv_prod hU (contDiffOn_dirDerivX hU hF v) hp]
    have hev : dirDerivX v F =ᶠ[nhds p] fun q => fderiv ℝ F q (v, 0) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact dirDerivX_eq_fderiv_prod hU hF v hq
    rw [hev.fderiv_eq]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))).hasFDerivAt).comp p hFd2
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (v, (0 : ℝ))) ∘ fderiv ℝ F) p) (0, 1) = _
    rw [hcomp.fderiv]
    rfl
  rw [h1, h2]
  exact ((hF.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq
    (v, 0) (0, 1)

lemma dirDerivX_smul (c : ℝ) (v : Space 2) (F : Space 2 × ℝ → ℝ) (p : Space 2 × ℝ) :
    dirDerivX (c • v) F p = c * dirDerivX v F p := by
  simp only [dirDerivX, map_smul, smul_eq_mul]

lemma dirDerivX_add (v1 v2 : Space 2) (F : Space 2 × ℝ → ℝ) (p : Space 2 × ℝ) :
    dirDerivX (v1 + v2) F p = dirDerivX v1 F p + dirDerivX v2 F p := by
  simp only [dirDerivX, map_add]

lemma two_prod_deriv3 {a b : ℝ} {p p1 p2 p3 q q1 q2 q3 : ℝ → ℝ} {Bp Bq : ℝ}
    (hBp : 0 ≤ Bp) (hBq : 0 ≤ Bq)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (p1 t) t)
    (hp1 : ∀ t ∈ Icc a b, HasDerivAt p1 (p2 t) t)
    (hp2 : ∀ t ∈ Icc a b, HasDerivAt p2 (p3 t) t)
    (hp3_cont : ContinuousOn p3 (Icc a b))
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (q1 t) t)
    (hq1 : ∀ t ∈ Icc a b, HasDerivAt q1 (q2 t) t)
    (hq2 : ∀ t ∈ Icc a b, HasDerivAt q2 (q3 t) t)
    (hq3_cont : ContinuousOn q3 (Icc a b))
    (hp0_le : ∀ t ∈ Icc a b, |p t| ≤ Bp) (hp1_le : ∀ t ∈ Icc a b, |p1 t| ≤ Bp)
    (hp2_le : ∀ t ∈ Icc a b, |p2 t| ≤ Bp) (hp3_le : ∀ t ∈ Icc a b, |p3 t| ≤ Bp)
    (hq0_le : ∀ t ∈ Icc a b, |q t| ≤ Bq) (hq1_le : ∀ t ∈ Icc a b, |q1 t| ≤ Bq)
    (hq2_le : ∀ t ∈ Icc a b, |q2 t| ≤ Bq) (hq3_le : ∀ t ∈ Icc a b, |q3 t| ≤ Bq)
    (hpa0 : p a = 0) (hpb0 : p b = 0) (hp1a0 : p1 a = 0) (hp1b0 : p1 b = 0)
    (hp2a0 : p2 a = 0) (hp2b0 : p2 b = 0) :
    ∃ r1 r2 r3 : ℝ → ℝ,
      (∀ t ∈ Icc a b, HasDerivAt (fun s => p s * q s) (r1 t) t) ∧
      (∀ t ∈ Icc a b, HasDerivAt r1 (r2 t) t) ∧
      (∀ t ∈ Icc a b, HasDerivAt r2 (r3 t) t) ∧
      ContinuousOn r3 (Icc a b) ∧
      (∀ t ∈ Icc a b, |p t * q t| ≤ 8 * Bp * Bq) ∧
      (∀ t ∈ Icc a b, |r1 t| ≤ 8 * Bp * Bq) ∧
      (∀ t ∈ Icc a b, |r2 t| ≤ 8 * Bp * Bq) ∧
      (∀ t ∈ Icc a b, |r3 t| ≤ 8 * Bp * Bq) ∧
      p a * q a = 0 ∧ p b * q b = 0 ∧
      r1 a = 0 ∧ r1 b = 0 ∧ r2 a = 0 ∧ r2 b = 0 := by
  let r1 : ℝ → ℝ := fun t => p1 t * q t + p t * q1 t
  let r2 : ℝ → ℝ := fun t => p2 t * q t + 2 * p1 t * q1 t + p t * q2 t
  let r3 : ℝ → ℝ := fun t => p3 t * q t + 3 * p2 t * q1 t + 3 * p1 t * q2 t + p t * q3 t
  have hp_cont : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hp1_cont : ContinuousOn p1 (Icc a b) := fun t ht => (hp1 t ht).continuousAt.continuousWithinAt
  have hp2_cont : ContinuousOn p2 (Icc a b) := fun t ht => (hp2 t ht).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn q (Icc a b) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hq1_cont : ContinuousOn q1 (Icc a b) := fun t ht => (hq1 t ht).continuousAt.continuousWithinAt
  have hq2_cont : ContinuousOn q2 (Icc a b) := fun t ht => (hq2 t ht).continuousAt.continuousWithinAt
  refine ⟨r1, r2, r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hp t ht).mul (hq t ht)
  · intro t ht
    refine (((hp1 t ht).mul (hq t ht)).add ((hp t ht).mul (hq1 t ht))).congr_deriv ?_
    ring
  · intro t ht
    have h1 := (hp2 t ht).mul (hq t ht)
    have h2 := ((hp1 t ht).const_mul 2).mul (hq1 t ht)
    have h3 := (hp t ht).mul (hq2 t ht)
    refine ((h1.add h2).add h3).congr_deriv ?_
    ring
  · exact (((hp3_cont.mul hq_cont).add ((continuousOn_const.mul hp2_cont).mul hq1_cont)).add
      ((continuousOn_const.mul hp1_cont).mul hq2_cont)).add (hp_cont.mul hq3_cont)
  · intro t ht
    rw [abs_mul]
    have h := mul_le_mul (hp0_le t ht) (hq0_le t ht) (abs_nonneg _) hBp
    nlinarith [mul_nonneg hBp hBq]
  · intro t ht
    have h1 : |p1 t * q t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp1_le t ht) (hq0_le t ht) (abs_nonneg _) hBp
    have h2 : |p t * q1 t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp0_le t ht) (hq1_le t ht) (abs_nonneg _) hBp
    calc |r1 t| ≤ |p1 t * q t| + |p t * q1 t| := abs_add_le _ _
      _ ≤ Bp * Bq + Bp * Bq := add_le_add h1 h2
      _ ≤ 8 * Bp * Bq := by nlinarith [mul_nonneg hBp hBq]
  · intro t ht
    have h1 : |p2 t * q t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp2_le t ht) (hq0_le t ht) (abs_nonneg _) hBp
    have h2 : |2 * p1 t * q1 t| ≤ 2 * (Bp * Bq) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_le_mul (hp1_le t ht) (hq1_le t ht) (abs_nonneg _) hBp
      linarith
    have h3 : |p t * q2 t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp0_le t ht) (hq2_le t ht) (abs_nonneg _) hBp
    calc |r2 t| ≤ |p2 t * q t + 2 * p1 t * q1 t| + |p t * q2 t| := abs_add_le _ _
      _ ≤ |p2 t * q t| + |2 * p1 t * q1 t| + |p t * q2 t| := by gcongr; exact abs_add_le _ _
      _ ≤ 8 * Bp * Bq := by nlinarith [mul_nonneg hBp hBq]
  · intro t ht
    have h1 : |p3 t * q t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp3_le t ht) (hq0_le t ht) (abs_nonneg _) hBp
    have h2 : |3 * p2 t * q1 t| ≤ 3 * (Bp * Bq) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := mul_le_mul (hp2_le t ht) (hq1_le t ht) (abs_nonneg _) hBp
      linarith
    have h3 : |3 * p1 t * q2 t| ≤ 3 * (Bp * Bq) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := mul_le_mul (hp1_le t ht) (hq2_le t ht) (abs_nonneg _) hBp
      linarith
    have h4 : |p t * q3 t| ≤ Bp * Bq := by
      rw [abs_mul]; exact mul_le_mul (hp0_le t ht) (hq3_le t ht) (abs_nonneg _) hBp
    calc |r3 t| ≤ |p3 t * q t + 3 * p2 t * q1 t + 3 * p1 t * q2 t| + |p t * q3 t| :=
          abs_add_le _ _
      _ ≤ |p3 t * q t + 3 * p2 t * q1 t| + |3 * p1 t * q2 t| + |p t * q3 t| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |p3 t * q t| + |3 * p2 t * q1 t| + |3 * p1 t * q2 t| + |p t * q3 t| := by
          gcongr; exact abs_add_le _ _
      _ ≤ 8 * Bp * Bq := by linarith
  · simp [hpa0]
  · simp [hpb0]
  · simp [r1, hpa0, hp1a0]
  · simp [r1, hpb0, hp1b0]
  · simp [r2, hpa0, hp1a0, hp2a0]
  · simp [r2, hpb0, hp1b0, hp2b0]

structure LocalChart (φ : Domain 1 → ℝ) where
  x0 : Space 2
  t0 : ℝ
  δ : ℝ
  hδ : 0 < δ
  u1 : Space 2
  u2 : Space 2
  hu1 : u1 ≠ 0
  hu2 : u2 ≠ 0
  hsub : Metric.closedBall x0 (3 * δ) ×ˢ Metric.closedBall (toSpace1Equiv t0) (3 * δ) ⊆
    unitDomain 1
  hg1_lo : ∀ x ∈ Metric.closedBall x0 (2 * δ), ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
    (9 : ℝ) / 10 ≤ derivT (dirDerivX u1 (fun p => φ (p.1, toSpace1Equiv p.2))) (x, t)
  hg1_d2 : ∀ x ∈ Metric.closedBall x0 (2 * δ), ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
    |derivT (derivT (dirDerivX u1 (fun p => φ (p.1, toSpace1Equiv p.2)))) (x, t)| ≤ (1 : ℝ) / 10
  hg2_d1 : ∀ x ∈ Metric.closedBall x0 (2 * δ), ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
    |derivT (dirDerivX u2 (fun p => φ (p.1, toSpace1Equiv p.2))) (x, t)| ≤ (1 : ℝ) / 10
  hg2_lo : ∀ x ∈ Metric.closedBall x0 (2 * δ), ∀ t ∈ Icc (t0 - 2 * δ) (t0 + 2 * δ),
    (9 : ℝ) / 10 ≤ derivT (derivT (dirDerivX u2 (fun p => φ (p.1, toSpace1Equiv p.2)))) (x, t)

lemma compact_bound_of_contDiffOn {F : Space 2 × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F unitDomainR) {K : Set (Space 2 × ℝ)}
    (hK : IsCompact K) (hKsub : K ⊆ unitDomainR) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, |F p| ≤ M := by
  have hcont : ContinuousOn (fun p => |F p|) K := (hF.continuousOn.mono hKsub).abs
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  exact le_trans (hM ⟨p, hp, rfl⟩) (le_max_left _ _)

lemma line_mem_closedBall {x0 e : Space 2} (he : ‖e‖ = 1) {δ t s : ℝ}
    (ht : t ∈ Icc (-δ) δ) (hs : s ∈ Icc (-δ) δ) :
    x0 + t • e + s • perpVec e ∈ Metric.closedBall x0 (2 * δ) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : x0 + t • e + s • perpVec e - x0 = t • e + s • perpVec e := by abel
  rw [hsub]
  have hnorm : ‖t • e + s • perpVec e‖ = ‖(WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))‖ :=
    (orthoEquiv e he).norm_map (WithLp.toLp 2 (t, s))
  rw [hnorm]
  have hsq : ‖(WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = t ^ 2 + s ^ 2 := by
    rw [norm_sq_withLp2_prod]
  have hδ : 0 ≤ δ := by linarith [ht.1, ht.2]
  have ht2 : t ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact abs_le.mpr ht)
  have hs2 : s ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact abs_le.mpr hs)
  have hle : ‖(WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))‖ ^ 2 ≤ (2 * δ) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))]

lemma line_not_mem_ball_of_abs_ge {x0 e : Space 2} (he : ‖e‖ = 1) {δ t s : ℝ}
    (hge : δ ≤ |t| ∨ δ ≤ |s|) :
    x0 + t • e + s • perpVec e ∉ Metric.ball x0 δ := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : x0 + t • e + s • perpVec e - x0 = t • e + s • perpVec e := by abel
  rw [hsub]
  have hnorm : ‖t • e + s • perpVec e‖ = ‖(WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))‖ :=
    (orthoEquiv e he).norm_map (WithLp.toLp 2 (t, s))
  rw [hnorm]
  have hsq : ‖(WithLp.toLp 2 (t, s) : WithLp 2 (ℝ × ℝ))‖ ^ 2 = t ^ 2 + s ^ 2 := by
    rw [norm_sq_withLp2_prod]
  intro hlt
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hlt2 : t ^ 2 + s ^ 2 < δ ^ 2 := by
    rw [← hsq]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
  rcases hge with ht | hs
  · have : δ ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact ht)
    nlinarith [sq_nonneg s]
  · have : δ ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact hs)
    nlinarith [sq_nonneg t]

lemma dirDerivX_zero_of_not_mem_tsupport {a : Domain 1 → ℝ}
    (ha : ContDiff ℝ ∞ a) (e : Space 2) {x : Space 2} {z : ℝ}
    (hnot : (x, toSpace1Equiv z) ∉ tsupport a) :
    let aR : Space 2 × ℝ → ℝ := fun p => a (p.1, toSpace1Equiv p.2)
    aR (x, z) = 0 ∧ dirDerivX e aR (x, z) = 0 ∧
      dirDerivX e (dirDerivX e aR) (x, z) = 0 := by
  intro aR
  have hopen : IsOpen ((tsupport a)ᶜ) := (isClosed_tsupport a).isOpen_compl
  have hcont_map : Continuous (fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) :=
    continuous_fst.prodMk (toSpace1Equiv.continuous.comp continuous_snd)
  have hU : IsOpen ((fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) ⁻¹' (tsupport a)ᶜ) :=
    hopen.preimage hcont_map
  have hmem : (x, z) ∈ (fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) ⁻¹' (tsupport a)ᶜ := hnot
  have haR_smooth : ContDiff ℝ ∞ aR :=
    ha.comp (contDiff_fst.prodMk (toSpace1Equiv.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  have h0 : ∀ p ∈ (fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) ⁻¹' (tsupport a)ᶜ,
      aR p = 0 :=
    fun p hp => show a (p.1, toSpace1Equiv p.2) = 0 from image_eq_zero_of_notMem_tsupport hp
  have h1 : ∀ p ∈ (fun p : Space 2 × ℝ => (p.1, toSpace1Equiv p.2)) ⁻¹' (tsupport a)ᶜ,
      dirDerivX e aR p = 0 := by
    intro p hp
    rw [dirDerivX_eq_fderiv_prod isOpen_univ haR_smooth.contDiffOn e trivial]
    have hev : aR =ᶠ[nhds p] Function.const (Space 2 × ℝ) (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact h0 q hq
    rw [hev.fderiv_eq, fderiv_const]
    simp
  have h2 : dirDerivX e (dirDerivX e aR) (x, z) = 0 := by
    rw [dirDerivX_eq_fderiv_prod isOpen_univ
      (contDiffOn_dirDerivX isOpen_univ haR_smooth.contDiffOn e) e trivial]
    have hev : dirDerivX e aR =ᶠ[nhds (x, z)] Function.const (Space 2 × ℝ) (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hmem] with q hq
      exact h1 q hq
    rw [hev.fderiv_eq, fderiv_const]
    simp
  exact ⟨h0 (x, z) hmem, h1 (x, z) hmem, h2⟩

noncomputable def kernel2D (φ a : Domain 1 → ℝ) (N zb hz wb hw : ℝ) : ℂ :=
  ∫ x : Space 2,
    Complex.exp (Complex.I * (N : ℂ) *
      ((φ (x, toSpace1Equiv (zb + hz)) + φ (x, toSpace1Equiv (zb - hz)) -
        φ (x, toSpace1Equiv (wb + hw)) - φ (x, toSpace1Equiv (wb - hw)) : ℝ) : ℂ)) *
    ((a (x, toSpace1Equiv (zb + hz)) * a (x, toSpace1Equiv (zb - hz)) *
      a (x, toSpace1Equiv (wb + hw)) * a (x, toSpace1Equiv (wb - hw)) : ℝ) : ℂ)

lemma kernel2D_decay_bound {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1))
    (ha : ContDiff ℝ ∞ a)
    (ch : LocalChart φ)
    (hsupp_a : tsupport a ⊆ Metric.ball ch.x0 ch.δ ×ˢ Metric.ball (toSpace1Equiv ch.t0) ch.δ) :
    ∃ CK : ℝ, 0 < CK ∧
      ∀ (N : ℝ), 1 ≤ N →
        ∀ zb wb hz hw : ℝ,
          |zb - ch.t0| ≤ ch.δ → |wb - ch.t0| ≤ ch.δ →
          0 ≤ hz → hz ≤ ch.δ → 0 ≤ hw → hw ≤ ch.δ →
          ‖kernel2D φ a N zb hz wb hw‖ ≤
            CK * ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ := by
  let φR : Space 2 × ℝ → ℝ := fun p => φ (p.1, toSpace1Equiv p.2)
  let aR : Space 2 × ℝ → ℝ := fun p => a (p.1, toSpace1Equiv p.2)
  have hφR : ContDiffOn ℝ ∞ φR unitDomainR := contDiffOn_phiR hφ
  have haR : ContDiff ℝ ∞ aR :=
    ha.comp (contDiff_fst.prodMk (toSpace1Equiv.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  have hK_comp : IsCompact (Metric.closedBall ch.x0 (2 * ch.δ) ×ˢ
      Icc (ch.t0 - 2 * ch.δ) (ch.t0 + 2 * ch.δ)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hK_sub : Metric.closedBall ch.x0 (2 * ch.δ) ×ˢ Icc (ch.t0 - 2 * ch.δ) (ch.t0 + 2 * ch.δ) ⊆
      unitDomainR := by
    intro p hp
    rw [mem_unitDomainR_iff]
    refine ch.hsub ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_closedBall (by linarith [ch.hδ]) hp.1
    · rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hp.2.1, ch.hδ], by linarith [hp.2.2, ch.hδ]⟩
  let e1 : Space 2 := (‖ch.u1‖⁻¹ : ℝ) • ch.u1
  let e2 : Space 2 := (‖ch.u2‖⁻¹ : ℝ) • ch.u2
  have he1 : ‖e1‖ = 1 := by
    simp only [e1, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ch.hu1)
  have he2 : ‖e2‖ = 1 := by
    simp only [e2, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ch.hu2)
  -- Helper: given a unit vector e and uniform lower bound c0 * D on |D_e Ψ|, deduce cubic bound
  have hdir_bound : ∀ (e : Space 2) (he : ‖e‖ = 1) (c0 : ℝ) (hc0 : 0 < c0),
      ∃ Cdir : ℝ, 0 < Cdir ∧
        ∀ (N : ℝ), 1 ≤ N →
          ∀ zb wb hz hw : ℝ,
            |zb - ch.t0| ≤ ch.δ → |wb - ch.t0| ≤ ch.δ →
            0 ≤ hz → hz ≤ ch.δ → 0 ≤ hw → hw ≤ ch.δ →
            (∀ x ∈ Metric.closedBall ch.x0 (2 * ch.δ),
              c0 * (|zb - wb| + |hz ^ 2 - hw ^ 2|) ≤
                |dirDerivX e φR (x, zb + hz) + dirDerivX e φR (x, zb - hz) -
                  dirDerivX e φR (x, wb + hw) - dirDerivX e φR (x, wb - hw)|) →
            ‖kernel2D φ a N zb hz wb hw‖ ≤
              Cdir * ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ := by
    intro e he c0 hc0
    let F1 := dirDerivX e φR
    let F2 := dirDerivX e F1
    let F3 := dirDerivX e F2
    let F4 := dirDerivX e F3
    have hF1 : ContDiffOn ℝ ∞ F1 unitDomainR := contDiffOn_dirDerivX isOpen_unitDomainR hφR e
    have hF2 : ContDiffOn ℝ ∞ F2 unitDomainR := contDiffOn_dirDerivX isOpen_unitDomainR hF1 e
    have hF3 : ContDiffOn ℝ ∞ F3 unitDomainR := contDiffOn_dirDerivX isOpen_unitDomainR hF2 e
    have hF4 : ContDiffOn ℝ ∞ F4 unitDomainR := contDiffOn_dirDerivX isOpen_unitDomainR hF3 e
    obtain ⟨M21, hM21_nn, hM21⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR hF2) hK_comp hK_sub
    obtain ⟨M22, hM22_nn, hM22⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hF2)) hK_comp hK_sub
    obtain ⟨M31, hM31_nn, hM31⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR hF3) hK_comp hK_sub
    obtain ⟨M32, hM32_nn, hM32⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hF3)) hK_comp hK_sub
    obtain ⟨M41, hM41_nn, hM41⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR hF4) hK_comp hK_sub
    obtain ⟨M42, hM42_nn, hM42⟩ := compact_bound_of_contDiffOn (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hF4)) hK_comp hK_sub
    let Mφ : ℝ := max (max (max M21 M22) (max M31 M32)) (max M41 M42)
    have hMφ_nn : 0 ≤ Mφ := le_trans hM21_nn (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    let M : ℝ := max 1 (2 * Mφ / c0)
    have hM1 : 1 ≤ M := le_max_left _ _
    let A1 := dirDerivX e aR
    let A2 := dirDerivX e A1
    let A3 := dirDerivX e A2
    have hA1 : ContDiff ℝ ∞ A1 := contDiffOn_univ.mp (contDiffOn_dirDerivX isOpen_univ haR.contDiffOn e)
    have hA2 : ContDiff ℝ ∞ A2 := contDiffOn_univ.mp (contDiffOn_dirDerivX isOpen_univ hA1.contDiffOn e)
    have hA3 : ContDiff ℝ ∞ A3 := contDiffOn_univ.mp (contDiffOn_dirDerivX isOpen_univ hA2.contDiffOn e)
    obtain ⟨Ma0, hMa0_nn, hMa0⟩ := compact_bound_of_contDiffOn haR.contDiffOn hK_comp hK_sub
    obtain ⟨Ma1, hMa1_nn, hMa1⟩ := compact_bound_of_contDiffOn hA1.contDiffOn hK_comp hK_sub
    obtain ⟨Ma2, hMa2_nn, hMa2⟩ := compact_bound_of_contDiffOn hA2.contDiffOn hK_comp hK_sub
    obtain ⟨Ma3, hMa3_nn, hMa3⟩ := compact_bound_of_contDiffOn hA3.contDiffOn hK_comp hK_sub
    let Ma : ℝ := max (max Ma0 Ma1) (max Ma2 Ma3)
    have hMa_nn : 0 ≤ Ma := le_trans hMa0_nn (le_trans (le_max_left _ _) (le_max_left _ _))
    let B : ℝ := 512 * Ma ^ 4
    have hB_nn : 0 ≤ B := by positivity
    let Aconst : ℝ := max (4 * ch.δ ^ 2 * B + 1) (4 * ch.δ ^ 2 * (52 * B * M ^ 3) / c0 ^ 3 + 1)
    have hAconst_pos : 0 < Aconst := by
      have : 0 < 4 * ch.δ ^ 2 * B + 1 := by positivity
      exact lt_of_lt_of_le this (le_max_left _ _)
    refine ⟨8 * Aconst, by positivity, fun N hN zb wb hz hw hzb hwb hhz0 hhz hhw0 hhw hlb => ?_⟩
    have hN_pos : 0 < N := by linarith
    set D : ℝ := |zb - wb| + |hz ^ 2 - hw ^ 2|
    have hD_nn : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
    -- Helper: z-points lie in Icc (t0 - 2*δ) (t0 + 2*δ)
    have hz_in : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
        z ∈ Icc (ch.t0 - 2 * ch.δ) (ch.t0 + 2 * ch.δ) := by
      intro z hz_eq
      rw [abs_le] at hzb hwb
      rcases hz_eq with rfl | rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    -- Integrand of kernel2D is continuous and compactly supported in ball ch.x0 ch.δ
    let kernIntegrand : Space 2 → ℂ := fun x =>
      Complex.exp (Complex.I * (N : ℂ) *
        ((φR (x, zb + hz) + φR (x, zb - hz) - φR (x, wb + hw) - φR (x, wb - hw) : ℝ) : ℂ)) *
      ((aR (x, zb + hz) * aR (x, zb - hz) * aR (x, wb + hw) * aR (x, wb - hw) : ℝ) : ℂ)
    have hkern_zero : ∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ → kernIntegrand x = 0 := by
      intro x hx
      have hnot : (x, toSpace1Equiv (zb + hz)) ∉ tsupport a := fun h => hx (hsupp_a h).1
      have ha0 : aR (x, zb + hz) = 0 :=
        show a (x, toSpace1Equiv (zb + hz)) = 0 from image_eq_zero_of_notMem_tsupport hnot
      simp [kernIntegrand, ha0]
    have hkern_cont : Continuous kernIntegrand := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Metric.ball ch.x0 (2 * ch.δ)
      · have hmem : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
            (x, z) ∈ unitDomainR := fun z hz_eq =>
          hK_sub ⟨Metric.ball_subset_closedBall hx, hz_in z hz_eq⟩
        have hφc : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
            ContinuousAt (fun y : Space 2 => φR (y, z)) x := by
          intro z hz_eq
          have h1 : ContinuousAt φR (x, z) :=
            hφR.continuousOn.continuousAt (isOpen_unitDomainR.mem_nhds (hmem z hz_eq))
          exact h1.comp (f := fun y : Space 2 => (y, z)) (continuousAt_id.prodMk continuousAt_const)
        have hac : ∀ z : ℝ, ContinuousAt (fun y : Space 2 => aR (y, z)) x := fun z =>
          (haR.continuous.continuousAt).comp (continuousAt_id.prodMk continuousAt_const)
        have hphase : ContinuousAt (fun y : Space 2 =>
            φR (y, zb + hz) + φR (y, zb - hz) - φR (y, wb + hw) - φR (y, wb - hw)) x :=
          (((hφc _ (Or.inl rfl)).add (hφc _ (Or.inr (Or.inl rfl)))).sub
            (hφc _ (Or.inr (Or.inr (Or.inl rfl))))).sub
            (hφc _ (Or.inr (Or.inr (Or.inr rfl))))
        have hamp : ContinuousAt (fun y : Space 2 =>
            aR (y, zb + hz) * aR (y, zb - hz) * aR (y, wb + hw) * aR (y, wb - hw)) x :=
          (((hac _).mul (hac _)).mul (hac _)).mul (hac _)
        exact (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hphase))).mul
          (Complex.continuous_ofReal.continuousAt.comp hamp)
      · have hopen : IsOpen ((Metric.closedBall ch.x0 ch.δ)ᶜ) := Metric.isClosed_closedBall.isOpen_compl
        have hmem_compl : x ∈ (Metric.closedBall ch.x0 ch.δ)ᶜ := by
          intro hcl
          exact hx (Metric.closedBall_subset_ball (by linarith [ch.hδ]) hcl)
        have hev : kernIntegrand =ᶠ[nhds x] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hmem_compl] with y hy
          exact hkern_zero y (fun hb => hy (Metric.ball_subset_closedBall hb))
        exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
    have hkern_int : Integrable kernIntegrand volume := by
      have hsupp_comp : HasCompactSupport kernIntegrand :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ch.x0 ch.δ)
          (fun x hx => by
            by_contra hnot
            exact hx (hkern_zero x (fun hb => hnot (Metric.ball_subset_closedBall hb))))
      exact hkern_cont.integrable_of_hasCompactSupport hsupp_comp
    have hiter : kernel2D φ a N zb hz wb hw =
        ∫ s in (-ch.δ)..ch.δ, ∫ t in (-ch.δ)..ch.δ,
          kernIntegrand (ch.x0 + t • e + s • perpVec e) := by
      have h1 := integral_space2_eq_iterated ch.x0 e he hkern_int
      change ∫ x : Space 2, kernIntegrand x = _
      rw [h1]
      have hinner_eq : ∀ s : ℝ,
          ∫ t : ℝ, kernIntegrand (ch.x0 + t • e + s • perpVec e) =
            ∫ t in (-ch.δ)..ch.δ, kernIntegrand (ch.x0 + t • e + s • perpVec e) := by
        intro s
        rw [intervalIntegral.integral_of_le (by linarith [ch.hδ])]
        rw [← integral_indicator measurableSet_Ioc]
        congr 1
        funext t
        by_cases ht : t ∈ Ioc (-ch.δ) ch.δ
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          have hge : ch.δ ≤ |t| := by
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with hle | hgt
            · rw [abs_of_nonpos (by linarith [ch.hδ])]; linarith
            · rw [abs_of_pos (by linarith [ch.hδ])]; linarith
          exact hkern_zero _ (line_not_mem_ball_of_abs_ge he (Or.inl hge))
      simp_rw [hinner_eq]
      rw [intervalIntegral.integral_of_le (by linarith [ch.hδ])]
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      funext s
      by_cases hs : s ∈ Ioc (-ch.δ) ch.δ
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        have hge : ch.δ ≤ |s| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
          rcases hs with hle | hgt
          · rw [abs_of_nonpos (by linarith [ch.hδ])]; linarith
          · rw [abs_of_pos (by linarith [ch.hδ])]; linarith
        have hz_all : ∀ t : ℝ, kernIntegrand (ch.x0 + t • e + s • perpVec e) = 0 :=
          fun t => hkern_zero _ (line_not_mem_ball_of_abs_ge he (Or.inr hge))
        simp [hz_all]
    -- Apply combine_trivial_and_cubic with x = N * D and A = Aconst
    rw [← div_eq_mul_inv]
    refine combine_trivial_and_cubic (y := ‖kernel2D φ a N zb hz wb hw‖)
      (x := N * D) (A := Aconst) (norm_nonneg _) (mul_nonneg hN_pos.le hD_nn) ?_ ?_
    · -- Trivial bound: ‖kernel2D‖ ≤ 4 * δ^2 * B ≤ Aconst
      rw [hiter]
      have hslice_triv : ∀ s ∈ Icc (-ch.δ) ch.δ,
          ‖∫ t in (-ch.δ)..ch.δ, kernIntegrand (ch.x0 + t • e + s • perpVec e)‖ ≤
            (2 * ch.δ) * B := by
        intro s hs
        have hpt : ∀ t ∈ Set.uIoc (-ch.δ) ch.δ,
            ‖kernIntegrand (ch.x0 + t • e + s • perpVec e)‖ ≤ B := by
          intro t ht
          rw [Set.uIoc_of_le (by linarith [ch.hδ])] at ht
          have ht_cc : t ∈ Icc (-ch.δ) ch.δ := Set.Ioc_subset_Icc_self ht
          have hx_cl := line_mem_closedBall (x0 := ch.x0) he ht_cc hs
          simp only [kernIntegrand, norm_mul, OMA.R_arxiv_2210_05851_R1.norm_exp_phase, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have ha_le : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
              |aR (ch.x0 + t • e + s • perpVec e, z)| ≤ Ma := fun z hz_eq =>
            le_trans (hMa0 _ ⟨hx_cl, hz_in z hz_eq⟩)
              (le_trans (le_max_left _ _) (le_max_left _ _))
          have h12 : |aR (ch.x0 + t • e + s • perpVec e, zb + hz)| *
              |aR (ch.x0 + t • e + s • perpVec e, zb - hz)| ≤ Ma * Ma :=
            mul_le_mul (ha_le _ (Or.inl rfl)) (ha_le _ (Or.inr (Or.inl rfl))) (abs_nonneg _) hMa_nn
          have h34 : |aR (ch.x0 + t • e + s • perpVec e, wb + hw)| *
              |aR (ch.x0 + t • e + s • perpVec e, wb - hw)| ≤ Ma * Ma :=
            mul_le_mul (ha_le _ (Or.inr (Or.inr (Or.inl rfl))))
              (ha_le _ (Or.inr (Or.inr (Or.inr rfl)))) (abs_nonneg _) hMa_nn
          have h1234 : |aR (ch.x0 + t • e + s • perpVec e, zb + hz)| *
              |aR (ch.x0 + t • e + s • perpVec e, zb - hz)| *
              |aR (ch.x0 + t • e + s • perpVec e, wb + hw)| *
              |aR (ch.x0 + t • e + s • perpVec e, wb - hw)| ≤ Ma ^ 4 := by
            have := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg hMa_nn hMa_nn)
            linarith
          have hMa4_nn : 0 ≤ Ma ^ 4 := by positivity
          simp only [B]; linarith
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        have hlen : |ch.δ - -ch.δ| = 2 * ch.δ := by
          rw [show ch.δ - -ch.δ = 2 * ch.δ by ring, abs_of_pos (by linarith [ch.hδ])]
        rw [hlen] at hle
        linarith
      have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ch.δ) (b := ch.δ)
        (C := (2 * ch.δ) * B) (fun s hs => by
          rw [Set.uIoc_of_le (by linarith [ch.hδ])] at hs
          exact hslice_triv s (Set.Ioc_subset_Icc_self hs))
      have hlen : |ch.δ - -ch.δ| = 2 * ch.δ := by
        rw [show ch.δ - -ch.δ = 2 * ch.δ by ring, abs_of_pos (by linarith [ch.hδ])]
      rw [hlen] at houter
      calc ‖∫ s in (-ch.δ)..ch.δ, ∫ t in (-ch.δ)..ch.δ,
            kernIntegrand (ch.x0 + t • e + s • perpVec e)‖
          ≤ 2 * ch.δ * B * (2 * ch.δ) := houter
        _ = 4 * ch.δ ^ 2 * B := by ring
        _ ≤ 4 * ch.δ ^ 2 * B + 1 := by linarith
        _ ≤ Aconst := le_max_left _ _
    · -- Cubic decay bound when 0 < N * D (hence 0 < D)
      intro hND_pos
      have hD_pos : 0 < D := pos_of_mul_pos_right hND_pos hN_pos.le
      rw [hiter]
      have hslice_ibp : ∀ s ∈ Icc (-ch.δ) ch.δ,
          ‖∫ t in (-ch.δ)..ch.δ, kernIntegrand (ch.x0 + t • e + s • perpVec e)‖ ≤
            (2 * ch.δ) * (52 * B * M ^ 3) / (N * (c0 * D)) ^ 3 := by
        intro s hs
        let lineX : ℝ → Space 2 := fun t => ch.x0 + t • e + s • perpVec e
        have hline_cl : ∀ t ∈ Icc (-ch.δ) ch.δ, lineX t ∈ Metric.closedBall ch.x0 (2 * ch.δ) :=
          fun t ht => line_mem_closedBall he ht hs
        let ψ : ℝ → ℝ := fun t =>
          φR (lineX t, zb + hz) + φR (lineX t, zb - hz) -
            φR (lineX t, wb + hw) - φR (lineX t, wb - hw)
        let ψ1 : ℝ → ℝ := fun t =>
          F1 (lineX t, zb + hz) + F1 (lineX t, zb - hz) -
            F1 (lineX t, wb + hw) - F1 (lineX t, wb - hw)
        let ψ2 : ℝ → ℝ := fun t =>
          F2 (lineX t, zb + hz) + F2 (lineX t, zb - hz) -
            F2 (lineX t, wb + hw) - F2 (lineX t, wb - hw)
        let ψ3 : ℝ → ℝ := fun t =>
          F3 (lineX t, zb + hz) + F3 (lineX t, zb - hz) -
            F3 (lineX t, wb + hw) - F3 (lineX t, wb - hw)
        let ψ4 : ℝ → ℝ := fun t =>
          F4 (lineX t, zb + hz) + F4 (lineX t, zb - hz) -
            F4 (lineX t, wb + hw) - F4 (lineX t, wb - hw)
        have hline_deriv : ∀ (G : Space 2 × ℝ → ℝ), ContDiffOn ℝ ∞ G unitDomainR →
            ∀ t ∈ Icc (-ch.δ) ch.δ,
              HasDerivAt (fun r =>
                G (lineX r, zb + hz) + G (lineX r, zb - hz) -
                  G (lineX r, wb + hw) - G (lineX r, wb - hw))
                (dirDerivX e G (lineX t, zb + hz) + dirDerivX e G (lineX t, zb - hz) -
                  dirDerivX e G (lineX t, wb + hw) - dirDerivX e G (lineX t, wb - hw)) t := by
          intro G hG t ht
          have hx_cl := hline_cl t ht
          have hd : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
              HasDerivAt (fun r => G (lineX r, z)) (dirDerivX e G (lineX t, z)) t := by
            intro z hz_eq
            have hmem : (ch.x0 + s • perpVec e + t • e, z) ∈ unitDomainR := by
              have heq : ch.x0 + s • perpVec e + t • e = lineX t := by simp only [lineX]; abel
              rw [heq]
              exact hK_sub ⟨hx_cl, hz_in z hz_eq⟩
            have hd1 := hasDerivAt_line_dirDerivX isOpen_unitDomainR hG (ch.x0 + s • perpVec e) e t z hmem
            have hfun : (fun r => G (ch.x0 + s • perpVec e + r • e, z)) =
                fun r => G (lineX r, z) := by
              funext r; congr 2; simp only [lineX]; abel
            have heq : ch.x0 + s • perpVec e + t • e = lineX t := by simp only [lineX]; abel
            rw [hfun, heq] at hd1
            exact hd1
          exact (((hd _ (Or.inl rfl)).add (hd _ (Or.inr (Or.inl rfl)))).sub
            (hd _ (Or.inr (Or.inr (Or.inl rfl))))).sub (hd _ (Or.inr (Or.inr (Or.inr rfl))))
        have hψ_d := hline_deriv φR hφR
        have hψ1_d := hline_deriv F1 hF1
        have hψ2_d := hline_deriv F2 hF2
        have hψ3_d := hline_deriv F3 hF3
        have hψ4_cont : ContinuousOn ψ4 (Icc (-ch.δ) ch.δ) := by
          have hc : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
              ContinuousOn (fun r => F4 (lineX r, z)) (Icc (-ch.δ) ch.δ) := by
            intro z hz_eq
            have hline_c : Continuous (fun r : ℝ => (lineX r, z)) :=
              (((continuous_const.add (continuous_id.smul continuous_const)).add
                continuous_const).prodMk continuous_const)
            exact hF4.continuousOn.comp hline_c.continuousOn
              (fun r hr => hK_sub ⟨hline_cl r hr, hz_in z hz_eq⟩)
          exact (((hc _ (Or.inl rfl)).add (hc _ (Or.inr (Or.inl rfl)))).sub
            (hc _ (Or.inr (Or.inr (Or.inl rfl))))).sub (hc _ (Or.inr (Or.inr (Or.inr rfl))))
        -- Ratio bounds for ψ2, ψ3, ψ4
        have hψ1_lb : ∀ t ∈ Icc (-ch.δ) ch.δ, c0 * D ≤ |ψ1 t| :=
          fun t ht => hlb (lineX t) (hline_cl t ht)
        have hratio : ∀ (G : Space 2 × ℝ → ℝ), ContDiffOn ℝ ∞ G unitDomainR →
            (∀ p ∈ Metric.closedBall ch.x0 (2 * ch.δ) ×ˢ Icc (ch.t0 - 2 * ch.δ) (ch.t0 + 2 * ch.δ),
              |derivT G p| ≤ Mφ) →
            (∀ p ∈ Metric.closedBall ch.x0 (2 * ch.δ) ×ˢ Icc (ch.t0 - 2 * ch.δ) (ch.t0 + 2 * ch.δ),
              |derivT (derivT G) p| ≤ Mφ) →
            ∀ t ∈ Icc (-ch.δ) ch.δ,
              |G (lineX t, zb + hz) + G (lineX t, zb - hz) -
                G (lineX t, wb + hw) - G (lineX t, wb - hw)| ≤ M * |ψ1 t| := by
          intro G hG hG1 hG2 t ht
          have hx_cl := hline_cl t ht
          have hup := two_step_diff_abs_le ch.hδ hMφ_nn
            (f := fun z => G (lineX t, z))
            (f' := fun z => derivT G (lineX t, z))
            (f'' := fun z => derivT (derivT G) (lineX t, z))
            (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR hG (lineX t) z (hK_sub ⟨hx_cl, hz_m⟩))
            (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hG)
              (lineX t) z (hK_sub ⟨hx_cl, hz_m⟩))
            (fun z hz_m => hG1 (lineX t, z) ⟨hx_cl, hz_m⟩)
            (fun z hz_m => hG2 (lineX t, z) ⟨hx_cl, hz_m⟩)
            hzb hwb hhz0 hhz hhw0 hhw
          have hMc0 : 2 * Mφ ≤ M * c0 := by
            have : 2 * Mφ / c0 ≤ M := le_max_right _ _
            exact (div_le_iff₀ hc0).mp this
          calc |G (lineX t, zb + hz) + G (lineX t, zb - hz) -
                G (lineX t, wb + hw) - G (lineX t, wb - hw)|
              ≤ 2 * Mφ * D := hup
            _ ≤ (M * c0) * D := mul_le_mul_of_nonneg_right hMc0 hD_nn
            _ = M * (c0 * D) := by ring
            _ ≤ M * |ψ1 t| := mul_le_mul_of_nonneg_left (hψ1_lb t ht) (by linarith)
        have hr2 : ∀ t ∈ Icc (-ch.δ) ch.δ, |ψ2 t| ≤ M * |ψ1 t| :=
          hratio F2 hF2
            (fun p hp => le_trans (hM21 p hp) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
            (fun p hp => le_trans (hM22 p hp) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
        have hr3 : ∀ t ∈ Icc (-ch.δ) ch.δ, |ψ3 t| ≤ M * |ψ1 t| :=
          hratio F3 hF3
            (fun p hp => le_trans (hM31 p hp) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
            (fun p hp => le_trans (hM32 p hp) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
        have hr4 : ∀ t ∈ Icc (-ch.δ) ch.δ, |ψ4 t| ≤ M * |ψ1 t| :=
          hratio F4 hF4
            (fun p hp => le_trans (hM41 p hp) (le_trans (le_max_left _ _) (le_max_right _ _)))
            (fun p hp => le_trans (hM42 p hp) (le_trans (le_max_right _ _) (le_max_right _ _)))
        -- Amplitude factor derivatives and vanishing at ±δ
        have hamp_one : ∀ z : ℝ, (z = zb + hz ∨ z = zb - hz ∨ z = wb + hw ∨ z = wb - hw) →
            (∀ t ∈ Icc (-ch.δ) ch.δ, HasDerivAt (fun r => aR (lineX r, z)) (A1 (lineX t, z)) t) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, HasDerivAt (fun r => A1 (lineX r, z)) (A2 (lineX t, z)) t) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, HasDerivAt (fun r => A2 (lineX r, z)) (A3 (lineX t, z)) t) ∧
            ContinuousOn (fun r => A3 (lineX r, z)) (Icc (-ch.δ) ch.δ) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, |aR (lineX t, z)| ≤ Ma) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, |A1 (lineX t, z)| ≤ Ma) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, |A2 (lineX t, z)| ≤ Ma) ∧
            (∀ t ∈ Icc (-ch.δ) ch.δ, |A3 (lineX t, z)| ≤ Ma) ∧
            aR (lineX (-ch.δ), z) = 0 ∧ aR (lineX ch.δ, z) = 0 ∧
            A1 (lineX (-ch.δ), z) = 0 ∧ A1 (lineX ch.δ, z) = 0 ∧
            A2 (lineX (-ch.δ), z) = 0 ∧ A2 (lineX ch.δ, z) = 0 := by
          intro z hz_eq
          have hd_glob : ∀ (G : Space 2 × ℝ → ℝ), ContDiff ℝ ∞ G →
              ∀ t ∈ Icc (-ch.δ) ch.δ,
                HasDerivAt (fun r => G (lineX r, z)) (dirDerivX e G (lineX t, z)) t := by
            intro G hG t _
            have hd1 := hasDerivAt_line_dirDerivX isOpen_univ hG.contDiffOn
              (ch.x0 + s • perpVec e) e t z trivial
            have hfun : (fun r => G (ch.x0 + s • perpVec e + r • e, z)) =
                fun r => G (lineX r, z) := by
              funext r; congr 2; simp only [lineX]; abel
            have heq : ch.x0 + s • perpVec e + t • e = lineX t := by simp only [lineX]; abel
            rw [hfun, heq] at hd1
            exact hd1
          have hnot_neg : (lineX (-ch.δ), toSpace1Equiv z) ∉ tsupport a := fun h =>
            line_not_mem_ball_of_abs_ge he
              (Or.inl (by rw [abs_neg, abs_of_pos ch.hδ])) (hsupp_a h).1
          have hnot_pos : (lineX ch.δ, toSpace1Equiv z) ∉ tsupport a := fun h =>
            line_not_mem_ball_of_abs_ge he
              (Or.inl (by rw [abs_of_pos ch.hδ])) (hsupp_a h).1
          have hz_neg := dirDerivX_zero_of_not_mem_tsupport ha e hnot_neg
          have hz_pos := dirDerivX_zero_of_not_mem_tsupport ha e hnot_pos
          refine ⟨hd_glob aR haR, hd_glob A1 hA1, hd_glob A2 hA2, ?_,
            fun t ht => le_trans (hMa0 _ ⟨hline_cl t ht, hz_in z hz_eq⟩)
              (le_trans (le_max_left _ _) (le_max_left _ _)),
            fun t ht => le_trans (hMa1 _ ⟨hline_cl t ht, hz_in z hz_eq⟩)
              (le_trans (le_max_right _ _) (le_max_left _ _)),
            fun t ht => le_trans (hMa2 _ ⟨hline_cl t ht, hz_in z hz_eq⟩)
              (le_trans (le_max_left _ _) (le_max_right _ _)),
            fun t ht => le_trans (hMa3 _ ⟨hline_cl t ht, hz_in z hz_eq⟩)
              (le_trans (le_max_right _ _) (le_max_right _ _)),
            hz_neg.1, hz_pos.1, hz_neg.2.1, hz_pos.2.1, hz_neg.2.2, hz_pos.2.2⟩
          have hline_c : Continuous (fun r : ℝ => (lineX r, z)) :=
            (((continuous_const.add (continuous_id.smul continuous_const)).add
              continuous_const).prodMk continuous_const)
          exact (hA3.continuous.comp hline_c).continuousOn
        have ha_z1 := hamp_one (zb + hz) (Or.inl rfl)
        have ha_z2 := hamp_one (zb - hz) (Or.inr (Or.inl rfl))
        have ha_w1 := hamp_one (wb + hw) (Or.inr (Or.inr (Or.inl rfl)))
        have ha_w2 := hamp_one (wb - hw) (Or.inr (Or.inr (Or.inr rfl)))
        obtain ⟨u1, u2, u3, hu_d, hu1_d, hu2_d, hu3_c, hu0_le, hu1_le, hu2_le, hu3_le,
            hua0, hub0, hu1a0, hu1b0, hu2a0, hu2b0⟩ :=
          two_prod_deriv3 hMa_nn hMa_nn
            ha_z1.1 ha_z1.2.1 ha_z1.2.2.1 ha_z1.2.2.2.1
            ha_z2.1 ha_z2.2.1 ha_z2.2.2.1 ha_z2.2.2.2.1
            ha_z1.2.2.2.2.1 ha_z1.2.2.2.2.2.1 ha_z1.2.2.2.2.2.2.1 ha_z1.2.2.2.2.2.2.2.1
            ha_z2.2.2.2.2.1 ha_z2.2.2.2.2.2.1 ha_z2.2.2.2.2.2.2.1 ha_z2.2.2.2.2.2.2.2.1
            ha_z1.2.2.2.2.2.2.2.2.1 ha_z1.2.2.2.2.2.2.2.2.2.1
            ha_z1.2.2.2.2.2.2.2.2.2.2.1 ha_z1.2.2.2.2.2.2.2.2.2.2.2.1
            ha_z1.2.2.2.2.2.2.2.2.2.2.2.2.1 ha_z1.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨v1, v2, v3, hv_d, hv1_d, hv2_d, hv3_c, hv0_le, hv1_le, hv2_le, hv3_le,
            hva0, hvb0, hv1a0, hv1b0, hv2a0, hv2b0⟩ :=
          two_prod_deriv3 hMa_nn hMa_nn
            ha_w1.1 ha_w1.2.1 ha_w1.2.2.1 ha_w1.2.2.2.1
            ha_w2.1 ha_w2.2.1 ha_w2.2.2.1 ha_w2.2.2.2.1
            ha_w1.2.2.2.2.1 ha_w1.2.2.2.2.2.1 ha_w1.2.2.2.2.2.2.1 ha_w1.2.2.2.2.2.2.2.1
            ha_w2.2.2.2.2.1 ha_w2.2.2.2.2.2.1 ha_w2.2.2.2.2.2.2.1 ha_w2.2.2.2.2.2.2.2.1
            ha_w1.2.2.2.2.2.2.2.2.1 ha_w1.2.2.2.2.2.2.2.2.2.1
            ha_w1.2.2.2.2.2.2.2.2.2.2.1 ha_w1.2.2.2.2.2.2.2.2.2.2.2.1
            ha_w1.2.2.2.2.2.2.2.2.2.2.2.2.1 ha_w1.2.2.2.2.2.2.2.2.2.2.2.2.2
        have h8Ma_nn : 0 ≤ 8 * Ma * Ma := by positivity
        obtain ⟨g1, g2, g3, hg_d, hg1_d, hg2_d, hg3_c, hg0_le, hg1_le, hg2_le, hg3_le,
            hga0, hgb0, hg1a0, hg1b0, hg2a0, hg2b0⟩ :=
          two_prod_deriv3 h8Ma_nn h8Ma_nn
            hu_d hu1_d hu2_d hu3_c hv_d hv1_d hv2_d hv3_c
            hu0_le hu1_le hu2_le hu3_le hv0_le hv1_le hv2_le hv3_le
            hua0 hub0 hu1a0 hu1b0 hu2a0 hu2b0
        have hB_eq : 8 * (8 * Ma * Ma) * (8 * Ma * Ma) = B := by simp only [B]; ring
        rw [hB_eq] at hg0_le hg1_le hg2_le hg3_le
        have hibp := ibp_three (by linarith [ch.hδ] : -ch.δ ≤ ch.δ) hN_pos
          (mul_pos hc0 hD_pos) hM1 hB_nn
          hψ_d hψ1_d hψ2_d hψ3_d hψ4_cont
          hg_d hg1_d hg2_d hg3_c
          hψ1_lb hr2 hr3 hr4
          hg0_le hg1_le hg2_le hg3_le
          hga0 hgb0 hg1a0 hg1b0 hg2a0 hg2b0
        have hcongr : (∫ t in (-ch.δ)..ch.δ, kernIntegrand (lineX t)) =
            ∫ t in (-ch.δ)..ch.δ, Complex.exp (Complex.I * (N : ℂ) * (ψ t : ℂ)) *
              (((aR (lineX t, zb + hz) * aR (lineX t, zb - hz)) *
                (aR (lineX t, wb + hw) * aR (lineX t, wb - hw)) : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          simp only [kernIntegrand, ψ]
          congr 2
          ring
        rw [hcongr]
        have hlen : ch.δ - -ch.δ = 2 * ch.δ := by ring
        rw [hlen] at hibp
        exact hibp
      have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ch.δ) (b := ch.δ)
        (C := (2 * ch.δ) * (52 * B * M ^ 3) / (N * (c0 * D)) ^ 3)
        (fun s hs => by
          rw [Set.uIoc_of_le (by linarith [ch.hδ])] at hs
          exact hslice_ibp s (Set.Ioc_subset_Icc_self hs))
      have hlen : |ch.δ - -ch.δ| = 2 * ch.δ := by
        rw [show ch.δ - -ch.δ = 2 * ch.δ by ring, abs_of_pos (by linarith [ch.hδ])]
      rw [hlen] at houter
      have hcalc : (2 * ch.δ) * (52 * B * M ^ 3) / (N * (c0 * D)) ^ 3 * (2 * ch.δ) =
          (4 * ch.δ ^ 2 * (52 * B * M ^ 3) / c0 ^ 3) / (N * D) ^ 3 := by
        field_simp [hc0.ne', hN_pos.ne', hD_pos.ne']
        ring
      calc ‖∫ s in (-ch.δ)..ch.δ, ∫ t in (-ch.δ)..ch.δ,
            kernIntegrand (ch.x0 + t • e + s • perpVec e)‖
          ≤ (2 * ch.δ) * (52 * B * M ^ 3) / (N * (c0 * D)) ^ 3 * (2 * ch.δ) := houter
        _ = (4 * ch.δ ^ 2 * (52 * B * M ^ 3) / c0 ^ 3) / (N * D) ^ 3 := hcalc
        _ ≤ Aconst / (N * D) ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact le_trans (by linarith) (le_max_right _ _)
  -- Obtain constants for directions e1 and e2
  have hc1_pos : 0 < (2 * ‖ch.u1‖)⁻¹ := inv_pos.mpr (by positivity [norm_pos_iff.mpr ch.hu1])
  have hc2_pos : 0 < (2 * ‖ch.u2‖)⁻¹ := inv_pos.mpr (by positivity [norm_pos_iff.mpr ch.hu2])
  obtain ⟨C1, hC1_pos, hC1⟩ := hdir_bound e1 he1 (2 * ‖ch.u1‖)⁻¹ hc1_pos
  obtain ⟨C2, hC2_pos, hC2⟩ := hdir_bound e2 he2 (2 * ‖ch.u2‖)⁻¹ hc2_pos
  refine ⟨max C1 C2, lt_of_lt_of_le hC1_pos (le_max_left _ _),
    fun N hN zb wb hz hw hzb hwb hhz0 hhz hhw0 hhw => ?_⟩
  by_cases hcase : (1 : ℝ) / 2 * |hz ^ 2 - hw ^ 2| ≤ |zb - wb|
  · refine (hC1 N hN zb wb hz hw hzb hwb hhz0 hhz hhw0 hhw ?_).trans ?_
    · intro x hx
      have hG := contDiffOn_dirDerivX isOpen_unitDomainR hφR ch.u1
      have hlo := two_step_diff_lower_case1 ch.hδ
        (f := fun z => dirDerivX ch.u1 φR (x, z))
        (f' := fun z => derivT (dirDerivX ch.u1 φR) (x, z))
        (f'' := fun z => derivT (derivT (dirDerivX ch.u1 φR)) (x, z))
        (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR hG x z (hK_sub ⟨hx, hz_m⟩))
        (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hG)
          x z (hK_sub ⟨hx, hz_m⟩))
        (fun z hz_m => ch.hg1_lo x hx z hz_m)
        (fun z hz_m => ch.hg1_d2 x hx z hz_m)
        hzb hwb hhz0 hhz hhw0 hhw hcase
      have hscale : dirDerivX e1 φR (x, zb + hz) + dirDerivX e1 φR (x, zb - hz) -
          dirDerivX e1 φR (x, wb + hw) - dirDerivX e1 φR (x, wb - hw) =
          ‖ch.u1‖⁻¹ * (dirDerivX ch.u1 φR (x, zb + hz) + dirDerivX ch.u1 φR (x, zb - hz) -
            dirDerivX ch.u1 φR (x, wb + hw) - dirDerivX ch.u1 φR (x, wb - hw)) := by
        simp only [e1, dirDerivX_smul]
        ring
      rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ch.hu1))]
      have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (norm_nonneg ch.u1))
      have hcoef : (2 * ‖ch.u1‖)⁻¹ = ‖ch.u1‖⁻¹ * (1 / 2) := by
        field_simp [norm_ne_zero_iff.mpr ch.hu1]
      rw [hcoef, mul_assoc]
      exact hmul
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hcase2 : |zb - wb| ≤ (1 : ℝ) / 2 * |hz ^ 2 - hw ^ 2| := le_of_not_ge hcase
    refine (hC2 N hN zb wb hz hw hzb hwb hhz0 hhz hhw0 hhw ?_).trans ?_
    · intro x hx
      have hG := contDiffOn_dirDerivX isOpen_unitDomainR hφR ch.u2
      have hlo := two_step_diff_lower_case2 ch.hδ
        (f := fun z => dirDerivX ch.u2 φR (x, z))
        (f' := fun z => derivT (dirDerivX ch.u2 φR) (x, z))
        (f'' := fun z => derivT (derivT (dirDerivX ch.u2 φR)) (x, z))
        (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR hG x z (hK_sub ⟨hx, hz_m⟩))
        (fun z hz_m => hasDerivAt_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hG)
          x z (hK_sub ⟨hx, hz_m⟩))
        (fun z hz_m => ch.hg2_d1 x hx z hz_m)
        (fun z hz_m => ch.hg2_lo x hx z hz_m)
        hzb hwb hhz0 hhz hhw0 hhw hcase2
      have hscale : dirDerivX e2 φR (x, zb + hz) + dirDerivX e2 φR (x, zb - hz) -
          dirDerivX e2 φR (x, wb + hw) - dirDerivX e2 φR (x, wb - hw) =
          ‖ch.u2‖⁻¹ * (dirDerivX ch.u2 φR (x, zb + hz) + dirDerivX ch.u2 φR (x, zb - hz) -
            dirDerivX ch.u2 φR (x, wb + hw) - dirDerivX ch.u2 φR (x, wb - hw)) := by
        simp only [e2, dirDerivX_smul]
        ring
      rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ch.hu2))]
      have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (norm_nonneg ch.u2))
      have hcoef : (2 * ‖ch.u2‖)⁻¹ = ‖ch.u2‖⁻¹ * (1 / 2) := by
        field_simp [norm_ne_zero_iff.mpr ch.hu2]
      rw [hcoef, mul_assoc]
      exact hmul
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 5b: 4D dyadic kernel integral bounds -/

lemma dyadic_4d_integral_diag {t0 δ β N : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hN : 0 < N)
    (hβ2 : β ^ 2 * N ≤ 1) :
    ∫ hz in Ioc 0 β, ∫ hw in Ioc 0 β, ∫ zb in Ioc (t0 - δ) (t0 + δ),
      ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤ (2 * δ) / N ^ 2 := by
  have hinner_zb : ∀ hz hw zb : ℝ,
      ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤ N⁻¹ := by
    intro hz hw zb
    rw [← intervalIntegral.integral_of_le (by linarith : t0 - δ ≤ t0 + δ)]
    set lam : ℝ := 1 + N * |hz ^ 2 - hw ^ 2|
    have hlam : 1 ≤ lam := by
      simp only [lam]
      nlinarith [abs_nonneg (hz ^ 2 - hw ^ 2)]
    have hlam_pos : 0 < lam := by linarith
    have heq : (fun wb => ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹) =
        fun wb => ((lam + N * |zb - wb|) ^ 3)⁻¹ := by
      funext wb; simp only [lam]; ring_nf
    rw [heq]
    refine (integral_inv_cube_abs_le (by linarith) hlam_pos hN).trans ?_
    refine inv_anti₀ hN ?_
    have hlam2 : 1 ≤ lam ^ 2 := one_le_pow₀ hlam
    nlinarith
  have hcont_all : Continuous (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) =>
      ((1 + N * (|p.2.1 - p.2.2| + |p.1.1 ^ 2 - p.1.2 ^ 2|)) ^ 3)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun p => pow_ne_zero 3 (by positivity))
    fun_prop
  have hstep1 : ∀ hz hw : ℝ,
      ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤ (2 * δ) * N⁻¹ := by
    intro hz hw
    have hcont_z : Continuous (fun zb => ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹) := by
      have hcont_zw : Continuous (fun p : ℝ × ℝ =>
          ((1 + N * (|p.1 - p.2| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹) := by
        refine Continuous.inv₀ ?_ (fun p => pow_ne_zero 3 (by positivity))
        fun_prop
      exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
        (fun zb => (hcont_zw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun zb => ae_of_all _ fun wb => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [abs_nonneg (zb - wb), abs_nonneg (hz ^ 2 - hw ^ 2)])))
        (integrableOn_const (μ := (volume : Measure ℝ)) (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        (ae_of_all _ fun wb => hcont_zw.comp (continuous_id.prodMk continuous_const))
    have hle : ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ _zb in Ioc (t0 - δ) (t0 + δ), N⁻¹ :=
      setIntegral_mono_on (hcont_z.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (μ := (volume : Measure ℝ)) (C := N⁻¹) (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun zb _ => hinner_zb hz hw zb)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (t0 + δ) - (t0 - δ))] at hle
    have hlen : (t0 + δ) - (t0 - δ) = 2 * δ := by ring
    rwa [hlen] at hle
  have hstep2 : ∀ hz : ℝ,
      ∫ hw in Ioc 0 β, ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤ β * ((2 * δ) * N⁻¹) := by
    intro hz
    have hle : ∫ hw in Ioc 0 β, ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ _hw in Ioc 0 β, ((2 * δ) * N⁻¹) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun hw =>
          setIntegral_nonneg measurableSet_Ioc fun zb _ =>
            setIntegral_nonneg measurableSet_Ioc fun wb _ => by positivity)
        (integrableOn_const (C := (2 * δ) * N⁻¹) (hs := measure_Ioc_lt_top.ne))
        (ae_of_all _ fun hw => hstep1 hz hw)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hβ.le] at hle
    exact hle
  have hstep3 :
      ∫ hz in Ioc 0 β, ∫ hw in Ioc 0 β, ∫ zb in Ioc (t0 - δ) (t0 + δ),
        ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        β * (β * ((2 * δ) * N⁻¹)) := by
    have hle : ∫ hz in Ioc 0 β, ∫ hw in Ioc 0 β, ∫ zb in Ioc (t0 - δ) (t0 + δ),
        ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ _hz in Ioc 0 β, (β * ((2 * δ) * N⁻¹)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun hz =>
          setIntegral_nonneg measurableSet_Ioc fun hw _ =>
            setIntegral_nonneg measurableSet_Ioc fun zb _ =>
              setIntegral_nonneg measurableSet_Ioc fun wb _ => by positivity)
        (integrableOn_const (C := β * ((2 * δ) * N⁻¹)) (hs := measure_Ioc_lt_top.ne))
        (ae_of_all _ fun hz => hstep2 hz)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hβ.le] at hle
    exact hle
  refine hstep3.trans ?_
  have hβ_inv : β ^ 2 ≤ N⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hN).mpr hβ2
  calc β * (β * ((2 * δ) * N⁻¹)) = β ^ 2 * ((2 * δ) * N⁻¹) := by ring
    _ ≤ N⁻¹ * ((2 * δ) * N⁻¹) := mul_le_mul_of_nonneg_right hβ_inv (by positivity)
    _ = (2 * δ) / N ^ 2 := by field_simp [hN.ne']

lemma dyadic_4d_integral_annulus {t0 δ α N : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hN : 0 < N) :
    ∫ hz in Ioc α (2 * α), ∫ hw in Ioc α (2 * α), ∫ zb in Ioc (t0 - δ) (t0 + δ),
      ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤ (2 * δ) / N ^ 2 := by
  have hstep1 : ∀ hz hw : ℝ,
      ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        (2 * δ) * (N * (1 + N * |hz ^ 2 - hw ^ 2|) ^ 2)⁻¹ := by
    intro hz hw
    have hinner : ∀ zb : ℝ,
        ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
          (N * (1 + N * |hz ^ 2 - hw ^ 2|) ^ 2)⁻¹ := by
      intro zb
      rw [← intervalIntegral.integral_of_le (by linarith : t0 - δ ≤ t0 + δ)]
      set lam : ℝ := 1 + N * |hz ^ 2 - hw ^ 2|
      have hlam_pos : 0 < lam := by positivity
      have heq : (fun wb => ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹) =
          fun wb => ((lam + N * |zb - wb|) ^ 3)⁻¹ := by
        funext wb; simp only [lam]; ring_nf
      rw [heq]
      exact integral_inv_cube_abs_le (by linarith) hlam_pos hN
    have hle : ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ _zb in Ioc (t0 - δ) (t0 + δ), (N * (1 + N * |hz ^ 2 - hw ^ 2|) ^ 2)⁻¹ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun zb =>
          setIntegral_nonneg measurableSet_Ioc fun wb _ => by positivity)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_of_all _ fun zb => hinner zb)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ (t0 + δ) - (t0 - δ))] at hle
    have hlen : (t0 + δ) - (t0 - δ) = 2 * δ := by ring
    rwa [hlen] at hle
  have hstep2 : ∀ hz ∈ Ioc α (2 * α),
      ∫ hw in Ioc α (2 * α), ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        (2 * δ) * N⁻¹ * (2 * (N * (2 * α))⁻¹) := by
    intro hz hhz
    have hcont_hw : Continuous (fun hw => (2 * δ) * N⁻¹ * ((1 + (N * (2 * α)) * |hz - hw|) ^ 2)⁻¹) := by
      refine continuous_const.mul (Continuous.inv₀ ?_ (fun hw => pow_ne_zero 2 (by positivity)))
      fun_prop
    have hdom_int : IntegrableOn
        (fun hw => (2 * δ) * N⁻¹ * ((1 + (N * (2 * α)) * |hz - hw|) ^ 2)⁻¹)
        (Ioc α (2 * α)) volume :=
      hcont_hw.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle : ∫ hw in Ioc α (2 * α), ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
        ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ hw in Ioc α (2 * α), (2 * δ) * N⁻¹ * ((1 + (N * (2 * α)) * |hz - hw|) ^ 2)⁻¹ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun hw =>
          setIntegral_nonneg measurableSet_Ioc fun zb _ =>
            setIntegral_nonneg measurableSet_Ioc fun wb _ => by positivity)
        hdom_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with hw hhw
      refine (hstep1 hz hw).trans ?_
      rw [mul_inv, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdiff_ge : 2 * α * |hz - hw| ≤ |hz ^ 2 - hw ^ 2| := by
        have hfac : hz ^ 2 - hw ^ 2 = (hz - hw) * (hz + hw) := by ring
        have hsum_pos : 0 < hz + hw := by linarith [hhz.1, hhw.1]
        rw [hfac, abs_mul, abs_of_pos hsum_pos]
        have hsum : 2 * α ≤ hz + hw := by linarith [hhz.1, hhw.1]
        nlinarith [abs_nonneg (hz - hw)]
      have hbase : 1 + N * (2 * α) * |hz - hw| ≤ 1 + N * |hz ^ 2 - hw ^ 2| := by
        have := mul_le_mul_of_nonneg_left hdiff_ge hN.le
        linarith
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) hbase 2
    refine hle.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : α ≤ 2 * α)]
    exact mul_le_mul_of_nonneg_left (integral_inv_sq_abs_le (by linarith) (by positivity))
      (by positivity)
  have hstep3 :
      ∫ hz in Ioc α (2 * α), ∫ hw in Ioc α (2 * α), ∫ zb in Ioc (t0 - δ) (t0 + δ),
        ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        α * ((2 * δ) * N⁻¹ * (2 * (N * (2 * α))⁻¹)) := by
    have hle : ∫ hz in Ioc α (2 * α), ∫ hw in Ioc α (2 * α), ∫ zb in Ioc (t0 - δ) (t0 + δ),
        ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ ≤
        ∫ _hz in Ioc α (2 * α), ((2 * δ) * N⁻¹ * (2 * (N * (2 * α))⁻¹)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun hz =>
          setIntegral_nonneg measurableSet_Ioc fun hw _ =>
            setIntegral_nonneg measurableSet_Ioc fun zb _ =>
              setIntegral_nonneg measurableSet_Ioc fun wb _ => by positivity)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with hz hhz
      exact hstep2 hz hhz
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show 2 * α - α = α by ring, ENNReal.toReal_ofReal hα.le] at hle
    exact hle
  refine hstep3.trans ?_
  have heq : α * ((2 * δ) * N⁻¹ * (2 * (N * (2 * α))⁻¹)) = (2 * δ) / N ^ 2 := by
    field_simp [hα.ne', hN.ne']
  rw [heq]

/-! ## Section 6: Localized Carleson-Sjolin estimate -/

lemma eLpNorm_two_le_of_integral_sq_le {T : Space 2 → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hT_int : Integrable (fun x : Space 2 => ‖T x‖ ^ 2) volume)
    (hle : ∫ x : Space 2, ‖T x‖ ^ 2 ≤ R ^ 2) :
    eLpNorm T (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal R := by
  have hp0 : ENNReal.ofReal (2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have hpt : ∀ x : Space 2, ‖T x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖T x‖ ^ 2) := by
    intro x
    rw [← ofReal_norm, ← Real.rpow_two ‖T x‖,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ fun x => sq_nonneg _)]
  calc (ENNReal.ofReal (∫ x : Space 2, ‖T x‖ ^ 2)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (R ^ 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)
    _ = ENNReal.ofReal ((R ^ 2) ^ (1 / (2 : ℝ))) :=
        (ENNReal.ofReal_rpow_of_nonneg (sq_nonneg R) (by positivity))
    _ = ENNReal.ofReal R := by
        congr 1
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR]
        norm_num

lemma eLpNorm_sq_eq {g : Space 2 → ℂ} {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => (g x) ^ 2) (ENNReal.ofReal (q / 2)) volume =
      (eLpNorm g (ENNReal.ofReal q) volume) ^ (2 : ℝ) := by
  have hq2 : 0 < q / 2 := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq2).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq2.le,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  have hpt : ∀ x : Space 2, ‖(g x) ^ 2‖ₑ ^ (q / 2) = ‖g x‖ₑ ^ q := by
    intro x
    rw [enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpt, ← ENNReal.rpow_mul]
  congr 1
  field_simp [hq.ne']

lemma eLpNorm_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Space 2 → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (F i) volume) :
    eLpNorm (fun x => ∑ i ∈ s, F i x) p volume ≤ ∑ i ∈ s, eLpNorm (F i) p volume := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change eLpNorm (0 : Space 2 → ℂ) p volume ≤ 0
      rw [eLpNorm_zero]
  | insert a s ha ih =>
      have hma : AEStronglyMeasurable (F a) volume := hm a (Finset.mem_insert_self a s)
      have hms : ∀ i ∈ s, AEStronglyMeasurable (F i) volume :=
        fun i hi => hm i (Finset.mem_insert_of_mem hi)
      have hsum_m : AEStronglyMeasurable (fun x => ∑ i ∈ s, F i x) volume :=
        Finset.aestronglyMeasurable_fun_sum s (fun i hi => hms i hi)
      have hfun : (fun x => ∑ i ∈ insert a s, F i x) =
          F a + fun x => ∑ i ∈ s, F i x := by
        funext x
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (eLpNorm_add_le hma hsum_m hp).trans (add_le_add_right (ih hms) _)

lemma integral_Ioc_dyadic_split {δ : ℝ} (hδ : 0 < δ) (F : ℝ → ℂ)
    (hF : IntegrableOn F (Ioc 0 δ) volume) :
    ∀ J : ℕ,
      ∫ h in Ioc 0 δ, F h =
        (∫ h in Ioc 0 (δ / (2 : ℝ) ^ J), F h) +
          ∑ j ∈ Finset.range J,
            ∫ h in Ioc (δ / (2 : ℝ) ^ (j + 1)) (δ / (2 : ℝ) ^ j), F h := by
  intro J
  induction J with
  | zero => simp
  | succ n ih =>
      have h0 : (0 : ℝ) ≤ δ / (2 : ℝ) ^ (n + 1) := by positivity
      have hle : δ / (2 : ℝ) ^ (n + 1) ≤ δ / (2 : ℝ) ^ n := by
        refine div_le_div_of_nonneg_left hδ.le (by positivity) ?_
        rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have hsub1 : Ioc 0 (δ / (2 : ℝ) ^ (n + 1)) ⊆ Ioc 0 δ :=
        Ioc_subset_Ioc_right (div_le_self hδ.le (one_le_pow₀ (by norm_num)))
      have hsub2 : Ioc (δ / (2 : ℝ) ^ (n + 1)) (δ / (2 : ℝ) ^ n) ⊆ Ioc 0 δ :=
        Ioc_subset_Ioc h0 (div_le_self hδ.le (one_le_pow₀ (by norm_num)))
      have hsplit : ∫ h in Ioc 0 (δ / (2 : ℝ) ^ n), F h =
          (∫ h in Ioc 0 (δ / (2 : ℝ) ^ (n + 1)), F h) +
            ∫ h in Ioc (δ / (2 : ℝ) ^ (n + 1)) (δ / (2 : ℝ) ^ n), F h := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hF.mono_set hsub1) (hF.mono_set hsub2), Ioc_union_Ioc_eq_Ioc h0 hle]
      rw [ih, hsplit, Finset.sum_range_succ]
      ring

noncomputable def locKernel (φ a : Domain 1 → ℝ) (N : ℝ) (x : Space 2) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv t) : ℂ)) * (a (x, toSpace1Equiv t) : ℂ)

noncomputable def locProd (φ a : Domain 1 → ℝ) (N : ℝ) (g : ℝ → ℂ)
    (x : Space 2) (t1 t2 : ℝ) : ℂ :=
  locKernel φ a N x t1 * locKernel φ a N x t2 * g t1 * g t2

noncomputable def dyadicPiece (φ a : Domain 1 → ℝ) (N t0 δ : ℝ) (g : ℝ → ℂ)
    (α β : ℝ) (x : Space 2) : ℂ :=
  ∫ h in Ioc α β, ∫ zb in Ioc (t0 - δ) (t0 + δ), locProd φ a N g x (zb - h) (zb + h)

lemma locKernel_continuous {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    (hsupp : tsupport a ⊆ unitDomain 1) (N : ℝ) :
    Continuous (Function.uncurry (locKernel φ a N)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ unitDomainR
  · have hφc : ContinuousAt (fun q : Space 2 × ℝ => φ (q.1, toSpace1Equiv q.2)) p :=
      (contDiffOn_phiR hφ).continuousOn.continuousAt (isOpen_unitDomainR.mem_nhds hp)
    have hac : ContinuousAt (fun q : Space 2 × ℝ => a (q.1, toSpace1Equiv q.2)) p :=
      (ha.continuous.comp (continuous_fst.prodMk (toSpace1Equiv.continuous.comp continuous_snd))).continuousAt
    exact (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hφc))).mul
      (Complex.continuous_ofReal.continuousAt.comp hac)
  · have hopen : IsOpen ((tsupport a)ᶜ) := (isClosed_tsupport a).isOpen_compl
    have hcont_map : Continuous (fun q : Space 2 × ℝ => (q.1, toSpace1Equiv q.2)) :=
      continuous_fst.prodMk (toSpace1Equiv.continuous.comp continuous_snd)
    have hU : IsOpen ((fun q : Space 2 × ℝ => (q.1, toSpace1Equiv q.2)) ⁻¹' (tsupport a)ᶜ) :=
      hopen.preimage hcont_map
    have hmem : p ∈ (fun q : Space 2 × ℝ => (q.1, toSpace1Equiv q.2)) ⁻¹' (tsupport a)ᶜ := by
      intro hts
      exact hp ((mem_unitDomainR_iff p).mpr (hsupp hts))
    have hev : Function.uncurry (locKernel φ a N) =ᶠ[nhds p] fun _ => (0 : ℂ) := by
      filter_upwards [hU.mem_nhds hmem] with q hq
      simp [Function.uncurry, locKernel, image_eq_zero_of_notMem_tsupport hq]
    exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm

lemma locProd_norm_le {φ a : Domain 1 → ℝ} {Ma : ℝ} (hMa : 0 ≤ Ma)
    (haM : ∀ p : Domain 1, |a p| ≤ Ma) (N : ℝ) {g : ℝ → ℂ} (hg_bdd : ∀ t, ‖g t‖ ≤ 1)
    (x : Space 2) (t1 t2 : ℝ) :
    ‖locProd φ a N g x t1 t2‖ ≤ Ma ^ 2 := by
  have hk : ∀ t, ‖locKernel φ a N x t‖ ≤ Ma := fun t => by
    simp only [locKernel, norm_mul, OMA.R_arxiv_2210_05851_R1.norm_exp_phase, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact haM (x, toSpace1Equiv t)
  simp only [locProd, norm_mul]
  have h12 : ‖locKernel φ a N x t1‖ * ‖locKernel φ a N x t2‖ ≤ Ma * Ma :=
    mul_le_mul (hk t1) (hk t2) (norm_nonneg _) hMa
  have h34 : ‖g t1‖ * ‖g t2‖ ≤ 1 * 1 := mul_le_mul (hg_bdd t1) (hg_bdd t2) (norm_nonneg _) zero_le_one
  have hprod := mul_le_mul h12 h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hMa hMa)
  linarith [show ‖locKernel φ a N x t1‖ * ‖locKernel φ a N x t2‖ * ‖g t1‖ * ‖g t2‖ =
    (‖locKernel φ a N x t1‖ * ‖locKernel φ a N x t2‖) * (‖g t1‖ * ‖g t2‖) by ring,
    show Ma * Ma * (1 * 1) = Ma ^ 2 by ring]

lemma oscillatory_sq_eq_dyadicPiece {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    {x0 : Space 2} {t0 δ Ma : ℝ} (hδ : 0 < δ) (hMa : 0 ≤ Ma)
    (haM : ∀ p : Domain 1, |a p| ≤ Ma)
    (hsupp_unit : tsupport a ⊆ unitDomain 1)
    (hsupp_a : tsupport a ⊆ Metric.ball x0 δ ×ˢ Metric.ball (toSpace1Equiv t0) δ)
    (N : ℝ) {g : ℝ → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ t, ‖g t‖ ≤ 1)
    (x : Space 2) :
    (∫ t : ℝ, locKernel φ a N x t * g t) ^ 2 = (4 : ℂ) * dyadicPiece φ a N t0 δ g 0 δ x := by
  have hk_cont := locKernel_continuous hφ ha hsupp_unit N
  have hk_zero_t : ∀ t : ℝ, δ ≤ |t - t0| → locKernel φ a N x t = 0 := by
    intro t ht
    have hnot : (x, toSpace1Equiv t) ∉ tsupport a := by
      intro h
      have h2 := (hsupp_a h).2
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map,
        Real.norm_eq_abs] at h2
      linarith
    simp [locKernel, image_eq_zero_of_notMem_tsupport hnot]
  have hP_symm : ∀ t1 t2, locProd φ a N g x t1 t2 = locProd φ a N g x t2 t1 :=
    fun t1 t2 => by simp only [locProd]; ring
  have hP_zero_t1 : ∀ t1 t2, δ ≤ |t1 - t0| → locProd φ a N g x t1 t2 = 0 :=
    fun t1 t2 ht => by simp [locProd, hk_zero_t t1 ht]
  have hP_zero_t2 : ∀ t1 t2, δ ≤ |t2 - t0| → locProd φ a N g x t1 t2 = 0 :=
    fun t1 t2 ht => by simp [locProd, hk_zero_t t2 ht]
  rw [sq]
  have hstep1 : (∫ t1 : ℝ, locKernel φ a N x t1 * g t1) *
      (∫ t2 : ℝ, locKernel φ a N x t2 * g t2) =
      ∫ t1 : ℝ, ∫ t2 : ℝ, locProd φ a N g x t1 t2 := by
    rw [← integral_mul_const]
    congr 1; funext t1
    rw [← integral_const_mul]
    congr 1; funext t2
    simp only [locProd]; ring
  rw [hstep1]
  have hstep2 : (∫ t1 : ℝ, ∫ t2 : ℝ, locProd φ a N g x t1 t2) =
      ∫ t1 : ℝ, ∫ d : ℝ, locProd φ a N g x t1 (t1 + d) := by
    congr 1; funext t1
    exact (integral_add_left_eq_self (fun t2 => locProd φ a N g x t1 t2) t1).symm
  rw [hstep2]
  have hP_shift_int : Integrable (fun p : ℝ × ℝ => locProd φ a N g x p.1 (p.1 + p.2))
      (volume.prod volume) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x p.1) :=
      (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.1 + p.2)) :=
      (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_fst.add measurable_snd)
    have hm3 : Measurable (fun p : ℝ × ℝ => g p.1) := hg_meas.comp measurable_fst
    have hm4 : Measurable (fun p : ℝ × ℝ => g (p.1 + p.2)) :=
      hg_meas.comp (measurable_fst.add measurable_snd)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => locProd φ a N g x p.1 (p.1 + p.2))
        (volume.prod volume) :=
      (((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable
    have hfin : (volume.prod volume) (Icc (t0 - δ) (t0 + δ) ×ˢ Icc (-2 * δ) (2 * δ)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hdom : Integrable
        ((Icc (t0 - δ) (t0 + δ) ×ˢ Icc (-2 * δ) (2 * δ)).indicator (fun _ => Ma ^ 2))
        (volume.prod volume) :=
      (integrableOn_const (C := Ma ^ 2) (hs := hfin)).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Icc (t0 - δ) (t0 + δ) ×ˢ Icc (-2 * δ) (2 * δ)
    · rw [Set.indicator_of_mem hp]; exact locProd_norm_le hMa haM N hg_bdd x p.1 (p.1 + p.2)
    · rw [Set.indicator_of_notMem hp]
      by_cases h1 : p.1 ∈ Icc (t0 - δ) (t0 + δ)
      · have h2 : p.2 ∉ Icc (-2 * δ) (2 * δ) := fun h => hp ⟨h1, h⟩
        have hge : δ ≤ |(p.1 + p.2) - t0| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h2
          rcases h2 with hlt | hgt
          · rw [abs_of_nonpos (by linarith [h1.2])]; linarith [h1.2]
          · rw [abs_of_nonneg (by linarith [h1.1])]; linarith [h1.1]
        rw [hP_zero_t2 p.1 (p.1 + p.2) hge, norm_zero]
      · have hge : δ ≤ |p.1 - t0| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
          rcases h1 with hlt | hgt
          · rw [abs_of_nonpos (by linarith [hδ])]; linarith
          · rw [abs_of_nonneg (by linarith [hδ])]; linarith
        rw [hP_zero_t1 p.1 (p.1 + p.2) hge, norm_zero]
  rw [integral_integral_swap hP_shift_int]
  have hstep3 : ∀ d : ℝ,
      (∫ t1 : ℝ, locProd φ a N g x t1 (t1 + d)) =
        ∫ zb : ℝ, locProd φ a N g x (zb - d / 2) (zb + d / 2) := by
    intro d
    have hsh := (integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun t1 => locProd φ a N g x t1 (t1 + d)) (d / 2)).symm
    rw [hsh]
    congr 1; funext zb
    rw [show zb - d / 2 + d = zb + d / 2 by ring]
  simp_rw [hstep3]
  let Q : ℝ → ℂ := fun h => ∫ zb : ℝ, locProd φ a N g x (zb - h) (zb + h)
  have hstep4 : (∫ d : ℝ, ∫ zb : ℝ, locProd φ a N g x (zb - d / 2) (zb + d / 2)) =
      (2 : ℂ) * ∫ h : ℝ, Q h := by
    have hsc := Measure.integral_comp_mul_left
      (fun d : ℝ => ∫ zb : ℝ, locProd φ a N g x (zb - d / 2) (zb + d / 2)) (2 : ℝ)
    have hsimp : (fun h : ℝ => ∫ zb : ℝ, locProd φ a N g x (zb - 2 * h / 2) (zb + 2 * h / 2)) = Q := by
      funext h; simp only [Q, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hsimp, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] at hsc
    have hsc2 : (2 : ℝ) • ∫ h : ℝ, Q h =
        ∫ d : ℝ, ∫ zb : ℝ, locProd φ a N g x (zb - d / 2) (zb + d / 2) := by
      rw [hsc, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    rw [← hsc2, Complex.real_smul]
    norm_cast
  rw [hstep4]
  have hQ_even : ∀ h : ℝ, Q (-h) = Q h := by
    intro h
    simp only [Q]
    congr 1; funext zb
    rw [sub_neg_eq_add, show zb + -h = zb - h by ring, hP_symm]
  have hQ_zero : ∀ h : ℝ, δ ≤ |h| → Q h = 0 := by
    intro h hh
    simp only [Q]
    have hpt : ∀ zb : ℝ, locProd φ a N g x (zb - h) (zb + h) = 0 := by
      intro zb
      by_cases h1 : δ ≤ |(zb - h) - t0|
      · exact hP_zero_t1 _ _ h1
      · have hlt : |(zb - h) - t0| < δ := not_le.mp h1
        have h2 : δ ≤ |(zb + h) - t0| := by
          have htri : |2 * h| = |((zb + h) - t0) - ((zb - h) - t0)| := by congr 1; ring
          have hle := abs_sub ((zb + h) - t0) ((zb - h) - t0)
          rw [← htri, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
          linarith
        exact hP_zero_t2 _ _ h2
    simp [hpt]
  have hQ_int : Integrable Q volume := by
    have hcomp_int : Integrable (fun d : ℝ => ∫ zb : ℝ, locProd φ a N g x (zb - d / 2) (zb + d / 2))
        volume :=
      hP_shift_int.integral_prod_right.congr (ae_of_all _ fun d => hstep3 d)
    have h2 := hcomp_int.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    refine h2.congr (ae_of_all _ fun h => ?_)
    simp [Q, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hsplit : ∫ h : ℝ, Q h = (∫ h in Ioi 0, Q h) + ∫ h in Iic 0, Q h := by
    have h := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hQ_int
    rw [Set.compl_Ioi] at h
    exact h.symm
  have hneg_eq : ∫ h in Iic 0, Q h = ∫ h in Ioi 0, Q h := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    have hsc := Measure.integral_comp_mul_left ((Iio (0 : ℝ)).indicator Q) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hsc
    rw [← hsc]
    congr 1; funext h
    by_cases hh : h ∈ Ioi (0 : ℝ)
    · have hneg : (-1 : ℝ) * h ∈ Iio (0 : ℝ) := by simp [Set.mem_Iio]; linarith [Set.mem_Ioi.mp hh]
      rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hh, neg_one_mul, hQ_even]
    · have hneg : (-1 : ℝ) * h ∉ Iio (0 : ℝ) := by
        simp only [Set.mem_Iio, not_lt]
        have : h ≤ 0 := not_lt.mp hh
        linarith
      rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hh]
  have hIoi_eq : ∫ h in Ioi 0, Q h = ∫ h in Ioc 0 δ, Q h := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; funext h
    by_cases h1 : h ∈ Ioc 0 δ
    · have h1' : h ∈ Ioi (0 : ℝ) := h1.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1']
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : h ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem h2]
        have hgt : δ < h := by
          rw [Set.mem_Ioc, not_and_or, not_le] at h1
          exact h1.resolve_left (not_not.mpr h2)
        exact hQ_zero h (by rw [abs_of_pos h2]; linarith)
      · rw [Set.indicator_of_notMem h2]
  have hQ_inner : ∀ h ∈ Ioc 0 δ,
      Q h = ∫ zb in Ioc (t0 - δ) (t0 + δ), locProd φ a N g x (zb - h) (zb + h) := by
    intro h hh
    simp only [Q]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext zb
    by_cases hzb : zb ∈ Ioc (t0 - δ) (t0 + δ)
    · rw [Set.indicator_of_mem hzb]
    · rw [Set.indicator_of_notMem hzb]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hzb
      rcases hzb with hle | hgt
      · exact hP_zero_t1 _ _ (by rw [abs_of_nonpos (by linarith [hle, hh.1])]; linarith [hle, hh.1])
      · exact hP_zero_t2 _ _ (by rw [abs_of_nonneg (by linarith [hgt, hh.1])]; linarith [hgt, hh.1])
  rw [hsplit, hneg_eq, hIoi_eq, setIntegral_congr_fun measurableSet_Ioc hQ_inner]
  simp only [dyadicPiece]
  ring

lemma dyadicPiece_props {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    (ch : LocalChart φ) {Ma : ℝ} (hMa : 0 ≤ Ma)
    (haM : ∀ p : Domain 1, |a p| ≤ Ma)
    (hsupp_unit : tsupport a ⊆ unitDomain 1)
    (hsupp_a : tsupport a ⊆ Metric.ball ch.x0 ch.δ ×ˢ Metric.ball (toSpace1Equiv ch.t0) ch.δ)
    (N : ℝ)
    {g : ℝ → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ t, ‖g t‖ ≤ 1)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβδ : β ≤ ch.δ) :
    Continuous (dyadicPiece φ a N ch.t0 ch.δ g α β) ∧
    (∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ → dyadicPiece φ a N ch.t0 ch.δ g α β x = 0) ∧
    (∀ x : Space 2, ‖dyadicPiece φ a N ch.t0 ch.δ g α β x‖ ≤ (β - α) * (2 * ch.δ * Ma ^ 2)) := by
  have _ := hα0
  have _ := hβδ
  have hk_cont := locKernel_continuous hφ ha hsupp_unit N
  have hk_zero_x : ∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ → ∀ t : ℝ, locKernel φ a N x t = 0 := by
    intro x hx t
    have hnot : (x, toSpace1Equiv t) ∉ tsupport a := fun h => hx (hsupp_a h).1
    simp [locKernel, image_eq_zero_of_notMem_tsupport hnot]
  let μS : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)))
  have : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hT_prod : ∀ x : Space 2,
      dyadicPiece φ a N ch.t0 ch.δ g α β x =
        ∫ p : ℝ × ℝ, locProd φ a N g x (p.2 - p.1) (p.2 + p.1) ∂μS := by
    intro x
    have hint_p : Integrable (fun p : ℝ × ℝ => locProd φ a N g x (p.2 - p.1) (p.2 + p.1)) μS := by
      have hm1 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 - p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.sub measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 + p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.add measurable_fst)
      have hm3 : Measurable (fun p : ℝ × ℝ => g (p.2 - p.1)) :=
        hg_meas.comp (measurable_snd.sub measurable_fst)
      have hm4 : Measurable (fun p : ℝ × ℝ => g (p.2 + p.1)) :=
        hg_meas.comp (measurable_snd.add measurable_fst)
      exact (integrable_const (Ma ^ 2)).mono'
        ((((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable)
        (ae_of_all _ fun p => locProd_norm_le hMa haM N hg_bdd x (p.2 - p.1) (p.2 + p.1))
    exact (integral_prod _ hint_p).symm
  have hT_cont : Continuous (dyadicPiece φ a N ch.t0 ch.δ g α β) := by
    have heq : dyadicPiece φ a N ch.t0 ch.δ g α β =
        fun x => ∫ p : ℝ × ℝ, locProd φ a N g x (p.2 - p.1) (p.2 + p.1) ∂μS :=
      funext hT_prod
    rw [heq]
    refine continuous_of_dominated (bound := fun _ => Ma ^ 2) (fun x => ?_)
      (fun x => ae_of_all _ fun p => locProd_norm_le hMa haM N hg_bdd x (p.2 - p.1) (p.2 + p.1))
      (integrable_const (Ma ^ 2)) (ae_of_all _ fun p => ?_)
    · have hm1 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 - p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.sub measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 + p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.add measurable_fst)
      have hm3 : Measurable (fun p : ℝ × ℝ => g (p.2 - p.1)) :=
        hg_meas.comp (measurable_snd.sub measurable_fst)
      have hm4 : Measurable (fun p : ℝ × ℝ => g (p.2 + p.1)) :=
        hg_meas.comp (measurable_snd.add measurable_fst)
      exact (((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable
    · have hc1 : Continuous (fun x : Space 2 => locKernel φ a N x (p.2 - p.1)) :=
        hk_cont.comp (continuous_id.prodMk continuous_const)
      have hc2 : Continuous (fun x : Space 2 => locKernel φ a N x (p.2 + p.1)) :=
        hk_cont.comp (continuous_id.prodMk continuous_const)
      exact ((hc1.mul hc2).mul continuous_const).mul continuous_const
  have hT_zero : ∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ →
      dyadicPiece φ a N ch.t0 ch.δ g α β x = 0 := by
    intro x hx
    simp only [dyadicPiece, locProd, hk_zero_x x hx, zero_mul, integral_zero]
  have hT_inf : ∀ x : Space 2,
      ‖dyadicPiece φ a N ch.t0 ch.δ g α β x‖ ≤ (β - α) * (2 * ch.δ * Ma ^ 2) := by
    intro x
    rw [hT_prod x]
    have h1 := norm_integral_le_integral_norm (μ := μS)
      (fun p : ℝ × ℝ => locProd φ a N g x (p.2 - p.1) (p.2 + p.1))
    have h2 : ∫ p : ℝ × ℝ, ‖locProd φ a N g x (p.2 - p.1) (p.2 + p.1)‖ ∂μS ≤
        ∫ _p : ℝ × ℝ, Ma ^ 2 ∂μS :=
      integral_mono_of_nonneg (ae_of_all _ fun p => norm_nonneg _) (integrable_const _)
        (ae_of_all _ fun p => locProd_norm_le hMa haM N hg_bdd x (p.2 - p.1) (p.2 + p.1))
    refine (h1.trans h2).trans ?_
    rw [integral_const, smul_eq_mul, Measure.real]
    have hvol : μS Set.univ = volume (Ioc α β) * volume (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)) := by
      simp only [μS, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    rw [hvol, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ),
      ENNReal.toReal_ofReal (by linarith [ch.hδ] : 0 ≤ (ch.t0 + ch.δ) - (ch.t0 - ch.δ))]
    have hlen : (ch.t0 + ch.δ) - (ch.t0 - ch.δ) = 2 * ch.δ := by ring
    rw [hlen]
    linarith
  exact ⟨hT_cont, hT_zero, hT_inf⟩

noncomputable def dyadicPieceProd (φ a : Domain 1 → ℝ) (N : ℝ) (g : ℝ → ℂ)
    (x : Space 2) (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  locProd φ a N g x (pq.1.2 - pq.1.1) (pq.1.2 + pq.1.1) *
    starRingEnd ℂ (locProd φ a N g x (pq.2.2 - pq.2.1) (pq.2.2 + pq.2.1))

lemma dyadicPieceProd_measurable {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    (hsupp_unit : tsupport a ⊆ unitDomain 1) (N : ℝ)
    {g : ℝ → ℂ} (hg_meas : Measurable g) :
    Measurable (Function.uncurry (dyadicPieceProd φ a N g)) := by
  have hmk : Measurable (Function.uncurry (locKernel φ a N)) :=
    (locKernel_continuous hφ ha hsupp_unit N).measurable
  have hm_x : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) => z.1) := measurable_fst
  have hm_p1 : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hm_p2 : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hm_q1 : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_q2 : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hm_pm := hm_p2.sub hm_p1
  have hm_pp := hm_p2.add hm_p1
  have hm_qm := hm_q2.sub hm_q1
  have hm_qp := hm_q2.add hm_q1
  have hmL : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      locProd φ a N g z.1 (z.2.1.2 - z.2.1.1) (z.2.1.2 + z.2.1.1)) :=
    (((hmk.comp (hm_x.prodMk hm_pm)).mul (hmk.comp (hm_x.prodMk hm_pp))).mul
      (hg_meas.comp hm_pm)).mul (hg_meas.comp hm_pp)
  have hmR : Measurable (fun z : Space 2 × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      locProd φ a N g z.1 (z.2.2.2 - z.2.2.1) (z.2.2.2 + z.2.2.1)) :=
    (((hmk.comp (hm_x.prodMk hm_qm)).mul (hmk.comp (hm_x.prodMk hm_qp))).mul
      (hg_meas.comp hm_qm)).mul (hg_meas.comp hm_qp)
  exact hmL.mul (Complex.continuous_conj.measurable.comp hmR)

lemma dyadicPieceProd_norm_le {φ a : Domain 1 → ℝ} {Ma : ℝ} (hMa : 0 ≤ Ma)
    (haM : ∀ p : Domain 1, |a p| ≤ Ma) (N : ℝ) {g : ℝ → ℂ} (hg_bdd : ∀ t, ‖g t‖ ≤ 1)
    (x : Space 2) (pq : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖dyadicPieceProd φ a N g x pq‖ ≤ Ma ^ 4 := by
  simp only [dyadicPieceProd, norm_mul, RCLike.norm_conj]
  have h1 := locProd_norm_le (φ := φ) hMa haM N hg_bdd x (pq.1.2 - pq.1.1) (pq.1.2 + pq.1.1)
  have h2 := locProd_norm_le (φ := φ) hMa haM N hg_bdd x (pq.2.2 - pq.2.1) (pq.2.2 + pq.2.1)
  have hmul := mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg Ma)
  linarith [show Ma ^ 2 * Ma ^ 2 = Ma ^ 4 by ring]

lemma dyadicPieceProd_measurable_at {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    (hsupp_unit : tsupport a ⊆ unitDomain 1) (N : ℝ)
    {g : ℝ → ℂ} (hg_meas : Measurable g) (x : Space 2) :
    Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => dyadicPieceProd φ a N g x pq) := by
  have hkx : Measurable (fun t : ℝ => locKernel φ a N x t) :=
    ((locKernel_continuous hφ ha hsupp_unit N).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hmP : Measurable (fun p : ℝ × ℝ => locProd φ a N g x (p.2 - p.1) (p.2 + p.1)) :=
    (((hkx.comp (measurable_snd.sub measurable_fst)).mul
      (hkx.comp (measurable_snd.add measurable_fst))).mul
      (hg_meas.comp (measurable_snd.sub measurable_fst))).mul
      (hg_meas.comp (measurable_snd.add measurable_fst))
  exact (hmP.comp measurable_fst).mul
    (Complex.continuous_conj.measurable.comp (hmP.comp measurable_snd))

lemma dyadicPieceProd_integral_x (φ a : Domain 1 → ℝ) (N : ℝ) (g : ℝ → ℂ)
    (pq : (ℝ × ℝ) × (ℝ × ℝ)) :
    ∫ x : Space 2, dyadicPieceProd φ a N g x pq =
      (g (pq.1.2 - pq.1.1) * g (pq.1.2 + pq.1.1) *
        starRingEnd ℂ (g (pq.2.2 - pq.2.1)) * starRingEnd ℂ (g (pq.2.2 + pq.2.1))) *
        kernel2D φ a N pq.1.2 pq.1.1 pq.2.2 pq.2.1 := by
  unfold kernel2D
  rw [← integral_const_mul]
  congr 1; funext x
  simp only [dyadicPieceProd, locProd, locKernel, map_mul]
  have hconj_exp : ∀ r : ℝ,
      starRingEnd ℂ (Complex.exp (Complex.I * (N : ℂ) * (r : ℂ))) =
        Complex.exp (-(Complex.I * (N : ℂ) * (r : ℂ))) := by
    intro r
    rw [← Complex.exp_conj]
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hconj_exp, hconj_exp, Complex.conj_ofReal, Complex.conj_ofReal]
  have hexp_prod :
      Complex.exp (Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv (pq.1.2 - pq.1.1)) : ℂ)) *
        Complex.exp (Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv (pq.1.2 + pq.1.1)) : ℂ)) *
        Complex.exp (-(Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv (pq.2.2 - pq.2.1)) : ℂ))) *
        Complex.exp (-(Complex.I * (N : ℂ) * (φ (x, toSpace1Equiv (pq.2.2 + pq.2.1)) : ℂ))) =
      Complex.exp (Complex.I * (N : ℂ) *
        ((φ (x, toSpace1Equiv (pq.1.2 + pq.1.1)) + φ (x, toSpace1Equiv (pq.1.2 - pq.1.1)) -
          φ (x, toSpace1Equiv (pq.2.2 + pq.2.1)) - φ (x, toSpace1Equiv (pq.2.2 - pq.2.1)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  push_cast at hexp_prod ⊢
  linear_combination
    (a (x, toSpace1Equiv (pq.1.2 - pq.1.1)) : ℂ) * (a (x, toSpace1Equiv (pq.1.2 + pq.1.1)) : ℂ) *
    (a (x, toSpace1Equiv (pq.2.2 - pq.2.1)) : ℂ) * (a (x, toSpace1Equiv (pq.2.2 + pq.2.1)) : ℂ) *
    g (pq.1.2 - pq.1.1) * g (pq.1.2 + pq.1.1) *
    starRingEnd ℂ (g (pq.2.2 - pq.2.1)) * starRingEnd ℂ (g (pq.2.2 + pq.2.1)) * hexp_prod

lemma dyadic_kernel_prod_integrable {t0 δ α β N : ℝ} (hN : 0 ≤ N) :
    Integrable
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹)
      (((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (t0 - δ) (t0 + δ)))).prod
        ((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (t0 - δ) (t0 + δ))))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (t0 - δ) (t0 + δ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun pq => ?_)
  · refine (Continuous.inv₀ ?_ (fun pq => pow_ne_zero 3 (by positivity))).aestronglyMeasurable
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀
      (by nlinarith [abs_nonneg (pq.1.2 - pq.2.2), abs_nonneg (pq.1.1 ^ 2 - pq.2.1 ^ 2)]))

lemma dyadic_kernel_prod_eq_iterated {t0 δ α β N : ℝ} (hN : 0 ≤ N) :
    ∫ pq : (ℝ × ℝ) × (ℝ × ℝ),
      ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹
      ∂(((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (t0 - δ) (t0 + δ)))).prod
        ((volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (t0 - δ) (t0 + δ))))) =
      ∫ hz in Ioc α β, ∫ hw in Ioc α β,
        ∫ zb in Ioc (t0 - δ) (t0 + δ), ∫ wb in Ioc (t0 - δ) (t0 + δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ := by
  have : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (t0 - δ) (t0 + δ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let μS : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (t0 - δ) (t0 + δ)))
  let ψK : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq =>
    ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹
  have hψK_int : Integrable ψK (μS.prod μS) := dyadic_kernel_prod_integrable hN
  rw [integral_prod ψK hψK_int]
  have h1 : ∀ p : ℝ × ℝ, ∫ q : ℝ × ℝ, ψK (p, q) ∂μS =
      ∫ hw in Ioc α β, ∫ wb in Ioc (t0 - δ) (t0 + δ), ψK (p, (hw, wb)) := by
    intro p
    have hint_q : Integrable (fun q : ℝ × ℝ => ψK (p, q)) μS := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
      · refine (Continuous.inv₀ ?_ (fun q => pow_ne_zero 3 (by positivity))).aestronglyMeasurable
        fun_prop
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀
          (by nlinarith [abs_nonneg (p.2 - q.2), abs_nonneg (p.1 ^ 2 - q.1 ^ 2)]))
    exact integral_prod _ hint_q
  simp_rw [h1]
  have hint_p : Integrable (fun p : ℝ × ℝ =>
      ∫ hw in Ioc α β, ∫ wb in Ioc (t0 - δ) (t0 + δ), ψK (p, (hw, wb))) μS :=
    hψK_int.integral_prod_left.congr (ae_of_all _ fun p => h1 p)
  rw [integral_prod _ hint_p]
  congr 1; funext hz
  have h3d : Integrable (fun z : (ℝ × ℝ) × ℝ => ψK ((hz, z.1.1), (z.1.2, z.2)))
      (((volume.restrict (Ioc (t0 - δ) (t0 + δ))).prod (volume.restrict (Ioc α β))).prod
        (volume.restrict (Ioc (t0 - δ) (t0 + δ)))) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · refine (Continuous.inv₀ ?_ (fun z => pow_ne_zero 3 (by positivity))).aestronglyMeasurable
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀
        (by nlinarith [abs_nonneg (z.1.1 - z.2), abs_nonneg (hz ^ 2 - z.1.2 ^ 2)]))
  exact integral_integral_swap h3d.integral_prod_left

lemma dyadicPiece_l2_bound {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1)) (ha : ContDiff ℝ ∞ a)
    (ch : LocalChart φ) {Ma CK : ℝ} (hMa : 0 ≤ Ma)
    (haM : ∀ p : Domain 1, |a p| ≤ Ma)
    (hsupp_unit : tsupport a ⊆ unitDomain 1)
    (hsupp_a : tsupport a ⊆ Metric.ball ch.x0 ch.δ ×ˢ Metric.ball (toSpace1Equiv ch.t0) ch.δ)
    {N : ℝ} (hN : 1 ≤ N)
    (hCK : ∀ zb wb hz hw : ℝ,
      |zb - ch.t0| ≤ ch.δ → |wb - ch.t0| ≤ ch.δ →
      0 ≤ hz → hz ≤ ch.δ → 0 ≤ hw → hw ≤ ch.δ →
      ‖kernel2D φ a N zb hz wb hw‖ ≤
        CK * ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹)
    {g : ℝ → ℂ} (hg_meas : Measurable g) (hg_bdd : ∀ t, ‖g t‖ ≤ 1)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβδ : β ≤ ch.δ) :
    ∫ x : Space 2, ‖dyadicPiece φ a N ch.t0 ch.δ g α β x‖ ^ 2 ≤
      CK * ∫ hz in Ioc α β, ∫ hw in Ioc α β,
        ∫ zb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ), ∫ wb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ),
          ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹ := by
  have hN_pos : 0 < N := by linarith
  have hk_cont := locKernel_continuous hφ ha hsupp_unit N
  have hk_zero_x : ∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ → ∀ t : ℝ, locKernel φ a N x t = 0 := by
    intro x hx t
    have hnot : (x, toSpace1Equiv t) ∉ tsupport a := fun h => hx (hsupp_a h).1
    simp [locKernel, image_eq_zero_of_notMem_tsupport hnot]
  have hbasic := dyadicPiece_props hφ ha ch hMa haM hsupp_unit hsupp_a N hg_meas hg_bdd hα0 hαβ hβδ
  have hT_cont := hbasic.1
  have hT_zero := hbasic.2.1
  let μS : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc α β)).prod (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)))
  have : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hT_prod : ∀ x : Space 2,
      dyadicPiece φ a N ch.t0 ch.δ g α β x =
        ∫ p : ℝ × ℝ, locProd φ a N g x (p.2 - p.1) (p.2 + p.1) ∂μS := by
    intro x
    have hint_p : Integrable (fun p : ℝ × ℝ => locProd φ a N g x (p.2 - p.1) (p.2 + p.1)) μS := by
      have hm1 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 - p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.sub measurable_fst)
      have hm2 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 + p.1)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
          (measurable_snd.add measurable_fst)
      have hm3 : Measurable (fun p : ℝ × ℝ => g (p.2 - p.1)) :=
        hg_meas.comp (measurable_snd.sub measurable_fst)
      have hm4 : Measurable (fun p : ℝ × ℝ => g (p.2 + p.1)) :=
        hg_meas.comp (measurable_snd.add measurable_fst)
      exact (integrable_const (Ma ^ 2)).mono'
        ((((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable)
        (ae_of_all _ fun p => locProd_norm_le hMa haM N hg_bdd x (p.2 - p.1) (p.2 + p.1))
    exact (integral_prod _ hint_p).symm
  have hnorm_re : ∀ x : Space 2,
      ‖dyadicPiece φ a N ch.t0 ch.δ g α β x‖ ^ 2 =
        (dyadicPiece φ a N ch.t0 ch.δ g α β x *
          starRingEnd ℂ (dyadicPiece φ a N ch.t0 ch.δ g α β x)).re := by
    intro x
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hprod_int_x : Integrable
      (fun x : Space 2 => dyadicPiece φ a N ch.t0 ch.δ g α β x *
        starRingEnd ℂ (dyadicPiece φ a N ch.t0 ch.δ g α β x)) volume := by
    have hcont : Continuous (fun x : Space 2 =>
        dyadicPiece φ a N ch.t0 ch.δ g α β x *
          starRingEnd ℂ (dyadicPiece φ a N ch.t0 ch.δ g α β x)) :=
      hT_cont.mul (Complex.continuous_conj.comp hT_cont)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ch.x0 ch.δ)
        (fun x hx => by
          by_contra hnot
          exact hx (by simp [hT_zero x (fun hb => hnot (Metric.ball_subset_closedBall hb))])))
  have hstep_re : ∫ x : Space 2, ‖dyadicPiece φ a N ch.t0 ch.δ g α β x‖ ^ 2 ≤
      ‖∫ x : Space 2, dyadicPiece φ a N ch.t0 ch.δ g α β x *
        starRingEnd ℂ (dyadicPiece φ a N ch.t0 ch.δ g α β x)‖ := by
    simp_rw [hnorm_re]
    exact (Complex.reCLM.integral_comp_comm hprod_int_x).trans_le (Complex.re_le_norm _)
  refine hstep_re.trans ?_
  have hmF4_all := dyadicPieceProd_measurable hφ ha hsupp_unit N hg_meas
  have hF4_eq : ∀ x : Space 2,
      dyadicPiece φ a N ch.t0 ch.δ g α β x *
        starRingEnd ℂ (dyadicPiece φ a N ch.t0 ch.δ g α β x) =
        ∫ pq : (ℝ × ℝ) × (ℝ × ℝ), dyadicPieceProd φ a N g x pq ∂(μS.prod μS) := by
    intro x
    rw [hT_prod x, ← integral_conj]
    have h1 : (∫ p : ℝ × ℝ, locProd φ a N g x (p.2 - p.1) (p.2 + p.1) ∂μS) *
        (∫ q : ℝ × ℝ, starRingEnd ℂ (locProd φ a N g x (q.2 - q.1) (q.2 + q.1)) ∂μS) =
        ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ, dyadicPieceProd φ a N g x (p, q) ∂μS ∂μS := by
      rw [← integral_mul_const]
      congr 1; funext p
      rw [← integral_const_mul]
      rfl
    rw [h1]
    have hF4_int_pq : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => dyadicPieceProd φ a N g x pq)
        (μS.prod μS) := by
      have hmF := dyadicPieceProd_measurable_at hφ ha hsupp_unit N hg_meas x
      exact (integrable_const (Ma ^ 4)).mono' hmF.aestronglyMeasurable
        (ae_of_all _ fun pq => dyadicPieceProd_norm_le hMa haM N hg_bdd x pq)
    exact (integral_prod _ hF4_int_pq).symm
  simp_rw [hF4_eq]
  have hF4_joint : Integrable (Function.uncurry (dyadicPieceProd φ a N g))
      (volume.prod (μS.prod μS)) := by
    have hdom : Integrable
        ((Metric.ball ch.x0 ch.δ ×ˢ Set.univ).indicator (fun _ => Ma ^ 4))
        (volume.prod (μS.prod μS)) := by
      have hfin : (volume.prod (μS.prod μS)) (Metric.ball ch.x0 ch.δ ×ˢ Set.univ) ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
      exact (integrableOn_const (C := Ma ^ 4) (hs := hfin)).integrable_indicator
        (measurableSet_ball.prod MeasurableSet.univ)
    refine hdom.mono' hmF4_all.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hx : z.1 ∈ Metric.ball ch.x0 ch.δ
    · have hmem : z ∈ Metric.ball ch.x0 ch.δ ×ˢ (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) :=
        ⟨hx, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hmem]
      exact dyadicPieceProd_norm_le hMa haM N hg_bdd z.1 z.2
    · rw [Set.indicator_of_notMem (fun h => hx h.1)]
      simp [Function.uncurry, dyadicPieceProd, locProd, hk_zero_x z.1 hx]
  rw [integral_integral_swap hF4_joint]
  have hbound_pq : ∀ᵐ pq ∂(μS.prod μS),
      ‖∫ x : Space 2, dyadicPieceProd φ a N g x pq‖ ≤
        CK * ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹ := by
    have hprod_res : μS = (volume.prod volume).restrict
        (Ioc α β ×ˢ Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)) :=
      Measure.prod_restrict _ _
    have hprod_res2 : μS.prod μS =
        ((volume.prod volume).prod (volume.prod volume)).restrict
          ((Ioc α β ×ˢ Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)) ×ˢ
            (Ioc α β ×ˢ Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ))) := by
      rw [hprod_res, Measure.prod_restrict]
    have hmem_ae : ∀ᵐ pq ∂(μS.prod μS),
        (pq.1.1 ∈ Ioc α β ∧ pq.1.2 ∈ Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)) ∧
        (pq.2.1 ∈ Ioc α β ∧ pq.2.2 ∈ Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)) := by
      rw [hprod_res2]
      exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
        (measurableSet_Ioc.prod measurableSet_Ioc))
    filter_upwards [hmem_ae] with pq hpq
    rw [dyadicPieceProd_integral_x φ a N g pq, norm_mul]
    have hg4 : ‖g (pq.1.2 - pq.1.1) * g (pq.1.2 + pq.1.1) *
        starRingEnd ℂ (g (pq.2.2 - pq.2.1)) * starRingEnd ℂ (g (pq.2.2 + pq.2.1))‖ ≤ 1 := by
      simp only [norm_mul, RCLike.norm_conj]
      have h12 := mul_le_mul (hg_bdd (pq.1.2 - pq.1.1)) (hg_bdd (pq.1.2 + pq.1.1))
        (norm_nonneg _) zero_le_one
      have h34 := mul_le_mul (hg_bdd (pq.2.2 - pq.2.1)) (hg_bdd (pq.2.2 + pq.2.1))
        (norm_nonneg _) zero_le_one
      have h1234 := mul_le_mul h12 h34 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      linarith [show ‖g (pq.1.2 - pq.1.1)‖ * ‖g (pq.1.2 + pq.1.1)‖ *
        ‖g (pq.2.2 - pq.2.1)‖ * ‖g (pq.2.2 + pq.2.1)‖ =
        (‖g (pq.1.2 - pq.1.1)‖ * ‖g (pq.1.2 + pq.1.1)‖) *
        (‖g (pq.2.2 - pq.2.1)‖ * ‖g (pq.2.2 + pq.2.1)‖) by ring]
    have hker := hCK pq.1.2 pq.2.2 pq.1.1 pq.2.1
      (abs_le.mpr ⟨by linarith [hpq.1.2.1], by linarith [hpq.1.2.2]⟩)
      (abs_le.mpr ⟨by linarith [hpq.2.2.1], by linarith [hpq.2.2.2]⟩)
      (le_trans hα0 hpq.1.1.1.le) (le_trans hpq.1.1.2 hβδ)
      (le_trans hα0 hpq.2.1.1.le) (le_trans hpq.2.1.2 hβδ)
    calc ‖g (pq.1.2 - pq.1.1) * g (pq.1.2 + pq.1.1) *
          starRingEnd ℂ (g (pq.2.2 - pq.2.1)) * starRingEnd ℂ (g (pq.2.2 + pq.2.1))‖ *
          ‖kernel2D φ a N pq.1.2 pq.1.1 pq.2.2 pq.2.1‖
        ≤ 1 * (CK * ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹) :=
          mul_le_mul hg4 hker (norm_nonneg _) zero_le_one
      _ = CK * ((1 + N * (|pq.1.2 - pq.2.2| + |pq.1.1 ^ 2 - pq.2.1 ^ 2|)) ^ 3)⁻¹ := one_mul _
  have hψK_int := dyadic_kernel_prod_integrable (t0 := ch.t0) (δ := ch.δ) (α := α) (β := β) hN_pos.le
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hψK_int.const_mul CK) hbound_pq)
  refine hnorm_le.trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  exact dyadic_kernel_prod_eq_iterated hN_pos.le

lemma localized_carleson_sjolin {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1))
    (ha : ContDiff ℝ ∞ a)
    (ch : LocalChart φ)
    (hsupp_a : tsupport a ⊆ Metric.ball ch.x0 ch.δ ×ˢ Metric.ball (toSpace1Equiv ch.t0) ch.δ)
    {q : ℝ} (hq : 4 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ), 1 ≤ N →
        ∀ f : Space 1 → ℂ,
          AEStronglyMeasurable f volume →
          (∀ z, ‖f z‖ ≤ 1) →
          eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal (C * Real.rpow N (-2 / q)) := by
  have hsupp_unit : tsupport a ⊆ unitDomain 1 := by
    intro p hp
    have h1 := hsupp_a hp
    exact ch.hsub ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [ch.hδ]) h1.1),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [ch.hδ]) h1.2)⟩
  obtain ⟨CK, hCK_pos, hCK⟩ := kernel2D_decay_bound hφ ha ch hsupp_a
  obtain ⟨Ma, hMa_pos, haM⟩ := OMA.R_arxiv_2210_05851_R1.exists_amplitude_bound ha hsupp_unit
  have hq_pos : 0 < q := by linarith
  have hq2_gt2 : 2 < q / 2 := by linarith
  have hexp_pos : 0 < 1 - 4 / q := by
    have : 4 / q < 1 := (div_lt_one hq_pos).mpr hq
    linarith
  set r : ℝ := (2 : ℝ) ^ (-(1 - 4 / q))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C2 : ℝ := Real.sqrt (2 * ch.δ * CK)
  have hC2_pos : 0 < C2 := Real.sqrt_pos.mpr (by positivity [ch.hδ])
  set B0 : ℝ := 2 * ch.δ * Ma ^ 2
  have hB0_pos : 0 < B0 := by positivity [ch.hδ]
  set Cdiag : ℝ := B0 ^ (1 - 4 / q) * C2 ^ (4 / q)
  set Cdyad : ℝ := (ch.δ * B0) ^ (1 - 4 / q) * C2 ^ (4 / q)
  have hCdiag_pos : 0 < Cdiag :=
    mul_pos (Real.rpow_pos_of_pos hB0_pos _) (Real.rpow_pos_of_pos hC2_pos _)
  have hCdyad_pos : 0 < Cdyad :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos ch.hδ hB0_pos) _) (Real.rpow_pos_of_pos hC2_pos _)
  set Csq : ℝ := 4 * (Cdiag + Cdyad * (1 - r)⁻¹)
  have hCsq_pos : 0 < Csq := by
    have h1r : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
    positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun N hN f hf hf_bdd => ?_⟩
  have hN_pos : 0 < N := by linarith
  let fR : ℝ → ℂ := fun t => f (toSpace1Equiv t)
  have hfR_meas : AEStronglyMeasurable fR volume :=
    hf.comp_measurePreserving measurePreserving_toSpace1
  let g0 : ℝ → ℂ := hfR_meas.mk fR
  let g : ℝ → ℂ := fun t => if ‖g0 t‖ ≤ 1 then g0 t else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le hfR_meas.stronglyMeasurable_mk.measurable.norm measurable_const)
      hfR_meas.stronglyMeasurable_mk.measurable measurable_const
  have hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ 1 := by
    intro t; dsimp only [g]; split_ifs with h <;> [exact h; simp]
  have hg_ae : fR =ᵐ[volume] g := by
    filter_upwards [hfR_meas.ae_eq_mk] with t ht
    have hle : ‖g0 t‖ ≤ 1 := by
      dsimp only [g0]
      rw [← ht]
      exact hf_bdd (toSpace1Equiv t)
    simp only [g, if_pos hle]
    exact ht
  have hosc_eq : ∀ x : Space 2, oscillatory φ a N f x = ∫ t : ℝ, locKernel φ a N x t * g t := by
    intro x
    rw [oscillatory_eq_real_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with t ht
    simp only [locKernel, fR] at ht ⊢
    rw [ht]
    ring
  let Tpiece : ℝ → ℝ → Space 2 → ℂ := dyadicPiece φ a N ch.t0 ch.δ g
  have hsq_eq : ∀ x : Space 2, (oscillatory φ a N f x) ^ 2 = (4 : ℂ) * Tpiece 0 ch.δ x := fun x => by
    rw [hosc_eq x]
    exact oscillatory_sq_eq_dyadicPiece hφ ha ch.hδ hMa_pos.le haM hsupp_unit hsupp_a N hg_meas hg_bdd x
  have hT_props : ∀ (α β : ℝ), 0 ≤ α → α ≤ β → β ≤ ch.δ →
      Continuous (Tpiece α β) ∧
      (∀ x : Space 2, x ∉ Metric.ball ch.x0 ch.δ → Tpiece α β x = 0) ∧
      (∀ x : Space 2, ‖Tpiece α β x‖ ≤ (β - α) * B0) ∧
      (∫ x : Space 2, ‖Tpiece α β x‖ ^ 2 ≤
        CK * ∫ hz in Ioc α β, ∫ hw in Ioc α β,
          ∫ zb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ), ∫ wb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ),
            ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹) := by
    intro α β hα0 hαβ hβδ
    have hb := dyadicPiece_props hφ ha ch hMa_pos.le haM hsupp_unit hsupp_a N hg_meas hg_bdd hα0 hαβ hβδ
    have hl2 := dyadicPiece_l2_bound hφ ha ch hMa_pos.le haM hsupp_unit hsupp_a hN
      (hCK N hN) hg_meas hg_bdd hα0 hαβ hβδ
    exact ⟨hb.1, hb.2.1, hb.2.2, hl2⟩
  have hk_cont := locKernel_continuous hφ ha hsupp_unit N
  -- Choose J such that (ch.δ / 2^J)^2 * N <= 1
  obtain ⟨J, hJ_gt⟩ := exists_nat_gt (ch.δ ^ 2 * N)
  have h2J_ge : (J : ℝ) ≤ (2 : ℝ) ^ J := by
    exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
  have h4J_ge : ch.δ ^ 2 * N ≤ ((2 : ℝ) ^ J) ^ 2 := by
    have h1 : (J : ℝ) ≤ ((2 : ℝ) ^ J) ^ 2 := by
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hβJ_sq : (ch.δ / (2 : ℝ) ^ J) ^ 2 * N ≤ 1 := by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ J) ^ 2 := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_one hpos]
    exact h4J_ge
  set βJ : ℝ := ch.δ / (2 : ℝ) ^ J
  have hβJ_pos : 0 < βJ := by positivity [ch.hδ]
  have hβJ_le : βJ ≤ ch.δ := div_le_self ch.hδ.le (one_le_pow₀ (by norm_num))
  have hTdiag := hT_props 0 βJ le_rfl hβJ_pos.le hβJ_le
  have hTdiag_l2 : eLpNorm (Tpiece 0 βJ) (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal (C2 / N) := by
    refine eLpNorm_two_le_of_integral_sq_le (by positivity) ?_ ?_
    · have hcont : Continuous (fun x : Space 2 => ‖Tpiece 0 βJ x‖ ^ 2) :=
        (continuous_norm.comp hTdiag.1).pow 2
      exact hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ch.x0 ch.δ)
          (fun x hx => by
            by_contra hnot
            exact hx (by simp [hTdiag.2.1 x (fun hb => hnot (Metric.ball_subset_closedBall hb))])))
    · refine hTdiag.2.2.2.trans ?_
      have h4d := dyadic_4d_integral_diag (t0 := ch.t0) ch.hδ hβJ_pos hN_pos hβJ_sq
      calc CK * ∫ hz in Ioc 0 βJ, ∫ hw in Ioc 0 βJ,
              ∫ zb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ), ∫ wb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ),
                ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹
          ≤ CK * ((2 * ch.δ) / N ^ 2) := mul_le_mul_of_nonneg_left h4d hCK_pos.le
        _ = (2 * ch.δ * CK) / N ^ 2 := by ring
        _ = (C2 / N) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity [ch.hδ])]
  have hβJ_le_rpow : βJ ≤ N ^ (-(1 / 2 : ℝ)) := by
    have hsq1 : βJ ^ 2 ≤ (N ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (N ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact (le_div_iff₀ hN_pos).mpr hβJ_sq
    nlinarith [Real.rpow_nonneg hN_pos.le (-(1 / 2 : ℝ))]
  have hTdiag_lq2 : eLpNorm (Tpiece 0 βJ) (ENNReal.ofReal (q / 2)) volume ≤
      ENNReal.ofReal (Cdiag * N ^ (-4 / q)) := by
    have hinf_d : ∀ x : Space 2, ‖Tpiece 0 βJ x‖ ≤ N ^ (-(1 / 2 : ℝ)) * B0 := by
      intro x
      refine (hTdiag.2.2.1 x).trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right hβJ_le_rpow hB0_pos.le
    have hinterp := OMA.R_arxiv_2210_05851_R1.eLpNorm_rpow_interp (Tpiece 0 βJ)
      (by norm_num : (0 : ℝ) < 2) hq2_gt2.le (by positivity) (by positivity) hinf_d hTdiag_l2
    refine hinterp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_rat : (2 : ℝ) / (q / 2) = 4 / q := by field_simp [hq_pos.ne']; ring
    rw [hq_rat, Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) hB0_pos.le,
      Real.div_rpow hC2_pos.le hN_pos.le, div_eq_mul_inv (C2 ^ (4 / q)),
      ← Real.rpow_neg hN_pos.le, ← Real.rpow_mul hN_pos.le]
    have hcomb : N ^ (-(1 / 2 : ℝ) * (1 - 4 / q)) * B0 ^ (1 - 4 / q) *
        (C2 ^ (4 / q) * N ^ (-(4 / q))) =
        Cdiag * N ^ (-(1 / 2 : ℝ) - 2 / q) := by
      have hmulN : N ^ (-(1 / 2 : ℝ) * (1 - 4 / q)) * N ^ (-(4 / q)) =
          N ^ (-(1 / 2 : ℝ) - 2 / q) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc N ^ (-(1 / 2 : ℝ) * (1 - 4 / q)) * B0 ^ (1 - 4 / q) *
            (C2 ^ (4 / q) * N ^ (-(4 / q)))
          = (B0 ^ (1 - 4 / q) * C2 ^ (4 / q)) *
            (N ^ (-(1 / 2 : ℝ) * (1 - 4 / q)) * N ^ (-(4 / q))) := by ring
        _ = Cdiag * N ^ (-(1 / 2 : ℝ) - 2 / q) := by rw [hmulN]
    rw [hcomb]
    refine mul_le_mul_of_nonneg_left ?_ hCdiag_pos.le
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    have h1 : 4 / q < 1 := (div_lt_one hq_pos).mpr hq
    have h2 : 2 / q = (4 / q) / 2 := by ring
    have h3 : -4 / q = -(4 / q) := by ring
    linarith
  have hTdyad_lq2 : ∀ j : ℕ,
      eLpNorm (Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j))
        (ENNReal.ofReal (q / 2)) volume ≤
        ENNReal.ofReal (Cdyad * r ^ j * N ^ (-4 / q)) := by
    intro j
    set αj : ℝ := ch.δ / (2 : ℝ) ^ (j + 1)
    have hαj_pos : 0 < αj := by positivity [ch.hδ]
    have h2αj : 2 * αj = ch.δ / (2 : ℝ) ^ j := by
      simp only [αj, pow_succ]; field_simp
    have h2αj_le : 2 * αj ≤ ch.δ := by
      rw [h2αj]; exact div_le_self ch.hδ.le (one_le_pow₀ (by norm_num))
    rw [← h2αj]
    have hTj := hT_props αj (2 * αj) hαj_pos.le (by linarith) h2αj_le
    have hTj_l2 : eLpNorm (Tpiece αj (2 * αj)) (ENNReal.ofReal 2) volume ≤
        ENNReal.ofReal (C2 / N) := by
      refine eLpNorm_two_le_of_integral_sq_le (by positivity) ?_ ?_
      · have hcont : Continuous (fun x : Space 2 => ‖Tpiece αj (2 * αj) x‖ ^ 2) :=
          (continuous_norm.comp hTj.1).pow 2
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ch.x0 ch.δ)
            (fun x hx => by
              by_contra hnot
              exact hx (by simp [hTj.2.1 x (fun hb => hnot (Metric.ball_subset_closedBall hb))])))
      · refine hTj.2.2.2.trans ?_
        have h4d := dyadic_4d_integral_annulus (t0 := ch.t0) ch.hδ hαj_pos hN_pos
        calc CK * ∫ hz in Ioc αj (2 * αj), ∫ hw in Ioc αj (2 * αj),
                ∫ zb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ), ∫ wb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ),
                  ((1 + N * (|zb - wb| + |hz ^ 2 - hw ^ 2|)) ^ 3)⁻¹
            ≤ CK * ((2 * ch.δ) / N ^ 2) := mul_le_mul_of_nonneg_left h4d hCK_pos.le
          _ = (2 * ch.δ * CK) / N ^ 2 := by ring
          _ = (C2 / N) ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity [ch.hδ])]
    have hinf_j : ∀ x : Space 2, ‖Tpiece αj (2 * αj) x‖ ≤ (2 : ℝ) ^ (-(j : ℝ)) * (ch.δ * B0) := by
      intro x
      refine (hTj.2.2.1 x).trans ?_
      have hsub : 2 * αj - αj = αj := by ring
      rw [hsub]
      have hα_le : αj ≤ (2 : ℝ) ^ (-(j : ℝ)) * ch.δ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div]
        simp only [αj]
        refine div_le_div_of_nonneg_left ch.hδ.le (by positivity) ?_
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      calc αj * B0 ≤ ((2 : ℝ) ^ (-(j : ℝ)) * ch.δ) * B0 :=
            mul_le_mul_of_nonneg_right hα_le hB0_pos.le
        _ = (2 : ℝ) ^ (-(j : ℝ)) * (ch.δ * B0) := by ring
    have hinterp := OMA.R_arxiv_2210_05851_R1.eLpNorm_rpow_interp (Tpiece αj (2 * αj))
      (by norm_num : (0 : ℝ) < 2) hq2_gt2.le
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg ch.hδ.le hB0_pos.le))
      (by positivity) hinf_j hTj_l2
    refine hinterp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hq_rat : (2 : ℝ) / (q / 2) = 4 / q := by field_simp [hq_pos.ne']; ring
    rw [hq_rat, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (mul_nonneg ch.hδ.le hB0_pos.le),
      Real.div_rpow hC2_pos.le hN_pos.le, div_eq_mul_inv (C2 ^ (4 / q)),
      ← Real.rpow_neg hN_pos.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hrj : (2 : ℝ) ^ (-(j : ℝ) * (1 - 4 / q)) = r ^ j := by
      simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - 4 / q))) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hN4 : N ^ (-(4 / q)) = N ^ (-4 / q) := by congr 1; ring
    rw [hrj, hN4]
    ring
  have hT_split : Tpiece 0 ch.δ =
      Tpiece 0 βJ + fun x => ∑ j ∈ Finset.range J,
        Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j) x := by
    funext x
    simp only [Pi.add_apply, Tpiece, dyadicPiece]
    have hint_outer : IntegrableOn
        (fun h => ∫ zb in Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ), locProd φ a N g x (zb - h) (zb + h))
        (Ioc 0 ch.δ) volume := by
      let μS : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc 0 ch.δ)).prod (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ)))
      have : IsFiniteMeasure (volume.restrict (Ioc 0 ch.δ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioc (ch.t0 - ch.δ) (ch.t0 + ch.δ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hint_p : Integrable (fun p : ℝ × ℝ => locProd φ a N g x (p.2 - p.1) (p.2 + p.1)) μS := by
        have hm1 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 - p.1)) :=
          (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
            (measurable_snd.sub measurable_fst)
        have hm2 : Measurable (fun p : ℝ × ℝ => locKernel φ a N x (p.2 + p.1)) :=
          (hk_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
            (measurable_snd.add measurable_fst)
        have hm3 : Measurable (fun p : ℝ × ℝ => g (p.2 - p.1)) :=
          hg_meas.comp (measurable_snd.sub measurable_fst)
        have hm4 : Measurable (fun p : ℝ × ℝ => g (p.2 + p.1)) :=
          hg_meas.comp (measurable_snd.add measurable_fst)
        exact (integrable_const (Ma ^ 2)).mono'
          ((((hm1.mul hm2).mul hm3).mul hm4).aestronglyMeasurable)
          (ae_of_all _ fun p => locProd_norm_le hMa_pos.le haM N hg_bdd x (p.2 - p.1) (p.2 + p.1))
      exact hint_p.integral_prod_left
    exact integral_Ioc_dyadic_split ch.hδ _ hint_outer J
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hT_total : eLpNorm (Tpiece 0 ch.δ) (ENNReal.ofReal (q / 2)) volume ≤
      ENNReal.ofReal ((Cdiag + Cdyad * (1 - r)⁻¹) * N ^ (-4 / q)) := by
    rw [hT_split]
    have hm_diag : AEStronglyMeasurable (Tpiece 0 βJ) volume := hTdiag.1.aestronglyMeasurable
    have hm_dyad : ∀ j ∈ Finset.range J,
        AEStronglyMeasurable (Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j)) volume := by
      intro j _
      have hα0 : 0 ≤ ch.δ / (2 : ℝ) ^ (j + 1) := by positivity [ch.hδ]
      have hαβ : ch.δ / (2 : ℝ) ^ (j + 1) ≤ ch.δ / (2 : ℝ) ^ j := by
        refine div_le_div_of_nonneg_left ch.hδ.le (by positivity) ?_
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have hβδ : ch.δ / (2 : ℝ) ^ j ≤ ch.δ := div_le_self ch.hδ.le (one_le_pow₀ (by norm_num))
      exact (hT_props _ _ hα0 hαβ hβδ).1.aestronglyMeasurable
    have hm_sum : AEStronglyMeasurable
        (fun x => ∑ j ∈ Finset.range J,
          Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j) x) volume :=
      Finset.aestronglyMeasurable_fun_sum _ hm_dyad
    have hsum_le : eLpNorm
        (fun x => ∑ j ∈ Finset.range J,
          Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j) x)
        (ENNReal.ofReal (q / 2)) volume ≤
        ENNReal.ofReal (Cdyad * (1 - r)⁻¹ * N ^ (-4 / q)) := by
      refine (eLpNorm_finset_sum_le (Finset.range J) _ hp_ge1 hm_dyad).trans ?_
      calc ∑ j ∈ Finset.range J,
              eLpNorm (Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j))
                (ENNReal.ofReal (q / 2)) volume
          ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (Cdyad * r ^ j * N ^ (-4 / q)) :=
            Finset.sum_le_sum (fun j _ => hTdyad_lq2 j)
        _ = ENNReal.ofReal (∑ j ∈ Finset.range J, Cdyad * r ^ j * N ^ (-4 / q)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        _ ≤ ENNReal.ofReal (Cdyad * (1 - r)⁻¹ * N ^ (-4 / q)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hfac : ∑ j ∈ Finset.range J, Cdyad * r ^ j * N ^ (-4 / q) =
                (∑ j ∈ Finset.range J, r ^ j) * (Cdyad * N ^ (-4 / q)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hfac]
            have hgeom : ∑ j ∈ Finset.range J, r ^ j ≤ (1 - r)⁻¹ := by
              rw [geom_sum_eq hr_lt1.ne]
              have h1 : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
                have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
                have hne2 : 1 - r ≠ 0 := by linarith
                field_simp [hne, hne2]; ring
              rw [h1, inv_eq_one_div]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le J]) (by linarith)
            calc (∑ j ∈ Finset.range J, r ^ j) * (Cdyad * N ^ (-4 / q))
                ≤ (1 - r)⁻¹ * (Cdyad * N ^ (-4 / q)) :=
                  mul_le_mul_of_nonneg_right hgeom (by positivity)
              _ = Cdyad * (1 - r)⁻¹ * N ^ (-4 / q) := by ring
    calc eLpNorm (Tpiece 0 βJ + fun x => ∑ j ∈ Finset.range J,
            Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j) x)
          (ENNReal.ofReal (q / 2)) volume
        ≤ eLpNorm (Tpiece 0 βJ) (ENNReal.ofReal (q / 2)) volume +
          eLpNorm (fun x => ∑ j ∈ Finset.range J,
            Tpiece (ch.δ / (2 : ℝ) ^ (j + 1)) (ch.δ / (2 : ℝ) ^ j) x)
            (ENNReal.ofReal (q / 2)) volume :=
          eLpNorm_add_le hm_diag hm_sum hp_ge1
      _ ≤ ENNReal.ofReal (Cdiag * N ^ (-4 / q)) +
          ENNReal.ofReal (Cdyad * (1 - r)⁻¹ * N ^ (-4 / q)) :=
          add_le_add hTdiag_lq2 hsum_le
      _ = ENNReal.ofReal ((Cdiag + Cdyad * (1 - r)⁻¹) * N ^ (-4 / q)) := by
          rw [← ENNReal.ofReal_add (by positivity)
            (by positivity [inv_nonneg.mpr (by linarith : 0 ≤ 1 - r)])]
          congr 1; ring
  have hsq_norm : (eLpNorm (oscillatory φ a N f) (ENNReal.ofReal q) volume) ^ (2 : ℝ) ≤
      ENNReal.ofReal (Csq * N ^ (-4 / q)) := by
    rw [← eLpNorm_sq_eq hq_pos]
    have hfun : (fun x => (oscillatory φ a N f x) ^ 2) = (4 : ℂ) • Tpiece 0 ch.δ := by
      funext x; simp [hsq_eq x]
    rw [hfun, eLpNorm_const_smul]
    have h4 : ‖(4 : ℂ)‖ₑ = ENNReal.ofReal 4 := by
      rw [← ofReal_norm]; norm_num
    rw [h4]
    calc ENNReal.ofReal 4 * eLpNorm (Tpiece 0 ch.δ) (ENNReal.ofReal (q / 2)) volume
        ≤ ENNReal.ofReal 4 * ENNReal.ofReal ((Cdiag + Cdyad * (1 - r)⁻¹) * N ^ (-4 / q)) := by
          gcongr
      _ = ENNReal.ofReal (Csq * N ^ (-4 / q)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [Csq]; ring
  have hsqrt := ENNReal.rpow_le_rpow hsq_norm (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hsqrt
  refine hsqrt.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  change (Csq * N ^ (-4 / q)) ^ (1 / 2 : ℝ) = Real.sqrt Csq * N ^ (-2 / q)
  rw [Real.mul_rpow hCsq_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
    Real.sqrt_eq_rpow]
  congr 2
  ring

/-! ## Section 7: Local charts from (H2), smooth partition of unity, and main theorem -/

lemma coordDeriv_space1_eq_deriv {G : Space 1 → ℝ} {t : ℝ}
    (hG : DifferentiableAt ℝ G (toSpace1Equiv t)) :
    coordDeriv G (toSpace1Equiv t) 0 = deriv (fun s : ℝ => G (toSpace1Equiv s)) t := by
  have h1 : PiLp.single 2 (0 : Fin 1) (1 : ℝ) = toSpace1Equiv 1 := by
    ext i
    fin_cases i
    simp [toSpace1Equiv]
  have hline : HasDerivAt (fun s : ℝ => toSpace1Equiv s) (toSpace1Equiv 1) t := by
    have h := toSpace1Equiv.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa using h
  have hcomp : HasDerivAt (fun s : ℝ => G (toSpace1Equiv s))
      (fderiv ℝ G (toSpace1Equiv t) (toSpace1Equiv 1)) t :=
    hG.hasFDerivAt.comp_hasDerivAt t hline
  rw [coordDeriv, h1, hcomp.deriv]

lemma exists_localChart_at {φ : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1))
    {p0 : Domain 1} (hp0 : p0 ∈ unitDomain 1)
    (hcurv : (along (normal φ) (frequencyHessian φ) p0).det ≠ 0) :
    ∃ ch : LocalChart φ, ch.x0 = p0.1 ∧ toSpace1Equiv ch.t0 = p0.2 := by
  let x0 : Space 2 := p0.1
  let t0 : ℝ := p0.2 0
  have ht0 : toSpace1Equiv t0 = p0.2 := toSpace1Equiv.right_inv p0.2
  have hp0R : (x0, t0) ∈ unitDomainR := by
    rw [mem_unitDomainR_iff, ht0]
    exact hp0
  let φR : Space 2 × ℝ → ℝ := fun p => φ (p.1, toSpace1Equiv p.2)
  have hφR : ContDiffOn ℝ ∞ φR unitDomainR := contDiffOn_phiR hφ
  let e0 : Space 2 := PiLp.single 2 (0 : Fin 2) 1
  let e1 : Space 2 := PiLp.single 2 (1 : Fin 2) 1
  let d0 : ℝ := derivT (dirDerivX e0 φR) (x0, t0)
  let d1 : ℝ := derivT (dirDerivX e1 φR) (x0, t0)
  let c0 : ℝ := derivT (derivT (dirDerivX e0 φR)) (x0, t0)
  let c1 : ℝ := derivT (derivT (dirDerivX e1 φR)) (x0, t0)
  -- Express coordDeriv of φ in terms of dirDerivX and derivT
  have hcoordX : ∀ (x : Space 2) (t : ℝ) (k : Fin 2),
      coordDeriv (fun y => φ (y, toSpace1Equiv t)) x k =
        dirDerivX (PiLp.single 2 k 1) φR (x, t) := fun _ _ _ => rfl
  have hmix : ∀ k : Fin 2,
      coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 k) p0.2 0 =
        derivT (dirDerivX (PiLp.single 2 k 1) φR) (x0, t0) := by
    intro k
    have hdiff : DifferentiableAt ℝ (fun z : Space 1 => coordDeriv (fun x => φ (x, z)) x0 k)
        (toSpace1Equiv t0) := by
      have hcd := contDiffOn_dirDerivX isOpen_unitDomainR hφR (PiLp.single 2 k 1)
      have hcomp : ContDiffAt ℝ ∞ (fun z : Space 1 =>
          dirDerivX (PiLp.single 2 k 1) φR (x0, toSpace1Equiv.symm z)) (toSpace1Equiv t0) := by
        have h1 : ContDiffAt ℝ ∞ (dirDerivX (PiLp.single 2 k 1) φR) (x0, t0) :=
          hcd.contDiffAt (isOpen_unitDomainR.mem_nhds hp0R)
        have h2 : ContDiffAt ℝ ∞ (fun z : Space 1 => (x0, toSpace1Equiv.symm z))
            (toSpace1Equiv t0) :=
          contDiffAt_const.prodMk
            toSpace1Equiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt
        have h3 := h1.comp (toSpace1Equiv t0) (by simpa [toSpace1Equiv] using h2)
        exact h3
      have hfun : (fun z : Space 1 => coordDeriv (fun x => φ (x, z)) x0 k) =
          fun z : Space 1 => dirDerivX (PiLp.single 2 k 1) φR (x0, toSpace1Equiv.symm z) := by
        funext z
        simp only [coordDeriv, dirDerivX, φR, toSpace1Equiv.apply_symm_apply]
      rw [hfun]
      exact hcomp.differentiableAt (by simp)
    rw [← ht0, coordDeriv_space1_eq_deriv hdiff]
    rfl
  have hnorm0 : normal φ p0 0 = -d1 := by
    simp only [normal, WithLp.ofLp_toLp]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun (k l : Fin 2) =>
      Fin.lastCases (if k = 0 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 k) p0.2 j) l)
    change M.det = -d1
    have h01 : M 0 1 = 1 := by
      change Fin.lastCases (if (0 : Fin 2) = 0 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 0) p0.2 j)
        (Fin.last 1) = (1 : ℝ)
      rw [Fin.lastCases_last]; simp
    have h11 : M 1 1 = 0 := by
      change Fin.lastCases (if (1 : Fin 2) = 0 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 1) p0.2 j)
        (Fin.last 1) = (0 : ℝ)
      rw [Fin.lastCases_last]; simp
    have h10 : M 1 0 = d1 := by
      change Fin.lastCases (if (1 : Fin 2) = 0 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 1) p0.2 j)
        (Fin.castSucc 0) = d1
      rw [Fin.lastCases_castSucc, hmix 1]
    rw [Matrix.det_fin_two, h01, h11, h10]
    ring
  have hnorm1 : normal φ p0 1 = d0 := by
    simp only [normal, WithLp.ofLp_toLp]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun (k l : Fin 2) =>
      Fin.lastCases (if k = 1 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 k) p0.2 j) l)
    change M.det = d0
    have h00 : M 0 0 = d0 := by
      change Fin.lastCases (if (0 : Fin 2) = 1 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 0) p0.2 j)
        (Fin.castSucc 0) = d0
      rw [Fin.lastCases_castSucc, hmix 0]
    have h01 : M 0 1 = 0 := by
      change Fin.lastCases (if (0 : Fin 2) = 1 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 0) p0.2 j)
        (Fin.last 1) = (0 : ℝ)
      rw [Fin.lastCases_last]; simp
    have h11 : M 1 1 = 1 := by
      change Fin.lastCases (if (1 : Fin 2) = 1 then (1 : ℝ) else 0)
        (fun j : Fin 1 => coordDeriv (fun z => coordDeriv (fun x => φ (x, z)) p0.1 1) p0.2 j)
        (Fin.last 1) = (1 : ℝ)
      rw [Fin.lastCases_last]; simp
    rw [Matrix.det_fin_two, h00, h01, h11]
    ring
  have hnorm_vec : normal φ p0 = (-d1) • e0 + d0 • e1 := by
    ext i
    fin_cases i
    · simp [hnorm0, e0, e1]
    · simp [hnorm1, e0, e1]
  -- Identify frequencyHessian (x, p0.2) 0 0 with derivT (derivT φR) (x, t0) near x0
  have hhess_ev : (fun x : Space 2 => frequencyHessian φ (x, p0.2) 0 0) =ᶠ[nhds x0]
      fun x : Space 2 => derivT (derivT φR) (x, t0) := by
    have hopenX : IsOpen {x : Space 2 | (x, t0) ∈ unitDomainR} :=
      isOpen_unitDomainR.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopenX.mem_nhds hp0R] with x hx
    simp only [frequencyHessian, Matrix.of_apply]
    have hinner : ∀ z ∈ Metric.ball (0 : Space 1) 1,
        coordDeriv (fun w => φ (x, w)) z 0 = derivT φR (x, z 0) := by
      intro z hz
      have hxz' : (x, z) ∈ unitDomain 1 :=
        ⟨((mem_unitDomainR_iff (x, t0)).mp hx).1, hz⟩
      have hdiff : DifferentiableAt ℝ (fun w : Space 1 => φ (x, w)) z := by
        have h1 : ContDiffAt ℝ ∞ φ (x, z) :=
          hφ.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hxz')
        exact (h1.comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hz_eq : toSpace1Equiv (z 0) = z := toSpace1Equiv.right_inv z
      rw [← hz_eq] at hdiff ⊢
      exact coordDeriv_space1_eq_deriv hdiff
    have hev_z : (fun z : Space 1 => coordDeriv (fun w => φ (x, w)) z 0) =ᶠ[nhds p0.2]
        fun z : Space 1 => derivT φR (x, z 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp0.2] with z hz
      exact hinner z hz
    have hdiff2 : DifferentiableAt ℝ (fun z : Space 1 => derivT φR (x, z 0)) p0.2 := by
      have h1 : ContDiffAt ℝ ∞ (derivT φR) (x, t0) :=
        (contDiffOn_derivT isOpen_unitDomainR hφR).contDiffAt (isOpen_unitDomainR.mem_nhds hx)
      have h2 : ContDiffAt ℝ ∞ (fun z : Space 1 => (x, toSpace1Equiv.symm z)) p0.2 :=
        contDiffAt_const.prodMk toSpace1Equiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt
      exact (h1.comp p0.2 (by simpa [toSpace1Equiv, t0] using h2)).differentiableAt (by simp)
    rw [coordDeriv, hev_z.fderiv_eq, ← coordDeriv, ← ht0, coordDeriv_space1_eq_deriv (by rwa [ht0])]
    rfl
  -- Compute determinant = d0 * c1 - d1 * c0
  have hdet_eq : (along (normal φ) (frequencyHessian φ) p0).det = d0 * c1 - d1 * c0 := by
    rw [Matrix.det_fin_one]
    simp only [along, Matrix.of_apply]
    rw [hhess_ev.fderiv_eq]
    change dirDerivX (normal φ p0) (derivT (derivT φR)) (x0, t0) = d0 * c1 - d1 * c0
    rw [hnorm_vec, dirDerivX_add, dirDerivX_smul, dirDerivX_smul]
    have hcomm : ∀ v : Space 2,
        dirDerivX v (derivT (derivT φR)) (x0, t0) = derivT (derivT (dirDerivX v φR)) (x0, t0) := by
      intro v
      rw [dirDerivX_derivT_comm isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR hφR) v hp0R]
      have hev : dirDerivX v (derivT φR) =ᶠ[nhds (x0, t0)] derivT (dirDerivX v φR) := by
        filter_upwards [isOpen_unitDomainR.mem_nhds hp0R] with q hq
        exact dirDerivX_derivT_comm isOpen_unitDomainR hφR v hq
      have hevT : (fun s => dirDerivX v (derivT φR) (x0, s)) =ᶠ[nhds t0]
          fun s => derivT (dirDerivX v φR) (x0, s) := by
        have hopenT : IsOpen {s : ℝ | (x0, s) ∈ unitDomainR} :=
          isOpen_unitDomainR.preimage (continuous_const.prodMk continuous_id)
        filter_upwards [hopenT.mem_nhds hp0R] with s hs
        exact dirDerivX_derivT_comm isOpen_unitDomainR hφR v hs
      exact hevT.deriv_eq
    rw [hcomm e0, hcomm e1]
    simp only [c0, c1]
    ring
  set Δ : ℝ := d0 * c1 - d1 * c0
  have hΔ_ne : Δ ≠ 0 := by rwa [← hdet_eq]
  -- Construct dual basis u1, u2
  let u1 : Space 2 := (c1 / Δ) • e0 + (-(c0 / Δ)) • e1
  let u2 : Space 2 := (-(d1 / Δ)) • e0 + (d0 / Δ) • e1
  have hlin_d1 : ∀ (a0 a1 : ℝ),
      derivT (dirDerivX (a0 • e0 + a1 • e1) φR) (x0, t0) = a0 * d0 + a1 * d1 := by
    intro a0 a1
    have hfun : (fun s => dirDerivX (a0 • e0 + a1 • e1) φR (x0, s)) =
        fun s => a0 * dirDerivX e0 φR (x0, s) + a1 * dirDerivX e1 φR (x0, s) := by
      funext s; rw [dirDerivX_add, dirDerivX_smul, dirDerivX_smul]
    simp only [derivT, hfun]
    have hd0 := hasDerivAt_derivT isOpen_unitDomainR (contDiffOn_dirDerivX isOpen_unitDomainR hφR e0)
      x0 t0 hp0R
    have hd1 := hasDerivAt_derivT isOpen_unitDomainR (contDiffOn_dirDerivX isOpen_unitDomainR hφR e1)
      x0 t0 hp0R
    exact ((hd0.const_mul a0).add (hd1.const_mul a1)).deriv
  have hlin_d2 : ∀ (a0 a1 : ℝ),
      derivT (derivT (dirDerivX (a0 • e0 + a1 • e1) φR)) (x0, t0) = a0 * c0 + a1 * c1 := by
    intro a0 a1
    have hopenT : IsOpen {s : ℝ | (x0, s) ∈ unitDomainR} :=
      isOpen_unitDomainR.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun s => derivT (dirDerivX (a0 • e0 + a1 • e1) φR) (x0, s)) =ᶠ[nhds t0]
        fun s => a0 * derivT (dirDerivX e0 φR) (x0, s) +
          a1 * derivT (dirDerivX e1 φR) (x0, s) := by
      filter_upwards [hopenT.mem_nhds hp0R] with s hs
      have hfun : (fun r => dirDerivX (a0 • e0 + a1 • e1) φR (x0, r)) =
          fun r => a0 * dirDerivX e0 φR (x0, r) + a1 * dirDerivX e1 φR (x0, r) := by
        funext r; rw [dirDerivX_add, dirDerivX_smul, dirDerivX_smul]
      simp only [derivT, hfun]
      have hd0 := hasDerivAt_derivT isOpen_unitDomainR
        (contDiffOn_dirDerivX isOpen_unitDomainR hφR e0) x0 s hs
      have hd1 := hasDerivAt_derivT isOpen_unitDomainR
        (contDiffOn_dirDerivX isOpen_unitDomainR hφR e1) x0 s hs
      exact ((hd0.const_mul a0).add (hd1.const_mul a1)).deriv
    change deriv (fun s => derivT (dirDerivX (a0 • e0 + a1 • e1) φR) (x0, s)) t0 = a0 * c0 + a1 * c1
    rw [hev.deriv_eq]
    have hd0 := hasDerivAt_derivT isOpen_unitDomainR
      (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_dirDerivX isOpen_unitDomainR hφR e0))
      x0 t0 hp0R
    have hd1 := hasDerivAt_derivT isOpen_unitDomainR
      (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_dirDerivX isOpen_unitDomainR hφR e1))
      x0 t0 hp0R
    exact ((hd0.const_mul a0).add (hd1.const_mul a1)).deriv
  have hu1_d1 : derivT (dirDerivX u1 φR) (x0, t0) = 1 := by
    rw [hlin_d1]; field_simp [hΔ_ne]; simp only [Δ]; ring
  have hu1_d2 : derivT (derivT (dirDerivX u1 φR)) (x0, t0) = 0 := by
    rw [hlin_d2]; field_simp [hΔ_ne]; ring
  have hu2_d1 : derivT (dirDerivX u2 φR) (x0, t0) = 0 := by
    rw [hlin_d1]; field_simp [hΔ_ne]; ring
  have hu2_d2 : derivT (derivT (dirDerivX u2 φR)) (x0, t0) = 1 := by
    rw [hlin_d2]; field_simp [hΔ_ne]; simp only [Δ]; ring
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    have hz : dirDerivX u1 φR = fun _ => 0 := by funext p; simp [dirDerivX, h0]
    have hd0 : derivT (dirDerivX u1 φR) (x0, t0) = 0 := by simp [derivT, hz]
    linarith
  have hu2_ne : u2 ≠ 0 := by
    intro h0
    have hz : dirDerivX u2 φR = fun _ => 0 := by funext p; simp [dirDerivX, h0]
    have hd0 : derivT (derivT (dirDerivX u2 φR)) (x0, t0) = 0 := by simp [derivT, hz]
    linarith
  -- Shrink δ > 0 by continuity at (x0, t0)
  have hc_u1_1 : ContinuousAt (derivT (dirDerivX u1 φR)) (x0, t0) :=
    (contDiffOn_derivT isOpen_unitDomainR
      (contDiffOn_dirDerivX isOpen_unitDomainR hφR u1)).continuousOn.continuousAt
      (isOpen_unitDomainR.mem_nhds hp0R)
  have hc_u1_2 : ContinuousAt (derivT (derivT (dirDerivX u1 φR))) (x0, t0) :=
    (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR
      (contDiffOn_dirDerivX isOpen_unitDomainR hφR u1))).continuousOn.continuousAt
      (isOpen_unitDomainR.mem_nhds hp0R)
  have hc_u2_1 : ContinuousAt (derivT (dirDerivX u2 φR)) (x0, t0) :=
    (contDiffOn_derivT isOpen_unitDomainR
      (contDiffOn_dirDerivX isOpen_unitDomainR hφR u2)).continuousOn.continuousAt
      (isOpen_unitDomainR.mem_nhds hp0R)
  have hc_u2_2 : ContinuousAt (derivT (derivT (dirDerivX u2 φR))) (x0, t0) :=
    (contDiffOn_derivT isOpen_unitDomainR (contDiffOn_derivT isOpen_unitDomainR
      (contDiffOn_dirDerivX isOpen_unitDomainR hφR u2))).continuousOn.continuousAt
      (isOpen_unitDomainR.mem_nhds hp0R)
  have hnbhd_u : unitDomainR ∈ nhds (x0, t0) := isOpen_unitDomainR.mem_nhds hp0R
  have hnbhd1 : {p | |derivT (dirDerivX u1 φR) p - 1| < 1 / 10} ∈ nhds (x0, t0) := by
    have h := hc_u1_1.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [h] with p hp
    simpa [hu1_d1, Real.dist_eq] using hp
  have hnbhd2 : {p | |derivT (derivT (dirDerivX u1 φR)) p| < 1 / 10} ∈ nhds (x0, t0) := by
    have h := hc_u1_2.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [h] with p hp
    simpa [hu1_d2, Real.dist_eq] using hp
  have hnbhd3 : {p | |derivT (dirDerivX u2 φR) p| < 1 / 10} ∈ nhds (x0, t0) := by
    have h := hc_u2_1.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [h] with p hp
    simpa [hu2_d1, Real.dist_eq] using hp
  have hnbhd4 : {p | |derivT (derivT (dirDerivX u2 φR)) p - 1| < 1 / 10} ∈ nhds (x0, t0) := by
    have h := hc_u2_2.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [h] with p hp
    simpa [hu2_d2, Real.dist_eq] using hp
  have hall := Filter.inter_mem hnbhd_u
    (Filter.inter_mem hnbhd1 (Filter.inter_mem hnbhd2 (Filter.inter_mem hnbhd3 hnbhd4)))
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp hall
  let δ : ℝ := r0 / 4
  have hδ_pos : 0 < δ := by positivity
  have hmem_r0 : ∀ x t, x ∈ Metric.closedBall x0 (3 * δ) → t ∈ Metric.closedBall t0 (3 * δ) →
      (x, t) ∈ Metric.ball (x0, t0) r0 := by
    intro x t hx ht
    rw [← ball_prod_same]
    exact ⟨Metric.closedBall_subset_ball (by simp only [δ]; linarith) hx,
      Metric.closedBall_subset_ball (by simp only [δ]; linarith) ht⟩
  refine ⟨⟨x0, t0, δ, hδ_pos, u1, u2, hu1_ne, hu2_ne, ?_, ?_, ?_, ?_, ?_⟩, rfl, ht0⟩
  · intro p hp
    have ht_cl : toSpace1Equiv.symm p.2 ∈ Metric.closedBall t0 (3 * δ) := by
      have h2 := hp.2
      rw [Metric.mem_closedBall, dist_eq_norm, ← toSpace1Equiv.apply_symm_apply p.2, ← map_sub,
        LinearIsometryEquiv.norm_map] at h2
      simpa [Metric.mem_closedBall, dist_eq_norm] using h2
    have h1 := (hr0_sub (hmem_r0 p.1 (toSpace1Equiv.symm p.2) hp.1 ht_cl)).1
    have h2 := (mem_unitDomainR_iff (p.1, toSpace1Equiv.symm p.2)).mp h1
    simpa [toSpace1Equiv.apply_symm_apply] using h2
  · intro x hx t ht
    have hmem := hr0_sub (hmem_r0 x t
      (Metric.closedBall_subset_closedBall (by linarith) hx)
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    have h1 : |derivT (dirDerivX u1 φR) (x, t) - 1| < 1 / 10 := hmem.2.1
    rw [abs_lt] at h1
    linarith
  · intro x hx t ht
    have hmem := hr0_sub (hmem_r0 x t
      (Metric.closedBall_subset_closedBall (by linarith) hx)
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    exact (hmem.2.2.1).le
  · intro x hx t ht
    have hmem := hr0_sub (hmem_r0 x t
      (Metric.closedBall_subset_closedBall (by linarith) hx)
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    exact (hmem.2.2.2.1).le
  · intro x hx t ht
    have hmem := hr0_sub (hmem_r0 x t
      (Metric.closedBall_subset_closedBall (by linarith) hx)
      (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    have h4 : |derivT (derivT (dirDerivX u2 φR)) (x, t) - 1| < 1 / 10 := hmem.2.2.2.2
    rw [abs_lt] at h4
    linarith

lemma oscillatory_cont_aestronglyMeasurable {φ a : Domain 1 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain 1))
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ unitDomain 1)
    (N : ℝ) {f : Space 1 → ℂ} (hf : AEStronglyMeasurable f volume) (hf_bdd : ∀ z, ‖f z‖ ≤ 1) :
    AEStronglyMeasurable (oscillatory φ a N f) volume := by
  obtain ⟨Ma, hMa_pos, haM⟩ := OMA.R_arxiv_2210_05851_R1.exists_amplitude_bound ha hsupp
  have hk_cont : Continuous (fun p : Domain 1 =>
      Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ)) * (a p : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ unitDomain 1
    · have hφc := hφ.continuousOn.continuousAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp)
      exact (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hφc))).mul
        (Complex.continuous_ofReal.continuousAt.comp ha.continuous.continuousAt)
    · have hopen : IsOpen ((tsupport a)ᶜ) := (isClosed_tsupport a).isOpen_compl
      have hmem : p ∈ (tsupport a)ᶜ := fun h => hp (hsupp h)
      have hev : (fun q : Domain 1 => Complex.exp (Complex.I * (N : ℂ) * (φ q : ℂ)) * (a q : ℂ)) =ᶠ[nhds p]
          fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        simp [image_eq_zero_of_notMem_tsupport hq]
      exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
  have hcont : Continuous (oscillatory φ a N f) := by
    unfold oscillatory
    refine continuous_of_dominated
      (bound := (Metric.ball (0 : Space 1) 1).indicator (fun _ => Ma))
      (fun x => ?_) (fun x => ae_of_all _ fun z => ?_)
      ((integrableOn_const (C := Ma) (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball)
      (ae_of_all _ fun z => ?_)
    · have h1 : Continuous (fun z : Space 1 =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (a (x, z) : ℂ)) :=
        hk_cont.comp (continuous_const.prodMk continuous_id)
      have heq : (fun z => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) =
          fun z => (Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (a (x, z) : ℂ)) * f z := by
        funext z; ring
      rw [heq]
      exact h1.aestronglyMeasurable.mul hf
    · by_cases hz : z ∈ Metric.ball (0 : Space 1) 1
      · rw [Set.indicator_of_mem hz, norm_mul, norm_mul,
          OMA.R_arxiv_2210_05851_R1.norm_exp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖f z‖ * |a (x, z)| ≤ 1 * Ma :=
              mul_le_mul (hf_bdd z) (haM (x, z)) (abs_nonneg _) zero_le_one
          _ = Ma := one_mul Ma
      · rw [Set.indicator_of_notMem hz]
        have hnot : (x, z) ∉ tsupport a := fun h => hz (hsupp h).2
        simp [image_eq_zero_of_notMem_tsupport hnot]
    · have h1 : Continuous (fun x : Space 2 =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (a (x, z) : ℂ)) :=
        hk_cont.comp (continuous_id.prodMk continuous_const)
      have heq : (fun x => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) =
          fun x => (Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (a (x, z) : ℂ)) * f z := by
        funext x; ring
      rw [heq]
      exact h1.mul continuous_const
  exact hcont.aestronglyMeasurable

end OMA.Proof_arxiv_2210_05851_R1_H1

open scoped ContDiff ENNReal BigOperators in
theorem OMA.solution : OMA.R_arxiv_2210_05851_R1.H1 := by
  intro φ a hφ ha hsupp _hnorm hcurv q hq
  open MeasureTheory Set OMA.S_arxiv_2210_05851 OMA.Proof_arxiv_2210_05851_R1_H1 in
  have hcomp : IsCompact (tsupport a) :=
    ((isCompact_closedBall (0 : Space 2) 1).prod (isCompact_closedBall (0 : Space 1) 1)).of_isClosed_subset
      (isClosed_tsupport a)
      (hsupp.trans (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall))
  -- For every p in tsupport a, choose a LocalChart centered at p
  have hex : ∀ p : tsupport a,
      ∃ ch : LocalChart φ, ch.x0 = p.1.1 ∧ toSpace1Equiv ch.t0 = p.1.2 :=
    fun p => exists_localChart_at hφ (hsupp p.2) (hcurv p.1 p.2)
  choose ch hch_x hch_t using hex
  -- Cover compact tsupport a by finitely many open balls of radius δ / 2
  have hopen_cov : ∀ p : tsupport a,
      IsOpen (Metric.ball p.1.1 ((ch p).δ / 2) ×ˢ Metric.ball p.1.2 ((ch p).δ / 2)) :=
    fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball
  have hsub_cov : tsupport a ⊆
      ⋃ p : tsupport a, Metric.ball p.1.1 ((ch p).δ / 2) ×ˢ Metric.ball p.1.2 ((ch p).δ / 2) := by
    intro q0 hq0
    refine Set.mem_iUnion.mpr ⟨⟨q0, hq0⟩, ?_⟩
    exact ⟨Metric.mem_ball_self (by linarith [(ch ⟨q0, hq0⟩).hδ]),
      Metric.mem_ball_self (by linarith [(ch ⟨q0, hq0⟩).hδ])⟩
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
    (fun p : tsupport a => Metric.ball p.1.1 ((ch p).δ / 2) ×ˢ Metric.ball p.1.2 ((ch p).δ / 2))
    hopen_cov hsub_cov
  -- Construct smooth bumps b_p and partition of unity pieces a_p
  let b : tsupport a → Domain 1 → ℝ := fun p q0 =>
    let b1 : ContDiffBump p.1.1 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    let b2 : ContDiffBump p.1.2 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    b1 q0.1 * b2 q0.2
  have hb_smooth : ∀ p : tsupport a, ContDiff ℝ ∞ (b p) := by
    intro p
    let b1 : ContDiffBump p.1.1 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    let b2 : ContDiffBump p.1.2 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    exact ((b1.contDiff (n := ⊤)).comp contDiff_fst).mul ((b2.contDiff (n := ⊤)).comp contDiff_snd)
  have hb_nonneg : ∀ p q0, 0 ≤ b p q0 := fun p q0 => by
    dsimp only [b]
    exact mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
  have hb_one : ∀ p q0,
      q0 ∈ Metric.ball p.1.1 ((ch p).δ / 2) ×ˢ Metric.ball p.1.2 ((ch p).δ / 2) → b p q0 = 1 := by
    intro p q0 hq0
    dsimp only [b]
    rw [ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hq0.1),
      ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hq0.2), mul_one]
  have hb_supp : ∀ p : tsupport a,
      tsupport (b p) ⊆ Metric.ball (ch p).x0 (ch p).δ ×ˢ
        Metric.ball (toSpace1Equiv (ch p).t0) (ch p).δ := by
    intro p
    rw [hch_x p, hch_t p]
    let b1 : ContDiffBump p.1.1 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    let b2 : ContDiffBump p.1.2 := ⟨(ch p).δ / 2, 3 * (ch p).δ / 4,
      by linarith [(ch p).hδ], by linarith [(ch p).hδ]⟩
    have hcl : IsClosed (Metric.closedBall p.1.1 (3 * (ch p).δ / 4) ×ˢ
        Metric.closedBall p.1.2 (3 * (ch p).δ / 4)) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    have hsub_cl : Function.support (b p) ⊆ Metric.closedBall p.1.1 (3 * (ch p).δ / 4) ×ˢ
        Metric.closedBall p.1.2 (3 * (ch p).δ / 4) := by
      intro q0 hq0
      simp only [Function.mem_support, b, mul_ne_zero_iff] at hq0
      have h1 : q0.1 ∈ Function.support (b1 : Space 2 → ℝ) := hq0.1
      have h2 : q0.2 ∈ Function.support (b2 : Space 1 → ℝ) := hq0.2
      rw [b1.support_eq] at h1
      rw [b2.support_eq] at h2
      exact ⟨Metric.ball_subset_closedBall h1, Metric.ball_subset_closedBall h2⟩
    refine (closure_minimal hsub_cl hcl).trans ?_
    exact Set.prod_mono
      (Metric.closedBall_subset_ball (by linarith [(ch p).hδ]))
      (Metric.closedBall_subset_ball (by linarith [(ch p).hδ]))
  let S : Domain 1 → ℝ := fun q0 => ∑ p ∈ s, b p q0
  have hS_smooth : ContDiff ℝ ∞ S :=
    ContDiff.sum (fun p _ => hb_smooth p)
  have hS_ge1 : ∀ q0 ∈ tsupport a, 1 ≤ S q0 := by
    intro q0 hq0
    have hmem := hs_cov hq0
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp_s, hq0_p⟩ := hmem
    have h1 := hb_one p q0 hq0_p
    calc (1 : ℝ) = b p q0 := h1.symm
      _ ≤ ∑ p' ∈ s, b p' q0 :=
        Finset.single_le_sum (fun p' _ => hb_nonneg p' q0) hp_s
  let piece : tsupport a → Domain 1 → ℝ := fun p q0 =>
    if 0 < S q0 then a q0 * b p q0 / S q0 else 0
  have hpiece_smooth : ∀ p : tsupport a, ContDiff ℝ ∞ (piece p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro q0
    by_cases hq0 : q0 ∈ tsupport a
    · have hSpos : 0 < S q0 := lt_of_lt_of_le zero_lt_one (hS_ge1 q0 hq0)
      have hopen : IsOpen {q1 : Domain 1 | 0 < S q1} :=
        isOpen_lt continuous_const hS_smooth.continuous
      have hev : piece p =ᶠ[nhds q0] fun q1 => a q1 * b p q1 / S q1 := by
        filter_upwards [hopen.mem_nhds hSpos] with q1 hq1
        simp [piece, hq1]
      exact (((ha.contDiffAt.mul (hb_smooth p).contDiffAt).div hS_smooth.contDiffAt
        hSpos.ne')).congr_of_eventuallyEq hev
    · have hopen : IsOpen ((tsupport a)ᶜ) := (isClosed_tsupport a).isOpen_compl
      have hev : piece p =ᶠ[nhds q0] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hq0] with q1 hq1
        simp [piece, image_eq_zero_of_notMem_tsupport hq1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hpiece_supp : ∀ p : tsupport a,
      tsupport (piece p) ⊆ Metric.ball (ch p).x0 (ch p).δ ×ˢ
        Metric.ball (toSpace1Equiv (ch p).t0) (ch p).δ := by
    intro p
    have hsub_supp : Function.support (piece p) ⊆ Function.support (b p) := by
      intro q0 hq0
      simp only [Function.mem_support, piece] at hq0 ⊢
      split_ifs at hq0 with hS
      · intro hb0; apply hq0; simp [hb0]
      · exact absurd rfl hq0
    exact (closure_mono hsub_supp).trans (hb_supp p)
  have hpiece_supp_unit : ∀ p : tsupport a, tsupport (piece p) ⊆ unitDomain 1 := by
    intro p q0 hq0
    have h1 := hpiece_supp p hq0
    exact (ch p).hsub
      ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [(ch p).hδ]) h1.1),
       Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [(ch p).hδ]) h1.2)⟩
  have hsum_piece : ∀ q0 : Domain 1, ∑ p ∈ s, piece p q0 = a q0 := by
    intro q0
    by_cases hq0 : q0 ∈ tsupport a
    · have hSpos : 0 < S q0 := lt_of_lt_of_le zero_lt_one (hS_ge1 q0 hq0)
      have hterm : ∀ p ∈ s, piece p q0 = a q0 * b p q0 / S q0 := fun p _ => if_pos hSpos
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ (a q0) hSpos.ne'
    · have ha0 : a q0 = 0 := image_eq_zero_of_notMem_tsupport hq0
      rw [ha0]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [piece, ha0]
  -- Apply localized Carleson-Sjolin to each piece p ∈ s
  have hloc : ∀ p : tsupport a, ∃ Cp : ℝ, 0 < Cp ∧
      ∀ (N : ℝ), 1 ≤ N →
        ∀ f : Space 1 → ℂ,
          AEStronglyMeasurable f volume →
          (∀ z, ‖f z‖ ≤ 1) →
          eLpNorm (oscillatory φ (piece p) N f) (ENNReal.ofReal q) volume ≤
            ENNReal.ofReal (Cp * Real.rpow N (-2 / q)) :=
    fun p => localized_carleson_sjolin hφ (hpiece_smooth p) (ch p) (hpiece_supp p) hq
  choose Cp hCp_pos hCp using hloc
  set Ctotal : ℝ := (∑ p ∈ s, Cp p) + 1
  have hCtotal_pos : 0 < Ctotal := by
    have hsum_nn : 0 ≤ ∑ p ∈ s, Cp p := Finset.sum_nonneg (fun p _ => (hCp_pos p).le)
    linarith
  refine ⟨Ctotal, hCtotal_pos, fun N hN f hf hf_bdd => ?_⟩
  have hN_pos : 0 < N := by linarith
  -- Express oscillatory φ a N f = ∑ p ∈ s, oscillatory φ (piece p) N f
  have hosc_sum : oscillatory φ a N f = fun x => ∑ p ∈ s, oscillatory φ (piece p) N f x := by
    funext x
    unfold oscillatory
    have hpt : (fun z : Space 1 =>
        Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) =
        fun z : Space 1 => ∑ p ∈ s,
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (piece p (x, z) : ℂ) := by
      funext z
      rw [← hsum_piece (x, z)]
      push_cast
      rw [Finset.mul_sum]
    rw [hpt]
    refine integral_finsetSum s fun p _ => ?_
    obtain ⟨Mp, hMp_pos, hMp⟩ :=
      OMA.R_arxiv_2210_05851_R1.exists_amplitude_bound (hpiece_smooth p) (hpiece_supp_unit p)
    have hdom : Integrable ((Metric.ball (0 : Space 1) 1).indicator (fun _ => Mp)) volume :=
      (integrableOn_const (C := Mp) (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball
    have hk_cont : Continuous (fun z : Space 1 =>
        Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (piece p (x, z) : ℂ)) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : (x, z) ∈ unitDomain 1
      · have hφc := (hφ.continuousOn.continuousAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz)).comp
            (f := fun w : Space 1 => (x, w)) (continuousAt_const.prodMk continuousAt_id)
        have hac : ContinuousAt (fun w : Space 1 => piece p (x, w)) z :=
          ((hpiece_smooth p).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        exact (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hφc))).mul
          (Complex.continuous_ofReal.continuousAt.comp hac)
      · have hopen : IsOpen ((tsupport (piece p))ᶜ) := (isClosed_tsupport _).isOpen_compl
        have hmem : (x, z) ∈ (tsupport (piece p))ᶜ := fun h => hz (hpiece_supp_unit p h)
        have hopenZ : IsOpen {w : Space 1 | (x, w) ∈ (tsupport (piece p))ᶜ} :=
          hopen.preimage (continuous_const.prodMk continuous_id)
        have hev : (fun w : Space 1 =>
            Complex.exp (Complex.I * (N : ℂ) * (φ (x, w) : ℂ)) * (piece p (x, w) : ℂ)) =ᶠ[nhds z]
            fun _ => (0 : ℂ) := by
          filter_upwards [hopenZ.mem_nhds hmem] with w hw
          simp [image_eq_zero_of_notMem_tsupport hw]
        exact (continuousAt_const (y := (0 : ℂ))).congr hev.symm
    have hm : AEStronglyMeasurable
        (fun z : Space 1 =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (piece p (x, z) : ℂ))
        volume := by
      have heq : (fun z : Space 1 =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (piece p (x, z) : ℂ)) =
          fun z => (Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * (piece p (x, z) : ℂ)) * f z := by
        funext z; ring
      rw [heq]
      exact hk_cont.aestronglyMeasurable.mul hf
    refine hdom.mono' hm (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Metric.ball (0 : Space 1) 1
    · rw [Set.indicator_of_mem hz, norm_mul, norm_mul,
        OMA.R_arxiv_2210_05851_R1.norm_exp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖f z‖ * |piece p (x, z)| ≤ 1 * Mp :=
            mul_le_mul (hf_bdd z) (hMp (x, z)) (abs_nonneg _) zero_le_one
        _ = Mp := one_mul Mp
    · rw [Set.indicator_of_notMem hz]
      have hnot : (x, z) ∉ tsupport (piece p) := fun h => hz (hpiece_supp_unit p h).2
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hosc_sum]
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm_pieces : ∀ p ∈ s, AEStronglyMeasurable (oscillatory φ (piece p) N f) volume :=
    fun p _ => oscillatory_cont_aestronglyMeasurable hφ (hpiece_smooth p) (hpiece_supp_unit p)
      N hf hf_bdd
  refine (eLpNorm_finset_sum_le s _ hp_ge1 hm_pieces).trans ?_
  calc ∑ p ∈ s, eLpNorm (oscillatory φ (piece p) N f) (ENNReal.ofReal q) volume
      ≤ ∑ p ∈ s, ENNReal.ofReal (Cp p * Real.rpow N (-2 / q)) :=
        Finset.sum_le_sum (fun p _ => hCp p N hN f hf hf_bdd)
    _ = ENNReal.ofReal (∑ p ∈ s, Cp p * Real.rpow N (-2 / q)) :=
        (ENNReal.ofReal_sum_of_nonneg (f := fun p => Cp p * Real.rpow N (-2 / q))
          (fun p _ => mul_nonneg (hCp_pos p).le (Real.rpow_nonneg hN_pos.le _))).symm
    _ ≤ ENNReal.ofReal (Ctotal * Real.rpow N (-2 / q)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by simp only [Ctotal]; linarith)
          (Real.rpow_nonneg hN_pos.le _)

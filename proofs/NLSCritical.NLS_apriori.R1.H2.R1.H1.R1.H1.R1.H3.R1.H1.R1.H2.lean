import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
# Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2`

Weak bubble extraction from a uniform `Ḣ^1` pairing lower bound (`Keraani.R1.H1.R1.H2`)
for the 3D energy-critical defocusing nonlinear Schrodinger equation.
Credit: @ssydyc2
-/

namespace Sobolev3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)

noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)

/- Section 1: 3D partial derivatives, cutoffs, IBP, and compactly supported time derivatives -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const


noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzPdc_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzPdc j f x = pdc j f x := rfl

lemma schwartz_integrable_pow (f : SchwartzMap R3 ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun x : R3 => ‖f x‖ ^ k) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖f x‖) volume := f.integrable.norm
  refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx (k - 1)) (norm_nonneg _)

lemma schwartz_integrable_mul_norm (f g : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => ‖f x‖ * ‖g x‖) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (fun x : R3 => ‖g x‖) volume := g.integrable.norm
  refine (h1.const_mul C).mono' (f.continuous.norm.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

noncomputable def r3EquivProd : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma r3EquivProd_mp :
    MeasurePreserving r3EquivProd (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

noncomputable def mkR3 (a b c : ℝ) : R3 := r3EquivProd.symm (a, (b, c))

lemma mkR3_coord (a b c : ℝ) :
    (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 0 = a; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 1 = b; simp
  · change (Fin.cons a ![b, c] : Fin 3 → ℝ) 2 = c; simp

lemma mkR3_add_e3 (a b c s : ℝ) :
    mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
    mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
    mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord (a + s) b c).1, (mkR3_coord (a + s) b c).2.1,
        (mkR3_coord (a + s) b c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a (b + s) c).1, (mkR3_coord a (b + s) c).2.1,
        (mkR3_coord a (b + s) c).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (mkR3_coord a b (c + s)).1, (mkR3_coord a b (c + s)).2.1,
        (mkR3_coord a b (c + s)).2.2, (mkR3_coord a b c).1, (mkR3_coord a b c).2.1,
        (mkR3_coord a b c).2.2]

lemma lintegral_r3_eq_triple (F : R3 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : R3, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F (mkR3 a b c) := by
  rw [← r3EquivProd_mp.symm.lintegral_comp_emb r3EquivProd.symm.measurableEmbedding F]
  have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => F (r3EquivProd.symm p)) :=
    hF.comp r3EquivProd.symm.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : Measurable (fun q : ℝ × ℝ => F (r3EquivProd.symm (a, q))) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]
  rfl

lemma lintegral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  have h1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h1] at h
  exact h

lemma loomis_whitney_lintegral {H0 H1 H2 : ℝ → ℝ → ℝ≥0∞}
    (h0 : Measurable (Function.uncurry H0))
    (h1 : Measurable (Function.uncurry H1))
    (h2 : Measurable (Function.uncurry H2)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
      H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
  have hm0_c : ∀ b : ℝ, Measurable (fun c : ℝ => H0 b c) := fun b =>
    h0.comp (measurable_const.prodMk measurable_id)
  have hm1_c : ∀ a : ℝ, Measurable (fun c : ℝ => H1 a c) := fun a =>
    h1.comp (measurable_const.prodMk measurable_id)
  have hm0_b : Measurable (fun b : ℝ => ∫⁻ c : ℝ, H0 b c) :=
    h0.lintegral_prod_right'
  have hm1_a : Measurable (fun a : ℝ => ∫⁻ c : ℝ, H1 a c) :=
    h1.lintegral_prod_right'
  have hm2_b : ∀ a : ℝ, Measurable (fun b : ℝ => H2 a b) := fun a =>
    h2.comp (measurable_const.prodMk measurable_id)
  have hm2_a : Measurable (fun a : ℝ => ∫⁻ b : ℝ, H2 a b) :=
    h2.lintegral_prod_right'
  have hstep1 : ∀ a b : ℝ,
      (∫⁻ c : ℝ, H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := fun a b => by
    have hprod_m : Measurable (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) :=
      ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
    have hrw : (fun c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) =
        fun c => H2 a b ^ (1 / 2 : ℝ) * (H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) := by
      funext c; ring
    rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
  have hstep2 : ∀ a : ℝ,
      (∫⁻ b : ℝ, ∫⁻ c : ℝ,
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := fun a => by
    have hprod_m : Measurable (fun b : ℝ => H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
      ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
    calc (∫⁻ b : ℝ, ∫⁻ c : ℝ,
            H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
        ≤ ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
            (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := lintegral_mono (hstep1 a)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul _ hprod_m]
          refine lintegral_congr fun b => by ring
      _ ≤ (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ((∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
              (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (lintegral_cs (hm2_b a).aemeasurable hm0_b.aemeasurable)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by ring
  have hprod_m3 : Measurable (fun a : ℝ => (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
    (hm1_a.pow_const _).mul (hm2_a.pow_const _)
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
      ≤ ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := lintegral_mono hstep2
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hprod_m3]
        refine lintegral_congr fun a => by ring
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ((∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (lintegral_cs hm1_a.aemeasurable hm2_a.aemeasurable)
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by ring

lemma schwartz_norm_pow4_le_line (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ENNReal.ofReal (‖f x‖ ^ 4) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
  have hderiv_pow4 : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4)
        (4 * ‖f (x + s • e3 j)‖ ^ 2 *
          (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := fun s => by
    have hf_d : HasDerivAt (fun r : ℝ => f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hre : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have him : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have hnsq : HasDerivAt (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2)
        (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
      have h1 : HasDerivAt (fun r : ℝ => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2)
          ((2 : ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
           (2 : ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
        (hre.pow 2).add (him.pow 2)
      have hfun : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 2) =
          fun r => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2 := by
        ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfun]
      convert h1 using 1
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h4 : HasDerivAt (fun r : ℝ => (‖f (x + r • e3 j)‖ ^ 2) ^ 2)
        ((2 : ℕ) * (‖f (x + s • e3 j)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
      hnsq.pow 2
    have hfun4 : (fun r : ℝ => ‖f (x + r • e3 j)‖ ^ 4) =
        fun r => (‖f (x + r • e3 j)‖ ^ 2) ^ 2 := by
      ext r; ring
    rw [hfun4]
    convert h4 using 1
    norm_num; ring
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
    intro R hR
    let g' : ℝ → ℝ := fun s =>
      4 * ‖f (x + s • e3 j)‖ ^ 2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
    have hg'_cont : Continuous g' := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfc : Continuous (fun s : ℝ => f (x + s • e3 j)) := f.continuous.comp hcl
      have hdfc : Continuous (fun s : ℝ => pdc j f (x + s • e3 j)) :=
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous).comp hcl
      exact (continuous_const.mul (hfc.norm.pow 2)).mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
    have hftc : ∫ s in (-R)..0, g' s = ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
      simpa only [zero_smul, add_zero] using h
    have hpw : ∀ s : ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := fun s => by
      dsimp only [g']
      have hre : (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re ≤
          ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by
        calc (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
            ≤ ‖starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
          _ = ‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖ := by rw [norm_mul, Complex.norm_conj]
      calc 4 * ‖f (x + s • e3 j)‖ ^ 2 *
              (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
          ≤ 4 * ‖f (x + s • e3 j)‖ ^ 2 * (‖f (x + s • e3 j)‖ * ‖pdc j f (x + s • e3 j)‖) :=
            mul_le_mul_of_nonneg_left hre (by positivity)
        _ = 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by ring
    have hmaj_cont : Continuous (fun s : ℝ => 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
      have hcl : Continuous (fun s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
        (((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.comp hcl).norm)
    have hle_real : ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 ≤
        ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
        (fun s _ => hpw s)
    calc ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4)
        ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ofReal_integral_eq_lintegral_ofReal
            (hmaj_cont.integrableOn_Ioc)
            (Eventually.of_forall fun _ => by positivity)
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          setLIntegral_le_lintegral _ _
  have hlim_zero : Tendsto (fun n : ℕ => ‖f (x + (-(n : ℝ)) • e3 j)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 1 0
    have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n : ℝ) →
        ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C / ((n : ℝ) - ‖x‖) := fun n hn => by
      have hdec := hC (x + (-(n : ℝ)) • e3 j)
      have hnorm_ge : (n : ℝ) - ‖x‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ := by
        have h1 : (n : ℝ) = ‖(-(n : ℝ)) • e3 j‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), norm_e3, mul_one]
        have h2 : ‖(-(n : ℝ)) • e3 j‖ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := by
          calc ‖(-(n : ℝ)) • e3 j‖ = ‖(x + (-(n : ℝ)) • e3 j) - x‖ := by congr 1; abel
            _ ≤ ‖x + (-(n : ℝ)) • e3 j‖ + ‖x‖ := norm_sub_le _ _
        linarith
      have hpos : 0 < (n : ℝ) - ‖x‖ := by linarith
      have hmul : ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
        have hdec' : ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C := by
          change ‖x + (-(n : ℝ)) • e3 j‖ * ‖f.toFun (x + (-(n : ℝ)) • e3 j)‖ ≤ C
          simpa only [pow_one, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] using hdec
        calc ((n : ℝ) - ‖x‖) * ‖f (x + (-(n : ℝ)) • e3 j)‖
            ≤ ‖x + (-(n : ℝ)) • e3 j‖ * ‖f (x + (-(n : ℝ)) • e3 j)‖ :=
              mul_le_mul_of_nonneg_right hnorm_ge (norm_nonneg _)
          _ ≤ C := hdec'
      exact (le_div_iff₀' hpos).mpr hmul
    have hdiv0 : Tendsto (fun n : ℕ => C / ((n : ℝ) - ‖x‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
  have hsub_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4))
      atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 4))) := by
    have h4 : Tendsto (fun n : ℕ => ‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4) atTop (𝓝 (‖f x‖ ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
  exact le_of_tendsto hsub_lim (Eventually.of_forall fun (n : ℕ) => hbound_R (n : ℝ) (Nat.cast_nonneg n))

lemma sobolev_lintegral_bound (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 0 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 1 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 2 f x‖)) ^ (1 / 2 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hG_meas : ∀ j : Fin 3, Measurable (G j) := fun j =>
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.mul (f.continuous.norm.pow 3)).mul
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm)).measurable)
  let H0 : ℝ → ℝ → ℝ≥0∞ := fun b c => ∫⁻ a : ℝ, G 0 (mkR3 a b c)
  let H1 : ℝ → ℝ → ℝ≥0∞ := fun a c => ∫⁻ b : ℝ, G 1 (mkR3 a b c)
  let H2 : ℝ → ℝ → ℝ≥0∞ := fun a b => ∫⁻ c : ℝ, G 2 (mkR3 a b c)
  have hmk_meas : Measurable (fun p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
    r3EquivProd.symm.measurable
  have hH0_meas : Measurable (Function.uncurry H0) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH1_meas : Measurable (Function.uncurry H1) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
      (hG_meas 1).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH2_meas : Measurable (Function.uncurry H2) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 2).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hpt_bound : ∀ a b c : ℝ,
      ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) ≤
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) := fun a b c => by
    have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H0 b c := by
      have h := schwartz_norm_pow4_le_line f 0 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H0, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := fun s =>
        (mkR3_add_e3 a b c s).1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖ ^ 3 * ‖pdc 0 f (mkR3 r b c)‖)) a
    have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H1 a c := by
      have h := schwartz_norm_pow4_le_line f 1 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H1, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := fun s =>
        (mkR3_add_e3 a b c s).2.1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖ ^ 3 * ‖pdc 1 f (mkR3 a r c)‖)) b
    have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H2 a b := by
      have h := schwartz_norm_pow4_le_line f 2 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H2, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := fun s =>
        (mkR3_add_e3 a b c s).2.2.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (fun r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖ ^ 3 * ‖pdc 2 f (mkR3 a b r)‖)) c
    have hpow : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) =
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_natCast ‖f (mkR3 a b c)‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      rw [← Real.rpow_natCast ‖f (mkR3 a b c)‖ 6]
      congr 1; norm_num
    rw [hpow]
    exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
      (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))
  have hH0_tot : (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) = ∫⁻ x : R3, G 0 x := by
    rw [lintegral_r3_eq_triple (G 0) (hG_meas 0)]
    have hm0 : Measurable (fun p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm1 : AEMeasurable (Function.uncurry fun a b : ℝ => ∫⁻ c : ℝ, G 0 (mkR3 a b c))
        (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1]
    refine lintegral_congr fun b => ?_
    have hm2 : AEMeasurable (Function.uncurry fun a c : ℝ => G 0 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 0).comp (hmk_meas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH1_tot : (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) = ∫⁻ x : R3, G 1 x := by
    rw [lintegral_r3_eq_triple (G 1) (hG_meas 1)]
    refine lintegral_congr fun a => ?_
    have hm2 : AEMeasurable (Function.uncurry fun b c : ℝ => G 1 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 1).comp (hmk_meas.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH2_tot : (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) = ∫⁻ x : R3, G 2 x := by
    rw [lintegral_r3_eq_triple (G 2) (hG_meas 2)]
  have hf6_m : Measurable (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable
  rw [lintegral_r3_eq_triple (fun x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) hf6_m]
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6))
      ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) :=
        lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => hpt_bound a b c
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) :=
        loomis_whitney_lintegral hH0_meas hH1_meas hH2_meas
    _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]

lemma sobolev_L6_le_H1 (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 := by
  have hcd : ContDiff ℝ ∞ (f : R3 → ℂ) := f.smooth ⊤
  let G : Fin 3 → R3 → ℝ≥0∞ := fun j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hlw : (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := sobolev_lintegral_bound f
  have hGj_le : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ≤
        ENNReal.ofReal 4 *
          (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2)) ^ (1 / 2 : ℝ) := fun j => by
    have hrw : ∀ x : R3, G j x =
        ENNReal.ofReal 4 *
          (ENNReal.ofReal (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ)) := fun x => by
      dsimp only [G]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) = ‖f x‖ ^ 3 := by
        rw [← Real.rpow_natCast ‖f x‖ 6, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ‖f x‖ 3]
        congr 1; norm_num
      have h2 : (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖pdc j f x‖ := by
        rw [← Real.rpow_natCast ‖pdc j f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [h1, h2]; ring
    simp_rw [hrw]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    exact mul_le_mul' le_rfl (lintegral_cs
      (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        ((contDiff_infty_fderiv_apply hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
  have hf6_int : Integrable (fun x : R3 => ‖f x‖ ^ 6) volume := schwartz_integrable_pow f 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖pdc j f x‖ ^ 2) volume := fun j =>
    schwartz_integrable_pow (schwartzPdc j f) 2 (by norm_num)
  set I6 : ℝ := ∫ x : R3, ‖f x‖ ^ 6
  set D : Fin 3 → ℝ := fun j => ∫ x : R3, ‖pdc j f x‖ ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hD_nn : ∀ j : Fin 3, 0 ≤ D j := fun j => integral_nonneg fun _ => by positivity
  have hI6_eq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6) = ENNReal.ofReal I6 :=
    (ofReal_integral_eq_lintegral_ofReal hf6_int (Eventually.of_forall fun _ => by positivity)).symm
  have hD_eq : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2) = ENNReal.ofReal (D j) := fun j =>
    (ofReal_integral_eq_lintegral_ofReal (hdu2_int j) (Eventually.of_forall fun _ => by positivity)).symm
  have hGj_real : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D j ^ (1 / 4 : ℝ)) := fun j => by
    have h := ENNReal.rpow_le_rpow (hGj_le j) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hI6_eq, hD_eq j] at h
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hI6_nn (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hD_nn j) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4]
  have hcomb_enn : ENNReal.ofReal I6 ≤
      ENNReal.ofReal (8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) := by
    rw [← hI6_eq]
    calc (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6))
        ≤ (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := hlw
      _ ≤ ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
          ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) :=
          mul_le_mul' (mul_le_mul' (hGj_real 0) (hGj_real 1)) (hGj_real 2)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hp3 : I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) = I6 ^ (3 / 4 : ℝ) := by
            rcases eq_or_lt_of_le hI6_nn with h0 | hpos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
          calc 2 * I6 ^ (1 / 4 : ℝ) * D 0 ^ (1 / 4 : ℝ) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ)) *
                (2 * I6 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))
              = 8 * (I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ) * I6 ^ (1 / 4 : ℝ)) *
                (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [hp3]
  have hcomb : I6 ≤ 8 * I6 ^ (3 / 4 : ℝ) * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb_enn
    rwa [ENNReal.toReal_ofReal hI6_nn, ENNReal.toReal_ofReal (by positivity)] at h
  have hI6_le_prod : I6 ≤ 4096 * (D 0 * D 1 * D 2) := by
    rcases eq_or_lt_of_le hI6_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h14 : I6 ^ (1 / 4 : ℝ) ≤ 8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ)) := by
        have hmul : I6 ^ (1 / 4 : ℝ) * I6 ^ (3 / 4 : ℝ) = I6 := by
          rw [← Real.rpow_add hpos]; norm_num
        have hpos34 : 0 < I6 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
        nlinarith [hcomb, hmul]
      have hpow4 := pow_le_pow_left₀ (by positivity) h14 4
      have h4_eq : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 4 : ℝ)) ^ 4 = y := fun y hy => by
        rw [← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hy]; norm_num
      calc I6 = (I6 ^ (1 / 4 : ℝ)) ^ 4 := (h4_eq I6 hI6_nn).symm
        _ ≤ (8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) ^ 4 := hpow4
        _ = 4096 * ((D 0 ^ (1 / 4 : ℝ)) ^ 4 * (D 1 ^ (1 / 4 : ℝ)) ^ 4 * (D 2 ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = 4096 * (D 0 * D 1 * D 2) := by
            rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
  set S : ℝ := ∑ j : Fin 3, D j
  have hS_ge : ∀ j : Fin 3, D j ≤ S := fun j =>
    Finset.single_le_sum (fun i _ => hD_nn i) (Finset.mem_univ j)
  have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hD_nn i
    calc D 0 * D 1 * D 2 ≤ S * S * S :=
          mul_le_mul (mul_le_mul (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
      _ = S ^ 3 := by ring
  exact hI6_le_prod.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))


end Sobolev3D
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)

namespace NLSCriticalKeraaniH1R1H2

section SchrodingerPropagator

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
 Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
 unfold schrodMult
 exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.measurable.comp
  ((continuous_ofReal.measurable.comp
   ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.comp
  ((continuous_ofReal.comp
   ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)

lemma schrodMult_zero (ξ : R3) : schrodMult 0 ξ = 1 := by
 simp [schrodMult]

lemma schrodMult_add (t s : ℝ) (ξ : R3) :
  schrodMult (t + s) ξ = schrodMult t ξ * schrodMult s ξ := by
 simp only [schrodMult, ← Complex.exp_add]
 congr 1; push_cast; ring

lemma conj_schrodMult (t : ℝ) (ξ : R3) :
  starRingEnd ℂ (schrodMult t ξ) = schrodMult (-t) ξ := by
 simp only [schrodMult, ← Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring

lemma memLp_schrodMult_mul (t : ℝ) (g : L2R3) :
  MemLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ) 2 volume := by
 refine (Lp.memLp g).mono ?_ ?_
 ·exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
 ·exact of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

noncomputable def schrodMultL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 where
 toFun g := (memLp_schrodMult_mul t g).toLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ)
 map_add' g₁ g₂ := by
  apply Lp.ext
  filter_upwards [(memLp_schrodMult_mul t (g₁ + g₂)).coeFn_toLp,
   (memLp_schrodMult_mul t g₁).coeFn_toLp, (memLp_schrodMult_mul t g₂).coeFn_toLp,
   Lp.coeFn_add g₁ g₂,
   Lp.coeFn_add ((memLp_schrodMult_mul t g₁).toLp _) ((memLp_schrodMult_mul t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
 map_smul' c g := by
  apply Lp.ext
  filter_upwards [(memLp_schrodMult_mul t (c • g)).coeFn_toLp,
   (memLp_schrodMult_mul t g).coeFn_toLp,
   Lp.coeFn_smul c g,
   Lp.coeFn_smul c ((memLp_schrodMult_mul t g).toLp _)] with ξ h1 h2 h3 h4
  rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
 norm_map' g := by
  simp only [Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine (eLpNorm_congr_ae (memLp_schrodMult_mul t g).coeFn_toLp).trans ?_
  refine eLpNorm_congr_norm_ae (of_forall fun ξ => ?_)
  rw [norm_mul, norm_schrodMult, one_mul]

lemma schrodMultL2_coeFn (t : ℝ) (g : L2R3) :
  (schrodMultL2 t g : R3 → ℂ) =ᵐ[volume] fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ :=
 (memLp_schrodMult_mul t g).coeFn_toLp

lemma schrodMultL2_zero (g : L2R3) : schrodMultL2 0 g = g := by
 apply Lp.ext
 filter_upwards [schrodMultL2_coeFn 0 g] with ξ hξ
 rw [hξ, schrodMult_zero, one_mul]

lemma schrodMultL2_comp (t s : ℝ) (g : L2R3) :
  schrodMultL2 t (schrodMultL2 s g) = schrodMultL2 (t + s) g := by
 apply Lp.ext
 filter_upwards [schrodMultL2_coeFn t (schrodMultL2 s g), schrodMultL2_coeFn s g,
  schrodMultL2_coeFn (t + s) g] with ξ h1 h2 h3
 rw [h1, h2, h3, schrodMult_add, mul_assoc]

lemma inner_schrodMultL2 (t : ℝ) (g₁ g₂ : L2R3) :
  inner ℂ (schrodMultL2 t g₁) g₂ = inner ℂ g₁ (schrodMultL2 (-t) g₂) := by
 rw [L2.inner_def, L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [schrodMultL2_coeFn t g₁, schrodMultL2_coeFn (-t) g₂] with ξ h1 h2
 rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_schrodMult]
 ring

noncomputable def schrodL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 :=
 ((Lp.fourierTransformₗᵢ R3 ℂ).symm.toLinearIsometry.comp (schrodMultL2 t)).comp
  (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry

lemma schrodL2_zero (f : L2R3) : schrodL2 0 f = f := by
 simp [schrodL2, schrodMultL2_zero]

lemma schrodL2_comp (t s : ℝ) (f : L2R3) :
  schrodL2 t (schrodL2 s f) = schrodL2 (t + s) f := by
 simp [schrodL2, schrodMultL2_comp]

lemma inner_schrodL2 (t : ℝ) (f g : L2R3) :
  inner ℂ (schrodL2 t f) g = inner ℂ f (schrodL2 (-t) g) := by
 have h1 : schrodL2 t f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
   (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl
 have h2 : schrodL2 (-t) g = (Lp.fourierTransformₗᵢ R3 ℂ).symm
   (schrodMultL2 (-t) (Lp.fourierTransformₗᵢ R3 ℂ g)) := rfl
 rw [h1, h2, ← (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
  LinearIsometryEquiv.apply_symm_apply, inner_schrodMultL2,
  ← (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map,
  LinearIsometryEquiv.symm_apply_apply]

open Classical in

noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
 simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
  AEStronglyMeasurable (schrodFun t f) volume := by
 by_cases h : MemLp f 2 volume
 ·rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
 ·simp [schrodFun, h]; exact aestronglyMeasurable_zero

lemma schrodFun_L2_isometry (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
 rw [schrodFun_of_memLp t hf]
 have hnorm : ‖schrodL2 t (hf.toLp f)‖ = ‖hf.toLp f‖ := (schrodL2 t).norm_map _
 have hsq : ∀ g : L2R3, ∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2) =
   ENNReal.ofReal (‖g‖ ^ 2) := fun g => by
  have he := Lp.norm_def g
  have h2 : eLpNorm (g : R3 → ℂ) 2 volume =
    (∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1
   refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    rpow_two]
  have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
  rw [he, ENNReal.ofReal_pow toReal_nonneg, ofReal_toReal hfin,
   h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [hsq, hnorm, ← hsq]
 refine lintegral_congr_ae ?_
 filter_upwards [hf.coeFn_toLp] with x hx
 rw [hx]

lemma schrodFun_add_ae (t : ℝ) {f₁ f₂ : R3 → ℂ} (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) :
  ∀ᵐ x, ‖schrodFun t (f₁ + f₂) x‖ ≤ ‖schrodFun t f₁ x‖ + ‖schrodFun t f₂ x‖ := by
 have h12 : MemLp (f₁ + f₂) 2 volume := h₁.add h₂
 rw [schrodFun_of_memLp t h12, schrodFun_of_memLp t h₁, schrodFun_of_memLp t h₂]
 have hto : h12.toLp (f₁ + f₂) = h₁.toLp f₁ + h₂.toLp f₂ := by
  apply Lp.ext
  filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
   h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc hd
  rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd]
 rw [hto, map_add]
 filter_upwards [Lp.coeFn_add (schrodL2 t (h₁.toLp f₁)) (schrodL2 t (h₂.toLp f₂))] with x hx
 rw [hx, Pi.add_apply]
 exact norm_add_le _ _

lemma norm_fourierChar_coe (r : ℝ) : ‖(fourierChar r : ℂ)‖ = 1 :=
 mem_sphere_zero_iff_norm.mp (fourierChar r).2

lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ x, fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
    ≤ ∫ x, ‖fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
   _ = ∫ x, ‖f x‖ := by
     refine integral_congr_ae (of_forall fun x => ?_)
     simp [Circle.smul_def, norm_fourierChar_coe]
 have hdiff_loc : LocallyIntegrable
   (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
 suffices hzero : (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
  filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp => ?_
 let ψ : SchwartzMap R3 ℂ :=
  (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
 have hψ_apply : ∀ ξ, (ψ : R3 → ℂ) ξ = (g ξ : ℂ) := fun _ => rfl
 have hψ_real : ∀ ξ, starRingEnd ℂ ((ψ : R3 → ℂ) ξ) = (g ξ : ℂ) := fun ξ => by
  rw [hψ_apply, Complex.conj_ofReal]
 have hinner_eq : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
   ∫ ξ, g ξ • 𝓕 f ξ := by
  have hadj : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
    inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
   have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map
    (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))
   rw [LinearIsometryEquiv.symm_apply_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourierInv_eq ψ
  rw [hadj, L2.inner_def]
  have hL2_int : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : R3 → ℂ) x) ((hf2.toLp f : R3 → ℂ) x) =
    ∫ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) * f x := by
   refine integral_congr_ae ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, hf2.coeFn_toLp] with x h1 h2
   rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hL2_int]
  have hconj_finv : ∀ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
    ∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
   rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
   rw [← integral_conj]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
  simp_rw [hconj_finv]
  have hprod_int : Integrable (uncurry fun x ξ : R3 =>
    (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun x ξ : R3 =>
     (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.neg)).smul
      (continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨x, ξ⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
    ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
   have hpull : ∀ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
     ∫ ξ, (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
    fun x => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only; rw [Complex.real_smul]
 have hinner_lhs : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
   ∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
  rw [hξ, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
 have hint1 : Integrable (fun ξ => g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume := by
  have h1 : Integrable (fun ξ => (ψ : R3 → ℂ) ξ * ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (of_forall fun ξ => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
  refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
 have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
   (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
   ∫ ξ, g ξ • 𝓕 f ξ := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
  (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
 have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (of_forall fun ξ => ?_)
  simp [Circle.smul_def, norm_fourierChar_coe]
 have hdiff_loc : LocallyIntegrable
   (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
 suffices hzero : (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
  filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp => ?_
 let ψ : SchwartzMap R3 ℂ :=
  (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
 have hψ_apply : ∀ x, (ψ : R3 → ℂ) x = (h x : ℂ) := fun _ => rfl
 have hψ_real : ∀ x, starRingEnd ℂ ((ψ : R3 → ℂ) x) = (h x : ℂ) := fun x => Complex.conj_ofReal _
 have hinner_eq : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
   ∫ x, h x • 𝓕⁻ g x := by
  have hadj : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
    inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g) := by
   have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
    (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g))
   rw [LinearIsometryEquiv.apply_symm_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourier_eq ψ
  rw [hadj, L2.inner_def]
  have hL2_int : ∫ ξ, inner ℂ (((𝓕 ψ).toLp 2 volume : R3 → ℂ) ξ) ((hg2.toLp g : R3 → ℂ) ξ) =
    ∫ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) * g ξ := by
   refine integral_congr_ae ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, hg2.coeFn_toLp] with ξ h1 h2
   rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [hL2_int]
  have hconj_f : ∀ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
    ∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
   rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [mul_comm, map_ofNat]
  simp_rw [hconj_f]
  have hprod_int : Integrable (uncurry fun ξ x : R3 =>
    (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun ξ x : R3 =>
     (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
      (continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨ξ, x⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
    ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
   have hpull : ∀ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
     ∫ x, (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
    fun ξ => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun x => ?_)
   dsimp only
   rw [Real.fourierInv_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun x => ?_)
  dsimp only; rw [Complex.real_smul]
 have hinner_lhs : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
   ∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
  rw [hx, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
 have hint1 : Integrable (fun x => h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume := by
  have h1 : Integrable (fun x => (ψ : R3 → ℂ) x * (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (of_forall fun x => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
  refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
  ·exact of_forall fun x => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
 have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
   (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
   ∫ x, h x • 𝓕⁻ g x := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by

 have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
  fourierL2_eq_ae_fourier hf1 hf2
 have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ y, fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
    ≤ ∫ y, ‖fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
   _ = ∫ y, ‖f y‖ := by
     refine integral_congr_ae (of_forall fun y => ?_)
     simp [Circle.smul_def, norm_fourierChar_coe]
 let b : ℕ → ℂ := fun n => ((4 * π ^ 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
 have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
  have hre : (b n).re = 4 * π ^ 2 * (1 / ((n : ℝ) + 1)) := by
   dsimp only [b]
   rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
   ring
  rw [hre]; positivity
 have hb_norm_ge : ∀ n : ℕ, 4 * π ^ 2 * |t| ≤ ‖b n‖ := fun n => by
  dsimp only [b]
  have h1 : ‖((4 * π ^ 2 : ℝ) : ℂ)‖ = 4 * π ^ 2 := by
   rw [norm_real, norm_of_nonneg (by positivity)]
  have h2 : |t| ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
   have him : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
   calc |t| = |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
    _ ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
  rw [norm_mul, h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
 let m : ℕ → R3 → ℂ := fun n ξ => Complex.exp (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
 have hm_norm_le : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
  dsimp only [m]
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have hre : (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -((b n).re * ‖ξ‖ ^ 2) := by
   rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring
  rw [hre]; nlinarith [hb_re n, sq_nonneg ‖ξ‖]
 have hm_int : ∀ n, Integrable (m n) volume := fun n => by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (hb_re n) 0 0
  simpa [m] using h
 have hm_cont : ∀ n, Continuous (m n) := fun n =>
  Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (continuous_norm.pow 2)))
 let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
 have hg1 : ∀ n, Integrable (g n) volume := fun n => by
  refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
  ·exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    dsimp only [g]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
 have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
  refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)

 have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  intro n x
  have hprod_int : Integrable (uncurry fun ξ y : R3 =>
    fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
   have hm_meas : AEStronglyMeasurable (uncurry fun ξ y : R3 =>
     fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 =>
      fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
     have hc_f1 : Continuous (fun p : R3 × R3 => fourierChar ⟪x, p.1⟫_ℝ) :=
      continuous_fourierChar.comp (continuous_const.inner continuous_fst)
     have hc_f2 : Continuous (fun p : R3 × R3 => (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
      continuous_subtype_val.comp
       (continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
     exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
    have heq : (uncurry fun ξ y : R3 =>
      fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
      fun p : R3 × R3 => (fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
     ext ⟨ξ, y⟩; simp [uncurry, Circle.smul_def, mul_assoc]
    rw [heq]
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
   have hdom : Integrable (uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
    (hm_int n).norm.mul_prod hf1.norm
   refine hdom.mono' hm_meas (of_forall fun ⟨ξ, y⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe]
  have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
   rw [Real.fourierInv_eq]
   have hinner : ∀ ξ, fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
     ∫ y, fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
    dsimp only [g]
    rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
     ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (of_forall fun y => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
   simp_rw [hinner]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun y => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_mul_const]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul]
   have hchar : (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
     (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
    push_cast; ring
   calc (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
     = ((fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
    _ = (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
  rw [hfinv_eq]
  have hker_bdd : ∀ w : R3, ‖𝓕 (m n) w‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
   intro w
   have hgf := fourier_gaussian_innerProductSpace (V := R3) (hb_re n) w
   have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
   rw [hdim] at hgf
   have hm_eq : 𝓕 (m n) w = ((π : ℂ) / b n) ^ ((3 : ℂ) / 2) *
     Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n) := by
    simpa [m] using hgf
   rw [hm_eq, norm_mul]
   have hexp_le : ‖Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n).re =
      -(π ^ 2 * ‖w‖ ^ 2 * (b n).re / Complex.normSq (b n)) := by
     have hnum_eq : -(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((-(π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
     rw [div_eq_mul_inv, hnum_eq, Complex.re_ofReal_mul, Complex.inv_re]
     ring
    rw [hre]
    have hnsq : 0 ≤ Complex.normSq (b n) := Complex.normSq_nonneg _
    have hnum : 0 ≤ π ^ 2 * ‖w‖ ^ 2 * (b n).re := mul_nonneg (by positivity) (hb_re n).le
    linarith [div_nonneg hnum hnsq]
   have hpow_le : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
    have hdiv_ne : (π : ℂ) / b n ≠ 0 := by
     apply div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
     intro h0; have := hb_re n; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hnorm_cpow : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ = ‖(π : ℂ) / b n‖ ^ (3 / 2 : ℝ) := by
     rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.norm_exp,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne)]
     congr 1
     have h32 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
     rw [h32, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re]
    rw [hnorm_cpow, norm_div, norm_real, norm_of_nonneg pi_pos.le]
    have hle_base : π / ‖b n‖ ≤ (4 * π * |t|)⁻¹ := by
     have h4t : 0 < 4 * π * |t| := by positivity
     have hbn_pos : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hb_norm_ge n)
     rw [div_le_iff₀ hbn_pos, inv_mul_eq_div, le_div_iff₀ h4t]
     have := hb_norm_ge n
     nlinarith [pi_pos, abs_pos.mpr ht]
    rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
    exact rpow_le_rpow (by positivity) hle_base (by norm_num)
   exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans hpow_le
  calc ‖∫ y, 𝓕 (m n) (y - x) * f y‖
    ≤ ∫ y, ‖𝓕 (m n) (y - x) * f y‖ := norm_integral_le_integral_norm _
   _ ≤ ∫ y, (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ‖f y‖ := by
     refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hf1.norm.const_mul _) (of_forall fun y => ?_)
     dsimp only; rw [norm_mul]
     exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
   _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _

 have hL2_tendsto : Tendsto (fun n : ℕ =>
   (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n))) atTop
   (𝓝 (schrodL2 t (hf2.toLp f))) := by
  have hmult_eq : schrodL2 t (hf2.toLp f) =
    (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))) := rfl
  rw [hmult_eq]
  refine ((Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.tendsto _).comp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ n : ℕ,
    ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
    ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2 := fun n => by
   have hsub_ae : (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) =ᵐ[volume]
     fun ξ => (m n ξ - schrodMult t ξ) * 𝓕 f ξ := by
    filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _, (hg2 n).coeFn_toLp,
     schrodMultL2_coeFn t _, hFf_eq] with ξ h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
   have hmem_sub := (Lp.memLp ((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)))).ae_eq hsub_ae
   have hsq_eq : ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
     (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)).toReal := by
    have h2 : eLpNorm (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) 2 volume =
      (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
     rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
     simp only [ENNReal.toReal_ofNat]
     congr 1
     refine lintegral_congr fun ξ => ?_
     rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      rpow_two]
    rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
   rw [hsq_eq]
   have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
    hmem_sub.norm.integrable_sq
   rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (of_forall fun _ => sq_nonneg _),
    toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
   have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
   have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
   ·intro n
    exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
   ·intro n
    exact of_forall fun ξ => by
     rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
     have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
      calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
       _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
       _ = 2 := by norm_num
     have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
     exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
   ·refine of_forall fun ξ => ?_
    have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
     have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
       (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
      have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
      have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
       (continuous_ofReal.tendsto 0).comp h1n
      have hb_lim : Tendsto b atTop (𝓝 (((4 * π ^ 2 : ℝ) : ℂ) * ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
       tendsto_const_nhds.mul (h1n_c.add tendsto_const_nhds)
      have hmul := (hb_lim.neg).mul_const ((‖ξ‖ ^ 2 : ℝ) : ℂ)
      convert hmul using 2
      push_cast; ring
     exact (Complex.continuous_exp.tendsto _).comp hexp_lim
    have hsub_lim : Tendsto (fun n : ℕ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
     have h1 := ((hm_lim.sub (tendsto_const_nhds (x := schrodMult t ξ))).mul_const (𝓕 f ξ)).norm.pow 2
     simpa using h1
    exact hsub_lim

  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

 have hsubseq : TendstoInMeasure volume
   (fun n : ℕ => (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n)) : L2R3) : R3 → ℂ))
   atTop ((schrodL2 t (hf2.toLp f) : L2R3) : R3 → ℂ) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
   (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  rw [ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
 obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hsubseq.exists_seq_tendsto_ae
 rw [schrodFun_of_memLp t hf2]
 have hfinv_all : ∀ᵐ x, ∀ n : ℕ,
   (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 (φ n)).toLp (g (φ n))) : L2R3) : R3 → ℂ) x =
   𝓕⁻ (g (φ n)) x :=
  ae_all_iff.mpr fun n => fourierInvL2_eq_ae_fourierInv (hg1 (φ n)) (hg2 (φ n))
 filter_upwards [hφ_ae, hfinv_all] with x hx_lim hx_eq
 have hnorm_lim : Tendsto (fun n => ‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(schrodL2 t (hf2.toLp f) : R3 → ℂ) x‖) := by
  refine hx_lim.norm.congr fun n => ?_
  rw [hx_eq n]
 exact le_of_tendsto' hnorm_lim fun n => hpoint_bdd (φ n) x

end SchrodingerPropagator

section R3ProdAndGauss
noncomputable def equivR3Prod : R3 ≃ᵐ ℝ × ℝ × ℝ :=
 (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))

lemma measurePreserving_equivR3Prod :
  MeasurePreserving equivR3Prod (volume : Measure R3)
   ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
 unfold equivR3Prod
 refine MeasurePreserving.trans ?_ ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
 exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma equivR3Prod_symm_apply (a b c : ℝ) :
  equivR3Prod.symm (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
 ext i
 fin_cases i <;> rfl

lemma gauss_1d_inv_rpow_integrable :
    Integrable (fun u : ℝ => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))) volume ∧
    ∫ u : ℝ, Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ)) ≤ 8 := by
  let g : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u => by dsimp only [g]; positivity
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : Measurable (fun u : ℝ => Real.exp (-(2 * u ^ 2))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).measurable
    have hm2 : Measurable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) :=
      continuous_abs.measurable.pow_const _
    exact (hm1.mul hm2).aestronglyMeasurable
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u => by dsimp only [g]; simp [abs_neg]
  have hint_01 : IntegrableOn (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) (Ioc 0 1) volume := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact hi.1
  have hval_01 : ∫ u in Ioc (0 : ℝ) 1, u ^ (-(2 / 3 : ℝ)) = 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 / 3)))]
    norm_num
  have hint_1inf : IntegrableOn (fun u : ℝ => u ^ (-(2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hval_1inf : ∫ u in Ioi (1 : ℝ), u ^ (-(2 : ℝ)) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  have hg_01 : IntegrableOn g (Ioc 0 1) volume ∧ ∫ u in Ioc (0 : ℝ) 1, g u ≤ 3 := by
    have hdom : ∀ u ∈ Ioc (0 : ℝ) 1, g u ≤ u ^ (-(2 / 3 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := hu.1
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ 1 * u ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (-(2 / 3 : ℝ)) := one_mul _
    have hint : IntegrableOn g (Ioc 0 1) volume :=
      hint_01.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_01 measurableSet_Ioc hdom).trans_eq hval_01⟩
  have hg_1inf : IntegrableOn g (Ioi 1) volume ∧ ∫ u in Ioi (1 : ℝ), g u ≤ 1 := by
    have hdom : ∀ u ∈ Ioi (1 : ℝ), g u ≤ u ^ (-(2 : ℝ)) := fun u hu => by
      have hu_pos : 0 < u := by linarith [mem_Ioi.mp hu]
      have hu1 : 1 ≤ u := le_of_lt (mem_Ioi.mp hu)
      dsimp only [g]
      rw [abs_of_pos hu_pos]
      have hpow1 : u ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      have hexp : Real.exp (-(2 * u ^ 2)) ≤ u ^ (-(2 : ℝ)) := by
        rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_two]
        have h1 : u ^ 2 ≤ Real.exp (2 * u ^ 2) := by
          have := Real.add_one_le_exp (2 * u ^ 2); nlinarith [sq_nonneg u]
        exact inv_anti₀ (by positivity) h1
      calc Real.exp (-(2 * u ^ 2)) * u ^ (-(2 / 3 : ℝ)) ≤ Real.exp (-(2 * u ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = Real.exp (-(2 * u ^ 2)) := mul_one _
        _ ≤ u ^ (-(2 : ℝ)) := hexp
    have hint : IntegrableOn g (Ioi 1) volume :=
      hint_1inf.mono' hg_meas.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun u hu => by rw [Real.norm_of_nonneg (hg_nn u)]; exact hdom u hu))
    exact ⟨hint, (setIntegral_mono_on hint hint_1inf measurableSet_Ioi hdom).trans_eq hval_1inf⟩
  have hIoi_eq : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
  have hg_pos : IntegrableOn g (Ioi 0) volume ∧ ∫ u in Ioi (0 : ℝ), g u ≤ 4 := by
    rw [hIoi_eq]
    refine ⟨hg_01.1.union hg_1inf.1, ?_⟩
    rw [setIntegral_union hdisj measurableSet_Ioi hg_01.1 hg_1inf.1]
    linarith [hg_01.2, hg_1inf.2]
  have hg_neg : IntegrableOn g (Iio 0) volume ∧ ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
    have hneg_set : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; change 0 < -u ↔ u < 0; constructor <;> intro h <;> linarith
    have hint : IntegrableOn g (Iio 0) volume := by
      have h1 := hg_pos.1.comp_neg
      have hcomp : (fun u : ℝ => g (-u)) = g := funext hg_even
      rwa [hcomp, hneg_set] at h1
    have heq : ∫ u in Iio (0 : ℝ), g u = ∫ u in Ioi (0 : ℝ), g u := by
      have h1 := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
      simp only [neg_zero, hg_even] at h1
      rw [integral_Iic_eq_integral_Iio] at h1
      exact h1.symm
    exact ⟨hint, heq⟩
  have hsplit : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext u; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff, ne_iff_lt_or_gt]
  have hae_compl : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] univ :=
    ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have hint_all : Integrable g volume := by
    have h1 : IntegrableOn g (({0} : Set ℝ)ᶜ) volume := by
      rw [← hsplit]; exact hg_neg.1.union hg_pos.1
    exact integrableOn_univ.mp (h1.congr_set_ae hae_compl.symm)
  refine ⟨hint_all, ?_⟩
  have hcompl_eq : ∫ u : ℝ, g u = ∫ u in ({0} : Set ℝ)ᶜ, g u :=
    setIntegral_univ.symm.trans (setIntegral_congr_set hae_compl).symm
  have hdisj2 : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [mem_Iio.mp hu1, mem_Ioi.mp hu2]
  rw [hcompl_eq, ← hsplit, setIntegral_union hdisj2 measurableSet_Ioi hg_neg.1 hg_pos.1, hg_neg.2]
  linarith [hg_pos.2]

lemma gauss_3d_inv_norm_sq_bound {M : ℝ} (hM : 0 < M) :
    Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume ∧
    ∫ ξ : R3, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ 172 * M := by
  let g1 : ℝ → ℝ := fun u => Real.exp (-(2 * u ^ 2)) * |u| ^ (-(2 / 3 : ℝ))
  let h1 : ℝ → ℝ := fun t => Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
  obtain ⟨hg1_int, hg1_le⟩ := gauss_1d_inv_rpow_integrable
  have hh1_eq : ∀ t : ℝ, h1 t = M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ * t) := fun t => by
    dsimp only [h1, g1]
    have hsq : 2 * (M⁻¹ * t) ^ 2 = 2 * t ^ 2 / M ^ 2 := by field_simp [hM.ne']
    have habs : |M⁻¹ * t| ^ (-(2 / 3 : ℝ)) = M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM), Real.mul_rpow (inv_pos.mpr hM).le (abs_nonneg t),
        Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, neg_neg]
    rw [hsq, habs]
    have hmul : M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
    calc Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))
        = (M ^ (-(2 / 3 : ℝ)) * M ^ (2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * |t| ^ (-(2 / 3 : ℝ))) := by
            rw [hmul, one_mul]
      _ = M ^ (-(2 / 3 : ℝ)) * (Real.exp (-(2 * t ^ 2 / M ^ 2)) * (M ^ (2 / 3 : ℝ) * |t| ^ (-(2 / 3 : ℝ)))) := by ring
  have hh1_int : Integrable h1 volume := by
    have hcomp : Integrable (fun t : ℝ => g1 (M⁻¹ * t)) volume :=
      hg1_int.comp_mul_left' (inv_ne_zero hM.ne')
    exact (hcomp.const_mul (M ^ (-(2 / 3 : ℝ)))).congr (Eventually.of_forall fun t => (hh1_eq t).symm)
  have hh1_val : ∫ t : ℝ, h1 t ≤ 8 * M ^ (1 / 3 : ℝ) := by
    have hfun : h1 = fun t => M ^ (-(2 / 3 : ℝ)) * g1 (M⁻¹ • t) := by
      ext t; rw [hh1_eq t, smul_eq_mul]
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ)) (f := g1) M⁻¹ (hR := by positivity),
      Module.finrank_self, pow_one, inv_inv, smul_eq_mul]
    have hMpow : M ^ (-(2 / 3 : ℝ)) * M = M ^ (1 / 3 : ℝ) := by
      calc M ^ (-(2 / 3 : ℝ)) * M = M ^ (-(2 / 3 : ℝ)) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = M ^ (-(2 / 3 : ℝ) + 1) := (Real.rpow_add hM _ _).symm
        _ = M ^ (1 / 3 : ℝ) := by norm_num
    calc M ^ (-(2 / 3 : ℝ)) * (M * ∫ u : ℝ, g1 u)
        = M ^ (1 / 3 : ℝ) * ∫ u : ℝ, g1 u := by rw [← mul_assoc, hMpow]
      _ ≤ M ^ (1 / 3 : ℝ) * 8 := mul_le_mul_of_nonneg_left hg1_le (by positivity)
      _ = 8 * M ^ (1 / 3 : ℝ) := by ring
  have hh1_nn : ∀ t : ℝ, 0 ≤ h1 t := fun t => by dsimp only [h1]; positivity
  have hr3_eval : ∀ ξ : R3, equivR3Prod ξ = (ξ 0, (ξ 1, ξ 2)) := fun ξ => by
    have hξ : equivR3Prod.symm (ξ 0, (ξ 1, ξ 2)) = ξ := by
      rw [equivR3Prod_symm_apply]; ext i; fin_cases i <;> rfl
    rw [← hξ]; exact equivR3Prod.apply_symm_apply _
  let H3 : R3 → ℝ := fun ξ => (1 / 3 : ℝ) * (h1 (ξ 0) * h1 (ξ 1) * h1 (ξ 2))
  let Fprod : ℝ × (ℝ × ℝ) → ℝ := fun p => (1 / 3 : ℝ) * (h1 p.1 * (h1 p.2.1 * h1 p.2.2))
  have hH3_eq_comp : H3 = Fprod ∘ equivR3Prod := by
    ext ξ; dsimp only [H3, Fprod, Function.comp_apply]; rw [hr3_eval ξ]; ring
  have hH3_prod : Integrable Fprod ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (hh1_int.mul_prod (hh1_int.mul_prod hh1_int)).const_mul _
  have hH3_int : Integrable H3 volume := by
    rw [hH3_eq_comp]
    exact (measurePreserving_equivR3Prod.integrable_comp_emb equivR3Prod.measurableEmbedding).mpr hH3_prod
  have hH3_val : ∫ ξ : R3, H3 ξ ≤ 172 * M := by
    have heq : ∫ ξ : R3, H3 ξ =
        ∫ p : ℝ × (ℝ × ℝ), Fprod p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) := by
      rw [hH3_eq_comp]
      exact measurePreserving_equivR3Prod.integral_comp equivR3Prod.measurableEmbedding Fprod
    rw [heq]
    dsimp only [Fprod]
    rw [integral_const_mul, integral_prod_mul (f := h1) (g := fun q : ℝ × ℝ => h1 q.1 * h1 q.2),
      integral_prod_mul (f := h1) (g := h1)]
    have hnn : 0 ≤ ∫ t : ℝ, h1 t := integral_nonneg hh1_nn
    have hcube : (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) ≤ (8 * M ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [show (∫ t : ℝ, h1 t) * ((∫ t : ℝ, h1 t) * ∫ t : ℝ, h1 t) = (∫ t : ℝ, h1 t) ^ 3 by ring]
      exact pow_le_pow_left₀ hnn hh1_val 3
    have hM3 : (8 * M ^ (1 / 3 : ℝ)) ^ 3 = 512 * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 3 : ℝ)), ← Real.rpow_mul hM.le]
      norm_num
    linarith
  have hae_nz : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0 := by
    have hplane : ∀ j : Fin 3, volume {ξ : R3 | ξ j = 0} = 0 := fun j => by
      have hpre : equivR3Prod ⁻¹'
          (match j with
            | ⟨0, _⟩ => ({0} : Set ℝ) ×ˢ (univ ×ˢ univ)
            | ⟨1, _⟩ => univ ×ˢ (({0} : Set ℝ) ×ˢ univ)
            | ⟨2, _⟩ => univ ×ˢ (univ ×ˢ ({0} : Set ℝ))) = {ξ : R3 | ξ j = 0} := by
        fin_cases j <;> (ext ξ; simp only [mem_preimage, hr3_eval, mem_prod, mem_singleton_iff, mem_univ,
          mem_setOf_eq, and_true, true_and]; rfl)
      rw [← hpre]
      fin_cases j
      · rw [measurePreserving_equivR3Prod.measure_preimage
          ((measurableSet_singleton 0).prod (MeasurableSet.univ.prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [measurePreserving_equivR3Prod.measure_preimage
          (MeasurableSet.univ.prod ((measurableSet_singleton 0).prod MeasurableSet.univ)).nullMeasurableSet]
        simp [Measure.prod_prod]
      · rw [measurePreserving_equivR3Prod.measure_preimage
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet]
        simp [Measure.prod_prod]
    have h0 : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 0
    have h1 : ∀ᵐ ξ : R3 ∂volume, ξ 1 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 1
    have h2 : ∀ᵐ ξ : R3 ∂volume, ξ 2 ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hplane 2
    filter_upwards [h0, h1, h2] with ξ hξ0 hξ1 hξ2 using ⟨hξ0, hξ1, hξ2⟩
  have hdom_ae : ∀ᵐ ξ : R3 ∂volume, Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹ ≤ H3 ξ := by
    filter_upwards [hae_nz] with ξ ⟨h0, h1, h2⟩
    have hnorm_eq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have ha : 0 < |ξ 0| := abs_pos.mpr h0
    have hb : 0 < |ξ 1| := abs_pos.mpr h1
    have hc : 0 < |ξ 2| := abs_pos.mpr h2
    set A : ℝ := |ξ 0| ^ (2 / 3 : ℝ)
    set B : ℝ := |ξ 1| ^ (2 / 3 : ℝ)
    set C : ℝ := |ξ 2| ^ (2 / 3 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos ha _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hb _
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hc _
    have hA3 : A ^ 3 = (ξ 0) ^ 2 := by
      dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    have hB3 : B ^ 3 = (ξ 1) ^ 2 := by
      dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    have hC3 : C ^ 3 = (ξ 2) ^ 2 := by
      dsimp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
    have hamgm : 3 * (A * B * C) ≤ ‖ξ‖ ^ 2 := by
      rw [hnorm_eq, ← hA3, ← hB3, ← hC3]
      nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A),
        mul_nonneg (by linarith : 0 ≤ A + B + C) (by positivity : 0 ≤ (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2)]
    have hinv : (‖ξ‖ ^ 2)⁻¹ ≤ (1 / 3 : ℝ) * (|ξ 0| ^ (-(2 / 3 : ℝ)) * |ξ 1| ^ (-(2 / 3 : ℝ)) * |ξ 2| ^ (-(2 / 3 : ℝ))) := by
      have h1 : (‖ξ‖ ^ 2)⁻¹ ≤ (3 * (A * B * C))⁻¹ := inv_anti₀ (by positivity) hamgm
      refine h1.trans_eq ?_
      rw [mul_inv, mul_inv, mul_inv, one_div]
      dsimp only [A, B, C]
      rw [← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le, ← Real.rpow_neg hc.le]
    have hexp : Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) =
        Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
          Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, hnorm_eq]; congr 1; ring
    dsimp only [H3, h1]
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity :
      0 ≤ Real.exp (-(2 * (ξ 0) ^ 2 / M ^ 2)) * Real.exp (-(2 * (ξ 1) ^ 2 / M ^ 2)) *
        Real.exp (-(2 * (ξ 2) ^ 2 / M ^ 2)))
    linarith
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume := by
    have hm1 : Measurable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2))) :=
      (Real.continuous_exp.comp (((continuous_const.mul (continuous_norm.pow 2)).div_const _).neg)).measurable
    have hm2 : Measurable (fun ξ : R3 => (‖ξ‖ ^ 2)⁻¹) := (continuous_norm.pow 2).measurable.inv
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint : Integrable (fun ξ : R3 => Real.exp (-(2 * ‖ξ‖ ^ 2 / M ^ 2)) * (‖ξ‖ ^ 2)⁻¹) volume :=
    hH3_int.mono' hmeas (by
      filter_upwards [hdom_ae] with ξ hξ
      rw [Real.norm_of_nonneg (by positivity)]; exact hξ)
  exact ⟨hint, (integral_mono_ae hint hH3_int hdom_ae).trans hH3_val⟩

end R3ProdAndGauss

section FourierHelpers
lemma finrank_R3_lp : Module.finrank ℝ R3 = 3 := by
  simp [R3, finrank_euclideanSpace_fin]

lemma norm_add_pow6_le (a b : ℂ) : ‖a + b‖ ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 6 ≤ (‖a‖ + ‖b‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h1 6
  have h3 : (‖a‖ + ‖b‖) ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
    have h4 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h5 : (‖a‖ + ‖b‖) ^ 6 ≤ (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h4 3
    have h6 : (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 3 ≤ 4 * (‖a‖ ^ 6 + ‖b‖ ^ 6) := by
      have ha : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), mul_nonneg (add_nonneg ha hb) (sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2))]
    nlinarith
  exact h2.trans h3

lemma norm_add_pow2_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_add_pow10_le_lp (a b : ℂ) : ‖a + b‖ ^ 10 ≤ 2 ^ 10 * ‖a‖ ^ 10 + 2 ^ 10 * ‖b‖ ^ 10 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  have h3 : ‖a + b‖ ^ 10 ≤ (2 * max ‖a‖ ‖b‖) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) h2 10
  rw [mul_pow] at h3
  have h4 : (max ‖a‖ ‖b‖) ^ 10 ≤ ‖a‖ ^ 10 + ‖b‖ ^ 10 := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) 10]
    · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg b) 10]
  nlinarith

lemma schwartz_translate (φ : SchwartzMap R3 ℂ) (x₀ : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = φ (y - x₀) := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : R3 => φ (y - x₀)) :=
    φ.smooth'.comp (contDiff_id.sub contDiff_const)
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ y : R3, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y‖ ≤ C := by
    intro k n
    obtain ⟨C1, hC1⟩ := φ.decay' k n
    obtain ⟨C2, hC2⟩ := φ.decay' 0 n
    have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (hC1 0)
    have hC2_nn : 0 ≤ C2 := le_trans (by positivity) (hC2 0)
    refine ⟨(2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2, fun y => ?_⟩
    have hder : iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y = iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀) :=
      iteratedFDeriv_comp_sub n x₀ y
    rw [hder]
    have hy : ‖y‖ ≤ 2 * max ‖y - x₀‖ ‖x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
      linarith [le_max_left ‖y - x₀‖ ‖x₀‖, le_max_right ‖y - x₀‖ ‖x₀‖]
    have hyk : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k := by
      have h1 : ‖y‖ ^ k ≤ (2 * max ‖y - x₀‖ ‖x₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hy k
      rw [mul_pow] at h1
      have h2 : (max ‖y - x₀‖ ‖x₀‖) ^ k ≤ ‖y - x₀‖ ^ k + ‖x₀‖ ^ k := by
        rcases le_total ‖y - x₀‖ ‖x₀‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (y - x₀)) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg x₀) k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hb1 : ‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C1 := hC1 (y - x₀)
    have hb2 : ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := by
      have h : ‖y - x₀‖ ^ 0 * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := hC2 (y - x₀)
      simpa only [pow_zero, one_mul] using h
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖
        ≤ ((2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k) * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ :=
          mul_le_mul_of_nonneg_right hyk (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖) +
          (2 : ℝ) ^ k * ‖x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ := by ring
      _ ≤ (2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2 :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hb2 (by positivity))
  exact ⟨⟨fun y => φ (y - x₀), hcd, hdec⟩, fun _ => rfl⟩

lemma schwartz_rescale_translate (φ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x)) := by
  obtain ⟨φ₁, hφ₁⟩ := schwartz_translate φ (lam • x)
  let e : R3 ≃L[ℝ] R3 :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ R3 lam hlam.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let φ₂ : SchwartzMap R3 ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e φ₁
  refine ⟨((Real.sqrt lam : ℝ) : ℂ) • φ₂, fun y => ?_⟩
  change ((Real.sqrt lam : ℝ) : ℂ) * φ₁ (lam • y) = _
  rw [hφ₁ (lam • y), smul_sub]

lemma U_zero_eq_self (ψ : SchwartzMap R3 ℂ) (y : R3) :
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) y = ψ y := by
  have hfun : (fun ξ : R3 =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) =
      (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) := by
    ext ξ
    simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    exact (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  rw [hfun, ← congrFun (SchwartzMap.fourierInv_coe (FourierTransform.fourier ψ)) y,
    FourierPair.fourierInv_fourier_eq ψ]

lemma fourier_rescale_translate (φ φ_sc : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3)
    (hφ_sc : ∀ y : R3, (φ_sc : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x))) (ξ : R3) :
    FourierTransform.fourier (φ_sc : R3 → ℂ) ξ =
      ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • (φ_sc : R3 → ℂ) y) x
  rw [← hshift]
  have h1 : ∀ y : R3, Real.fourierChar (-inner ℝ (y + x) ξ) • (φ_sc : R3 → ℂ) (y + x) =
      (((Real.sqrt lam : ℝ) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ)) *
        (Real.fourierChar (-inner ℝ (lam • y) (lam⁻¹ • ξ)) • (φ : R3 → ℂ) (lam • y)) := fun y => by
    rw [hφ_sc (y + x), add_sub_cancel_right]
    have hin1 : -inner ℝ (y + x) ξ = (-inner ℝ x ξ) + (-inner ℝ y ξ) := by
      rw [inner_add_left]; ring
    have hin2 : inner ℝ (lam • y) (lam⁻¹ • ξ) = inner ℝ y ξ := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hin1, hin2, AddChar.map_add_eq_mul]
    simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
    ring
  simp_rw [h1, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun z : R3 => Real.fourierChar (-inner ℝ z (lam⁻¹ • ξ)) • (φ : R3 → ℂ) z)
    lam (hR := hlam.le), finrank_R3_lp]
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, inv_pow]
  ring

lemma plancherel_kinetic_le_energy_lp (w : SchwartzMap R3 ℂ) :
    ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤ NLSCritical.energy (w : R3 → ℂ) := by
  let Fw : SchwartzMap R3 ℂ := FourierTransform.fourier w
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fw.decay' 0 0
    refine ((Fw.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fw : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * ‖(Fw : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) := by ring
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((FourierTransform.fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (FourierTransform.fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djw : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djw : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hkin : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by
    have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum, ← Finset.mul_sum]; congr 1
    rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hE_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
      (((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)
  have hgrad_le : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 ≤
      NLSCritical.energy (w : R3 → ℂ) := by
    rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
    exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _) hE_int
      fun x => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6 by positivity]
  have hK_nn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hpi : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

lemma energy_density_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) y‖ ^ 6) volume :=
  ((integrable_finset_sum Finset.univ fun j _ =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ φ)).memLp 2 volume).norm.integrable_sq).const_mul _).add
    (((φ.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)

lemma freq_kin_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2) volume := by
  let Fφ : SchwartzMap R3 ℂ := FourierTransform.fourier φ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (φ : R3 → ℂ) ξ = Fφ ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
  obtain ⟨C, hC⟩ := Fφ.decay' 0 0
  refine ((Fφ.integrable_pow_mul volume 2).const_mul C).mono'
    (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fφ.continuous.norm.pow 2)).aestronglyMeasurable)
    (of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), hF_eq]
  have hb : ‖(Fφ : R3 → ℂ) ξ‖ ≤ C := by
    have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
  calc ‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * ‖(Fφ : R3 → ℂ) ξ‖ := by ring
    _ ≤ (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) := by ring

end FourierHelpers


section KeraaniH2Proof

open FourierTransform

noncomputable def Ufree (t : ℝ) (g : R3 → ℂ) : R3 → ℂ :=
  FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier g ξ)

noncomputable def h1Inner (f g : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 *
    (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re

noncomputable def h1NormSq (f : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2

noncomputable def W0Int (r : SchwartzMap R3 ℂ) (lam : ℝ) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 *
    (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
      FourierTransform.fourier (r : R3 → ℂ) ξ *
      star (FourierTransform.fourier (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) ξ)).re

def W0Seq (r : ℕ → SchwartzMap R3 ℂ) (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ) : Prop :=
  ∀ χ : SchwartzMap R3 ℂ, Tendsto (fun n => W0Int (r n) (lam n) (x n) (τ n) χ) atTop (𝓝 0)

def OrthPair (lam lam' : ℕ → ℝ) (x x' : ℕ → R3) (τ τ' : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
    M ≤ lam n / lam' n + lam' n / lam n +
      lam n * lam' n * |τ n - τ' n| + Real.sqrt (lam n * lam' n) * ‖x n - x' n‖


lemma contDiff_const_smul_R3 (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => c • η) :=
  (c • ContinuousLinearMap.id ℝ R3).contDiff.of_le le_top

lemma fourier_schwartz_add (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      FourierTransform.fourier (f : R3 → ℂ) ξ + FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hf : Integrable (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • (f : R3 → ℂ) x) volume :=
    f.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul f.continuous).aestronglyMeasurable)
      (of_forall fun x => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul])
  have hg : Integrable (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • (g : R3 → ℂ) x) volume :=
    g.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul g.continuous).aestronglyMeasurable)
      (of_forall fun x => by rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul])
  have hpt : (fun x : R3 => Real.fourierChar (-inner ℝ x ξ) • ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
      fun x => Real.fourierChar (-inner ℝ x ξ) • (f : R3 → ℂ) x + Real.fourierChar (-inner ℝ x ξ) • (g : R3 → ℂ) x := by
    ext x; change Real.fourierChar (-inner ℝ x ξ) • ((f : R3 → ℂ) x + (g : R3 → ℂ) x) = _; rw [smul_add]
  rw [hpt, integral_add hf hg]

lemma fourier_schwartz_neg (g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((-g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      -FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg]
  refine integral_congr_ae (of_forall fun x => ?_)
  change Real.fourierChar (-inner ℝ x ξ) • (-(g : R3 → ℂ) x) = _; rw [smul_neg]

lemma fourier_schwartz_sub (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      FourierTransform.fourier (f : R3 → ℂ) ξ - FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [sub_eq_add_neg, fourier_schwartz_add, fourier_schwartz_neg, ← sub_eq_add_neg]

lemma fourier_schwartz_smul (c : ℂ) (g : SchwartzMap R3 ℂ) (ξ : R3) :
    FourierTransform.fourier ((c • g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      c * FourierTransform.fourier (g : R3 → ℂ) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (of_forall fun x => ?_)
  change Real.fourierChar (-inner ℝ x ξ) • (c * (g : R3 → ℂ) x) = _
  simp only [Circle.smul_def, smul_eq_mul]; ring

lemma fourier_schwartz_zero (ξ : R3) :
    FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = 0 := by
  rw [Real.fourier_eq]; simp


lemma amgm_pow6_51 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    a * b ^ 5 ≤ (c⁻¹ ^ 30 / 6) * a ^ 6 + (5 * c ^ 6 / 6) * b ^ 6 := by
  set u : ℝ := c⁻¹ ^ 5 * a
  set v : ℝ := c * b
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hpoly : 0 ≤ (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + 5 * v ^ 4) := by
    positivity
  have hid : u ^ 6 + 5 * v ^ 6 - 6 * (u * v ^ 5) =
      (u - v) ^ 2 * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + 5 * v ^ 4) := by ring
  have huv : u * v ^ 5 = a * b ^ 5 := by
    dsimp only [u, v]
    have hinv : c⁻¹ ^ 5 * c ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    calc c⁻¹ ^ 5 * a * (c * b) ^ 5 = (c⁻¹ ^ 5 * c ^ 5) * (a * b ^ 5) := by ring
      _ = a * b ^ 5 := by rw [hinv, one_mul]
  have hu6 : u ^ 6 = c⁻¹ ^ 30 * a ^ 6 := by dsimp only [u]; ring
  have hv6 : v ^ 6 = c ^ 6 * b ^ 6 := by dsimp only [v]; ring
  linarith only [hpoly, hid, huv, hu6, hv6]

lemma amgm_pow5_26 {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    b ^ 5 ≤ (c⁻¹ ^ 12 / 4) * b ^ 2 + (3 * c ^ 4 / 4) * b ^ 6 := by
  set t : ℝ := Real.sqrt b
  have ht : 0 ≤ t := Real.sqrt_nonneg b
  have htsq : t ^ 2 = b := Real.sq_sqrt hb
  set u : ℝ := c⁻¹ ^ 3 * t
  set v : ℝ := c * t ^ 3
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hpoly : 0 ≤ (u - v) ^ 2 * (u ^ 2 + 2 * u * v + 3 * v ^ 2) := by positivity
  have hid : u ^ 4 + 3 * v ^ 4 - 4 * (u * v ^ 3) =
      (u - v) ^ 2 * (u ^ 2 + 2 * u * v + 3 * v ^ 2) := by ring
  have huv : u * v ^ 3 = b ^ 5 := by
    dsimp only [u, v]
    have hinv : c⁻¹ ^ 3 * c ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
    calc c⁻¹ ^ 3 * t * (c * t ^ 3) ^ 3 = (c⁻¹ ^ 3 * c ^ 3) * (t ^ 2) ^ 5 := by ring
      _ = b ^ 5 := by rw [hinv, one_mul, htsq]
  have hu4 : u ^ 4 = c⁻¹ ^ 12 * b ^ 2 := by
    dsimp only [u]
    calc (c⁻¹ ^ 3 * t) ^ 4 = c⁻¹ ^ 12 * (t ^ 2) ^ 2 := by ring
      _ = c⁻¹ ^ 12 * b ^ 2 := by rw [htsq]
  have hv4 : v ^ 4 = c ^ 4 * b ^ 6 := by
    dsimp only [v]
    calc (c * t ^ 3) ^ 4 = c ^ 4 * (t ^ 2) ^ 6 := by ring
      _ = c ^ 4 * b ^ 6 := by rw [htsq]
  linarith only [hpoly, hid, huv, hu4, hv4]

lemma add_pow6_cross_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 6 ≤ a ^ 6 + b ^ 6 + 62 * (a ^ 5 * b + a * b ^ 5) := by
  have h1 : (a + b) ^ 6 - a ^ 6 - b ^ 6 =
      6 * (a ^ 5 * b) + 15 * (a ^ 4 * b ^ 2) + 20 * (a ^ 3 * b ^ 3) + 15 * (a ^ 2 * b ^ 4) + 6 * (a * b ^ 5) := by ring
  rcases le_total a b with hab | hba
  · have h42 : a ^ 4 * b ^ 2 ≤ a * b ^ 5 := by
      have : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a * b ^ 2)
      linarith only [hmul]
    have h33 : a ^ 3 * b ^ 3 ≤ a * b ^ 5 := by
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a * b ^ 3)
      linarith only [hmul]
    have h24 : a ^ 2 * b ^ 4 ≤ a * b ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ a * b ^ 4)
      linarith only [hmul]
    have hnn1 : 0 ≤ a ^ 5 * b := by positivity
    have hnn2 : 0 ≤ a * b ^ 5 := by positivity
    have hexp : 62 * (a ^ 5 * b + a * b ^ 5) = 62 * (a ^ 5 * b) + 62 * (a * b ^ 5) := by ring
    linarith only [h1, h42, h33, h24, hnn1, hnn2, hexp]
  · have h42 : a ^ 4 * b ^ 2 ≤ a ^ 5 * b := by
      have hmul := mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ a ^ 4 * b)
      linarith only [hmul]
    have h33 : a ^ 3 * b ^ 3 ≤ a ^ 5 * b := by
      have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb hba 2
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a ^ 3 * b)
      linarith only [hmul]
    have h24 : a ^ 2 * b ^ 4 ≤ a ^ 5 * b := by
      have : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb hba 3
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a ^ 2 * b)
      linarith only [hmul]
    have hnn1 : 0 ≤ a ^ 5 * b := by positivity
    have hnn2 : 0 ≤ a * b ^ 5 := by positivity
    have hexp : 62 * (a ^ 5 * b + a * b ^ 5) = 62 * (a ^ 5 * b) + 62 * (a * b ^ 5) := by ring
    linarith only [h1, h42, h33, h24, hnn1, hnn2, hexp]

lemma norm_add_pow6_cross_le (z w : ℂ) :
    ‖z + w‖ ^ 6 ≤ ‖z‖ ^ 6 + ‖w‖ ^ 6 + 62 * (‖z‖ ^ 5 * ‖w‖ + ‖z‖ * ‖w‖ ^ 5) := by
  calc ‖z + w‖ ^ 6 ≤ (‖z‖ + ‖w‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 6
    _ ≤ ‖z‖ ^ 6 + ‖w‖ ^ 6 + 62 * (‖z‖ ^ 5 * ‖w‖ + ‖z‖ * ‖w‖ ^ 5) :=
        add_pow6_cross_le (norm_nonneg z) (norm_nonneg w)

lemma sq_le_of_amgm_kh2 {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ c > (0 : ℝ), x ≤ (1 / (2 * c)) * A + (c / 2) * B) :
    x ≤ Real.sqrt A * Real.sqrt B := by
  by_cases hB0 : B = 0
  · subst hB0; rw [Real.sqrt_zero, mul_zero]
    by_contra hlt; push Not at hlt
    have hc : 0 < (A + 1) / x := by positivity
    have h1 := h ((A + 1) / x) hc
    simp only [mul_zero, add_zero] at h1
    have h2 : 1 / (2 * ((A + 1) / x)) * A = (A / (2 * (A + 1))) * x := by field_simp [hlt.ne']
    rw [h2] at h1
    have hfrac : A / (2 * (A + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    by_cases hA0 : A = 0
    · subst hA0; rw [Real.sqrt_zero, zero_mul]
      by_contra hlt; push Not at hlt
      have hc : 0 < x / B := by positivity
      have h1 := h (x / B) hc
      simp only [mul_zero, zero_add] at h1
      have h2 : x / B / 2 * B = x / 2 := by field_simp [hBpos.ne']
      rw [h2] at h1; linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hc : 0 < Real.sqrt A / Real.sqrt B := by positivity
      have h1 := h (Real.sqrt A / Real.sqrt B) hc
      have hval : 1 / (2 * (Real.sqrt A / Real.sqrt B)) * A + (Real.sqrt A / Real.sqrt B) / 2 * B =
          Real.sqrt A * Real.sqrt B := by
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
      linarith only [h1, hval]


lemma h1NormSq_nonneg (f : SchwartzMap R3 ℂ) : 0 ≤ h1NormSq f :=
  integral_nonneg fun _ => by positivity

lemma h1Inner_integrable (f g : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) volume := by
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
  have hmeas : AEStronglyMeasurable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) volume := by
    simp_rw [hF_f, hF_g]
    exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
      ((FourierTransform.fourier f).continuous.mul
        (Complex.continuous_conj.comp (FourierTransform.fourier g).continuous)))).aestronglyMeasurable
  refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hre : |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re| ≤
      ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
    calc |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re|
        ≤ ‖FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
          rw [norm_mul, norm_star]
  have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
      (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
    nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
  have hmul := mul_le_mul_of_nonneg_left (hre.trans hab) (sq_nonneg ‖ξ‖)
  dsimp only [Pi.add_apply]
  linarith only [hmul]

lemma h1Inner_abs_le (f g : SchwartzMap R3 ℂ) :
    |h1Inner f g| ≤ Real.sqrt (h1NormSq f) * Real.sqrt (h1NormSq g) := by
  refine sq_le_of_amgm_kh2 (abs_nonneg _) (h1NormSq_nonneg f) (h1NormSq_nonneg g) fun c hc => ?_
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have h1 : |h1Inner f g| ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 *
      (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) := by
    have hnorm := norm_integral_le_integral_norm (μ := volume) (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (integral_mono (h1Inner_integrable f g).norm ?_ fun ξ => ?_)
    · have hmeas : AEStronglyMeasurable (fun ξ : R3 => ‖ξ‖ ^ 2 *
          (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)) volume := by
        have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
          fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
        have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
          fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
        simp_rw [hF_f, hF_g]
        exact ((continuous_norm.pow 2).mul
          ((FourierTransform.fourier f).continuous.norm.mul (FourierTransform.fourier g).continuous.norm)).aestronglyMeasurable
      refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
          (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
      have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
      linarith only [hmul]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc |(FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re|
          ≤ ‖FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ := by
            rw [norm_mul, norm_star]
  have hint_rhs : Integrable (fun ξ : R3 =>
      (1 / (2 * c)) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) +
      (c / 2) * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2)) volume :=
    (hf.const_mul _).add (hg.const_mul _)
  have hint_mid : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
      (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)) volume := by
    have hF_f : ∀ ξ : R3, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    have hF_g : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
    refine ((hf.add hg).const_mul (1 / 2 : ℝ)).mono'
      (by simp_rw [hF_f, hF_g]; exact ((continuous_norm.pow 2).mul
        ((FourierTransform.fourier f).continuous.norm.mul (FourierTransform.fourier g).continuous.norm)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
        (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
    have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
    linarith only [hmul]
  refine h1.trans ?_
  have h2 := integral_mono hint_mid hint_rhs fun ξ => ?_
  · rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at h2
    exact h2
  · have hq : 0 ≤ (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ / Real.sqrt c -
        Real.sqrt c * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hcsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hident : (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ / Real.sqrt c -
        Real.sqrt c * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) ^ 2 =
        2 * ((1 / (2 * c)) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) -
        2 * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖) +
        2 * ((c / 2) * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
      field_simp [hsc, hc.ne']; rw [hcsq]; ring
    have hstep : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
        (1 / (2 * c)) * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        (c / 2) * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 := by linarith only [hq, hident]
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg ‖ξ‖)
    linarith only [hmul]

lemma plancherel_kinetic_exact (w : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) =
      (4 * Real.pi ^ 2) * h1NormSq w := by
  let Fw : SchwartzMap R3 ℂ := FourierTransform.fourier w
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume :=
    freq_kin_integrable w
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((FourierTransform.fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (FourierTransform.fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djw : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djw : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma energy_eq_h1_plus_L6 (w : SchwartzMap R3 ℂ) :
    NLSCritical.energy (w : R3 → ℂ) =
      2 * Real.pi ^ 2 * h1NormSq w + (1 / 6 : ℝ) * ∫ y : R3, ‖(w : R3 → ℂ) y‖ ^ 6 := by
  unfold NLSCritical.energy
  have hdj : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hkin : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume :=
    (integrable_finsetSum Finset.univ fun j _ => hdj j).const_mul _
  have hpot : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _
  rw [integral_add hkin hpot, integral_const_mul, integral_const_mul, plancherel_kinetic_exact w]
  ring

lemma h1NormSq_add (f g : SchwartzMap R3 ℂ) :
    h1NormSq (f + g) = h1NormSq f + h1NormSq g + 2 * h1Inner f g := by
  have hF_add := fourier_schwartz_add f g
  have hpt : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 =
      (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) +
      2 * (‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) := fun ξ => by
    rw [hF_add ξ]
    have hnorm : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := fun a b => by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hnorm]; ring
  unfold h1NormSq h1Inner
  simp_rw [hpt]
  have hf := freq_kin_integrable f
  have hg := freq_kin_integrable g
  have hfg := h1Inner_integrable f g
  have hfg_sum : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) volume := hf.add hg
  rw [integral_add hfg_sum (hfg.const_mul 2), integral_add hf hg, integral_const_mul]

lemma h1NormSq_sub (f g : SchwartzMap R3 ℂ) :
    h1NormSq (f - g) = h1NormSq f + h1NormSq g - 2 * h1Inner f g := by
  have hF_neg := fourier_schwartz_neg g
  have h1 := h1NormSq_add f (-g)
  rw [← sub_eq_add_neg] at h1
  have hng : h1NormSq (-g) = h1NormSq g := by
    unfold h1NormSq; refine integral_congr_ae (of_forall fun ξ => ?_); dsimp only; rw [hF_neg ξ, norm_neg]
  have hin : h1Inner f (-g) = -h1Inner f g := by
    unfold h1Inner
    have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ *
        star (FourierTransform.fourier ((-g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)).re) =
        fun ξ => -(‖ξ‖ ^ 2 * (FourierTransform.fourier (f : R3 → ℂ) ξ *
          star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) := by
      ext ξ; rw [hF_neg ξ, star_neg, mul_neg, Complex.neg_re, mul_neg]
    rw [hpt, integral_neg]
  linarith only [h1, hng, hin]

lemma h1Inner_add_left (f₁ f₂ g : SchwartzMap R3 ℂ) :
    h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  have hF := fourier_schwartz_add f₁ f₂
  unfold h1Inner
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier ((f₁ + f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
      star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) =
      fun ξ => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re +
        ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re := by
    ext ξ; rw [hF ξ, add_mul, Complex.add_re, mul_add]
  rw [hpt, integral_add (h1Inner_integrable f₁ g) (h1Inner_integrable f₂ g)]

lemma h1Inner_sub_left (f₁ f₂ g : SchwartzMap R3 ℂ) :
    h1Inner (f₁ - f₂) g = h1Inner f₁ g - h1Inner f₂ g := by
  have hF := fourier_schwartz_sub f₁ f₂
  unfold h1Inner
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
      star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re) =
      fun ξ => ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re -
        ‖ξ‖ ^ 2 * (FourierTransform.fourier (f₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)).re := by
    ext ξ; rw [hF ξ, sub_mul, Complex.sub_re, mul_sub]
  rw [hpt, integral_sub (h1Inner_integrable f₁ g) (h1Inner_integrable f₂ g)]

lemma h1Inner_self (f : SchwartzMap R3 ℂ) : h1Inner f f = h1NormSq f := by
  unfold h1Inner h1NormSq
  refine integral_congr_ae (of_forall fun ξ => ?_)
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma h1Inner_symm (f g : SchwartzMap R3 ℂ) : h1Inner f g = h1Inner g f := by
  unfold h1Inner
  refine integral_congr_ae (of_forall fun ξ => ?_)
  congr 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring


lemma fourier_profile_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) (ξ : R3) :
    FourierTransform.fourier (ψ : R3 → ℂ) ξ =
      schrodMult (-τ) ξ * ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
    funext fun z => (hφ_sc z).symm
  let g : R3 → ℂ := fun η => schrodMult (-τ) η * FourierTransform.fourier (φ_sc : R3 → ℂ) η
  have hF_sc : ∀ η : R3, FourierTransform.fourier (φ_sc : R3 → ℂ) η =
      (FourierTransform.fourier φ_sc : SchwartzMap R3 ℂ) η := fun η =>
    (congrFun (SchwartzMap.fourier_coe φ_sc) η).symm
  have hg_cont : Continuous g := by
    dsimp only [g]; simp_rw [hF_sc]
    exact (continuous_schrodMult (-τ)).mul (FourierTransform.fourier φ_sc).continuous
  have hg1 : Integrable g volume := by
    refine (FourierTransform.fourier φ_sc).integrable.norm.mono' hg_cont.aestronglyMeasurable
      (of_forall fun η => ?_)
    dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hF_sc]
  have hg2 : MemLp g 2 volume := by
    refine ((FourierTransform.fourier φ_sc).memLp 2 volume).norm.mono' hg_cont.aestronglyMeasurable
      (of_forall fun η => ?_)
    dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hF_sc]
  have hψ_ae : (ψ : R3 → ℂ) =ᵐ[volume] (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) := by
    filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with y hy
    rw [hy, hψ y, hφ_eq]; rfl
  have hψ_lp : ψ.toLp 2 volume = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
    apply Lp.ext
    filter_upwards [(ψ.memLp 2 volume).coeFn_toLp, hψ_ae] with y h1 h2
    exact h1.trans h2
  have hF_lp : Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) = hg2.toLp g := by
    rw [hψ_lp, LinearIsometryEquiv.apply_symm_apply]
  have hF_ae' : FourierTransform.fourier (ψ : R3 → ℂ) =ᵐ[volume] g := by
    have hcoe1 : ((Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume]
        FourierTransform.fourier (ψ : R3 → ℂ) := by
      have hsub := fourierL2_eq_ae_fourier ψ.integrable (ψ.memLp 2 volume)
      exact hsub
    have hcoe2 : ((Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume] g := by
      rw [hF_lp]; exact hg2.coeFn_toLp
    exact hcoe1.symm.trans hcoe2
  have hF_cont : Continuous (FourierTransform.fourier (ψ : R3 → ℂ)) := by
    have h : FourierTransform.fourier (ψ : R3 → ℂ) = (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) :=
      funext fun η => (congrFun (SchwartzMap.fourier_coe ψ) η).symm
    rw [h]; exact (FourierTransform.fourier ψ).continuous
  have heq_all : FourierTransform.fourier (ψ : R3 → ℂ) = g :=
    (hF_cont.ae_eq_iff_eq volume hg_cont).mp hF_ae'
  have hξ := congrFun heq_all ξ
  rw [hξ]; dsimp only [g]
  rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
  simp only [Circle.smul_def, smul_eq_mul]; ring

lemma h1NormSq_profile_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    h1NormSq ψ = h1NormSq φ := by
  unfold h1NormSq
  have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) =
      fun ξ => (lam ^ (-3 : ℤ) : ℝ) * (‖lam⁻¹ • ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by
    ext ξ
    rw [fourier_profile_eq φ ψ hlam x τ hψ ξ, norm_mul, norm_mul, norm_schrodMult, one_mul,
      Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    rw [zpow_neg, zpow_ofNat, mul_pow, mul_pow, mul_pow, hsq]
    field_simp [hlam.ne']
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun η : R3 => ‖η‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) η‖ ^ 2)
      lam⁻¹ (hR := (inv_pos.mpr hlam).le),
    finrank_R3_lp, inv_pow, inv_inv, smul_eq_mul, zpow_neg, zpow_ofNat]
  field_simp [hlam.ne']

lemma h1NormSq_pos_of_energy_pos (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y)
    (hE : 0 < NLSCritical.energy (ψ : R3 → ℂ)) :
    0 < h1NormSq φ := by
  have hnn : 0 ≤ h1NormSq φ := h1NormSq_nonneg φ
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hψ0 : h1NormSq ψ = 0 := (h1NormSq_profile_eq φ ψ hlam x τ hψ).trans h0.symm
    have hF_eq : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ =
        (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) ξ := fun ξ =>
      (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
    have hcont : Continuous (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2) := by
      simp_rw [hF_eq]; exact (continuous_norm.pow 2).mul ((FourierTransform.fourier ψ).continuous.norm.pow 2)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (freq_kin_integrable ψ)).mp hψ0
    have hall : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 = 0 := fun ξ =>
      congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae) ξ
    have hF_zero : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = 0 := by
      have hnz : ∀ ξ : R3, ξ ≠ 0 → FourierTransform.fourier (ψ : R3 → ℂ) ξ = 0 := fun ξ hξ => by
        have h1 := hall ξ
        have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
        have h2 : ‖FourierTransform.fourier (ψ : R3 → ℂ) ξ‖ ^ 2 = 0 :=
          (mul_eq_zero.mp h1).resolve_left hn
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have hF_cont : Continuous (FourierTransform.fourier (ψ : R3 → ℂ)) := by
        rw [funext hF_eq]; exact (FourierTransform.fourier ψ).continuous
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ)) atTop (𝓝 (0 : R3)) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using h1.smul_const (single (0 : Fin 3) (1 : ℝ))
        have hlim := (hF_cont.tendsto 0).comp hseq
        have hzero : ∀ n : ℕ, FourierTransform.fourier (ψ : R3 → ℂ) (((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ)) = 0 := fun n => by
          apply hnz
          intro heq
          have h0c := congrArg (fun v : R3 => v 0) heq
          simp at h0c
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          linarith
        have hlim0 : Tendsto (fun n : ℕ => FourierTransform.fourier (ψ : R3 → ℂ) (((1 / ((n : ℝ) + 1)) : ℝ) • single (0 : Fin 3) (1 : ℝ))) atTop (𝓝 0) := by
          simp_rw [hzero]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hlim hlim0
      · exact hnz ξ hξ
    have hψ_zero : ∀ y : R3, (ψ : R3 → ℂ) y = 0 := fun y => by
      have hinv := U_zero_eq_self ψ y
      rw [← hinv]
      simp only [neg_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
      have hf0 : FourierTransform.fourier (ψ : R3 → ℂ) = 0 := funext hF_zero
      rw [hf0, Real.fourierInv_eq]; simp
    have hE0 : NLSCritical.energy (ψ : R3 → ℂ) = 0 := by
      have hψ_eq0 : ψ = 0 := by ext y; exact hψ_zero y
      rw [hψ_eq0]
      rw [energy_eq_h1_plus_L6 0]
      have h0 : h1NormSq 0 = 0 := by
        unfold h1NormSq
        have hF0 : FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = 0 := by
          ext ξ; exact fourier_schwartz_zero ξ
        rw [hF0]; simp
      rw [h0]; simp
    linarith only [hE, hE0]
  · exact hpos

lemma W0Int_eq_h1Inner_profile (r φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    W0Int r lam x τ φ = h1Inner r ψ := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
    funext fun z => (hφ_sc z).symm
  unfold W0Int h1Inner
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only; congr 1; congr 1
  rw [hφ_eq, fourier_profile_eq φ ψ hlam x τ hψ ξ, fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
  have hstar : star (schrodMult (-τ) ξ) =
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) := by
    rw [Complex.star_def, conj_schrodMult (-τ) ξ]; unfold schrodMult; congr 1; push_cast; ring
  rw [star_mul, star_mul, star_mul, hstar]; ring

lemma W0Int_sub_left (r₁ r₂ : SchwartzMap R3 ℂ) (lam : ℝ) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) :
    W0Int (r₁ - r₂) lam x τ χ = W0Int r₁ lam x τ χ - W0Int r₂ lam x τ χ := by
  by_cases hlam : 0 < lam
  · obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
    have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
      funext fun z => (hχ_sc z).symm
    have hF_sub := fourier_schwartz_sub r₁ r₂
    have hint : ∀ r : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r : R3 → ℂ) ξ *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re) volume := fun r => by
      have hr := freq_kin_integrable r
      have hc := freq_kin_integrable χ_sc
      have hFr : ∀ ξ, FourierTransform.fourier (r : R3 → ℂ) ξ = (FourierTransform.fourier r : SchwartzMap R3 ℂ) ξ :=
        fun ξ => (congrFun (SchwartzMap.fourier_coe r) ξ).symm
      have hFc : ∀ ξ, FourierTransform.fourier (χ_sc : R3 → ℂ) ξ = (FourierTransform.fourier χ_sc : SchwartzMap R3 ℂ) ξ :=
        fun ξ => (congrFun (SchwartzMap.fourier_coe χ_sc) ξ).symm
      refine ((hr.add hc).const_mul (1 / 2 : ℝ)).mono' ?_ (of_forall fun ξ => ?_)
      · simp_rw [hFr, hFc]
        exact ((continuous_norm.pow 2).mul (Complex.continuous_re.comp
          (((continuous_schrodMult τ).mul (FourierTransform.fourier r).continuous).mul
            (Complex.continuous_conj.comp (FourierTransform.fourier χ_sc).continuous)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        change |‖ξ‖ ^ 2 * (schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re| ≤ _
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hre : |(schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ *
            star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re| ≤
            ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ := by
          calc _ ≤ ‖schrodMult τ ξ * FourierTransform.fourier (r : R3 → ℂ) ξ *
                star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)‖ := Complex.abs_re_le_norm _
            _ = ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ := by
                rw [norm_mul, norm_mul, norm_schrodMult, one_mul, norm_star]
        have hab : ‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ≤
            (1 / 2 : ℝ) * (‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ^ 2) := by
          nlinarith [sq_nonneg (‖FourierTransform.fourier (r : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖)]
        have hmul := mul_le_mul_of_nonneg_left (hre.trans hab) (sq_nonneg ‖ξ‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
    unfold W0Int; simp_rw [hχ_eq]
    have hpt : (fun ξ : R3 => ‖ξ‖ ^ 2 *
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier ((r₁ - r₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re) =
        fun ξ => ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r₁ : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re -
          ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (r₂ : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re := by
      ext ξ; rw [hF_sub ξ]; simp only [mul_sub, sub_mul, Complex.sub_re]
    rw [hpt, integral_sub (hint r₁) (hint r₂)]
  · -- lam ≤ 0: sqrt lam = 0 so everything is 0
    have hsq0 : Real.sqrt lam = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hlam)
    unfold W0Int; simp [hsq0, Real.fourier_eq]

lemma W0Int_add_left (r₁ r₂ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) (χ : SchwartzMap R3 ℂ) :
    W0Int (r₁ + r₂) lam x τ χ = W0Int r₁ lam x τ χ + W0Int r₂ lam x τ χ := by
  have h1 := W0Int_sub_left r₁ (-r₂) lam x τ χ
  rw [sub_neg_eq_add] at h1
  have hneg : W0Int (-r₂) lam x τ χ = -W0Int r₂ lam x τ χ := by
    have h2 := W0Int_sub_left 0 r₂ lam x τ χ
    have h0 : W0Int 0 lam x τ χ = 0 := by
      unfold W0Int
      have hF0 : FourierTransform.fourier ((0 : SchwartzMap R3 ℂ) : R3 → ℂ) = 0 := by
        ext ξ; exact fourier_schwartz_zero ξ
      rw [hF0]; simp
    rw [zero_sub, h0, zero_sub] at h2; exact h2
  linarith only [h1, hneg]

lemma contDiff_schrodMult_inf (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (schrodMult s) := by
  unfold schrodMult
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => -(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top)).neg
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

lemma contDiff_fourierChar_inner_inf (y : R3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => (Real.fourierChar (-inner ℝ y η) : ℂ)) := by
  have hfun : (fun η : R3 => (Real.fourierChar (-inner ℝ y η) : ℂ)) =
      fun η => Complex.exp ((-(2 * Real.pi * inner ℝ y η) : ℝ) * Complex.I) := by
    ext η; rw [Real.fourierChar_apply]; congr 1; push_cast; ring
  rw [hfun]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => inner ℝ y η) :=
    ((innerSL ℝ y).contDiff).of_le le_top
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hlin).neg).mul contDiff_const)

lemma contDiff_annular_inv_norm_sq {δ L : ℝ} (hδ : 0 < δ) (hL : 2 * δ < L) :
    let c₁ : ContDiffBump (0 : R3) := ⟨δ, 2 * δ, hδ, by linarith⟩
    let c₂ : ContDiffBump (0 : R3) := ⟨L, 2 * L, by linarith, by linarith⟩
    ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
  intro c₁ c₂
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < δ
  · have hev : (fun ζ : R3 => c₂ ζ * (1 - c₁ ζ) * (‖ζ‖ ^ 2)⁻¹) =ᶠ[𝓝 η] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen (Metric.ball (0 : R3) δ) := Metric.isOpen_ball
      have hmem : η ∈ Metric.ball (0 : R3) δ := by simpa [Metric.mem_ball, dist_zero_right] using hη
      filter_upwards [hopen.mem_nhds hmem] with ζ hζ
      have h1 : c₁ ζ = 1 := c₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hζ)
      simp [h1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hη
    have hnz : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hδ hη))
    have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => c₂ ζ * (1 - c₁ ζ)) η :=
      (c₂.contDiff.contDiffAt).mul (contDiffAt_const.sub c₁.contDiff.contDiffAt)
    have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => (‖ζ‖ ^ 2)⁻¹) η :=
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt.inv hnz
    exact hc1.mul hc2
lemma L6_profile_eq_scaled (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    ∫ y : R3, ‖(ψ : R3 → ℂ) y‖ ^ 6 = ∫ z : R3, ‖schrodFun (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z‖ ^ 6 := by
  have hae_sc : ∀ᵐ z : R3 ∂volume,
      schrodFun (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z =
        Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z := by
    rw [schrodFun_of_memLp _ (φ.memLp 2 volume)]
    let g : R3 → ℂ := fun ζ => schrodMult (-(lam ^ 2 * τ)) ζ * FourierTransform.fourier (φ : R3 → ℂ) ζ
    have hFφ : ∀ ζ, FourierTransform.fourier (φ : R3 → ℂ) ζ = (FourierTransform.fourier φ : SchwartzMap R3 ℂ) ζ :=
      fun ζ => (congrFun (SchwartzMap.fourier_coe φ) ζ).symm
    have hg1 : Integrable g volume := by
      refine (FourierTransform.fourier φ).integrable.norm.mono'
        (by dsimp only [g]; simp_rw [hFφ]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier φ).continuous).aestronglyMeasurable)
        (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFφ])
    have hg2 : MemLp g 2 volume := by
      refine ((FourierTransform.fourier φ).memLp 2 volume).norm.mono'
        (by dsimp only [g]; simp_rw [hFφ]; exact ((continuous_schrodMult _).mul (FourierTransform.fourier φ).continuous).aestronglyMeasurable)
        (of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFφ])
    have hlp : schrodL2 (-(lam ^ 2 * τ)) ((φ.memLp 2 volume).toLp (φ : R3 → ℂ)) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
      unfold schrodL2
      simp only [LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
      apply Lp.ext
      filter_upwards [schrodMultL2_coeFn (-(lam ^ 2 * τ)) (Lp.fourierTransformₗᵢ R3 ℂ ((φ.memLp 2 volume).toLp (φ : R3 → ℂ))),
        fourierL2_eq_ae_fourier φ.integrable (φ.memLp 2 volume), hg2.coeFn_toLp] with ζ h1 h2 h3
      change ((schrodMultL2 (-(lam ^ 2 * τ))) ((Lp.fourierTransformₗᵢ R3 ℂ) ((φ.memLp 2 volume).toLp (φ : R3 → ℂ))) : R3 → ℂ) ζ = _
      rw [h1, h2, h3]
    rw [hlp]
    filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with z hz
    rw [hz]; rfl
  have hU_eq : ∀ y : R3, (ψ : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • (y - x)) := fun y => by
    rw [hψ y]
    obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
    have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
      funext fun z => (hφ_sc z).symm
    rw [hφ_eq]; unfold Ufree; rw [Real.fourierInv_eq, Real.fourierInv_eq]
    have hpt : ∀ ξ : R3,
        Real.fourierChar (inner ℝ ξ y) • (Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ_sc : R3 → ℂ) ξ) =
        (((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ)) *
          (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) •
            (Complex.exp ((-(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖lam⁻¹ • ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ))) := fun ξ => by
      rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
      have hin : inner ℝ (lam⁻¹ • ξ) (lam • (y - x)) = inner ℝ ξ y - inner ℝ x ξ := by
        rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, inner_sub_right, real_inner_comm ξ x]
      have hfc : (Real.fourierChar (inner ℝ ξ y) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
          (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) : ℂ) := by
        rw [hin, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
      have hsm : (-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) =
          -(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖lam⁻¹ • ξ‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), mul_pow]
        field_simp [hlam.ne']
      rw [hsm]
      simp only [Circle.smul_def, smul_eq_mul]
      rw [← hfc]; ring
    simp_rw [hpt, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun ζ : R3 => Real.fourierChar (inner ℝ ζ (lam • (y - x))) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * (-(lam ^ 2 * τ)) * ‖ζ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ : R3 → ℂ) ζ))
      lam⁻¹ (hR := (inv_pos.mpr hlam).le), finrank_R3_lp, inv_pow, inv_inv, Complex.real_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hcoef_c : (↑(Real.sqrt lam) * ((↑lam : ℂ) ^ 3)⁻¹) * (↑lam ^ 3) = ↑(Real.sqrt lam) := by field_simp [hlc]
    rw [← mul_assoc, hcoef_c]
  have h1 : (fun y : R3 => ‖(ψ : R3 → ℂ) y‖ ^ 6) =
      fun y => lam ^ 3 * ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • (y - x))‖ ^ 6 := by
    ext y; rw [hU_eq y, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hlam), mul_pow]
    have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
      calc Real.sqrt lam ^ 6 = (Real.sqrt lam ^ 2) ^ 3 := by ring
        _ = lam ^ 3 := by rw [Real.sq_sqrt hlam.le]
    rw [hsq]
  rw [h1, integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3))
    (fun y : R3 => ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) (lam • y)‖ ^ 6) x
  rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun z : R3 => ‖Ufree (-(lam ^ 2 * τ)) (φ : R3 → ℂ) z‖ ^ 6)
    lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_sc] with z hz
  rw [hz]

lemma L6_profile_dispersive_tendsto_zero (φ : SchwartzMap R3 ℂ) (ψ : ℕ → SchwartzMap R3 ℂ)
    (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ)
    (hψ : ∀ n, 0 < lam n ∧ ∀ y, (ψ n : R3 → ℂ) y =
      Ufree (-(τ n)) (fun z => ((Real.sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y)
    (hdiv : (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam n ^ 2 * τ n) ∨
      (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam n ^ 2 * τ n ≤ -M)) :
    Tendsto (fun n => ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6) atTop (𝓝 0) := by
  have habs_inf' : ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ |lam n ^ 2 * τ n| := fun M => by
    rcases hdiv with hp | hn
    · obtain ⟨N₀, hN₀⟩ := hp M
      exact ⟨N₀, fun n hn => le_trans (hN₀ n hn) (le_abs_self _)⟩
    · obtain ⟨N₀, hN₀⟩ := hn M
      exact ⟨N₀, fun n hn => le_trans (by linarith [hN₀ n hn]) (neg_le_abs _)⟩
  set L1φ : ℝ := ∫ y : R3, ‖(φ : R3 → ℂ) y‖
  set L2φ : ℝ := ∫ y : R3, ‖(φ : R3 → ℂ) y‖ ^ 2
  have hL1_nn : 0 ≤ L1φ := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2φ := integral_nonneg fun _ => sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M₀ : ℝ := max 1 (((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) + 1)
  obtain ⟨N₀, hN₀⟩ := habs_inf' M₀
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity),
    L6_profile_eq_scaled φ (ψ n) (hψ n).1 (x n) (τ n) (hψ n).2]
  have hs_pos : 0 < |lam n ^ 2 * τ n| := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) (hN₀ n hn)
  have hs_ne : -(lam n ^ 2 * τ n) ≠ 0 := neg_ne_zero.mpr (abs_pos.mp hs_pos)
  have hdisp := schrodFun_dispersive_L1_Linf (t := -(lam n ^ 2 * τ n)) hs_ne φ.integrable (φ.memLp 2 volume)
  rw [abs_neg] at hdisp
  set B : ℝ := (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(3 / 2 : ℝ)) * L1φ
  have hB_nn : 0 ≤ B := by positivity
  have h2_int : Integrable (fun z : R3 => ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2) volume := by
    rw [schrodFun_of_memLp _ (φ.memLp 2 volume)]
    exact (Lp.memLp _).norm.integrable_sq
  have h2_val : ∫ z : R3, ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 = L2φ := by
    have hl := schrodFun_L2_isometry (-(lam n ^ 2 * τ n)) (φ.memLp 2 volume)
    rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) h2_int.aestronglyMeasurable,
      hl, ← integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) ((φ.memLp 2 volume).norm.integrable_sq).aestronglyMeasurable]
  have h6_int : Integrable (fun z : R3 => ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6) volume := by
    refine (h2_int.const_mul (B ^ 4)).mono' ((aestronglyMeasurable_schrodFun _ _).norm.pow 6) ?_
    filter_upwards [hdisp] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    have h4 : ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 ≤ B ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 4
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖)
    linarith only [hmul, show ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6 =
      ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 * ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 by ring]
  have hmono := integral_mono_ae h6_int (h2_int.const_mul (B ^ 4)) (by
    filter_upwards [hdisp] with z hz
    have h4 : ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 ≤ B ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 4
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖)
    linarith only [hmul, show ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 6 =
      ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 4 * ‖schrodFun (-(lam n ^ 2 * τ n)) (φ : R3 → ℂ) z‖ ^ 2 by ring])
  rw [integral_const_mul, h2_val] at hmono
  refine lt_of_le_of_lt hmono ?_
  have hB4 : B ^ 4 = (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * L1φ ^ 4 := by
    dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(3 / 2 : ℝ))), ← Real.rpow_mul (by positivity)]; norm_num
  rw [hB4, mul_assoc]
  have hgt : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) < 4 * Real.pi * |lam n ^ 2 * τ n| := by
    have h1 : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) + 1 ≤ M₀ := le_max_right _ _
    have h2 : ((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ) / (4 * Real.pi) < |lam n ^ 2 * τ n| := by linarith only [h1, hN₀ n hn]
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp h2
    linarith only [h3]
  have hpow : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) < ε / (L1φ ^ 4 * L2φ + 1) := by
    have hA : 0 < (L1φ ^ 4 * L2φ + 1) / ε := by positivity
    have h1 : (((L1φ ^ 4 * L2φ + 1) / ε) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) < (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (6 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hgt (by norm_num)
    rw [← Real.rpow_mul hA.le] at h1; norm_num at h1
    rw [Real.rpow_neg (by positivity)]
    have h2 := inv_strictAnti₀ hA h1
    rw [inv_div] at h2
    rw [abs_mul, abs_of_pos (sq_pos_of_pos (hψ n).1)]
    have h6 : (4 * Real.pi * (lam n ^ 2 * |τ n|)) ^ (6 : ℝ) = (4 * Real.pi * (lam n ^ 2 * |τ n|)) ^ (6 : ℕ) := by norm_cast
    rw [h6]; exact h2
  have hle1 : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ) ≤
      (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hlt2 : (4 * Real.pi * |lam n ^ 2 * τ n|) ^ (-(6 : ℝ)) * (L1φ ^ 4 * L2φ + 1) < ε := by
    have h := mul_lt_mul_of_pos_right hpow (by positivity : 0 < L1φ ^ 4 * L2φ + 1)
    have hpos_d : (L1φ ^ 4 * L2φ + 1 : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hpos_d] at h; exact h
  exact lt_of_le_of_lt hle1 hlt2


lemma pull_back_schwartz (B : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∃ Btilde : SchwartzMap R3 ℂ,
      (∀ z : R3, (Btilde : R3 → ℂ) z = ((Real.sqrt lam⁻¹ : ℝ) : ℂ) * B (x + lam⁻¹ • z)) ∧
      NLSCritical.energy (Btilde : R3 → ℂ) = NLSCritical.energy (B : R3 → ℂ) ∧
      (∀ χ : SchwartzMap R3 ℂ, h1Inner Btilde χ = W0Int B lam x 0 χ) := by
  obtain ⟨Bt, hBt⟩ := schwartz_rescale_translate B (inv_pos.mpr hlam) (-(lam • x))
  have hBt_apply : ∀ z : R3, (Bt : R3 → ℂ) z = ((Real.sqrt lam⁻¹ : ℝ) : ℂ) * B (x + lam⁻¹ • z) := fun z => by
    rw [hBt z]; congr 2
    rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
  have hFBt : ∀ η : R3, FourierTransform.fourier (Bt : R3 → ℂ) η =
      ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • FourierTransform.fourier (B : R3 → ℂ) (lam • η)) := fun η => by
    rw [fourier_rescale_translate B Bt (inv_pos.mpr hlam) (-(lam • x)) hBt η, inv_inv]
    congr 2
    rw [inner_neg_left, neg_neg, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
  have h1_eq : h1NormSq Bt = h1NormSq B := by
    unfold h1NormSq
    have hpt : (fun η : R3 => ‖η‖ ^ 2 * ‖FourierTransform.fourier (Bt : R3 → ℂ) η‖ ^ 2) =
        fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (B : R3 → ℂ) (lam • η)‖ ^ 2) := by
      ext η; rw [hFBt η, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (inv_pos.mpr hlam).le]
      field_simp [hlam.ne']
    rw [hpt, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (B : R3 → ℂ) ξ‖ ^ 2)
        lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  have h6_eq : ∫ z : R3, ‖(Bt : R3 → ℂ) z‖ ^ 6 = ∫ y : R3, ‖(B : R3 → ℂ) y‖ ^ 6 := by
    have hpt : (fun z : R3 => ‖(Bt : R3 → ℂ) z‖ ^ 6) =
        fun z => lam⁻¹ ^ 3 * ‖(B : R3 → ℂ) (x + lam⁻¹ • z)‖ ^ 6 := by
      ext z; rw [hBt_apply z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hlam)), mul_pow]
      have hsq : Real.sqrt lam⁻¹ ^ 6 = lam⁻¹ ^ 3 := by
        calc Real.sqrt lam⁻¹ ^ 6 = (Real.sqrt lam⁻¹ ^ 2) ^ 3 := by ring
          _ = lam⁻¹ ^ 3 := by rw [Real.sq_sqrt (inv_pos.mpr hlam).le]
      rw [hsq]
    rw [hpt, integral_const_mul]
    have h1 : (fun z : R3 => ‖(B : R3 → ℂ) (x + lam⁻¹ • z)‖ ^ 6) =
        fun z => ‖(B : R3 → ℂ) (lam⁻¹ • (z + lam • x))‖ ^ 6 := by
      ext z; congr 2; rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
    rw [h1, integral_add_right_eq_self (μ := (volume : Measure R3)) (fun z : R3 => ‖(B : R3 → ℂ) (lam⁻¹ • z)‖ ^ 6) (lam • x),
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun y : R3 => ‖(B : R3 → ℂ) y‖ ^ 6) lam⁻¹ (hR := (inv_pos.mpr hlam).le),
      finrank_R3_lp, smul_eq_mul, inv_pow, inv_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
  have hE_eq : NLSCritical.energy (Bt : R3 → ℂ) = NLSCritical.energy (B : R3 → ℂ) := by
    rw [energy_eq_h1_plus_L6 Bt, energy_eq_h1_plus_L6 B, h1_eq, h6_eq]
  refine ⟨Bt, hBt_apply, hE_eq, fun χ => ?_⟩
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
  have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  unfold h1Inner W0Int
  rw [hχ_eq]
  simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  have hpt : (fun η : R3 => ‖η‖ ^ 2 * (FourierTransform.fourier (Bt : R3 → ℂ) η *
      star (FourierTransform.fourier (χ : R3 → ℂ) η)).re) =
      fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * (FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
        star (FourierTransform.fourier (χ_sc : R3 → ℂ) (lam • η))).re) := by
    ext η
    rw [hFBt η, fourier_rescale_translate χ χ_sc hlam x hχ_sc (lam • η)]
    have hinv_sm : lam⁻¹ • (lam • η) = η := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [hinv_sm]
    have hfc_star : star (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hnorm : ‖lam • η‖ ^ 2 = lam ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
    have hcoef : Real.sqrt lam⁻¹ * lam ^ 3 = lam ^ 3 * lam ^ 2 * (Real.sqrt lam * lam⁻¹ ^ 3) := by
      rw [Real.sqrt_inv]
      have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      have hsr : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [hlam.ne', hsr]; exact hsq.symm
    rw [hnorm]
    have hcm1 : ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • FourierTransform.fourier (B : R3 → ℂ) (lam • η)) *
        star (FourierTransform.fourier (χ : R3 → ℂ) η) =
        ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      simp only [Circle.smul_def, smul_eq_mul]; ring
    have hcm2 : FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
        star (((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ x (lam • η)) • FourierTransform.fourier (χ : R3 → ℂ) η)) =
        ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * FourierTransform.fourier (B : R3 → ℂ) (lam • η) *
          star (FourierTransform.fourier (χ : R3 → ℂ) η)) := by
      simp only [Circle.smul_def, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hfc' : (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := hfc_star
      rw [hfc']; ring
    rw [hcm1, hcm2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hcoef]; ring
  rw [hpt, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun ξ : R3 => ‖ξ‖ ^ 2 * (FourierTransform.fourier (B : R3 → ℂ) ξ *
        star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)).re)
      lam (hR := hlam.le), finrank_R3_lp, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]

-- =========================================================================
-- Section: 3D Sobolev Bridge, WbdSeq, Hilbert Weak Compactness, Density,
--          Quantitative Rellich, and Weak Bubble Extraction
-- =========================================================================

def WbdSeq (r : ℕ → SchwartzMap R3 ℂ) (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ ρ' < ρ, ∀ χ : SchwartzMap R3 ℂ, ∃ N₀, ∀ n ≥ N₀,
    |W0Int (r n) (lam n) (x n) (τ n) χ| ≤ ρ' * Real.sqrt (h1NormSq χ)

lemma sobolev_L6_le_h1NormSq (f : SchwartzMap R3 ℂ) :
    ∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6 ≤ 4096 * (4 * Real.pi ^ 2) ^ 3 * (h1NormSq f) ^ 3 := by
  have h1 := Sobolev3D.sobolev_L6_le_H1 f
  have h2 : ∑ j : Fin 3, ∫ x : R3, ‖Sobolev3D.pdc j f x‖ ^ 2 = (4 * Real.pi ^ 2) * h1NormSq f := by
    rw [← plancherel_kinetic_exact f]
    have hdj : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
      ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume).norm.integrable_sq
    rw [integral_finsetSum Finset.univ fun j _ => hdj j]
    rfl
  rw [h2, mul_pow] at h1
  linarith only [h1]

lemma energy_sub_le_64 (f g : SchwartzMap R3 ℂ) :
    NLSCritical.energy ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) ≤
      64 * (NLSCritical.energy (f : R3 → ℂ) + NLSCritical.energy (g : R3 → ℂ)) := by
  rw [energy_eq_h1_plus_L6 (f - g), energy_eq_h1_plus_L6 f, energy_eq_h1_plus_L6 g]
  have hh1 : h1NormSq (f - g) ≤ 2 * (h1NormSq f + h1NormSq g) := by
    unfold h1NormSq
    have hrhs : Integrable (fun ξ : R3 => 2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 +
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2)) volume :=
      ((freq_kin_integrable f).add (freq_kin_integrable g)).const_mul 2
    have hmono := integral_mono (freq_kin_integrable (f - g)) hrhs fun ξ => by
      rw [fourier_schwartz_sub f g ξ]
      have h1 : ‖FourierTransform.fourier (f : R3 → ℂ) ξ - FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
          2 * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (FourierTransform.fourier (f : R3 → ℂ) ξ) (FourierTransform.fourier (g : R3 → ℂ) ξ)) 2
        nlinarith [htri, sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
      linarith only [hm]
    rw [integral_const_mul, integral_add (freq_kin_integrable f) (freq_kin_integrable g)] at hmono
    exact hmono
  have hL6 : ∫ y : R3, ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤
      64 * ((∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6) + (∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6)) := by
    have hf6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume := (f.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hg6 : Integrable (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) volume := (g.memLp 6 volume).integrable_norm_pow (by norm_num)
    have hfg6 : Integrable (fun y : R3 => ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((f - g).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hrhs6 : Integrable (fun y : R3 => 64 * (‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6)) volume :=
      (hf6.add hg6).const_mul 64
    have hmono := integral_mono hfg6 hrhs6 fun y => by
      change ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ^ 6 ≤ 64 * (‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6)
      have h1 : ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ≤ 2 * max ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖ := by
        calc ‖(f : R3 → ℂ) y - (g : R3 → ℂ) y‖ ≤ ‖(f : R3 → ℂ) y‖ + ‖(g : R3 → ℂ) y‖ := norm_sub_le _ _
          _ ≤ max _ _ + max _ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max _ _ := by ring
      have hp := pow_le_pow_left₀ (norm_nonneg _) h1 6
      rw [mul_pow] at hp
      have hm6 : (max ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖) ^ 6 ≤ ‖(f : R3 → ℂ) y‖ ^ 6 + ‖(g : R3 → ℂ) y‖ ^ 6 := by
        rcases le_total ‖(f : R3 → ℂ) y‖ ‖(g : R3 → ℂ) y‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg ((f : R3 → ℂ) y)) 6]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg ((g : R3 → ℂ) y)) 6]
      linarith only [hp, hm6, show (2 : ℝ) ^ 6 = 64 by norm_num]
    rw [integral_const_mul, integral_add hf6 hg6] at hmono
    exact hmono
  have h1nn := h1NormSq_nonneg f
  have h2nn := h1NormSq_nonneg g
  have hpi : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  nlinarith only [hh1, hL6, h1nn, h2nn, hpi]

-- Embedding of Schwartz functions into L2R3 via ξ ↦ ‖ξ‖ * 𝓕 f ξ

lemma memLp_h1_fourier (f : SchwartzMap R3 ℂ) :
    MemLp (fun ξ : R3 => ((‖ξ‖ : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ) 2 volume := by
  have hF : ∀ ξ, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  rw [memLp_two_iff_integrable_sq_norm]
  · refine (freq_kin_integrable f).congr (of_forall fun ξ => ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  · simp_rw [hF]
    exact ((Complex.continuous_ofReal.comp continuous_norm).mul (FourierTransform.fourier f).continuous).aestronglyMeasurable

noncomputable def h1ToL2 (f : SchwartzMap R3 ℂ) : L2R3 :=
  (memLp_h1_fourier f).toLp (fun ξ : R3 => ((‖ξ‖ : ℝ) : ℂ) * FourierTransform.fourier (f : R3 → ℂ) ξ)

lemma h1ToL2_norm_sq (f : SchwartzMap R3 ℂ) : ‖h1ToL2 f‖ ^ 2 = h1NormSq f := by
  have h1 := Lp.norm_def (h1ToL2 f)
  have h2 : eLpNorm (h1ToL2 f : R3 → ℂ) 2 volume =
      (∫⁻ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    dsimp only [h1ToL2]
    rw [eLpNorm_congr_ae (memLp_h1_fourier f).coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1; refine lintegral_congr fun ξ => ?_
    rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  have h3 : ∫⁻ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) =
      ENNReal.ofReal (h1NormSq f) :=
    (ofReal_integral_eq_lintegral_ofReal (freq_kin_integrable f) (of_forall fun _ => by positivity)).symm
  rw [h1, h2, h3, ofReal_rpow_of_nonneg (h1NormSq_nonneg f) (by norm_num), toReal_ofReal (Real.rpow_nonneg (h1NormSq_nonneg f) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (h1NormSq_nonneg f)]
  norm_num

lemma h1ToL2_inner (f g : SchwartzMap R3 ℂ) :
    @inner ℂ L2R3 _ (h1ToL2 g) (h1ToL2 f) =
      ∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_h1_fourier g).coeFn_toLp, (memLp_h1_fourier f).coeFn_toLp] with ξ hg hf
  rw [RCLike.inner_apply]; dsimp only [h1ToL2]; rw [hg, hf]
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def, Complex.ofReal_pow]; ring

lemma h1ToL2_inner_re (f g : SchwartzMap R3 ℂ) :
    (@inner ℂ L2R3 _ (h1ToL2 g) (h1ToL2 f)).re = h1Inner f g := by
  rw [h1ToL2_inner f g]
  have hint_c : Integrable (fun ξ : R3 => ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (g : R3 → ℂ) ξ))) volume := by
    have hFf := freq_kin_integrable f
    have hFg := freq_kin_integrable g
    have h1 : ∀ ξ, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    have h2 : ∀ ξ, FourierTransform.fourier (g : R3 → ℂ) ξ = (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe g) ξ).symm
    refine ((hFf.add hFg).const_mul (1 / 2 : ℝ)).mono'
      (by simp_rw [h1, h2]; exact ((Complex.ofRealCLM.continuous.comp (continuous_norm.pow 2)).mul
        ((FourierTransform.fourier f).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier g).continuous))).aestronglyMeasurable)
      (of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star]
    have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ≤
        (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖)]
    have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
    dsimp only [Pi.add_apply]; linarith only [hmul]
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hint_c]
  unfold h1Inner
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul]

lemma h1ToL2_sub (f g : SchwartzMap R3 ℂ) : h1ToL2 (f - g) = h1ToL2 f - h1ToL2 g := by
  apply Lp.ext
  filter_upwards [(memLp_h1_fourier (f - g)).coeFn_toLp, (memLp_h1_fourier f).coeFn_toLp,
    (memLp_h1_fourier g).coeFn_toLp, Lp.coeFn_sub (h1ToL2 f) (h1ToL2 g)] with ξ hfg hf hg hsub
  change (h1ToL2 (f - g) : R3 → ℂ) ξ = _
  rw [hsub, Pi.sub_apply]; dsimp only [h1ToL2]; rw [hfg, hf, hg, fourier_schwartz_sub f g ξ]; ring

lemma h1ToL2_smul (c : ℂ) (f : SchwartzMap R3 ℂ) : h1ToL2 (c • f) = c • h1ToL2 f := by
  apply Lp.ext
  filter_upwards [(memLp_h1_fourier (c • f)).coeFn_toLp, (memLp_h1_fourier f).coeFn_toLp,
    Lp.coeFn_smul c (h1ToL2 f)] with ξ hcf hf hsm
  change (h1ToL2 (c • f) : R3 → ℂ) ξ = _
  rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [h1ToL2]; rw [hcf, hf, fourier_schwartz_smul c f ξ]; ring

-- Frame pullback of a Schwartz function in L2R3 (works for ANY τ : ℝ!)

lemma memLp_frame_pullback (f : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    MemLp (fun η : R3 => ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
      (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η)))) 2 volume := by
  have hF : ∀ ξ, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
    fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  rw [memLp_two_iff_integrable_sq_norm]
  · have hpt : (fun η : R3 => ‖((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η)))‖ ^ 2) =
        fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) (lam • η)‖ ^ 2) := by
      ext η
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (by positivity), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
        norm_mul, norm_schrodMult, one_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_pos.mpr hlam).le,
        norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      field_simp [hlam.ne']
    rw [hpt]
    exact ((freq_kin_integrable f).comp_smul hlam.ne').const_mul _
  · have hcont : Continuous (fun η : R3 => ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * (schrodMult τ (lam • η) * (FourierTransform.fourier f : SchwartzMap R3 ℂ) (lam • η)))) := by
      have hfc : Continuous (fun η : R3 => (Real.fourierChar (inner ℝ x (lam • η)) : ℂ)) := by
        have h : (fun η : R3 => (Real.fourierChar (inner ℝ x (lam • η)) : ℂ)) =
            fun η => Complex.exp (((2 * Real.pi * inner ℝ x (lam • η) : ℝ) : ℂ) * Complex.I) := by
          ext η; rw [Real.fourierChar_apply]
        rw [h]
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((innerSL ℝ x).continuous.comp (continuous_const_smul lam)))).mul continuous_const)
      exact ((Complex.continuous_ofReal.comp continuous_norm).mul continuous_const).mul
        (hfc.mul (((continuous_schrodMult τ).comp (continuous_const_smul lam)).mul ((FourierTransform.fourier f).continuous.comp (continuous_const_smul lam))))
    have heq : (fun η : R3 => ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η)))) =
        fun η => ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
          ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * (schrodMult τ (lam • η) * (FourierTransform.fourier f : SchwartzMap R3 ℂ) (lam • η))) := by
      ext η; simp only [Circle.smul_def, smul_eq_mul, hF]
    rw [heq]; exact hcont.aestronglyMeasurable

noncomputable def framePullL2 (f : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) : L2R3 :=
  (memLp_frame_pullback f hlam x τ).toLp (fun η : R3 => ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
    (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η))))

lemma framePullL2_norm_sq (f : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    ‖framePullL2 f hlam x τ‖ ^ 2 = h1NormSq f := by
  have h1 := Lp.norm_def (framePullL2 f hlam x τ)
  have hpt : (fun η : R3 => ‖((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
      (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η)))‖ ^ 2) =
      fun η => lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) (lam • η)‖ ^ 2) := by
    ext η
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (by positivity), Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul,
      norm_mul, norm_schrodMult, one_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_pos.mpr hlam).le,
      norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    field_simp [hlam.ne']
  have hint : Integrable (fun η : R3 => lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) (lam • η)‖ ^ 2)) volume :=
    ((freq_kin_integrable f).comp_smul hlam.ne').const_mul _
  have hval : ∫ η : R3, lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) (lam • η)‖ ^ 2) = h1NormSq f := by
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2) lam (hR := hlam.le),
      finrank_R3_lp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam.ne'), one_mul]
    rfl
  have h2 : eLpNorm (framePullL2 f hlam x τ : R3 → ℂ) 2 volume = ENNReal.ofReal (h1NormSq f) ^ (1 / 2 : ℝ) := by
    dsimp only [framePullL2]
    rw [eLpNorm_congr_ae (memLp_frame_pullback f hlam x τ).coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    calc ∫⁻ η : R3, ‖((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ x (lam • η)) • (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η)))‖ₑ ^ (2 : ℝ)
        = ∫⁻ η : R3, ENNReal.ofReal (lam ^ 3 * (‖lam • η‖ ^ 2 * ‖FourierTransform.fourier (f : R3 → ℂ) (lam • η)‖ ^ 2)) := by
          refine lintegral_congr fun η => ?_
          rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, congrFun hpt η]
      _ = ENNReal.ofReal (h1NormSq f) := by
          rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (of_forall fun _ => by positivity)]
  rw [h1, h2, ofReal_rpow_of_nonneg (h1NormSq_nonneg f) (by norm_num), toReal_ofReal (Real.rpow_nonneg (h1NormSq_nonneg f) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (h1NormSq_nonneg f)]
  norm_num

lemma framePullL2_inner_h1ToL2 (f χ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    @inner ℂ L2R3 _ (h1ToL2 χ) (framePullL2 f hlam x τ) =
      ∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (schrodMult τ ξ * FourierTransform.fourier (f : R3 → ℂ) ξ *
        star (FourierTransform.fourier (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) ξ)) := by
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
  have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  rw [L2.inner_def, hχ_eq]
  have h1 : ∫ η : R3, @inner ℂ ℂ _ ((h1ToL2 χ : R3 → ℂ) η) ((framePullL2 f hlam x τ : R3 → ℂ) η) =
      ∫ η : R3, ((lam ^ 3 : ℝ) : ℂ) * (((‖lam • η‖ ^ 2 : ℝ) : ℂ) *
        (schrodMult τ (lam • η) * FourierTransform.fourier (f : R3 → ℂ) (lam • η) *
          star (FourierTransform.fourier (χ_sc : R3 → ℂ) (lam • η)))) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_h1_fourier χ).coeFn_toLp, (memLp_frame_pullback f hlam x τ).coeFn_toLp] with η hχ_ae hf_ae
    rw [RCLike.inner_apply]; dsimp only [h1ToL2, framePullL2]; rw [hχ_ae, hf_ae]
    rw [fourier_rescale_translate χ χ_sc hlam x hχ_sc (lam • η)]
    have hinv_sm : lam⁻¹ • (lam • η) = η := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    rw [hinv_sm]
    have hfc_star : star (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    have hnorm : ‖lam • η‖ ^ 2 = lam ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    rw [hnorm]
    simp only [Circle.smul_def, smul_eq_mul, star_mul, map_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hfc' : (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) := hfc_star
    rw [hfc', Real.sqrt_inv, Complex.ofReal_inv]
    have hsr_ne : ((Real.sqrt lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam).ne'
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hsr_sq : ((Real.sqrt lam : ℝ) : ℂ) ^ 2 = (lam : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hlam.le]
    simp only [map_one, map_pow, map_inv₀, Complex.conj_ofReal]
    field_simp [hsr_ne, hlam_ne]
    rw [hsr_sq]
  rw [h1, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun ξ : R3 => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (schrodMult τ ξ * FourierTransform.fourier (f : R3 → ℂ) ξ *
        star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ)))
      lam (hR := hlam.le),
    finrank_R3_lp, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  have hlc : ((lam : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hlam.ne')
  rw [← mul_assoc, mul_inv_cancel₀ hlc, one_mul]

lemma framePullL2_inner_re (f χ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    (@inner ℂ L2R3 _ (h1ToL2 χ) (framePullL2 f hlam x τ)).re = W0Int f lam x τ χ := by
  rw [framePullL2_inner_h1ToL2 f χ hlam x τ]
  obtain ⟨χ_sc, hχ_sc⟩ := schwartz_rescale_translate χ hlam x
  have hχ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ (lam • (z - x))) = (χ_sc : R3 → ℂ) :=
    funext fun z => (hχ_sc z).symm
  unfold W0Int; rw [hχ_eq]
  have hint_c : Integrable (fun ξ : R3 => ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (schrodMult τ ξ * FourierTransform.fourier (f : R3 → ℂ) ξ * star (FourierTransform.fourier (χ_sc : R3 → ℂ) ξ))) volume := by
    have hFf := freq_kin_integrable f
    have hFχ := freq_kin_integrable χ_sc
    have h1 : ∀ ξ, FourierTransform.fourier (f : R3 → ℂ) ξ = (FourierTransform.fourier f : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    have h2 : ∀ ξ, FourierTransform.fourier (χ_sc : R3 → ℂ) ξ = (FourierTransform.fourier χ_sc : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe χ_sc) ξ).symm
    refine ((hFf.add hFχ).const_mul (1 / 2 : ℝ)).mono'
      (by simp_rw [h1, h2]; exact ((Complex.ofRealCLM.continuous.comp (continuous_norm.pow 2)).mul
        (((continuous_schrodMult τ).mul (FourierTransform.fourier f).continuous).mul
          (Complex.continuous_conj.comp (FourierTransform.fourier χ_sc).continuous))).aestronglyMeasurable)
      (of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, norm_schrodMult, one_mul, norm_star]
    have hab : ‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ * ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ≤
        (1 / 2 : ℝ) * (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ ^ 2 + ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖FourierTransform.fourier (f : R3 → ℂ) ξ‖ - ‖FourierTransform.fourier (χ_sc : R3 → ℂ) ξ‖)]
    have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖ξ‖)
    dsimp only [Pi.add_apply]; linarith only [hmul]
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hint_c]
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul]; rfl

lemma framePullL2_profile_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) :
    framePullL2 ψ hlam x τ = h1ToL2 φ := by
  apply Lp.ext
  filter_upwards [(memLp_frame_pullback ψ hlam x τ).coeFn_toLp, (memLp_h1_fourier φ).coeFn_toLp] with η h1 h2
  change (framePullL2 ψ hlam x τ : R3 → ℂ) η = (h1ToL2 φ : R3 → ℂ) η
  dsimp only [framePullL2, h1ToL2]
  rw [h1, h2, fourier_profile_eq φ ψ hlam x τ hψ (lam • η)]
  have hinv_sm : lam⁻¹ • (lam • η) = η := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  rw [hinv_sm]
  have hsm : schrodMult τ (lam • η) * schrodMult (-τ) (lam • η) = 1 := by
    rw [← schrodMult_add, add_neg_cancel, schrodMult_zero]
  have hfc : (Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one]
  have hcoef : (Real.sqrt lam⁻¹ * lam ^ 3) * (Real.sqrt lam * lam⁻¹ ^ 3) = 1 := by
    rw [Real.sqrt_inv]
    have hsr : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hlam.ne', hsr]
  simp only [Circle.smul_def, smul_eq_mul]
  calc ((‖η‖ : ℝ) : ℂ) * ((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) *
        ((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) *
          (schrodMult τ (lam • η) * (schrodMult (-τ) (lam • η) * ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
            ((Real.fourierChar (-inner ℝ x (lam • η)) : ℂ) * FourierTransform.fourier (φ : R3 → ℂ) η))))
      = ((‖η‖ : ℝ) : ℂ) * (((Real.sqrt lam⁻¹ * lam ^ 3 : ℝ) : ℂ) * ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ)) *
        (((Real.fourierChar (inner ℝ x (lam • η)) : ℂ) * (Real.fourierChar (-inner ℝ x (lam • η)) : ℂ)) *
          ((schrodMult τ (lam • η) * schrodMult (-τ) (lam • η)) * FourierTransform.fourier (φ : R3 → ℂ) η)) := by ring
    _ = ((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (φ : R3 → ℂ) η := by
        rw [← Complex.ofReal_mul, hcoef, Complex.ofReal_one, mul_one, hfc, one_mul, hsm, one_mul]

lemma framePullL2_sub (f g : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    framePullL2 (f - g) hlam x τ = framePullL2 f hlam x τ - framePullL2 g hlam x τ := by
  apply Lp.ext
  filter_upwards [(memLp_frame_pullback (f - g) hlam x τ).coeFn_toLp,
    (memLp_frame_pullback f hlam x τ).coeFn_toLp, (memLp_frame_pullback g hlam x τ).coeFn_toLp,
    Lp.coeFn_sub (framePullL2 f hlam x τ) (framePullL2 g hlam x τ)] with η hfg hf hg hsub
  change (framePullL2 (f - g) hlam x τ : R3 → ℂ) η = _
  rw [hsub, Pi.sub_apply]; dsimp only [framePullL2]; rw [hfg, hf, hg, fourier_schwartz_sub f g (lam • η)]
  simp only [Circle.smul_def, smul_eq_mul]; ring

-- Construct Schwartz profile ψ = U(-τ) (S_{lam, x} φ) when 𝓕 φ has compact support!

lemma construct_profile_schwartz (φ : SchwartzMap R3 ℂ)
    (hsupp : HasCompactSupport (FourierTransform.fourier (φ : R3 → ℂ)))
    {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ : ℝ) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y =
      Ufree (-τ) (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_eq : (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) :=
    funext fun z => (hφ_sc z).symm
  let Fψ_fun : R3 → ℂ := fun ξ => schrodMult (-τ) ξ * FourierTransform.fourier (φ_sc : R3 → ℂ) ξ
  have hFψ_cd : ContDiff ℝ (⊤ : ℕ∞) Fψ_fun := by
    have hF : ∀ ξ, FourierTransform.fourier (φ_sc : R3 → ℂ) ξ = (FourierTransform.fourier φ_sc : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
    dsimp only [Fψ_fun]; simp_rw [hF]
    exact (contDiff_schrodMult_inf (-τ)).mul (FourierTransform.fourier φ_sc).smooth'
  have hFψ_supp : HasCompactSupport Fψ_fun := by
    have hcomp : IsCompact (tsupport (FourierTransform.fourier (φ : R3 → ℂ))) := hsupp
    have hsc_supp : HasCompactSupport (fun ξ : R3 => FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
      have himg : IsCompact ((fun ζ : R3 => lam • ζ) '' tsupport (FourierTransform.fourier (φ : R3 → ℂ))) :=
        hcomp.image (continuous_const_smul lam)
      refine HasCompactSupport.of_support_subset_isCompact himg fun ξ hξ => ?_
      refine ⟨lam⁻¹ • ξ, subset_tsupport _ hξ, ?_⟩
      dsimp only; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    have hsc_eq : FourierTransform.fourier (φ_sc : R3 → ℂ) =
        fun ξ => ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) •
          FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
      ext ξ; exact fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ
    have hφsc_supp : HasCompactSupport (FourierTransform.fourier (φ_sc : R3 → ℂ)) := by
      rw [hsc_eq]
      exact (hsc_supp.smul_left).mul_left
    exact hφsc_supp.mul_left
  let Fψ : SchwartzMap R3 ℂ := hFψ_supp.toSchwartzMap hFψ_cd
  let ψ : SchwartzMap R3 ℂ := FourierTransform.fourierInv Fψ
  refine ⟨ψ, fun y => ?_⟩
  rw [hφ_eq]; unfold Ufree
  have h1 := congrFun (SchwartzMap.fourierInv_coe Fψ) y
  exact h1

-- =========================================================================
-- Lemma 1: Hilbert-space Weak Sequential Compactness (No Separability Needed!)
-- =========================================================================

set_option maxHeartbeats 800000 in
lemma hilbert_weak_subseq (v : ℕ → L2R3) {M : ℝ} (hM : 0 < M) (hv : ∀ n, ‖v n‖ ≤ M) (w₀ : L2R3) :
    ∃ (sub : ℕ → ℕ) (vstar : L2R3), StrictMono sub ∧
      ‖vstar‖ ≤ M ∧
      ∀ y : L2R3, Tendsto (fun n => @inner ℂ L2R3 _ y (v (sub n))) atTop (𝓝 (@inner ℂ L2R3 _ y vstar)) := by
  let d : ℕ → L2R3 := fun m => match m with | 0 => w₀ | n + 1 => v n
  -- Build nested subsequences by recursion so seq (m+1) makes ⟪d m, v (seq (m+1) j)⟫ converge
  have hstep : ∀ (m : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, j + 1 ≤ k j) ∧
        ∃ L : ℂ, Tendsto (fun j => @inner ℂ L2R3 _ (d m) (v (s (k j)))) atTop (𝓝 L) := fun m s _hs => by
    have hmem : ∀ j : ℕ, @inner ℂ L2R3 _ (d m) (v (s j)) ∈ Metric.closedBall (0 : ℂ) (‖d m‖ * M) := fun j => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm (d m) (v (s j))).trans (mul_le_mul_of_nonneg_left (hv (s j)) (norm_nonneg _))
    obtain ⟨L, _, k₀, hk₀_mono, hk₀_lim⟩ := (isCompact_closedBall (0 : ℂ) (‖d m‖ * M)).tendsto_subseq hmem
    refine ⟨fun j => k₀ (j + 1), fun a b hab => hk₀_mono (Nat.add_lt_add_right hab 1),
      fun j => hk₀_mono.id_le (j + 1), L, hk₀_lim.comp (tendsto_add_atTop_nat 1)⟩
  -- Recursive construction of sequence of strictly monotone maps
  let build : ℕ → { s : ℕ → ℕ // StrictMono s } := fun m =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun k prev => ⟨prev.1 ∘ Classical.choose (hstep k prev.1 prev.2),
        prev.2.comp (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩) m
  have hbuild_step : ∀ m j, (build (m + 1)).1 j = (build m).1 (Classical.choose (hstep m (build m).1 (build m).2) j) :=
    fun _ _ => rfl
  have hbuild_conv : ∀ m, ∃ L : ℂ, Tendsto (fun j => @inner ℂ L2R3 _ (d m) (v ((build (m + 1)).1 j))) atTop (𝓝 L) :=
    fun m => (Classical.choose_spec (hstep m (build m).1 (build m).2)).2.2
  have hbuild_ge : ∀ m j, (build m).1 (j + 1) ≤ (build (m + 1)).1 j := fun m j => by
    rw [hbuild_step m j]
    exact (build m).2.monotone ((Classical.choose_spec (hstep m (build m).1 (build m).2)).2.1 j)
  have hbuild_comp : ∀ m r, ∃ t : ℕ → ℕ, StrictMono t ∧ (build (m + r)).1 = (build m).1 ∘ t := by
    intro m r
    induction r with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ r ih =>
      obtain ⟨t, ht_mono, ht_eq⟩ := ih
      let k := Classical.choose (hstep (m + r) (build (m + r)).1 (build (m + r)).2)
      have hk_mono : StrictMono k := (Classical.choose_spec (hstep (m + r) (build (m + r)).1 (build (m + r)).2)).1
      refine ⟨t ∘ k, ht_mono.comp hk_mono, ?_⟩
      ext j; change (build (m + r)).1 (k j) = _; rw [ht_eq]; rfl
  let sub : ℕ → ℕ := fun n => (build n).1 n
  have hsub_mono : StrictMono sub := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp only [sub]
    have h1 : (build n).1 n < (build n).1 (n + 1) := (build n).2 (Nat.lt_succ_self n)
    have h2 : (build n).1 (n + 1) ≤ (build (n + 1)).1 n := hbuild_ge n n
    have h3 : (build (n + 1)).1 n < (build (n + 1)).1 (n + 1) := (build (n + 1)).2 (Nat.lt_succ_self n)
    omega
  -- For every m, ⟪d m, v (sub n)⟫ converges!
  have hd_conv : ∀ m : ℕ, ∃ L : ℂ, Tendsto (fun n => @inner ℂ L2R3 _ (d m) (v (sub n))) atTop (𝓝 L) := fun m => by
    obtain ⟨L, hL⟩ := hbuild_conv m
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hL ε hε
    refine ⟨max (m + 1) J, fun n hn => ?_⟩
    have hm1 : m + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hJn : J ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨t, ht_mono, ht_eq⟩ := hbuild_comp (m + 1) (n - (m + 1))
    have hsub_eq : sub n = (build (m + 1)).1 (t n) := by
      dsimp only [sub]
      have hadd : m + 1 + (n - (m + 1)) = n := Nat.add_sub_of_le hm1
      have h1 := congrFun ht_eq n
      rw [hadd] at h1; exact h1
    rw [hsub_eq]
    exact hJ (t n) (le_trans hJn (ht_mono.id_le n))
  -- Extend convergence to span ℂ (range d)
  let S₀ : Submodule ℂ L2R3 := Submodule.span ℂ (Set.range d)
  have hspan_conv : ∀ y ∈ S₀, ∃ L : ℂ, Tendsto (fun n => @inner ℂ L2R3 _ y (v (sub n))) atTop (𝓝 L) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz; obtain ⟨m, rfl⟩ := hz; exact hd_conv m
    · exact ⟨0, by simp only [inner_zero_left]; exact tendsto_const_nhds⟩
    · intro x y _ _ ⟨Lx, hLx⟩ ⟨Ly, hLy⟩
      refine ⟨Lx + Ly, ?_⟩
      simp_rw [inner_add_left]; exact hLx.add hLy
    · intro a x _ ⟨Lx, hLx⟩
      refine ⟨starRingEnd ℂ a * Lx, ?_⟩
      simp_rw [inner_smul_left]; exact tendsto_const_nhds.mul hLx
  -- Extend convergence to V = S₀.topologicalClosure via CauchySeq + equicontinuity
  let V : Submodule ℂ L2R3 := S₀.topologicalClosure
  have hV_conv : ∀ y ∈ V, ∃ L : ℂ, Tendsto (fun n => @inner ℂ L2R3 _ y (v (sub n))) atTop (𝓝 L) := fun y hy => by
    have hcauchy : CauchySeq (fun n => @inner ℂ L2R3 _ y (v (sub n))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcl : y ∈ closure (S₀ : Set L2R3) := hy
      obtain ⟨z, hzS, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / (3 * M)) (by positivity)
      obtain ⟨Lz, hLz⟩ := hspan_conv z hzS
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hLz.cauchySeq (ε / 3) (by positivity)
      refine ⟨N₀, fun a ha b hb => ?_⟩
      have h1 : dist (@inner ℂ L2R3 _ y (v (sub a))) (@inner ℂ L2R3 _ z (v (sub a))) ≤ ε / 3 := by
        rw [dist_eq_norm, ← inner_sub_left]
        refine (norm_inner_le_norm (y - z) (v (sub a))).trans ?_
        have hle := mul_le_mul hdist.le (hv (sub a)) (norm_nonneg _) (by positivity)
        have heq : ε / (3 * M) * M = ε / 3 := by field_simp [hM.ne']
        rwa [dist_eq_norm, heq] at hle
      have h2 : dist (@inner ℂ L2R3 _ z (v (sub a))) (@inner ℂ L2R3 _ z (v (sub b))) < ε / 3 := hN₀ a ha b hb
      have h3 : dist (@inner ℂ L2R3 _ z (v (sub b))) (@inner ℂ L2R3 _ y (v (sub b))) ≤ ε / 3 := by
        rw [dist_comm, dist_eq_norm, ← inner_sub_left]
        refine (norm_inner_le_norm (y - z) (v (sub b))).trans ?_
        have hle := mul_le_mul hdist.le (hv (sub b)) (norm_nonneg _) (by positivity)
        have heq : ε / (3 * M) * M = ε / 3 := by field_simp [hM.ne']
        rwa [dist_eq_norm, heq] at hle
      have ht1 := dist_triangle (@inner ℂ L2R3 _ y (v (sub a))) (@inner ℂ L2R3 _ z (v (sub a))) (@inner ℂ L2R3 _ y (v (sub b)))
      have ht2 := dist_triangle (@inner ℂ L2R3 _ z (v (sub a))) (@inner ℂ L2R3 _ z (v (sub b))) (@inner ℂ L2R3 _ y (v (sub b)))
      linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  -- Extend convergence to ALL y : L2R3 via orthogonal projection onto V!
  haveI : CompleteSpace V := S₀.isClosed_topologicalClosure.completeSpace_coe
  have hall_conv : ∀ y : L2R3, ∃ L : ℂ, Tendsto (fun n => @inner ℂ L2R3 _ y (v (sub n))) atTop (𝓝 L) := fun y => by
    obtain ⟨L, hL⟩ := hV_conv (V.starProjection y) (Submodule.starProjection_apply_mem V y)
    refine ⟨L, hL.congr fun n => ?_⟩
    have hv_mem : v (sub n) ∈ V :=
      Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨sub n + 1, rfl⟩)
    have horth : y - V.starProjection y ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hzero : @inner ℂ L2R3 _ (y - V.starProjection y) (v (sub n)) = 0 := by
      have h := horth (v (sub n)) hv_mem
      rw [← inner_conj_symm, h, map_zero]
    rw [inner_sub_left, sub_eq_zero] at hzero
    exact hzero.symm
  -- Build bounded ℂ-linear functional Λ(y) = conj(lim ⟪y, v(sub n)⟫) = lim ⟪v(sub n), y⟫
  let Λfun : L2R3 → ℂ := fun y => starRingEnd ℂ (Classical.choose (hall_conv y))
  have hΛ_lim : ∀ y : L2R3, Tendsto (fun n => @inner ℂ L2R3 _ (v (sub n)) y) atTop (𝓝 (Λfun y)) := fun y => by
    have h1 := Classical.choose_spec (hall_conv y)
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]; exact inner_conj_symm _ _
  let Λlin : L2R3 →ₗ[ℂ] ℂ :=
    { toFun := Λfun
      map_add' := fun x y => by
        have h1 := hΛ_lim (x + y)
        have h2 := (hΛ_lim x).add (hΛ_lim y)
        exact tendsto_nhds_unique h1 (h2.congr fun n => (inner_add_right _ _ _).symm)
      map_smul' := fun c x => by
        have h1 := hΛ_lim (c • x)
        have h2 := tendsto_const_nhds (x := c) |>.mul (hΛ_lim x)
        exact tendsto_nhds_unique h1 (h2.congr fun n => (inner_smul_right _ _ _).symm) }
  have hΛ_bd : ∀ y : L2R3, ‖Λlin y‖ ≤ M * ‖y‖ := fun y => by
    have h1 := (hΛ_lim y).norm
    refine le_of_tendsto h1 (of_forall fun n => ?_)
    exact (norm_inner_le_norm (v (sub n)) y).trans (mul_le_mul_of_nonneg_right (hv (sub n)) (norm_nonneg _))
  let Λ : StrongDual ℂ L2R3 := Λlin.mkContinuous M hΛ_bd
  let vstar : L2R3 := (InnerProductSpace.toDual ℂ L2R3).symm Λ
  have hvstar_norm : ‖vstar‖ ≤ M := by
    have h1 : ‖vstar‖ = ‖Λ‖ := (InnerProductSpace.toDual ℂ L2R3).symm.norm_map Λ
    rw [h1]
    exact LinearMap.mkContinuous_norm_le Λlin hM.le hΛ_bd
  refine ⟨sub, vstar, hsub_mono, hvstar_norm, fun y => ?_⟩
  have h1 := (Complex.continuous_conj.tendsto _).comp (hΛ_lim y)
  have h2 : (starRingEnd ℂ) (Λfun y) = @inner ℂ L2R3 _ y vstar := by
    have hto : @inner ℂ L2R3 _ vstar y = Λfun y := by
      have := (InnerProductSpace.toDual ℂ L2R3).apply_symm_apply Λ
      exact congrArg (fun f : StrongDual ℂ L2R3 => f y) this
    rw [← hto, inner_conj_symm]
  rw [h2] at h1
  exact h1.congr fun n => inner_conj_symm _ _

-- =========================================================================
-- Lemma 2: Density of Compactly-Supported-Fourier Schwartz Functions in L2R3
-- =========================================================================

set_option maxHeartbeats 800000 in
lemma density_compact_fourier_in_L2 (vstar : L2R3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : SchwartzMap R3 ℂ,
      HasCompactSupport (FourierTransform.fourier (φ : R3 → ℂ)) ∧
      ‖h1ToL2 φ - vstar‖ < δ := by
  -- Step 1: Cut out a small ball around 0 so vstar on ball 0 ε has L2 norm < δ / 4
  have hv_sq : Integrable (fun η : R3 => ‖(vstar : R3 → ℂ) η‖ ^ 2) volume :=
    (Lp.memLp vstar).norm.integrable_sq
  have hsmall_ball : Tendsto (fun r : ℝ => ∫ η : R3, Set.indicator (Metric.closedBall (0 : R3) r) (fun η => ‖(vstar : R3 → ℂ) η‖ ^ 2) η) (𝓝[>] 0) (𝓝 0) := by
    have h0_int : (∫ _η : R3, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← h0_int]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun η => ‖(vstar : R3 → ℂ) η‖ ^ 2) ?_ ?_ hv_sq ?_
    · exact Eventually.of_forall fun r => hv_sq.aestronglyMeasurable.indicator measurableSet_closedBall
    · exact Eventually.of_forall fun r => of_forall fun η => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
        by_cases h : η ∈ Metric.closedBall (0 : R3) r <;> simp [h]
    · have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.mpr hzero] with η hη
      have hpos : 0 < ‖η‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hη)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)] with r hr
      rw [Set.indicator_of_notMem]; simp only [Metric.mem_closedBall, dist_zero_right, not_le]; exact hr
  rw [Metric.tendsto_nhdsWithin_nhds] at hsmall_ball
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := hsmall_ball ((δ / 4) ^ 2) (by positivity)
  set ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_int : ∫ η : R3, Set.indicator (Metric.closedBall (0 : R3) ε) (fun η => ‖(vstar : R3 → ℂ) η‖ ^ 2) η < (δ / 4) ^ 2 := by
    have h1 := hr₀_bd (Set.mem_Ioi.mpr hε_pos) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)] at h1
  -- Step 2: Approximate v_cut = indicator (closedBall 0 ε)ᶜ vstar by compactly supported continuous g
  let v_cut : R3 → ℂ := (Metric.closedBall (0 : R3) ε)ᶜ.indicator (vstar : R3 → ℂ)
  have hv_cut_mem : MemLp v_cut 2 volume := (Lp.memLp vstar).indicator measurableSet_closedBall.compl
  have he_vcut : eLpNorm ((vstar : R3 → ℂ) - v_cut) 2 volume ≤ ENNReal.ofReal (δ / 4) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hpt : (fun η : R3 => ‖((vstar : R3 → ℂ) - v_cut) η‖ₑ ^ (2 : ℝ)) =
        fun η => ENNReal.ofReal (Set.indicator (Metric.closedBall (0 : R3) ε) (fun η => ‖(vstar : R3 → ℂ) η‖ ^ 2) η) := by
      ext η; dsimp only [Pi.sub_apply, v_cut]
      by_cases h : η ∈ Metric.closedBall (0 : R3) ε
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), sub_zero, Set.indicator_of_mem h,
          ← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      · rw [Set.indicator_of_mem (Set.mem_compl h), sub_self, Set.indicator_of_notMem h]; simp
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (hv_sq.indicator measurableSet_closedBall)
      (of_forall fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
    refine (ENNReal.rpow_le_rpow (ofReal_le_ofReal hε_int.le) (by norm_num)).trans (le_of_eq ?_)
    rw [ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast (δ / 4) 2,
      ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨g, hg_supp, hg_elp, hg_cont, _hg_mem⟩ :=
    hv_cut_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ofReal_pos.mpr (by positivity : 0 < δ / 4)).ne'
  -- Step 3: Smoothly approximate g uniformly on R3, then cut off with b_out * (1 - b_in)
  obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : R3)
  set R : ℝ := max (max R₀ 1) (2 * ε)
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right R₀ 1)) (le_max_left _ _)
  have hsupp_R : tsupport g ⊆ Metric.closedBall (0 : R3) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_trans (le_max_left R₀ 1) (le_max_left _ _)))
  set V2R : ℝ := (volume (Metric.closedBall (0 : R3) (2 * R))).toReal
  have hV2R_lt : volume (Metric.closedBall (0 : R3) (2 * R)) < ⊤ := measure_closedBall_lt_top
  set η_u : ℝ := (δ / 4) / (Real.sqrt V2R + 1)
  have hηu_pos : 0 < η_u := by positivity
  obtain ⟨h, hh_cd, hh_dist⟩ := (hg_supp.uniformContinuous_of_continuous hg_cont).exists_contDiff_dist_le hηu_pos
  let b_out : ContDiffBump (0 : R3) := ⟨R, 2 * R, hR_pos, by linarith⟩
  let b_in : ContDiffBump (0 : R3) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let G : R3 → ℂ := fun η => ((b_out η * (1 - b_in η) : ℝ) : ℂ) * h η
  have hG_mem : MemLp G 2 volume := by
    have hG_supp : HasCompactSupport G := ((b_out.hasCompactSupport.mul_right).comp_left Complex.ofReal_zero).mul_right
    have hG_cont : Continuous G :=
      (Complex.continuous_ofReal.comp (b_out.continuous.mul (continuous_const.sub b_in.continuous))).mul hh_cd.continuous
    exact hG_cont.memLp_of_hasCompactSupport hG_supp
  -- Bound eLpNorm (G - v_cut) 2 ≤ δ / 2 via triangle on (1 - b_in) * (b_out * h - g) + (1 - b_in) * (g - v_cut)
  have hG_sub_vcut : ∀ η : R3, ‖G η - v_cut η‖ ≤ ‖(b_out η : ℂ) * h η - g η‖ + ‖g η - v_cut η‖ := fun η => by
    have h1 : (1 - b_in η) * 1 = 1 - b_in η := mul_one _
    by_cases hη : ‖η‖ ≤ ε
    · have hv0 : v_cut η = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simpa [Metric.mem_closedBall, dist_zero_right] using hη)) _
      rw [hv0, sub_zero, sub_zero]
      dsimp only [G]
      rw [Complex.ofReal_mul, mul_comm ((b_out η : ℝ) : ℂ), mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr b_in.le_one)]
      have hle1 : (1 - b_in η) * ‖((b_out η : ℝ) : ℂ) * h η‖ ≤ ‖((b_out η : ℝ) : ℂ) * h η‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [b_in.nonneg' η])
      have htri : ‖((b_out η : ℝ) : ℂ) * h η‖ ≤ ‖((b_out η : ℝ) : ℂ) * h η - g η‖ + ‖g η‖ := by
        simpa [sub_add_cancel] using norm_add_le (((b_out η : ℝ) : ℂ) * h η - g η) (g η)
      linarith
    · push Not at hη
      have hbin0 : b_in η = 0 := b_in.zero_of_le_dist (by simp only [b_in, dist_zero_right]; linarith)
      dsimp only [G]; rw [hbin0, sub_zero, mul_one]
      have : ((b_out η : ℝ) : ℂ) * h η - v_cut η = (((b_out η : ℝ) : ℂ) * h η - g η) + (g η - v_cut η) := by ring
      rw [this]; exact norm_add_le _ _
  have hbh_sub_g : eLpNorm (fun η : R3 => ((b_out η : ℝ) : ℂ) * h η - g η) 2 volume ≤ ENNReal.ofReal (δ / 4) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hpt : ∀ η : R3, ‖((b_out η : ℝ) : ℂ) * h η - g η‖ₑ ^ (2 : ℝ) ≤
        Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun _ => ENNReal.ofReal (η_u ^ 2)) η := fun η => by
      by_cases hmem : η ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hmem, ← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        refine ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        by_cases hg0 : g η = 0
        · rw [hg0, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (b_out.nonneg' η)]
          have hh0 : ‖h η‖ < η_u := by simpa [hg0, dist_zero_right] using hh_dist η
          calc b_out η * ‖h η‖ ≤ 1 * ‖h η‖ := mul_le_mul_of_nonneg_right b_out.le_one (norm_nonneg _)
            _ = ‖h η‖ := one_mul _
            _ ≤ η_u := hh0.le
        · have hts : η ∈ tsupport g := subset_tsupport g hg0
          have hb1 : b_out η = 1 := b_out.one_of_mem_closedBall (hsupp_R hts)
          rw [hb1, Complex.ofReal_one, one_mul]
          exact (dist_eq_norm (h η) (g η) ▸ hh_dist η).le
      · rw [Set.indicator_of_notMem hmem]
        have hgt : 2 * R < dist η 0 := by simpa [Metric.mem_closedBall, not_le] using hmem
        have hb0 : b_out η = 0 := b_out.zero_of_le_dist hgt.le
        have hg0 : g η = 0 := by
          by_contra hne
          have h1 : dist η 0 ≤ R := by simpa [Metric.mem_closedBall] using hsupp_R (subset_tsupport g hne)
          linarith
        rw [hb0, hg0]; simp
    have h1 := (lintegral_mono hpt).trans (by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const (μ := volume)])
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_natCast η_u 2, ← Real.rpow_mul hηu_pos.le, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      ← ofReal_toReal hV2R_lt.ne, ofReal_rpow_of_nonneg toReal_nonneg (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul hηu_pos.le] at h2
    refine h2.trans (ofReal_le_ofReal ?_)
    have hle : Real.sqrt V2R ≤ Real.sqrt V2R + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hle hηu_pos.le
    dsimp only [η_u] at hm ⊢
    rw [div_mul_cancel₀ _ (by positivity : Real.sqrt V2R + 1 ≠ 0)] at hm
    exact hm
  have he_G_vstar : eLpNorm (G - (vstar : R3 → ℂ)) 2 volume ≤ ENNReal.ofReal (3 * δ / 4) := by
    have htri1 : eLpNorm (G - v_cut) 2 volume ≤
        eLpNorm (fun η : R3 => ((b_out η : ℝ) : ℂ) * h η - g η) 2 volume + eLpNorm (g - v_cut) 2 volume := by
      have hm1 : AEStronglyMeasurable (fun η : R3 => ((b_out η : ℝ) : ℂ) * h η - g η) volume :=
        ((Complex.continuous_ofReal.comp b_out.continuous).mul hh_cd.continuous |>.sub hg_cont).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (g - v_cut) volume := hg_cont.aestronglyMeasurable.sub hv_cut_mem.aestronglyMeasurable
      have hmono : eLpNorm (G - v_cut) 2 volume ≤
          eLpNorm (fun η => ‖((b_out η : ℝ) : ℂ) * h η - g η‖ + ‖(g - v_cut) η‖) 2 volume := by
        refine eLpNorm_mono_real fun η => hG_sub_vcut η
      have hadd := eLpNorm_add_le hm1.norm hm2.norm one_le_two
      rw [eLpNorm_norm, eLpNorm_norm] at hadd
      exact hmono.trans hadd
    have hg_sym : eLpNorm (g - v_cut) 2 volume = eLpNorm (v_cut - g) 2 volume := by
      rw [← eLpNorm_neg, neg_sub]
    have hsub_eq : G - (vstar : R3 → ℂ) = (G - v_cut) - ((vstar : R3 → ℂ) - v_cut) := by ext η; simp
    rw [hsub_eq]
    have htri2 := eLpNorm_sub_le (hG_mem.aestronglyMeasurable.sub hv_cut_mem.aestronglyMeasurable)
      ((Lp.aestronglyMeasurable vstar).sub hv_cut_mem.aestronglyMeasurable) one_le_two
    calc eLpNorm ((G - v_cut) - ((vstar : R3 → ℂ) - v_cut)) 2 volume
        ≤ eLpNorm (G - v_cut) 2 volume + eLpNorm ((vstar : R3 → ℂ) - v_cut) 2 volume := htri2
      _ ≤ (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 4) := by
          rw [hg_sym] at htri1
          exact add_le_add (htri1.trans (add_le_add hbh_sub_g hg_elp)) he_vcut
      _ = ENNReal.ofReal (3 * δ / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Step 4: Divide G by ‖η‖ to get Fφ ∈ C_c^∞, then φ = 𝓕⁻¹ Fφ!
  let Fφ_fun : R3 → ℂ := fun η => ((b_out η * (1 - b_in η) * ‖η‖⁻¹ : ℝ) : ℂ) * h η
  have hFφ_supp : HasCompactSupport Fφ_fun :=
    (((b_out.hasCompactSupport.mul_right).mul_right).comp_left Complex.ofReal_zero).mul_right
  have hFφ_cd : ContDiff ℝ (⊤ : ℕ∞) Fφ_fun := by
    have hleft : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 => ((b_out η * (1 - b_in η) * ‖η‖⁻¹ : ℝ) : ℂ)) := by
      refine Complex.ofRealCLM.contDiff.comp ?_
      rw [contDiff_iff_contDiffAt]; intro η
      by_cases hη : ‖η‖ < ε / 4
      · have hev : (fun ζ : R3 => b_out ζ * (1 - b_in ζ) * ‖ζ‖⁻¹) =ᶠ[𝓝 η] (fun _ => (0 : ℝ)) := by
          have hmem : η ∈ Metric.ball (0 : R3) (ε / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hη
          filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with ζ hζ
          have hζ_lt : ‖ζ‖ < ε / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
          have h1 : b_in ζ = 1 := b_in.one_of_mem_closedBall (by simp only [b_in, Metric.mem_closedBall, dist_zero_right]; exact hζ_lt.le)
          rw [h1, sub_self, mul_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · push Not at hη
        have hnz : ‖η‖ ≠ 0 := by linarith
        have hη0 : η ≠ 0 := norm_ne_zero_iff.mp hnz
        have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => b_out ζ * (1 - b_in ζ)) η :=
          b_out.contDiff.contDiffAt.mul (contDiffAt_const.sub b_in.contDiff.contDiffAt)
        have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => ‖ζ‖⁻¹) η :=
          (contDiffAt_norm ℝ hη0).inv hnz
        exact hc1.mul hc2
    exact hleft.mul (hh_cd.of_le (by simp))
  let Fφ : SchwartzMap R3 ℂ := hFφ_supp.toSchwartzMap hFφ_cd
  let φ : SchwartzMap R3 ℂ := FourierTransform.fourierInv Fφ
  have hF_φ : ∀ η : R3, FourierTransform.fourier (φ : R3 → ℂ) η = Fφ_fun η := fun η => by
    have h1 := congrFun (SchwartzMap.fourier_coe φ) η
    rw [← h1]
    exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq Fφ)) η
  have hsupp_φ : HasCompactSupport (FourierTransform.fourier (φ : R3 → ℂ)) := by
    have heq : FourierTransform.fourier (φ : R3 → ℂ) = Fφ_fun := funext hF_φ
    rw [heq]; exact hFφ_supp
  have hmul_G : (fun η : R3 => ((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (φ : R3 → ℂ) η) = G := by
    ext η; rw [hF_φ η]; dsimp only [Fφ_fun, G]
    by_cases hη : η = 0
    · subst hη
      have h1 : b_in 0 = 1 := b_in.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      simp [h1]
    · have hnz : ((‖η‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη)
      simp only [Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [hnz]
  refine ⟨φ, hsupp_φ, ?_⟩
  have hnorm_eq : ‖h1ToL2 φ - vstar‖ = (eLpNorm (G - (vstar : R3 → ℂ)) 2 volume).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h1ToL2 φ) vstar, (memLp_h1_fourier φ).coeFn_toLp] with η h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply]; dsimp only [h1ToL2]; rw [h2, congrFun hmul_G η]
  rw [hnorm_eq]
  have hfin : eLpNorm (G - (vstar : R3 → ℂ)) 2 volume ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top he_G_vstar
  have hle : (eLpNorm (G - (vstar : R3 → ℂ)) 2 volume).toReal ≤ 3 * δ / 4 := by
    have := ENNReal.toReal_mono ofReal_ne_top he_G_vstar
    rwa [toReal_ofReal (by positivity)] at this
  linarith

-- =========================================================================
-- Lemma 3: Quantitative Rellich-Kondrachov on Closed Balls for WbdSeq
-- =========================================================================

set_option maxHeartbeats 3000000 in
lemma quantitative_rellich_ball_L2 (E_b R ε : ℝ) (hEb : 0 < E_b) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ_rel > (0 : ℝ), ∀ w : ℕ → SchwartzMap R3 ℂ,
      (∀ n, NLSCritical.energy (w n) ≤ E_b) →
      WbdSeq w (fun _ => 1) (fun _ => 0) (fun _ => 0) δ_rel →
      ∃ N₀, ∀ n ≥ N₀, ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2 < ε := by
  let b : ContDiffBump (0 : R3) := ⟨R, 2 * R, hR, by linarith⟩
  have hV2R_lt : volume (Metric.closedBall (0 : R3) (2 * R)) < ⊤ := measure_closedBall_lt_top
  set V2R : ℝ := (volume (Metric.closedBall (0 : R3) (2 * R))).toReal
  have hV2R_nn : 0 ≤ V2R := ENNReal.toReal_nonneg
  have hMb_ex : ∃ M_b ≥ (1 : ℝ), ∀ z : R3, ∀ j : Fin 3, ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖ ≤ M_b := by
    have hcont : Continuous (fun z : R3 => ∑ j : Fin 3, ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖) :=
      continuous_finset_sum Finset.univ fun j _ =>
        (((b.contDiff.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const).norm)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R3) (2 * R)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M₀ 1, le_max_right _ _, fun z j => ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
    · have h1 : ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖ ≤
          ∑ i : Fin 3, ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single i 1)‖ :=
        Finset.single_le_sum (f := fun i : Fin 3 => ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single i 1)‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 := hM₀ z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at h2
      exact le_trans (h1.trans h2) (le_max_left _ _)
    · have hopen : IsOpen (Metric.closedBall (0 : R3) (2 * R))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : (fun y : R3 => (b y : ℝ)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hz] with y hy
        exact b.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hy : 2 * R < dist y 0).le
      rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
  obtain ⟨M_b, hMb_ge1, hMb_le⟩ := hMb_ex
  set C₁ : ℝ := 6 * M_b ^ 2 * (V2R + 6 * E_b) + 4 * E_b
  have hC₁_nn : 0 ≤ C₁ := by positivity
  set C₂ : ℝ := V2R + 6 * E_b
  have hC₂_nn : 0 ≤ C₂ := by positivity
  set K : ℝ := Real.sqrt (2 * (C₁ + 1) / ε) + 1
  have hK_pos : 0 < K := by positivity
  have hK_tail : C₁ / K ^ 2 < ε / 2 := by
    have h1 : 2 * (C₁ + 1) / ε < K ^ 2 := by
      have hs : Real.sqrt (2 * (C₁ + 1) / ε) < K := by dsimp only [K]; linarith
      have hsq := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [div_lt_iff₀ (sq_pos_of_pos hK_pos)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have hVK_lt : volume (Metric.closedBall (0 : R3) K) < ⊤ := measure_closedBall_lt_top
  set VK : ℝ := (volume (Metric.closedBall (0 : R3) K)).toReal
  have hVK_nn : 0 ≤ VK := ENNReal.toReal_nonneg
  set δ₀ : ℝ := Real.sqrt (ε / (4 * (VK + 1)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  -- Uniform Fourier bounds for h_ξ(z) = b(z) * exp(2π i ⟨z, ξ⟩): ‖𝓕 h_ξ‖_∞ ≤ V2R and ‖𝓕 h_ξ‖_L2^2 ≤ V2R!
  set A_low : ℝ := Real.exp 1 * (V2R + 1) * Real.sqrt (344 * E_b)
  have hA_pos : 0 < A_low := by positivity
  set δ : ℝ := (δ₀ / (8 * A_low)) ^ 2
  have hδ_pos : 0 < δ := by positivity
  set L : ℝ := max (2 * δ + 1) (4 * (E_b + V2R + 1) / δ₀)
  have hL_gt : 2 * δ < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hL_pos : 0 < L := lt_trans (by positivity) hL_gt
  let c₁ : ContDiffBump (0 : R3) := ⟨δ, 2 * δ, hδ_pos, by linarith⟩
  let c₂ : ContDiffBump (0 : R3) := ⟨L, 2 * L, hL_pos, by linarith⟩
  -- Annular test function χ_ξ satisfies h1NormSq χ_ξ ≤ δ⁻² * V2R!
  -- So choosing δ_rel := δ₀ / (8 * (Real.sqrt (δ⁻¹ ^ 2 * V2R) + 1)) ensures ‖main_part‖ ≤ δ₀ / 4!
  set δ_rel : ℝ := δ₀ / (8 * (Real.sqrt (δ⁻¹ ^ 2 * V2R) + 1))
  have hδrel_pos : 0 < δ_rel := by positivity
  refine ⟨δ_rel, hδrel_pos, fun w hwE hWbd => ?_⟩
  -- Build v n = b * w n
  have hex_v : ∀ n, ∃ vn : SchwartzMap R3 ℂ, ∀ z : R3, (vn : R3 → ℂ) z = ((b z : ℝ) : ℂ) * (w n : R3 → ℂ) z := fun n => by
    let gfun : R3 → ℂ := fun z => ((b z : ℝ) : ℂ) * (w n : R3 → ℂ) z
    have hsupp : HasCompactSupport gfun := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hcd : ContDiff ℝ (⊤ : ℕ∞) gfun := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (w n).smooth'
    exact ⟨hsupp.toSchwartzMap hcd, fun _ => rfl⟩
  choose v hv_apply using hex_v
  -- Step 1: Uniform h1NormSq (v n) ≤ C₁
  have hv_h1 : ∀ n, h1NormSq (v n) ≤ C₁ := fun n => by
    have hkin := plancherel_kinetic_exact (v n)
    have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by have := Real.pi_gt_three; nlinarith
    have hgrad_le : ∫ z : R3, ∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤ C₁ := by
      have hpt : ∀ z : R3, ∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤
          (6 * M_b ^ 2) * Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z +
          2 * (∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2) := fun z => by
        have hterm : ∀ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤
            (2 * M_b ^ 2) * Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z +
            2 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 := fun j => by
          have hv_eq : (v n : R3 → ℂ) = (fun y => ((b y : ℝ) : ℂ)) * (w n : R3 → ℂ) := funext (hv_apply n)
          have hdb : HasFDerivAt (fun y : R3 => ((b y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (fun y : R3 => (b y : ℝ)) z)) z :=
            Complex.ofRealCLM.hasFDerivAt.comp z ((b.contDiff (n := (1 : ℕ∞))).differentiable (by simp) z).hasFDerivAt
          have hdw : HasFDerivAt (w n : R3 → ℂ) (fderiv ℝ (w n : R3 → ℂ) z) z := ((w n).smooth 1).differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) z |>.hasFDerivAt
          have hprod := hdb.mul hdw
          rw [hv_eq, hprod.fderiv]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, smul_eq_mul]
          by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
          · rw [Set.indicator_of_mem hz]
            have h1 : ‖((b z : ℝ) : ℂ) * fderiv ℝ (w n : R3 → ℂ) z (single j 1) +
                (w n : R3 → ℂ) z * ((fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1) : ℝ) : ℂ)‖ ≤
                ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ + M_b * ‖(w n : R3 → ℂ) z‖ := by
              calc _ ≤ ‖((b z : ℝ) : ℂ) * fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ +
                    ‖(w n : R3 → ℂ) z * ((fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1) : ℝ) : ℂ)‖ := norm_add_le _ _
                _ = b z * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ +
                    ‖fderiv ℝ (fun y : R3 => (b y : ℝ)) z (single j 1)‖ * ‖(w n : R3 → ℂ) z‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' z), mul_comm ‖(w n : R3 → ℂ) z‖]
                _ ≤ 1 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ + M_b * ‖(w n : R3 → ℂ) z‖ :=
                  add_le_add (mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right (hMb_le z j) (norm_nonneg _))
                _ = _ := by rw [one_mul]
            have h2 : (‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ + M_b * ‖(w n : R3 → ℂ) z‖) ^ 2 ≤
                2 * ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 + 2 * M_b ^ 2 * ‖(w n : R3 → ℂ) z‖ ^ 2 := by
              nlinarith [sq_nonneg (‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ - M_b * ‖(w n : R3 → ℂ) z‖)]
            have hpow : ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ 1 + ‖(w n : R3 → ℂ) z‖ ^ 6 := by
              rcases le_total ‖(w n : R3 → ℂ) z‖ 1 with hle | hge
              · have : ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((w n : R3 → ℂ) z)]
                linarith [pow_nonneg (norm_nonneg ((w n : R3 → ℂ) z)) 6]
              · have h4 : (1 : ℝ) ≤ ‖(w n : R3 → ℂ) z‖ ^ 4 := one_le_pow₀ hge
                nlinarith [sq_nonneg ‖(w n : R3 → ℂ) z‖]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * M_b ^ 2)
            linarith only [hsq, h2, hmul]
          · have hopen : IsOpen (Metric.closedBall (0 : R3) (2 * R))ᶜ := Metric.isClosed_closedBall.isOpen_compl
            have hev : (fun y : R3 => (b y : ℝ)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
              filter_upwards [hopen.mem_nhds hz] with y hy
              exact b.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hy : 2 * R < dist y 0).le
            have hbz : b z = 0 := hev.self_of_nhds
            rw [hbz, hev.fderiv_eq, fderiv_const_apply]
            simp only [ContinuousLinearMap.zero_apply, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
            have hi : 0 ≤ Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z :=
              Set.indicator_nonneg (fun _ _ => by positivity) _
            positivity
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
        push_cast at hsum; linarith only [hsum]
      have hdv_int : Integrable (fun z : R3 => ∑ j : Fin 3, ‖fderiv ℝ (v n : R3 → ℂ) z (single j 1)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ =>
          ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (v n))).memLp 2 volume).norm.integrable_sq
      have hdw_int : Integrable (fun z : R3 => ∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ =>
          ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ (w n))).memLp 2 volume).norm.integrable_sq
      have hw6_int : Integrable (fun z : R3 => ‖(w n : R3 → ℂ) z‖ ^ 6) volume :=
        ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hind_int : Integrable (fun z : R3 => Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr ((integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)).add hw6_int.integrableOn)
      have hmono := integral_mono hdv_int ((hind_int.const_mul (6 * M_b ^ 2)).add (hdw_int.const_mul 2)) hpt
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hind_int.const_mul _) (hdw_int.const_mul 2), integral_const_mul, integral_const_mul] at hmono
      have hind_val : ∫ z : R3, Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z ≤ V2R + 6 * E_b := by
        rw [integral_indicator measurableSet_closedBall,
          integral_add (integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)) hw6_int.integrableOn,
          setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
        have h6 := setIntegral_le_integral (s := Metric.closedBall (0 : R3) (2 * R)) hw6_int (of_forall fun _ => by positivity)
        have hE := energy_eq_h1_plus_L6 (w n)
        have h6E : ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ 6 * E_b := by
          have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (w n) := mul_nonneg (by positivity) (h1NormSq_nonneg (w n))
          have := hwE n; linarith
        linarith only [h6, h6E]
      have hgrad_w : ∫ z : R3, ∑ j : Fin 3, ‖fderiv ℝ (w n : R3 → ℂ) z (single j 1)‖ ^ 2 ≤ 2 * E_b := by
        rw [plancherel_kinetic_exact (w n)]
        have hE := energy_eq_h1_plus_L6 (w n)
        have h6nn : 0 ≤ ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 := integral_nonneg fun _ => by positivity
        have := hwE n; linarith
      dsimp only [C₁]; nlinarith only [hmono, hind_val, hgrad_w, sq_nonneg M_b]
    have hnn := h1NormSq_nonneg (v n)
    nlinarith only [hkin, h4pi, hgrad_le, hnn]
  -- Step 2: Uniform L^1 bound ∫ ‖v n z‖ ≤ C₂ and uniform Lipschitz bound on 𝓕 (v n)!
  have hv_L1 : ∀ n, ∫ z : R3, ‖(v n : R3 → ℂ) z‖ ≤ C₂ := fun n => by
    have hw6_int : Integrable (fun z : R3 => ‖(w n : R3 → ℂ) z‖ ^ 6) volume := ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hind_int : Integrable (fun z : R3 => Set.indicator (Metric.closedBall (0 : R3) (2 * R)) (fun z => (1 : ℝ) + ‖(w n : R3 → ℂ) z‖ ^ 6) z) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr ((integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)).add hw6_int.integrableOn)
    have hmono := integral_mono (v n).integrable.norm hind_int fun z => by
      rw [hv_apply n z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' z)]
      by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hz]
        have h1 : b z * ‖(w n : R3 → ℂ) z‖ ≤ ‖(w n : R3 → ℂ) z‖ := mul_le_of_le_one_left (norm_nonneg _) b.le_one
        have h2 : ‖(w n : R3 → ℂ) z‖ ≤ 1 + ‖(w n : R3 → ℂ) z‖ ^ 6 := by
          rcases le_total ‖(w n : R3 → ℂ) z‖ 1 with hle | hge
          · linarith [pow_nonneg (norm_nonneg ((w n : R3 → ℂ) z)) 6]
          · have h5 : (1 : ℝ) ≤ ‖(w n : R3 → ℂ) z‖ ^ 5 := one_le_pow₀ hge
            nlinarith [norm_nonneg ((w n : R3 → ℂ) z)]
        linarith only [h1, h2]
      · rw [b.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hz : 2 * R < dist z 0).le, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    refine hmono.trans ?_
    rw [integral_indicator measurableSet_closedBall,
      integral_add (integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne)) hw6_int.integrableOn,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have h6 := setIntegral_le_integral (s := Metric.closedBall (0 : R3) (2 * R)) hw6_int (of_forall fun _ => by positivity)
    have hE := energy_eq_h1_plus_L6 (w n)
    have h6E : ∫ z : R3, ‖(w n : R3 → ℂ) z‖ ^ 6 ≤ 6 * E_b := by
      have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (w n) := mul_nonneg (by positivity) (h1NormSq_nonneg (w n))
      have := hwE n; linarith
    dsimp only [C₂]; linarith only [h6, h6E]
  set L_lip : ℝ := 4 * Real.pi * R * C₂ + 1
  have hLlip_pos : 0 < L_lip := by positivity
  have hFv_lip : ∀ n (ξ ξ' : R3), ‖FourierTransform.fourier (v n : R3 → ℂ) ξ - FourierTransform.fourier (v n : R3 → ℂ) ξ'‖ ≤
      L_lip * ‖ξ - ξ'‖ := fun n ξ ξ' => by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hi : ∀ ζ : R3, Integrable (fun z : R3 => Real.fourierChar (-inner ℝ z ζ) • (v n : R3 → ℂ) z) volume := fun ζ => by
      refine (v n).integrable.norm.mono' ?_ (of_forall fun z => by
        rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul])
      exact (Real.continuous_fourierChar.comp ((innerSL ℝ).flip ζ).continuous.neg).aestronglyMeasurable.smul (v n).continuous.aestronglyMeasurable
    rw [← integral_sub (hi ξ) (hi ξ')]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono := integral_mono ((hi ξ).sub (hi ξ')).norm ((v n).integrable.norm.const_mul (4 * Real.pi * R * ‖ξ - ξ'‖)) fun z => by
      dsimp only [Pi.sub_apply]
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul]
      by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
      · have hz_le : ‖z‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hcexp : ‖(Real.fourierChar (-inner ℝ z ξ) : ℂ) - (Real.fourierChar (-inner ℝ z ξ') : ℂ)‖ ≤
            2 * Real.pi * |inner ℝ z (ξ - ξ')| := by
          rw [Real.fourierChar_apply, Real.fourierChar_apply]
          let efun : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
          have hed : ∀ t : ℝ, HasDerivAt efun (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t => by
            simpa [efun, one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := efun) (s := Set.univ) (C := 1)
            (fun t _ => (hed t).differentiableAt)
            (fun t _ => by rw [(hed t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
            convex_univ (Set.mem_univ (2 * Real.pi * (-inner ℝ z ξ'))) (Set.mem_univ (2 * Real.pi * (-inner ℝ z ξ)))
          rw [one_mul, Real.norm_eq_abs] at hmv
          have hsimp : |2 * Real.pi * (-inner ℝ z ξ) - 2 * Real.pi * (-inner ℝ z ξ')| = 2 * Real.pi * |inner ℝ z (ξ - ξ')| := by
            rw [show 2 * Real.pi * (-inner ℝ z ξ) - 2 * Real.pi * (-inner ℝ z ξ') = -(2 * Real.pi * inner ℝ z (ξ - ξ')) by
              rw [inner_sub_right]; ring, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          simpa only [efun, hsimp] using hmv
        have hcs : |inner ℝ z (ξ - ξ')| ≤ 2 * R * ‖ξ - ξ'‖ :=
          (abs_real_inner_le_norm z (ξ - ξ')).trans (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
        have hfac : ‖(Real.fourierChar (-inner ℝ z ξ) : ℂ) - (Real.fourierChar (-inner ℝ z ξ') : ℂ)‖ ≤ 4 * Real.pi * R * ‖ξ - ξ'‖ := by
          have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith only [hcexp, this]
        exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      · have hgt : 2 * R < dist z 0 := by simpa [Metric.mem_closedBall, not_le] using hz
        have hv0 : (v n : R3 → ℂ) z = 0 := by rw [hv_apply n z, b.zero_of_le_dist hgt.le]; simp
        rw [hv0, norm_zero, mul_zero, mul_zero]
    rw [integral_const_mul] at hmono
    refine hmono.trans ?_
    have hm := mul_le_mul_of_nonneg_left (hv_L1 n) (by positivity : (0 : ℝ) ≤ 4 * Real.pi * R * ‖ξ - ξ'‖)
    dsimp only [L_lip]; nlinarith [norm_nonneg (ξ - ξ')]
  -- Step 3: For EVERY ξ : R3, eventually ‖𝓕 (v n) ξ‖ ≤ 3 * δ₀ / 4!
  obtain ⟨ρ', hρ', hWbd_χ⟩ := hWbd
  have hFv_pt : ∀ ξ : R3, ∃ N_ξ : ℕ, ∀ n ≥ N_ξ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ≤ 3 * δ₀ / 4 := fun ξ => by
    let hξ_fun : R3 → ℂ := fun z => ((b z : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ z ξ : ℝ) * Complex.I)
    have hhξ_supp : HasCompactSupport hξ_fun := (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
    have hhξ_cd : ContDiff ℝ (⊤ : ℕ∞) hξ_fun := by
      refine (Complex.ofRealCLM.contDiff.comp b.contDiff).mul ?_
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((((innerSL ℝ).flip ξ).contDiff).of_le le_top))).mul contDiff_const)
    let hξ : SchwartzMap R3 ℂ := hhξ_supp.toSchwartzMap hhξ_cd
    have hFh_eq : ∀ η, FourierTransform.fourier (hξ : R3 → ℂ) η = (FourierTransform.fourier hξ : SchwartzMap R3 ℂ) η :=
      fun η => (congrFun (SchwartzMap.fourier_coe hξ) η).symm
    have hFh_linf : ∀ η : R3, ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤ V2R := fun η => by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi1 : Integrable (fun z : R3 => ‖Real.fourierChar (-inner ℝ z η) • (hξ : R3 → ℂ) z‖) volume := by
        refine hξ.integrable.norm.congr (of_forall fun z => ?_)
        dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
      have hind : Integrable (Set.indicator (Metric.closedBall (0 : R3) (2 * R)) fun _ : R3 => (1 : ℝ)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne))
      have hmono := integral_mono hi1 hind fun z => by
        rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul]
        change ‖hξ_fun z‖ ≤ _
        dsimp only [hξ_fun]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' z), Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
        · rw [Set.indicator_of_mem hz]; exact b.le_one
        · rw [Set.indicator_of_notMem hz, b.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hz : 2 * R < dist z 0).le]
      refine hmono.trans (le_of_eq ?_)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have hFh_sq_int : Integrable (fun η : R3 => ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) volume := by
      simp_rw [hFh_eq]; exact ((FourierTransform.fourier hξ).memLp 2 volume).norm.integrable_sq
    have hFh_L2 : ∫ η : R3, ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2 ≤ V2R := by
      have hpl : ∫ η : R3, ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2 = ∫ z : R3, ‖(hξ : R3 → ℂ) z‖ ^ 2 := by
        have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
          have hmem := φ.memLp 2 volume
          rw [Lp.norm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ 2 volume), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
          rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) (hmem.norm.integrable_sq).aestronglyMeasurable]
          congr 1; refine lintegral_congr fun x => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
        have hF2 : (fun η : R3 => ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) =
            fun η => ‖((FourierTransform.fourier hξ : SchwartzMap R3 ℂ) : R3 → ℂ) η‖ ^ 2 := by
          ext η; rw [hFh_eq]
        rw [hF2, hsq (FourierTransform.fourier hξ), hsq hξ, ← SchwartzMap.toLp_fourier_eq hξ]
        exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map _)
      rw [hpl]
      have hind : Integrable (Set.indicator (Metric.closedBall (0 : R3) (2 * R)) fun _ : R3 => (1 : ℝ)) volume :=
        (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (C := (1 : ℝ)) (hs := hV2R_lt.ne))
      have hmono := integral_mono ((hξ.memLp 2 volume).norm.integrable_sq) hind fun z => by
        change ‖hξ_fun z‖ ^ 2 ≤ _
        dsimp only [hξ_fun]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' z), Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
        · rw [Set.indicator_of_mem hz]; nlinarith [b.nonneg' z, b.le_one (x := z)]
        · rw [Set.indicator_of_notMem hz, b.zero_of_le_dist (by simpa [Metric.mem_closedBall, not_le] using hz : 2 * R < dist z 0).le]; simp
      refine hmono.trans (le_of_eq ?_)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have hFv_parseval : ∀ n, FourierTransform.fourier (v n : R3 → ℂ) ξ =
        ∫ η : R3, FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η) := fun n => by
      let uh : L2R3 := (hξ.memLp 2 volume).toLp (hξ : R3 → ℂ)
      let uw : L2R3 := ((w n).memLp 2 volume).toLp (w n : R3 → ℂ)
      have hinner := ((Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map uh uw).symm
      have hlhs : @inner ℂ L2R3 _ uh uw = FourierTransform.fourier (v n : R3 → ℂ) ξ := by
        rw [L2.inner_def, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [(hξ.memLp 2 volume).coeFn_toLp, ((w n).memLp 2 volume).coeFn_toLp] with z h1 h2
        rw [RCLike.inner_apply]; dsimp only [uh, uw]; rw [h1, h2]
        change (w n : R3 → ℂ) z * star (hξ_fun z) = Real.fourierChar (-inner ℝ z ξ) • (v n : R3 → ℂ) z
        dsimp only [hξ_fun]
        rw [hv_apply n z, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, star_mul, Complex.star_def,
          Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have hrhs : @inner ℂ L2R3 _ (Lp.fourierTransformₗᵢ R3 ℂ uh) (Lp.fourierTransformₗᵢ R3 ℂ uw) =
          ∫ η : R3, FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [fourierL2_eq_ae_fourier hξ.integrable (hξ.memLp 2 volume),
          fourierL2_eq_ae_fourier (w n).integrable ((w n).memLp 2 volume)] with η h1 h2
        rw [RCLike.inner_apply]; dsimp only [uh, uw]; rw [h1, h2]; rfl
      rw [← hlhs, hinner, hrhs]
    let Fcut_fun : R3 → ℂ := fun η => ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ) * FourierTransform.fourier (hξ : R3 → ℂ) η
    have hFc_supp : HasCompactSupport Fcut_fun :=
      (((c₂.hasCompactSupport.mul_right).mul_right).comp_left Complex.ofReal_zero).mul_right
    have hFc_cd : ContDiff ℝ (⊤ : ℕ∞) Fcut_fun := by
      dsimp only [Fcut_fun]; simp_rw [hFh_eq]
      exact (contDiff_annular_inv_norm_sq hδ_pos hL_gt).mul (FourierTransform.fourier hξ).smooth'
    let Fcut : SchwartzMap R3 ℂ := hFc_supp.toSchwartzMap hFc_cd
    let χ : SchwartzMap R3 ℂ := FourierTransform.fourierInv Fcut
    have hFχ : ∀ η : R3, FourierTransform.fourier (χ : R3 → ℂ) η = Fcut_fun η := fun η => by
      have h1 := congrFun (SchwartzMap.fourier_coe χ) η
      rw [← h1]; exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq Fcut)) η
    have hχ_norm : h1NormSq χ ≤ δ⁻¹ ^ 2 * V2R := by
      unfold h1NormSq
      have hmono := integral_mono (freq_kin_integrable χ) (hFh_sq_int.const_mul (δ⁻¹ ^ 2)) fun η => by
        rw [hFχ η]; dsimp only [Fcut_fun]
        by_cases hη : ‖η‖ < δ
        · have hc1 : c₁ η = 1 := c₁.one_of_mem_closedBall (by simp [c₁, Metric.mem_closedBall, dist_zero_right, hη.le])
          rw [hc1, sub_self, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero, mul_zero]
          positivity
        · push Not at hη
          have hnz : ‖η‖ ≠ 0 := by linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have hc01 : (c₂ η * (1 - c₁ η)) ^ 2 ≤ 1 := by
            have h1 : 0 ≤ c₂ η * (1 - c₁ η) := mul_nonneg (c₂.nonneg' η) (sub_nonneg.mpr c₁.le_one)
            have h2 : c₂ η * (1 - c₁ η) ≤ 1 := by nlinarith [c₂.nonneg' η, c₂.le_one (x := η), c₁.nonneg' η, c₁.le_one (x := η)]
            nlinarith
          have hinv : (‖η‖ ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos hη) 2
          have hcal : ‖η‖ ^ 2 * ((c₂ η * (1 - c₁ η) * (‖η‖ ^ 2)⁻¹) ^ 2 * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) =
              (c₂ η * (1 - c₁ η)) ^ 2 * (‖η‖ ^ 2)⁻¹ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2 := by
            field_simp [pow_ne_zero 2 hnz]
          rw [hcal]
          calc (c₂ η * (1 - c₁ η)) ^ 2 * (‖η‖ ^ 2)⁻¹ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2
              ≤ 1 * δ⁻¹ ^ 2 * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul hc01 hinv (by positivity) zero_le_one) (sq_nonneg _)
            _ = δ⁻¹ ^ 2 * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2 := by rw [one_mul]
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hFh_L2 (by positivity))
    -- Get N₁, N₂ from WbdSeq for χ and (-I) • χ
    obtain ⟨N₁, hN₁⟩ := hWbd_χ χ
    obtain ⟨N₂, hN₂⟩ := hWbd_χ ((-Complex.I) • χ)
    have hIχ_norm : h1NormSq ((-Complex.I) • χ) = h1NormSq χ := by
      unfold h1NormSq; refine integral_congr_ae (of_forall fun η => ?_)
      dsimp only; rw [fourier_schwartz_smul (-Complex.I) χ η, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hW0_eq : ∀ (r ψ : SchwartzMap R3 ℂ), W0Int r 1 0 0 ψ = h1Inner r ψ := fun r ψ => by
      unfold W0Int h1Inner
      have hψ_id : (fun z : R3 => ((Real.sqrt 1 : ℝ) : ℂ) * ψ ((1 : ℝ) • (z - 0))) = (ψ : R3 → ℂ) := by
        ext z; simp
      rw [hψ_id]
      simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    have hmain_eq : ∀ n, ∫ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
        ((h1Inner (w n) χ : ℝ) : ℂ) - Complex.I * ((h1Inner (w n) ((-Complex.I) • χ) : ℝ) : ℂ) := fun n => by
      have hpt_c : ∀ η : R3, ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
          ((‖η‖ ^ 2 : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η)) := fun η => by
        rw [hFχ η]; dsimp only [Fcut_fun]; rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        by_cases hη : η = 0
        · subst hη; have h1 : c₁ 0 = 1 := c₁.one_of_mem_closedBall (Metric.mem_closedBall_self hδ_pos.le); simp [h1]
        · have hnz_c : ((‖η‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hη))
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]; field_simp [hnz_c]
      simp_rw [hpt_c]
      have hint_c : Integrable (fun η : R3 => ((‖η‖ ^ 2 : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (χ : R3 → ℂ) η))) volume := by
        have hFw := freq_kin_integrable (w n); have hFχk := freq_kin_integrable χ
        have h1 : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
        have h2 : ∀ η, FourierTransform.fourier (χ : R3 → ℂ) η = (FourierTransform.fourier χ : SchwartzMap R3 ℂ) η :=
          fun η => (congrFun (SchwartzMap.fourier_coe χ) η).symm
        refine ((hFw.add hFχk).const_mul (1 / 2 : ℝ)).mono'
          (by simp_rw [h1, h2]; exact ((Complex.ofRealCLM.continuous.comp (continuous_norm.pow 2)).mul
            ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier χ).continuous))).aestronglyMeasurable)
          (of_forall fun η => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_star]
        have hab : ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (χ : R3 → ℂ) η‖ ≤
            (1 / 2 : ℝ) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (χ : R3 → ℂ) η‖ ^ 2) := by
          nlinarith [sq_nonneg (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ - ‖FourierTransform.fourier (χ : R3 → ℂ) η‖)]
        have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖η‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, sub_zero]
        change Complex.reCLM _ = _
        rw [← Complex.reCLM.integral_comp_comm hint_c]; unfold h1Inner
        refine integral_congr_ae (of_forall fun η => by dsimp only [Complex.reCLM_apply]; rw [Complex.re_ofReal_mul])
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub]
        change Complex.imCLM _ = _
        rw [← Complex.imCLM.integral_comp_comm hint_c]; unfold h1Inner
        symm; rw [zero_add, ← integral_neg]; symm
        refine integral_congr_ae (of_forall fun η => ?_)
        dsimp only [Complex.imCLM_apply]
        rw [fourier_schwartz_smul (-Complex.I) χ η, Complex.im_ofReal_mul]
        simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
    -- Remainder bound ≤ δ₀ / 8 + δ₀ / 8 = δ₀ / 4 uniformly in n!
    obtain ⟨hG_int, hG_le⟩ := gauss_3d_inv_norm_sq_bound (M := 2 * δ) (by positivity)
    have hrem_le : ∀ n, ‖∫ η : R3, ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖ ≤ δ₀ / 4 := fun n => by
      have hFw_eq : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
        fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
      have hint_prod : Integrable (fun η : R3 => ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) volume := by
        obtain ⟨Cw, hCw⟩ := (FourierTransform.fourier (w n)).decay' 0 0
        refine ((FourierTransform.fourier hξ).integrable.norm.const_mul Cw).mono'
          (by simp_rw [hFw_eq, hFh_eq]; exact ((FourierTransform.fourier (w n)).continuous.norm.mul (FourierTransform.fourier hξ).continuous.norm).aestronglyMeasurable)
          (of_forall fun η => by
            rw [Real.norm_of_nonneg (by positivity), hFw_eq, hFh_eq]
            have hb : ‖(FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η‖ ≤ Cw := by
              have h := hCw η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
            exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      have hint_a : Integrable (fun η : R3 => c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
        hint_prod.mono' (c₁.continuous.aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
          rw [Real.norm_of_nonneg (mul_nonneg (c₁.nonneg' η) (by positivity))]
          exact mul_le_of_le_one_left (by positivity) c₁.le_one)
      have hint_b : Integrable (fun η : R3 => (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) volume :=
        hint_prod.mono' ((continuous_const.sub c₂.continuous).aestronglyMeasurable.mul hint_prod.aestronglyMeasurable) (of_forall fun η => by
          rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr c₂.le_one) (by positivity))]
          exact mul_le_of_le_one_left (by positivity) (by linarith [c₂.nonneg' η]))
      have hint_lhs : Integrable (fun η : R3 => ‖((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖) volume := by
        refine hint_prod.mono' ?_ (of_forall fun η => ?_)
        · simp_rw [hFw_eq, hFh_eq]
          exact ((Complex.ofRealCLM.continuous.comp (continuous_const.sub (c₂.continuous.mul (continuous_const.sub c₁.continuous)))).mul
            ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous))).norm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have h01 : 0 ≤ 1 - c₂ η * (1 - c₁ η) ∧ 1 - c₂ η * (1 - c₁ η) ≤ 1 := by
            constructor <;> nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
          rw [abs_of_nonneg h01.1]; exact mul_le_of_le_one_left (by positivity) h01.2
      have h1 : ‖∫ η : R3, ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
          (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))‖ ≤
          (∫ η : R3, c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) +
          (∫ η : R3, (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)) := by
        rw [← integral_add hint_a hint_b]
        refine (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs (hint_a.add hint_b) fun η => ?_)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        have h01 : 0 ≤ 1 - c₂ η * (1 - c₁ η) := by nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        rw [abs_of_nonneg h01]
        have hle_c : 1 - c₂ η * (1 - c₁ η) ≤ c₁ η + (1 - c₂ η) := by nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        have hmul := mul_le_mul_of_nonneg_right hle_c (by positivity : 0 ≤ ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
        dsimp only [Pi.add_apply]; linarith only [hmul]
      have hlow : ∫ η : R3, c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤ δ₀ / 8 := by
        have hzero_ae : ∀ᵐ η : R3 ∂volume, η ≠ 0 := by
          rw [ae_iff]; have : {η : R3 | ¬ η ≠ 0} = {(0 : R3)} := by ext η; simp
          rw [this]; exact measure_singleton 0
        have ham : ∀ t > (0 : ℝ), ∫ η : R3, c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤
            (1 / (2 * t)) * ((Real.exp 1 * (V2R + 1)) ^ 2 * (344 * δ)) + (t / 2) * E_b := fun t ht => by
          have hpt_ae : ∀ᵐ η : R3 ∂volume,
              c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤
              (1 / (2 * t)) * ((Real.exp 1 * (V2R + 1)) ^ 2 * (Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹)) +
              (t / 2) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2) := by
            filter_upwards [hzero_ae] with η hη
            have hn_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
            have hcb : c₁ η * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                Real.exp 1 * (V2R + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
              by_cases hball : ‖η‖ ≤ 2 * δ
              · have hexp_ge : Real.exp (-1) ≤ Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) :=
                  Real.exp_le_exp.mpr (by have : ‖η‖ ^ 2 / (2 * δ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) hball 2); linarith)
                have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
                  have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos 1).le
                  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
                have hprod1 : c₁ η * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤ V2R + 1 :=
                  (mul_le_of_le_one_left (norm_nonneg _) c₁.le_one).trans (by linarith [hFh_linf η])
                have hprod2 := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ V2R + 1)
                linarith only [hprod1, hprod2]
              · push Not at hball; rw [c₁.zero_of_le_dist (by simpa [c₁, dist_zero_right] using hball.le), zero_mul]; positivity
            set A := Real.exp 1 * (V2R + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) / ‖η‖
            set B := ‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖
            have hAB : c₁ η * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤ A * B := by
              have h1 : A * B = Real.exp 1 * (V2R + 1) * Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ := by
                dsimp only [A, B]; field_simp [hn_pos.ne']
              rw [h1]; exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hcb (norm_nonneg _))
            have hq : 0 ≤ (A / Real.sqrt t - Real.sqrt t * B) ^ 2 := sq_nonneg _
            have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
            have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
            have hid : (A / Real.sqrt t - Real.sqrt t * B) ^ 2 = 2 * ((1 / (2 * t)) * A ^ 2) - 2 * (A * B) + 2 * ((t / 2) * B ^ 2) := by
              field_simp [hst, ht.ne']; rw [htsq]; ring
            have hA2 : A ^ 2 = (Real.exp 1 * (V2R + 1)) ^ 2 * (Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) * (‖η‖ ^ 2)⁻¹) := by
              dsimp only [A]
              have hexp2 : Real.exp (-(‖η‖ ^ 2 / (2 * δ) ^ 2)) ^ 2 = Real.exp (-(2 * ‖η‖ ^ 2 / (2 * δ) ^ 2)) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [div_pow, mul_pow, hexp2, div_eq_mul_inv]; ring
            have hB2 : B ^ 2 = ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 := by dsimp only [B]; ring
            rw [hA2, hB2] at hid; linarith only [hAB, hq, hid]
          have hmono := integral_mono_ae hint_a (((hG_int.const_mul _).const_mul _).add ((freq_kin_integrable (w n)).const_mul _)) hpt_ae
          dsimp only [Pi.add_apply] at hmono
          rw [integral_add ((hG_int.const_mul _).const_mul _) ((freq_kin_integrable (w n)).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul] at hmono
          have h1 := mul_le_mul_of_nonneg_left hG_le (sq_nonneg (Real.exp 1 * (V2R + 1)))
          have h2 : h1NormSq (w n) ≤ E_b := le_trans (plancherel_kinetic_le_energy_lp (w n)) (hwE n)
          have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * t))
          have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t / 2)
          unfold h1NormSq at h2'; linarith only [hmono, h1', h2']
        have hcs := sq_le_of_amgm_kh2 (integral_nonneg fun η => mul_nonneg (c₁.nonneg' η) (by positivity))
          (by positivity) hEb.le ham
        refine hcs.trans ?_
        have hsimp : Real.sqrt ((Real.exp 1 * (V2R + 1)) ^ 2 * (344 * δ)) * Real.sqrt E_b = A_low * Real.sqrt δ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 344)]
          dsimp only [A_low]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 344)]; ring
        rw [hsimp]; dsimp only [δ]; rw [Real.sqrt_sq (by positivity)]; field_simp [hA_pos.ne']; linarith
      have hhigh : ∫ η : R3, (1 - c₂ η) * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) ≤ δ₀ / 8 := by
        have hint_rhs : Integrable (fun η : R3 =>
            (1 / (2 * L)) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 +
              ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2)) volume :=
          ((freq_kin_integrable (w n)).add hFh_sq_int).const_mul _
        have hmono := integral_mono hint_b hint_rhs fun η => by
          by_cases hLη : L ≤ ‖η‖
          · have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) (by linarith [c₂.nonneg' η] : 1 - c₂ η ≤ 1)
            have h2 : 1 ≤ ‖η‖ / L := (one_le_div hL_pos).mpr hLη
            have h3 : ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                (1 / L) * ((‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) := by
              have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)
              linarith only [hm, show ‖η‖ / L * (‖FourierTransform.fourier (w n : R3 → ℂ) η‖ * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) =
                (1 / L) * ((‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖) by ring]
            have hab : (‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖) * ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ≤
                (1 / 2 : ℝ) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) := by
              nlinarith [sq_nonneg (‖η‖ * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ - ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖)]
            have hm2 := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 1 / L)
            linarith only [h1, h3, hm2, show (1 / L) * ((1 / 2 : ℝ) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2)) =
              (1 / (2 * L)) * (‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 + ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) by ring]
          · push Not at hLη
            rw [c₂.one_of_mem_closedBall (by simp [c₂, Metric.mem_closedBall, dist_zero_right, hLη.le]), sub_self, zero_mul]; positivity
        rw [integral_const_mul, integral_add (freq_kin_integrable (w n)) hFh_sq_int] at hmono
        have hw_le : ∫ η : R3, ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2 ≤ E_b :=
          le_trans (plancherel_kinetic_le_energy_lp (w n)) (hwE n)
        have hsum_le : (1 / (2 * L)) * ((∫ η : R3, ‖η‖ ^ 2 * ‖FourierTransform.fourier (w n : R3 → ℂ) η‖ ^ 2) +
            ∫ η : R3, ‖FourierTransform.fourier (hξ : R3 → ℂ) η‖ ^ 2) ≤ (1 / (2 * L)) * (E_b + V2R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hw_le, hFh_L2]) (by positivity)
        have hL_ge : 4 * (E_b + V2R + 1) / δ₀ ≤ L := le_max_right _ _
        have hfinal : (1 / (2 * L)) * (E_b + V2R + 1) ≤ δ₀ / 8 := by
          rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hmul := (div_le_iff₀ hδ₀_pos).mp hL_ge; linarith only [hmul]
        exact hmono.trans (hsum_le.trans hfinal)
      linarith only [h1, hlow, hhigh]
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [hFv_parseval n]
    have hFw_eq : ∀ η, FourierTransform.fourier (w n : R3 → ℂ) η = (FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η :=
      fun η => (congrFun (SchwartzMap.fourier_coe (w n)) η).symm
    have hint_all : Integrable (fun η : R3 => FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) volume := by
      obtain ⟨Cw, hCw⟩ := (FourierTransform.fourier (w n)).decay' 0 0
      refine ((FourierTransform.fourier hξ).integrable.norm.const_mul Cw).mono'
        (by simp_rw [hFw_eq, hFh_eq]; exact ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous)).aestronglyMeasurable)
        (of_forall fun η => by
          rw [norm_mul, norm_star, hFw_eq, hFh_eq]
          have hb : ‖(FourierTransform.fourier (w n) : SchwartzMap R3 ℂ) η‖ ≤ Cw := by
            have h := hCw η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    have hint_m : Integrable (fun η : R3 => ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))) volume := by
      refine hint_all.norm.mono' ?_ (of_forall fun η => ?_)
      · simp_rw [hFw_eq, hFh_eq]
        exact ((Complex.ofRealCLM.continuous.comp (c₂.continuous.mul (continuous_const.sub c₁.continuous))).mul
          ((FourierTransform.fourier (w n)).continuous.mul (Complex.continuous_conj.comp (FourierTransform.fourier hξ).continuous))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h01 : 0 ≤ c₂ η * (1 - c₁ η) ∧ c₂ η * (1 - c₁ η) ≤ 1 := by
          constructor <;> nlinarith [c₁.nonneg' η, c₁.le_one (x := η), c₂.nonneg' η, c₂.le_one (x := η)]
        rw [abs_of_nonneg h01.1]; exact mul_le_of_le_one_left (norm_nonneg _) h01.2
    have hint_r' : Integrable (fun η : R3 => ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) *
        (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η))) volume := by
      refine (hint_all.sub hint_m).congr (of_forall fun η => ?_)
      dsimp only [Pi.sub_apply]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hsplit : (fun η : R3 => FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) =
        fun η => ((c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) +
          ((1 - c₂ η * (1 - c₁ η) : ℝ) : ℂ) * (FourierTransform.fourier (w n : R3 → ℂ) η * star (FourierTransform.fourier (hξ : R3 → ℂ) η)) := by
      ext η; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsplit, integral_add hint_m hint_r']
    refine (norm_add_le _ _).trans ?_
    rw [hmain_eq n]
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [hW0_eq] at h1 h2; rw [hIχ_norm] at h2
    have hsr : Real.sqrt (h1NormSq χ) ≤ Real.sqrt (δ⁻¹ ^ 2 * V2R) + 1 := by
      linarith [Real.sqrt_le_sqrt hχ_norm]
    have hρ_le : ρ' * Real.sqrt (h1NormSq χ) ≤ δ₀ / 8 := by
      have hm1 := mul_le_mul_of_nonneg_right hρ'.le (Real.sqrt_nonneg (h1NormSq χ))
      have hm2 := mul_le_mul_of_nonneg_left hsr hδrel_pos.le
      have heq : δ_rel * (Real.sqrt (δ⁻¹ ^ 2 * V2R) + 1) = δ₀ / 8 := by
        dsimp only [δ_rel]; field_simp [show Real.sqrt (δ⁻¹ ^ 2 * V2R) + 1 ≠ 0 by positivity]
      linarith only [hm1, hm2, heq]
    have hmain_bd : ‖((h1Inner (w n) χ : ℝ) : ℂ) - Complex.I * ((h1Inner (w n) ((-Complex.I) • χ) : ℝ) : ℂ)‖ ≤ δ₀ / 4 := by
      calc _ ≤ ‖((h1Inner (w n) χ : ℝ) : ℂ)‖ + ‖Complex.I * ((h1Inner (w n) ((-Complex.I) • χ) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = |h1Inner (w n) χ| + |h1Inner (w n) ((-Complex.I) • χ)| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ δ₀ / 8 + δ₀ / 8 := add_le_add (h1.trans hρ_le) (h2.trans hρ_le)
        _ = δ₀ / 4 := by ring
    linarith only [hmain_bd, hrem_le n, hδ₀_pos]
  -- Step 4: Cover compact closedBall 0 K by finitely many balls of radius r_lip = δ₀ / (4 * L_lip)!
  set r_lip : ℝ := δ₀ / (4 * L_lip)
  have hrlip_pos : 0 < r_lip := by positivity
  obtain ⟨F, _hF_mem, hF_cov⟩ := (isCompact_closedBall (0 : R3) K).elim_nhds_subcover (fun ξ => Metric.ball ξ r_lip)
    (fun ξ _ => Metric.ball_mem_nhds ξ hrlip_pos)
  choose N_of hN_of using hFv_pt
  refine ⟨F.sup N_of, fun n hn => ?_⟩
  have hball_unif : ∀ ξ ∈ Metric.closedBall (0 : R3) K, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ≤ δ₀ := fun ξ hξ => by
    obtain ⟨ξ₀, hξ₀F, hξ_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hξ)
    have h1 := hN_of ξ₀ n (le_trans (Finset.le_sup (f := N_of) hξ₀F) hn)
    have h2 := hFv_lip n ξ ξ₀
    have hdist : ‖ξ - ξ₀‖ < r_lip := by simpa [Metric.mem_ball, dist_eq_norm] using hξ_ball
    have h3 : L_lip * ‖ξ - ξ₀‖ ≤ δ₀ / 4 := by
      have hm := mul_le_mul_of_nonneg_left hdist.le hLlip_pos.le
      have heq : L_lip * r_lip = δ₀ / 4 := by dsimp only [r_lip]; field_simp [hLlip_pos.ne']
      linarith only [hm, heq]
    have htri : ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ≤
        ‖FourierTransform.fourier (v n : R3 → ℂ) ξ - FourierTransform.fourier (v n : R3 → ℂ) ξ₀‖ +
        ‖FourierTransform.fourier (v n : R3 → ℂ) ξ₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (FourierTransform.fourier (v n : R3 → ℂ) ξ - FourierTransform.fourier (v n : R3 → ℂ) ξ₀)
        (FourierTransform.fourier (v n : R3 → ℂ) ξ₀)
    linarith only [htri, h1, h2, h3]
  -- Step 5: Plancherel + high-frequency tail + uniform ball bound < ε!
  have hle_v : ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2 ≤ ∫ z : R3, ‖(v n : R3 → ℂ) z‖ ^ 2 := by
    have hv_sq_int : Integrable (fun z : R3 => ‖(v n : R3 → ℂ) z‖ ^ 2) volume := ((v n).memLp 2 volume).norm.integrable_sq
    have heq_on : ∫ z in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) z‖ ^ 2 =
        ∫ z in Metric.closedBall (0 : R3) R, ‖(v n : R3 → ℂ) z‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
      rw [hv_apply n z, b.one_of_mem_closedBall hz, Complex.ofReal_one, one_mul]
    rw [heq_on]; exact setIntegral_le_integral hv_sq_int (of_forall fun _ => sq_nonneg _)
  have hFv_sq_int : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) volume := by
    have hF : ∀ ξ, FourierTransform.fourier (v n : R3 → ℂ) ξ = (FourierTransform.fourier (v n) : SchwartzMap R3 ℂ) ξ :=
      fun ξ => (congrFun (SchwartzMap.fourier_coe (v n)) ξ).symm
    simp_rw [hF]; exact ((FourierTransform.fourier (v n)).memLp 2 volume).norm.integrable_sq
  have hplanch : ∫ z : R3, ‖(v n : R3 → ℂ) z‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 := by
    have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
      have hmem := φ.memLp 2 volume
      rw [Lp.norm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ 2 volume), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
      rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) (hmem.norm.integrable_sq).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    have hF : (fun ξ : R3 => ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => ‖((FourierTransform.fourier (v n) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
      ext ξ; rw [(congrFun (SchwartzMap.fourier_coe (v n)) ξ).symm]
    rw [hF, hsq (FourierTransform.fourier (v n)), hsq (v n), ← SchwartzMap.toLp_fourier_eq (v n)]
    exact (congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map _)).symm
  have hsplit : ∫ ξ : R3, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 =
      (∫ ξ in Metric.closedBall (0 : R3) K, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2) +
      ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 :=
    (integral_add_compl measurableSet_closedBall hFv_sq_int).symm
  have hball_le : ∫ ξ in Metric.closedBall (0 : R3) K, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 ≤ ε / 4 := by
    have hmono := setIntegral_mono_on (s := Metric.closedBall (0 : R3) K) hFv_sq_int.integrableOn (integrableOn_const (C := δ₀ ^ 2) (hs := hVK_lt.ne))
      measurableSet_closedBall fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hball_unif ξ hξ) 2
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    refine hmono.trans ?_
    have hδ2 : δ₀ ^ 2 = ε / (4 * (VK + 1)) := Real.sq_sqrt (by positivity)
    rw [hδ2]
    have hm := mul_le_mul_of_nonneg_right (show VK ≤ VK + 1 by linarith) (by positivity : 0 ≤ ε / (4 * (VK + 1)))
    rw [show (VK + 1) * (ε / (4 * (VK + 1))) = ε / 4 by field_simp [show VK + 1 ≠ 0 by positivity]] at hm
    exact hm
  have hcompl_le : ∫ ξ in (Metric.closedBall (0 : R3) K)ᶜ, ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖ ^ 2 ≤ C₁ / K ^ 2 := by
    have hmono := setIntegral_mono_on (s := (Metric.closedBall (0 : R3) K)ᶜ) hFv_sq_int.integrableOn ((freq_kin_integrable (v n)).const_mul (K ^ 2)⁻¹).integrableOn
      measurableSet_closedBall.compl fun ξ hξ => by
        have hgt : K < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
        have hsq : K ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hK_pos.le hgt.le 2
        have h1 : 1 ≤ (K ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr (sq_pos_of_pos hK_pos)).le
          rwa [inv_mul_cancel₀ (sq_pos_of_pos hK_pos).ne'] at this
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖FourierTransform.fourier (v n : R3 → ℂ) ξ‖)
        rw [one_mul, mul_assoc] at hm
        exact hm
    rw [integral_const_mul] at hmono
    have hle := setIntegral_le_integral (s := (Metric.closedBall (0 : R3) K)ᶜ) (freq_kin_integrable (v n)) (of_forall fun _ => by positivity)
    have hfin := mul_le_mul_of_nonneg_left (hle.trans (hv_h1 n)) (inv_pos.mpr (sq_pos_of_pos hK_pos)).le
    exact hmono.trans (hfin.trans (le_of_eq (inv_mul_eq_div _ _)))
  linarith only [hle_v, hplanch, hsplit, hball_le, hcompl_le, hK_tail, hε]

-- =========================================================================
-- Lemma 4: Main Theorem — Weak Bubble Extraction from Ḣ^1 Pairing Lower Bound
-- =========================================================================

lemma norm_pow6_sub_le_cross (a b : ℂ) :
    |‖a + b‖ ^ 6 - ‖b‖ ^ 6| ≤ 200 * (‖a‖ ^ 6 + ‖a‖ * ‖b‖ ^ 5) := by
  have habs : |‖a + b‖ - ‖b‖| ≤ ‖a‖ := (abs_norm_sub_norm_le (a + b) b).trans (by simp)
  have hfac : ‖a + b‖ ^ 6 - ‖b‖ ^ 6 = (‖a + b‖ - ‖b‖) *
      (‖a + b‖ ^ 5 + ‖a + b‖ ^ 4 * ‖b‖ + ‖a + b‖ ^ 3 * ‖b‖ ^ 2 + ‖a + b‖ ^ 2 * ‖b‖ ^ 3 + ‖a + b‖ * ‖b‖ ^ 4 + ‖b‖ ^ 5) := by ring
  rw [hfac, abs_mul]
  set x : ℝ := ‖a + b‖
  set y : ℝ := ‖b‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hpoly_nn : 0 ≤ x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5 := by positivity
  rw [abs_of_nonneg hpoly_nn]
  have hpoly : x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5 ≤ 6 * (x ^ 5 + y ^ 5) := by
    have h41 : x ^ 4 * y ≤ x ^ 5 + y ^ 5 := by
      rcases le_total x y with h | h
      · calc x ^ 4 * y ≤ y ^ 4 * y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 4) hy
          _ = y ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_left (pow_nonneg hx 5)
      · calc x ^ 4 * y ≤ x ^ 4 * x := mul_le_mul_of_nonneg_left h (pow_nonneg hx 4)
          _ = x ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_right (pow_nonneg hy 5)
    have h32 : x ^ 3 * y ^ 2 ≤ x ^ 5 + y ^ 5 := by
      rcases le_total x y with h | h
      · calc x ^ 3 * y ^ 2 ≤ y ^ 3 * y ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) (sq_nonneg y)
          _ = y ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_left (pow_nonneg hx 5)
      · calc x ^ 3 * y ^ 2 ≤ x ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) (pow_nonneg hx 3)
          _ = x ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_right (pow_nonneg hy 5)
    have h23 : x ^ 2 * y ^ 3 ≤ x ^ 5 + y ^ 5 := by
      rcases le_total x y with h | h
      · calc x ^ 2 * y ^ 3 ≤ y ^ 2 * y ^ 3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) (pow_nonneg hy 3)
          _ = y ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_left (pow_nonneg hx 5)
      · calc x ^ 2 * y ^ 3 ≤ x ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 3) (sq_nonneg x)
          _ = x ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_right (pow_nonneg hy 5)
    have h14 : x * y ^ 4 ≤ x ^ 5 + y ^ 5 := by
      rcases le_total x y with h | h
      · calc x * y ^ 4 ≤ y * y ^ 4 := mul_le_mul_of_nonneg_right h (pow_nonneg hy 4)
          _ = y ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_left (pow_nonneg hx 5)
      · calc x * y ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 4) hx
          _ = x ^ 5 := by ring
          _ ≤ x ^ 5 + y ^ 5 := le_add_of_nonneg_right (pow_nonneg hy 5)
    linarith
  have hx5 : x ^ 5 ≤ 32 * ‖a‖ ^ 5 + 32 * y ^ 5 := by
    have htri : x ≤ 2 * max ‖a‖ y := by
      calc x ≤ ‖a‖ + y := norm_add_le a b
        _ ≤ max ‖a‖ y + max ‖a‖ y := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖a‖ y := by ring
    have hp := pow_le_pow_left₀ hx htri 5
    rw [mul_pow] at hp
    have hm5 : (max ‖a‖ y) ^ 5 ≤ ‖a‖ ^ 5 + y ^ 5 := by
      rcases le_total ‖a‖ y with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) 5]
      · rw [max_eq_left h]; linarith [pow_nonneg hy 5]
    linarith only [hp, hm5, show (2 : ℝ) ^ 5 = 32 by norm_num]
  have hcomb : x ^ 5 + x ^ 4 * y + x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 + x * y ^ 4 + y ^ 5 ≤ 200 * (‖a‖ ^ 5 + y ^ 5) := by
    linarith only [hpoly, hx5, pow_nonneg (norm_nonneg a) 5, pow_nonneg hy 5]
  have hm := mul_le_mul habs hcomb hpoly_nn (norm_nonneg a)
  linarith only [hm, show ‖a‖ * (200 * (‖a‖ ^ 5 + y ^ 5)) = 200 * (‖a‖ ^ 6 + ‖a‖ * y ^ 5) by ring]

lemma norm_add_pow6_ge_sub_cross (a b : ℂ) :
    ‖a‖ ^ 6 + ‖b‖ ^ 6 ≤ ‖a + b‖ ^ 6 + 16 * (‖a‖ ^ 5 * ‖b‖ + ‖a‖ * ‖b‖ ^ 5) := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a + b‖ := by
    have h := abs_norm_sub_norm_le a (-b)
    simpa [sub_neg_eq_add, norm_neg] using h
  have h6 : (‖a‖ - ‖b‖) ^ 6 ≤ ‖a + b‖ ^ 6 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) h1 6
    have hev : |‖a‖ - ‖b‖| ^ 6 = (‖a‖ - ‖b‖) ^ 6 := by
      calc |‖a‖ - ‖b‖| ^ 6 = (|‖a‖ - ‖b‖| ^ 2) ^ 3 := by ring
        _ = ((‖a‖ - ‖b‖) ^ 2) ^ 3 := by rw [sq_abs]
        _ = (‖a‖ - ‖b‖) ^ 6 := by ring
    rwa [hev] at hp
  set u : ℝ := ‖a‖; set v : ℝ := ‖b‖
  have hu : 0 ≤ u := norm_nonneg _; have hv : 0 ≤ v := norm_nonneg _
  have hid : (u - v) ^ 6 + 16 * (u ^ 5 * v + u * v ^ 5) - (u ^ 6 + v ^ 6) =
      10 * u * v * (u ^ 2 - v ^ 2) ^ 2 + 15 * u ^ 2 * v ^ 2 * (u - v) ^ 2 + 30 * u ^ 3 * v ^ 3 := by ring
  have hnn : 0 ≤ 10 * u * v * (u ^ 2 - v ^ 2) ^ 2 + 15 * u ^ 2 * v ^ 2 * (u - v) ^ 2 + 30 * u ^ 3 * v ^ 3 := by positivity
  linarith only [h6, hid, hnn]

lemma L6_perturb_le (f g : SchwartzMap R3 ℂ) {B : ℝ} (hB : 0 < B)
    (hg6 : ∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6 ≤ B) {s : ℝ} (hs : 0 < s) :
    |(∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ 6) - (∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ 6)| ≤
      200 * (1 + s⁻¹ ^ 30 / 6) * (∫ y : R3, ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) +
      200 * (5 * s ^ 6 / 6) * B := by
  have hf_int : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume := (f.memLp 6 volume).integrable_norm_pow (by norm_num)
  have hg_int : Integrable (fun y : R3 => ‖(g : R3 → ℂ) y‖ ^ 6) volume := (g.memLp 6 volume).integrable_norm_pow (by norm_num)
  have hd_int : Integrable (fun y : R3 => ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
    ((f - g).memLp 6 volume).integrable_norm_pow (by norm_num)
  rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hrhs_int : Integrable (fun y : R3 =>
      200 * (1 + s⁻¹ ^ 30 / 6) * ‖((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 +
      200 * (5 * s ^ 6 / 6) * ‖(g : R3 → ℂ) y‖ ^ 6) volume :=
    (hd_int.const_mul _).add (hg_int.const_mul _)
  have hmono := integral_mono (hf_int.sub hg_int).norm hrhs_int fun y => by
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs]
    have hsplit : (f : R3 → ℂ) y = ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y + (g : R3 → ℂ) y := by
      change (f : R3 → ℂ) y = ((f : R3 → ℂ) y - (g : R3 → ℂ) y) + (g : R3 → ℂ) y; ring
    rw [hsplit]
    have h1 := norm_pow6_sub_le_cross (((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y) ((g : R3 → ℂ) y)
    have h2 := amgm_pow6_51 (norm_nonneg (((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y)) (norm_nonneg ((g : R3 → ℂ) y)) hs
    linarith only [h1, h2]
  rw [integral_add (hd_int.const_mul _) (hg_int.const_mul _), integral_const_mul, integral_const_mul] at hmono
  have hm := mul_le_mul_of_nonneg_left hg6 (by positivity : 0 ≤ 200 * (5 * s ^ 6 / 6))
  dsimp only [Pi.sub_apply] at hmono; linarith only [hmono, hm]

set_option maxHeartbeats 3000000 in
lemma weak_bubble_extraction (χ₀ : SchwartzMap R3 ℂ) (hχ₀ : 0 < h1NormSq χ₀)
    (E_b c : ℝ) (hEb : 0 < E_b) (hc : 0 < c) :
    ∃ η > (0 : ℝ), ∀ g : ℕ → SchwartzMap R3 ℂ,
      (∀ n, NLSCritical.energy (g n) ≤ E_b) →
      (∀ n, ∃ l : ℝ, 0 < l ∧ ∃ x : R3, ∃ t : ℝ,
        c ≤ ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (g n : R3 → ℂ) ξ *
          star (FourierTransform.fourier (fun z => ((Real.sqrt l : ℝ) : ℂ) * χ₀ (l • (z - x))) ξ))‖) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ φ : SchwartzMap R3 ℂ,
        ∃ l : ℕ → ℝ, ∃ x : ℕ → R3, ∃ t : ℕ → ℝ, ∃ ψ : ℕ → SchwartzMap R3 ℂ,
          (∀ n, 0 < l n ∧ ∀ y, (ψ n : R3 → ℂ) y =
            Ufree (-(t n)) (fun z => ((Real.sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) y) ∧
          ((∀ n, t n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ l n ^ 2 * t n) ∨
            (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, l n ^ 2 * t n ≤ -M)) ∧
          (η ≤ h1NormSq φ) ∧
          (∀ n, η ≤ NLSCritical.energy (ψ n)) ∧
          WbdSeq (fun n => g (k n) - ψ n) l x t (Real.sqrt η / 4) ∧
          (∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
            NLSCritical.energy (ψ n) + NLSCritical.energy ((g (k n) : R3 → ℂ) - (ψ n : R3 → ℂ)) ≤
              NLSCritical.energy (g (k n)) + ε) := by
  set H₀ : ℝ := h1NormSq χ₀
  set η : ℝ := c ^ 2 / (16 * H₀)
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun g hgE hpair => ?_⟩
  choose l₀ hl₀ x₀ t₀ hpair_lb using hpair
  -- Dichotomy on |l₀ n ^ 2 * t₀ n|: bounded subsequence vs diverges to ±∞
  by_cases hbdd : ∃ M : ℝ, 0 < M ∧ ∃ᶠ n in atTop, |l₀ n ^ 2 * t₀ n| ≤ M
  · -- =====================================================================
    -- CASE 1: Bounded l₀^2 * t₀ along a subsequence -> extract with τ n = 0!
    -- =====================================================================
    obtain ⟨M_t, hMt, hfreq⟩ := hbdd
    obtain ⟨k₁, hk₁_mono, hk₁_bdd⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hmem_Icc : ∀ n, l₀ (k₁ n) ^ 2 * t₀ (k₁ n) ∈ Icc (-M_t) M_t := fun n => abs_le.mp (hk₁_bdd n)
    obtain ⟨s₀, _hs₀, k₂, hk₂_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
    let k_base : ℕ → ℕ := k₁ ∘ k₂
    have hk_base_mono : StrictMono k_base := hk₁_mono.comp hk₂_mono
    -- Pull back g (k_base n) into frame (l₀ (k_base n), x₀ (k_base n), 0)!
    have hex_u : ∀ n, ∃ u : SchwartzMap R3 ℂ,
        (∀ z : R3, (u : R3 → ℂ) z = ((Real.sqrt (l₀ (k_base n))⁻¹ : ℝ) : ℂ) * g (k_base n) (x₀ (k_base n) + (l₀ (k_base n))⁻¹ • z)) ∧
        NLSCritical.energy (u : R3 → ℂ) = NLSCritical.energy (g (k_base n) : R3 → ℂ) ∧
        (∀ χ : SchwartzMap R3 ℂ, h1Inner u χ = W0Int (g (k_base n)) (l₀ (k_base n)) (x₀ (k_base n)) 0 χ) := fun n =>
      pull_back_schwartz (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n))
    choose u hu_apply hu_E hu_W using hex_u
    -- Show h1ToL2 (u n) = framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0!
    have hu_pull : ∀ n, h1ToL2 (u n) = framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0 := fun n => by
      apply Lp.ext
      filter_upwards [(memLp_h1_fourier (u n)).coeFn_toLp,
        (memLp_frame_pullback (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0).coeFn_toLp] with η h1 h2
      change (h1ToL2 (u n) : R3 → ℂ) η = (framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0 : R3 → ℂ) η
      dsimp only [h1ToL2, framePullL2]
      rw [h1, h2, schrodMult_zero, one_mul]
      have hlam := hl₀ (k_base n)
      obtain ⟨Bt, hBt⟩ := schwartz_rescale_translate (g (k_base n)) (inv_pos.mpr hlam) (-(l₀ (k_base n) • x₀ (k_base n)))
      have hu_eq : u n = Bt := by
        ext z; rw [hu_apply n z, hBt z]; congr 2
        rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, add_comm]
      rw [hu_eq, fourier_rescale_translate (g (k_base n)) Bt (inv_pos.mpr hlam) (-(l₀ (k_base n) • x₀ (k_base n))) hBt η, inv_inv]
      have hin : -inner ℝ (-(l₀ (k_base n) • x₀ (k_base n))) η = inner ℝ (x₀ (k_base n)) (l₀ (k_base n) • η) := by
        rw [inner_neg_left, neg_neg, inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [hin]; ring
    have hu_L2_bd : ∀ n, ‖h1ToL2 (u n)‖ ≤ Real.sqrt E_b := fun n => by
      have h1 : ‖h1ToL2 (u n)‖ ^ 2 ≤ E_b := by
        rw [h1ToL2_norm_sq (u n)]; unfold h1NormSq
        exact (plancherel_kinetic_le_energy_lp (u n)).trans (hu_E n ▸ hgE (k_base n))
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt h1
    -- Define w₀ = schrodMultL2 (-s₀) (h1ToL2 χ₀) with ‖w₀‖ = √H₀
    let w₀ : L2R3 := schrodMultL2 (-s₀) (h1ToL2 χ₀)
    have hw₀_norm : ‖w₀‖ = Real.sqrt H₀ := by
      have h1 : ‖w₀‖ = ‖h1ToL2 χ₀‖ := (schrodMultL2 (-s₀)).norm_map _
      rw [h1, ← Real.sqrt_sq (norm_nonneg _), h1ToL2_norm_sq χ₀]
    -- Show ‖⟪w₀, h1ToL2 (u n)⟫‖ →≥ c (in fact liminf ≥ c, so eventually ≥ c/2!)
    have hpairing_lim : ∀ n, ‖@inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀)) (h1ToL2 (u n))‖ ≥ c := fun n => by
      have h1 := hpair_lb (k_base n)
      have heq : @inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀)) (h1ToL2 (u n)) =
          @inner ℂ L2R3 _ (h1ToL2 χ₀) (framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) (t₀ (k_base n))) := by
        rw [inner_schrodMultL2, neg_neg, hu_pull n]
        congr 1; apply Lp.ext
        filter_upwards [schrodMultL2_coeFn (l₀ (k_base n) ^ 2 * t₀ (k_base n)) (framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0),
          (memLp_frame_pullback (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) 0).coeFn_toLp,
          (memLp_frame_pullback (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) (t₀ (k_base n))).coeFn_toLp] with η h1 h2 h3
        change (schrodMultL2 _ _ : R3 → ℂ) η = (framePullL2 _ _ _ _ : R3 → ℂ) η
        rw [h1]; dsimp only [framePullL2]; rw [h2, h3, schrodMult_zero, one_mul]
        have hsm : schrodMult (l₀ (k_base n) ^ 2 * t₀ (k_base n)) η = schrodMult (t₀ (k_base n)) (l₀ (k_base n) • η) := by
          unfold schrodMult; rw [norm_smul, Real.norm_of_nonneg (hl₀ (k_base n)).le, mul_pow]; congr 1; push_cast; ring
        rw [hsm]; simp only [Circle.smul_def, smul_eq_mul]; ring
      rw [heq, framePullL2_inner_h1ToL2]; exact h1
    have hwn_tendsto : Tendsto (fun n => ‖schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀) - w₀‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => ∫ η : R3, ‖(schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
          (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)‖ ^ 2) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _η : R3, (0 : ℝ) by simp]
        refine tendsto_integral_of_dominated_convergence (fun η => 4 * (‖η‖ ^ 2 * ‖FourierTransform.fourier (χ₀ : R3 → ℂ) η‖ ^ 2)) ?_
          ((freq_kin_integrable χ₀).const_mul 4) ?_ ?_
        · intro n
          have hF : ∀ η, FourierTransform.fourier (χ₀ : R3 → ℂ) η = (FourierTransform.fourier χ₀ : SchwartzMap R3 ℂ) η :=
            fun η => (congrFun (SchwartzMap.fourier_coe χ₀) η).symm
          simp_rw [hF]
          exact ((((continuous_schrodMult _).sub (continuous_schrodMult _)).mul
            ((Complex.continuous_ofReal.comp continuous_norm).mul (FourierTransform.fourier χ₀).continuous)).norm.pow 2).aestronglyMeasurable
        · intro n; refine of_forall fun η => ?_
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow, mul_pow]
          have h1 : ‖schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η‖ ≤ 2 := by
            calc _ ≤ ‖schrodMult _ η‖ + ‖schrodMult (-s₀) η‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_schrodMult, norm_schrodMult]; norm_num
          have h2 : ‖schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η‖ ^ 2 ≤ 4 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h1 2; linarith
          have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ ‖η‖ ^ 2 * ‖FourierTransform.fourier (χ₀ : R3 → ℂ) η‖ ^ 2)
          linarith only [hm]
        · refine of_forall fun η => ?_
          have hsm_lim : Tendsto (fun n => schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η) atTop (𝓝 (schrodMult (-s₀) η)) := by
            unfold schrodMult
            exact (Complex.continuous_exp.tendsto _).comp
              (((Complex.continuous_ofReal.tendsto _).comp (((tendsto_const_nhds.mul hs_lim.neg).mul tendsto_const_nhds).neg)).mul_const Complex.I)
          have h0 := (((hsm_lim.sub (tendsto_const_nhds (x := schrodMult (-s₀) η))).mul_const (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)).norm.pow 2)
          simpa only [sub_self, zero_mul, norm_zero, zero_pow two_ne_zero] using h0
      have hnorm_sq : ∀ n, ‖schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀) - w₀‖ ^ 2 =
          ∫ η : R3, ‖(schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
            (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)‖ ^ 2 := fun n => by
        have h1 := Lp.norm_def (schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀) - w₀)
        have hae : ((schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀) - w₀ : L2R3) : R3 → ℂ) =ᵐ[volume]
            fun η => (schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
              (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η) := by
          filter_upwards [Lp.coeFn_sub (schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀)) w₀,
            schrodMultL2_coeFn (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀),
            schrodMultL2_coeFn (-s₀) (h1ToL2 χ₀), (memLp_h1_fourier χ₀).coeFn_toLp] with η hsub h1' h2' h3'
          rw [hsub, Pi.sub_apply, h1', h2']; change _ * (h1ToL2 χ₀ : R3 → ℂ) η - _ * (h1ToL2 χ₀ : R3 → ℂ) η = _
          dsimp only [h1ToL2]; rw [h3']; ring
        have hint : Integrable (fun η : R3 => ‖(schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
            (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)‖ ^ 2) volume :=
          ((Lp.memLp (schrodMultL2 (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) (h1ToL2 χ₀) - w₀)).norm.integrable_sq).congr
            (by filter_upwards [hae] with η hη; rw [hη])
        rw [h1, eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        have hli : ∫⁻ η : R3, ‖(schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
            (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal (∫ η : R3, ‖(schrodMult (-(l₀ (k_base n) ^ 2 * t₀ (k_base n))) η - schrodMult (-s₀) η) *
              (((‖η‖ : ℝ) : ℂ) * FourierTransform.fourier (χ₀ : R3 → ℂ) η)‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (of_forall fun _ => sq_nonneg _)]
          refine lintegral_congr fun η => ?_
          rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        rw [hli, ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num), toReal_ofReal (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n => ?_
      dsimp only [Function.comp_apply]; rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
    -- Weak sequential compactness on h1ToL2 (u n)!
    obtain ⟨sub, vstar, hsub_mono, hvstar_bd, hvstar_lim⟩ :=
      hilbert_weak_subseq (fun n => h1ToL2 (u n)) (Real.sqrt_pos.mpr hEb) hu_L2_bd w₀
    -- Lower bound ‖vstar‖ ≥ c / √H₀ (in fact c ≤ ‖⟪w₀, vstar⟫‖ → 4 * η ≤ ‖vstar‖^2!)
    have hvstar_lb : c ≤ ‖@inner ℂ L2R3 _ w₀ vstar‖ := by
      have h1 := ((hvstar_lim w₀).norm)
      have h2 := (hwn_tendsto.comp hsub_mono.tendsto_atTop).const_mul (Real.sqrt E_b)
      rw [mul_zero] at h2
      have h3 := h1.add h2; rw [add_zero] at h3
      refine ge_of_tendsto h3 (of_forall fun n => ?_)
      have hdiff : ‖@inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀)) (h1ToL2 (u (sub n)))‖ ≤
          ‖@inner ℂ L2R3 _ w₀ (h1ToL2 (u (sub n)))‖ + Real.sqrt E_b * ‖schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀) - w₀‖ := by
        have htri : ‖@inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀)) (h1ToL2 (u (sub n)))‖ ≤
            ‖@inner ℂ L2R3 _ w₀ (h1ToL2 (u (sub n)))‖ +
            ‖@inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀) - w₀) (h1ToL2 (u (sub n)))‖ := by
          rw [inner_sub_left]; simpa [add_sub_cancel] using norm_add_le (@inner ℂ L2R3 _ w₀ (h1ToL2 (u (sub n))))
            (@inner ℂ L2R3 _ (schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀)) (h1ToL2 (u (sub n))) - @inner ℂ L2R3 _ w₀ (h1ToL2 (u (sub n))))
        have hcs := (norm_inner_le_norm (𝕜 := ℂ) (schrodMultL2 (-(l₀ (k_base (sub n)) ^ 2 * t₀ (k_base (sub n)))) (h1ToL2 χ₀) - w₀) (h1ToL2 (u (sub n)))).trans
          (mul_le_mul_of_nonneg_left (hu_L2_bd (sub n)) (norm_nonneg _))
        linarith only [htri, hcs]
      exact (hpairing_lim (sub n)).trans hdiff
    have hvstar_norm_sq : 16 * η ≤ ‖vstar‖ ^ 2 := by
      have hcs : c ≤ Real.sqrt H₀ * ‖vstar‖ := by
        calc c ≤ ‖@inner ℂ L2R3 _ w₀ vstar‖ := hvstar_lb
          _ ≤ ‖w₀‖ * ‖vstar‖ := norm_inner_le_norm w₀ vstar
          _ = Real.sqrt H₀ * ‖vstar‖ := by rw [hw₀_norm]
      have hsq := pow_le_pow_left₀ hc.le hcs 2
      rw [mul_pow, Real.sq_sqrt hχ₀.le] at hsq
      dsimp only [η]
      rw [show 16 * (c ^ 2 / (16 * H₀)) = c ^ 2 / H₀ by field_simp [hχ₀.ne']]
      exact (div_le_iff₀ hχ₀).mpr (by linarith only [hsq])
    have hvstar_pos : 0 < ‖vstar‖ := by
      have h1 : 0 < ‖vstar‖ ^ 2 := by linarith only [hvstar_norm_sq, hη]
      by_contra h0; push Not at h0
      have h2 : ‖vstar‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h2, zero_pow two_ne_zero] at h1; linarith
    -- Choose σ, Δ_kin, δ_fix, φ_fix, R, K_L2, δ_rel, then φ₀ and φ = (1 - σ) • φ₀!
    set σ : ℝ := min (1 / 8 : ℝ) (Real.sqrt η / (16 * (‖vstar‖ + 1)))
    have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
    have hσ_le : σ ≤ 1 / 8 := min_le_left _ _
    set Δ_kin : ℝ := Real.pi ^ 2 * σ * ‖vstar‖ ^ 2
    have hΔ_pos : 0 < Δ_kin := by positivity
    -- Pick B_L6 bound for any φ' with ‖h1ToL2 φ' - vstar‖ ≤ 1
    set C_sob : ℝ := 4096 * (4 * Real.pi ^ 2) ^ 3
    have hCsob_pos : 0 < C_sob := by positivity
    set B_L6 : ℝ := 2048 * (6 * E_b + C_sob * (‖vstar‖ + 1) ^ 6) + 1
    have hBL6_pos : 0 < B_L6 := by positivity
    set s_p : ℝ := (Δ_kin / (2000 * B_L6)) ^ (1 / 6 : ℝ)
    have hsp_pos : 0 < s_p := by positivity
    have hsp6 : 200 * (5 * s_p ^ 6 / 6) * B_L6 = Δ_kin / 12 := by
      dsimp only [s_p]; rw [← Real.rpow_natCast ((Δ_kin / (2000 * B_L6)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [hBL6_pos.ne']; ring
    set K_p : ℝ := 200 * (1 + s_p⁻¹ ^ 30 / 6) * C_sob + 1
    have hKp_pos : 0 < K_p := by positivity
    set δ_p : ℝ := (Δ_kin / (768 * K_p)) ^ (1 / 6 : ℝ)
    have hδp_pos : 0 < δ_p := by positivity
    set δ_fix : ℝ := min (min (min 1 (σ * ‖vstar‖ / 8)) (Real.sqrt η / 16)) δ_p
    have hδfix_pos : 0 < δ_fix := lt_min (lt_min (lt_min one_pos (by positivity)) (by positivity)) hδp_pos
    -- Fix φ_fix!
    obtain ⟨φ_fix, _hφfix_supp, hφfix_dist⟩ := density_compact_fourier_in_L2 vstar hδfix_pos
    -- Choose R > 0 large so exterior L^6 error of φ_fix on B_R^c is < Δ_kin / 4!
    set E_w : ℝ := 64 * (E_b + (2 * Real.pi ^ 2 * (‖vstar‖ + 1) ^ 2 + (1 / 6 : ℝ) * C_sob * (‖vstar‖ + 1) ^ 6)) + 1
    have hEw_pos : 0 < E_w := by positivity
    set s_out : ℝ := (Δ_kin / (40000 * E_w)) ^ (1 / 6 : ℝ)
    have hsout_pos : 0 < s_out := by positivity
    have hsout6 : (401 / 6 : ℝ) * (5 * s_out ^ 6 / 6) * (6 * E_w) ≤ Δ_kin / 8 := by
      dsimp only [s_out]; rw [← Real.rpow_natCast ((Δ_kin / (40000 * E_w)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num; have : (401 / 6 : ℝ) * (5 * (Δ_kin / (40000 * E_w)) / 6) * (6 * E_w) = 401 / 48000 * Δ_kin := by
        field_simp [hEw_pos.ne']; ring
      linarith only [this, hΔ_pos]
    set K_out : ℝ := (401 / 6 : ℝ) * (1 + s_out⁻¹ ^ 30 / 6) + 1
    have hKout_pos : 0 < K_out := by positivity
    have hφfix6_int : Integrable (fun z : R3 => ‖(φ_fix : R3 → ℂ) z‖ ^ 6) volume := (φ_fix.memLp 6 volume).integrable_norm_pow (by norm_num)
    have htail : Tendsto (fun R : ℝ => ∫ z : R3, Set.indicator (Metric.closedBall (0 : R3) R)ᶜ (fun z => ‖(φ_fix : R3 → ℂ) z‖ ^ 6) z) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _z : R3, (0 : ℝ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖(φ_fix : R3 → ℂ) z‖ ^ 6) ?_ ?_ hφfix6_int ?_
      · exact Eventually.of_forall fun R => hφfix6_int.aestronglyMeasurable.indicator measurableSet_closedBall.compl
      · exact Eventually.of_forall fun R => of_forall fun z => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
          by_cases h : z ∈ (Metric.closedBall (0 : R3) R)ᶜ <;> simp [h]
      · exact of_forall fun z => tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop ‖z‖] with R hR
          rw [Set.indicator_of_notMem]; simp [Metric.mem_closedBall, dist_zero_right, hR.le])
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨R₀, hR₀⟩ := htail (Δ_kin / (8 * K_out)) (by positivity)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hR_tail : ∫ z in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ_fix : R3 → ℂ) z‖ ^ 6 < Δ_kin / (8 * K_out) := by
      have h1 := hR₀ R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _),
        integral_indicator measurableSet_closedBall.compl] at h1
      exact h1
    -- Interior Young parameters for FIXED φ_fix on B_R!
    obtain ⟨Mφ, hMφ⟩ := φ_fix.decay' 0 0
    have hMφ_nn : 0 ≤ Mφ := by have h := hMφ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact le_trans (norm_nonneg _) h
    set Mφ1 : ℝ := Mφ + 1
    have hMφ1_pos : 0 < Mφ1 := by positivity
    set Iφ10 : ℝ := ∫ z : R3, ‖(φ_fix : R3 → ℂ) z‖ ^ 10
    have hIφ10_nn : 0 ≤ Iφ10 := integral_nonneg fun _ => by positivity
    have hφ10_int : Integrable (fun z : R3 => ‖(φ_fix : R3 → ℂ) z‖ ^ 10) volume := (φ_fix.memLp 10 volume).integrable_norm_pow (by norm_num)
    set c_in1 : ℝ := Δ_kin / (208 * (Iφ10 + 1))
    have hci1_pos : 0 < c_in1 := by positivity
    set c_in2 : ℝ := (Δ_kin / (1248 * Mφ1 * E_w)) ^ (1 / 4 : ℝ)
    have hci2_pos : 0 < c_in2 := by positivity
    set K_L2 : ℝ := 13 * (1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4)) + 1
    have hKL2_pos : 0 < K_L2 := by positivity
    -- Obtain δ_rel from quantitative_rellich_ball_L2 for FIXED (E_w, R, Δ_kin / (8 * K_L2))!
    obtain ⟨δ_rel, hδrel_pos, hrellich⟩ := quantitative_rellich_ball_L2 E_w R (Δ_kin / (8 * K_L2)) hEw_pos hR_pos (by positivity)
    -- NOW choose φ₀ with compactly supported 𝓕 φ₀ and ‖h1ToL2 φ₀ - vstar‖ < min δ_fix (δ_rel / 2)!
    obtain ⟨φ₀, hφ₀_supp, hφ₀_dist⟩ := density_compact_fourier_in_L2 vstar (lt_min hδfix_pos (by positivity : 0 < δ_rel / 2))
    have hφ₀_fix : ‖h1ToL2 φ₀ - vstar‖ < δ_fix := lt_of_lt_of_le hφ₀_dist (min_le_left _ _)
    have hφ₀_rel : ‖h1ToL2 φ₀ - vstar‖ < δ_rel / 2 := lt_of_lt_of_le hφ₀_dist (min_le_right _ _)
    -- Define φ := ((1 - σ : ℝ) : ℂ) • φ₀!
    let φ : SchwartzMap R3 ℂ := ((1 - σ : ℝ) : ℂ) • φ₀
    have hφ_supp : HasCompactSupport (FourierTransform.fourier (φ : R3 → ℂ)) := by
      have heq : FourierTransform.fourier (φ : R3 → ℂ) = fun ξ => ((1 - σ : ℝ) : ℂ) * FourierTransform.fourier (φ₀ : R3 → ℂ) ξ :=
        funext fun ξ => fourier_schwartz_smul ((1 - σ : ℝ) : ℂ) φ₀ ξ
      rw [heq]; exact hφ₀_supp.mul_left
    -- Build profiles ψ n for frame (l n, x n, 0) along k = k_base ∘ sub!
    let K : ℕ → ℕ := k_base ∘ sub
    have hK_mono : StrictMono K := hk_base_mono.comp hsub_mono
    let l : ℕ → ℝ := fun n => l₀ (K n)
    let x : ℕ → R3 := fun n => x₀ (K n)
    let t : ℕ → ℝ := fun _ => 0
    have hex_ψ : ∀ n, ∃ ψn : SchwartzMap R3 ℂ, ∀ y : R3, (ψn : R3 → ℂ) y =
        Ufree (-(t n)) (fun z => ((Real.sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) y := fun n =>
      construct_profile_schwartz φ hφ_supp (hl₀ (K n)) (x n) (t n)
    choose ψ hψ_spec using hex_ψ
    -- Check η ≤ h1NormSq φ and ∀ n, η ≤ energy (ψ n)
    have hφ₀_norm_lo : (3 / 4 : ℝ) * ‖vstar‖ ≤ ‖h1ToL2 φ₀‖ := by
      have h1 : δ_fix ≤ σ * ‖vstar‖ / 8 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
      have h2 : ‖h1ToL2 φ₀ - vstar‖ ≤ ‖vstar‖ / 4 := by nlinarith only [hφ₀_fix, h1, hσ_le, hvstar_pos]
      have htri : ‖vstar‖ - ‖h1ToL2 φ₀‖ ≤ ‖h1ToL2 φ₀ - vstar‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le vstar (h1ToL2 φ₀)
      linarith only [h2, htri]
    have hφ₀_norm_hi : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + 1 := by
      have h1 : δ_fix ≤ 1 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)
      have htri : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + ‖h1ToL2 φ₀ - vstar‖ := by
        simpa [add_sub_cancel] using norm_add_le vstar (h1ToL2 φ₀ - vstar)
      linarith only [htri, hφ₀_fix, h1]
    have hφ_h1_lb : η ≤ h1NormSq φ := by
      rw [← h1ToL2_norm_sq φ]
      have h1 : ‖h1ToL2 φ‖ = (1 - σ) * ‖h1ToL2 φ₀‖ := by
        dsimp only [φ]; rw [h1ToL2_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h1, mul_pow]
      have h1σ : (7 / 8 : ℝ) ^ 2 ≤ (1 - σ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hlo2 : (9 / 16 : ℝ) * ‖vstar‖ ^ 2 ≤ ‖h1ToL2 φ₀‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hφ₀_norm_lo 2; rw [mul_pow] at this; norm_num at this; linarith
      have hm := mul_le_mul h1σ hlo2 (by positivity) (by positivity)
      nlinarith only [hm, hvstar_norm_sq, hη]
    have hψ_E_lb : ∀ n, η ≤ NLSCritical.energy (ψ n) := fun n => by
      rw [energy_eq_h1_plus_L6 (ψ n), h1NormSq_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n)]
      have h6nn : 0 ≤ ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6 := integral_nonneg fun _ => by positivity
      have hpi : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith only [hφ_h1_lb, h6nn, hpi, hη]
    -- Check WbdSeq (g ∘ K - ψ) l x t (√η / 4)
    have hv_φ_dist : ‖vstar - h1ToL2 φ‖ < Real.sqrt η / 4 := by
      have hsub : vstar - h1ToL2 φ = (vstar - h1ToL2 φ₀) + ((σ : ℂ) • h1ToL2 φ₀) := by
        dsimp only [φ]; rw [h1ToL2_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub]
      have htri := norm_add_le (vstar - h1ToL2 φ₀) ((σ : ℂ) • h1ToL2 φ₀)
      rw [norm_sub_rev, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at htri
      have h1 : ‖h1ToL2 φ₀ - vstar‖ < Real.sqrt η / 16 := lt_of_lt_of_le hφ₀_fix (le_trans (min_le_left _ _) (min_le_right _ _))
      have h2 : σ * ‖h1ToL2 φ₀‖ ≤ Real.sqrt η / 16 := by
        have hσ_r : σ ≤ Real.sqrt η / (16 * (‖vstar‖ + 1)) := min_le_right _ _
        calc σ * ‖h1ToL2 φ₀‖ ≤ (Real.sqrt η / (16 * (‖vstar‖ + 1))) * (‖vstar‖ + 1) :=
              mul_le_mul hσ_r hφ₀_norm_hi (norm_nonneg _) (by positivity)
          _ = Real.sqrt η / 16 := by field_simp [show ‖vstar‖ + 1 ≠ 0 by positivity]
      have hsr_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      linarith only [htri, h1, h2, hsr_pos]
    have hWbd_rem : WbdSeq (fun n => g (K n) - ψ n) l x t (Real.sqrt η / 4) := by
      set ρ' : ℝ := (‖vstar - h1ToL2 φ‖ + Real.sqrt η / 4) / 2
      have hρ'_lt : ρ' < Real.sqrt η / 4 := by dsimp only [ρ']; linarith
      have hρ'_gt : ‖vstar - h1ToL2 φ‖ < ρ' := by dsimp only [ρ']; linarith
      refine ⟨ρ', hρ'_lt, fun χ => ?_⟩
      have hlim : Tendsto (fun n => W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ) atTop
          (𝓝 ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)) := by
        have h1 : Tendsto (fun n => @inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 (u (sub n))) - @inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 φ)) atTop
            (𝓝 (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ))) := by rw [inner_sub_right]; exact (hvstar_lim (h1ToL2 χ)).sub tendsto_const_nhds
        have h2 := (Complex.continuous_re.tendsto _).comp h1
        refine h2.congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [← framePullL2_inner_re (g (K n) - ψ n) χ (hl₀ (K n)) (x n) (t n),
          framePullL2_sub (g (K n)) (ψ n) (hl₀ (K n)) (x n) (t n),
          framePullL2_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n),
          inner_sub_right, hu_pull (sub n)]
        rfl
      rcases eq_or_lt_of_le (h1NormSq_nonneg χ) with hχ0 | hχ_pos
      · have hL2_0 : h1ToL2 χ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [h1ToL2_norm_sq χ, ← hχ0]))
        refine ⟨0, fun n _ => ?_⟩
        rw [← framePullL2_inner_re (g (K n) - ψ n) χ (hl₀ (K n)) (x n) (t n), hL2_0, inner_zero_left,
          Complex.zero_re, abs_zero, ← hχ0, Real.sqrt_zero, mul_zero]
      · have hgap : 0 < (ρ' - ‖vstar - h1ToL2 φ‖) * Real.sqrt (h1NormSq χ) :=
          mul_pos (by linarith) (Real.sqrt_pos.mpr hχ_pos)
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨N₀, hN₀⟩ := hlim ((ρ' - ‖vstar - h1ToL2 φ‖) * Real.sqrt (h1NormSq χ)) hgap
        refine ⟨N₀, fun n hn => ?_⟩
        have h1 := hN₀ n hn; rw [Real.dist_eq] at h1
        have hcs : |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| ≤ ‖vstar - h1ToL2 φ‖ * Real.sqrt (h1NormSq χ) := by
          calc _ ≤ ‖@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖h1ToL2 χ‖ * ‖vstar - h1ToL2 φ‖ := norm_inner_le_norm _ _
            _ = ‖vstar - h1ToL2 φ‖ * Real.sqrt (h1NormSq χ) := by
              rw [mul_comm, ← Real.sqrt_sq (norm_nonneg (h1ToL2 χ)), h1ToL2_norm_sq χ]
        have htri : |W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ| ≤
            |W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| +
            |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| := by
          simpa [sub_add_cancel] using abs_add_le (W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)
            ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)
        linarith only [htri, h1, hcs]
    -- Check sharp energy drop: energy(ψ n) + energy(g(K n) - ψ n) ≤ energy(g(K n)) for all large n!
    -- Pull back to u (sub n): energy(ψ n) = energy(φ), energy(g(K n) - ψ n) = energy(u (sub n) - φ), energy(g(K n)) = energy(u (sub n))!
    have hE_pull : ∀ n, NLSCritical.energy (ψ n) = NLSCritical.energy (φ : R3 → ℂ) ∧
        NLSCritical.energy ((g (K n) : R3 → ℂ) - (ψ n : R3 → ℂ)) = NLSCritical.energy ((u (sub n) - φ : SchwartzMap R3 ℂ) : R3 → ℂ) ∧
        NLSCritical.energy (g (K n)) = NLSCritical.energy (u (sub n)) := fun n => by
      have hψ_z : ∀ y, (ψ n : R3 → ℂ) y = ((Real.sqrt (l n) : ℝ) : ℂ) * φ (l n • (y - x n)) := fun y => by
        obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ (hl₀ (K n)) (x n)
        have h1 := hψ_spec n y
        dsimp only [t] at h1; rw [neg_zero] at h1
        have hφ_eq : (fun z => ((Real.sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) = (φ_sc : R3 → ℂ) :=
          funext fun z => (hφ_sc z).symm
        rw [hφ_eq] at h1; unfold Ufree at h1; rw [h1, U_zero_eq_self φ_sc y, hφ_sc y]
      have hEψ : NLSCritical.energy (ψ n) = NLSCritical.energy (φ : R3 → ℂ) := by
        rw [energy_eq_h1_plus_L6 (ψ n), energy_eq_h1_plus_L6 φ,
          h1NormSq_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n),
          L6_profile_eq_scaled φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n)]
        dsimp only [t]; rw [mul_zero, neg_zero]
        congr 2; rw [schrodFun_of_memLp 0 (φ.memLp 2 volume), schrodL2_zero]
        refine integral_congr_ae ?_; filter_upwards [(φ.memLp 2 volume).coeFn_toLp] with z hz; rw [hz]
      have hErem : NLSCritical.energy ((g (K n) : R3 → ℂ) - (ψ n : R3 → ℂ)) =
          NLSCritical.energy ((u (sub n) - φ : SchwartzMap R3 ℂ) : R3 → ℂ) := by
        obtain ⟨Bt, hBt_apply, hBt_E, _⟩ := pull_back_schwartz (g (K n) - ψ n) (hl₀ (K n)) (x n)
        have hBt_eq : Bt = u (sub n) - φ := by
          ext z; rw [hBt_apply z]
          change ((Real.sqrt (l n)⁻¹ : ℝ) : ℂ) * ((g (K n) : R3 → ℂ) (x n + (l n)⁻¹ • z) - (ψ n : R3 → ℂ) (x n + (l n)⁻¹ • z)) =
            (u (sub n) : R3 → ℂ) z - (φ : R3 → ℂ) z
          rw [hψ_z, hu_apply (sub n) z]
          have harg : l n • (x n + (l n)⁻¹ • z - x n) = z := by
            rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (hl₀ (K n)).ne', one_smul]
          have hsr : Real.sqrt (l n)⁻¹ * Real.sqrt (l n) = 1 := by
            rw [Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hl₀ (K n))).ne']
          rw [harg, mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hsr, Complex.ofReal_one, one_mul]; rfl
        rw [← hBt_eq, hBt_E]; rfl
      exact ⟨hEψ, hErem, (hu_E (sub n)).symm⟩
    -- Define w n := u (sub n) - φ₀; show energy(w n) ≤ E_w and WbdSeq w 1 0 0 δ_rel!
    let w : ℕ → SchwartzMap R3 ℂ := fun n => u (sub n) - φ₀
    have hw_E : ∀ n, NLSCritical.energy (w n) ≤ E_w := fun n => by
      have h1 := energy_sub_le_64 (u (sub n)) φ₀
      have huE : NLSCritical.energy (u (sub n)) ≤ E_b := by rw [hu_E (sub n)]; exact hgE (K n)
      have hφ₀E : NLSCritical.energy (φ₀ : R3 → ℂ) ≤ 2 * Real.pi ^ 2 * (‖vstar‖ + 1) ^ 2 + (1 / 6 : ℝ) * C_sob * (‖vstar‖ + 1) ^ 6 := by
        rw [energy_eq_h1_plus_L6 φ₀]
        have hh1 : h1NormSq φ₀ ≤ (‖vstar‖ + 1) ^ 2 := by
          rw [← h1ToL2_norm_sq φ₀]; exact pow_le_pow_left₀ (norm_nonneg _) hφ₀_norm_hi 2
        have hL6 : ∫ y : R3, ‖(φ₀ : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by
          refine (sobolev_L6_le_h1NormSq φ₀).trans ?_
          have h3 := pow_le_pow_left₀ (h1NormSq_nonneg φ₀) hh1 3
          have heq : ((‖vstar‖ + 1) ^ 2) ^ 3 = (‖vstar‖ + 1) ^ 6 := by ring
          rw [heq] at h3; dsimp only [C_sob]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
        have hpi : 0 ≤ 2 * Real.pi ^ 2 := by positivity
        nlinarith only [hh1, hL6, hpi]
      dsimp only [w, E_w]; linarith only [h1, huE, hφ₀E]
    have hw_Wbd : WbdSeq w (fun _ => 1) (fun _ => 0) (fun _ => 0) δ_rel := by
      set ρ_w : ℝ := (‖vstar - h1ToL2 φ₀‖ + δ_rel) / 2
      have hφ₀_rel' : ‖vstar - h1ToL2 φ₀‖ < δ_rel / 2 := by rwa [norm_sub_rev]
      have hρw_lt : ρ_w < δ_rel := by dsimp only [ρ_w]; linarith only [hφ₀_rel', hδrel_pos]
      have hρw_gt : ‖vstar - h1ToL2 φ₀‖ < ρ_w := by dsimp only [ρ_w]; linarith only [hφ₀_rel', hδrel_pos]
      refine ⟨ρ_w, hρw_lt, fun χ => ?_⟩
      have hW0_eq : ∀ n, W0Int (w n) 1 0 0 χ = (@inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 (w n))).re := fun n => by
        rw [h1ToL2_inner_re (w n) χ]
        unfold W0Int h1Inner
        have hχ_id : (fun z : R3 => ((Real.sqrt 1 : ℝ) : ℂ) * χ ((1 : ℝ) • (z - 0))) = (χ : R3 → ℂ) := by ext z; simp
        rw [hχ_id]; simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
      have hlim : Tendsto (fun n => W0Int (w n) 1 0 0 χ) atTop (𝓝 ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re)) := by
        have h0 : Tendsto (fun n => @inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 (u (sub n))) - @inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 φ₀)) atTop
            (𝓝 (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀))) := by rw [inner_sub_right]; exact (hvstar_lim (h1ToL2 χ)).sub tendsto_const_nhds
        have h1 := (Complex.continuous_re.tendsto _).comp h0
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_apply, w]; rw [hW0_eq n, h1ToL2_sub, inner_sub_right]
      rcases eq_or_lt_of_le (h1NormSq_nonneg χ) with hχ0 | hχ_pos
      · have hL2_0 : h1ToL2 χ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [h1ToL2_norm_sq χ, ← hχ0]))
        refine ⟨0, fun n _ => ?_⟩
        rw [hW0_eq n, hL2_0, inner_zero_left, Complex.zero_re, abs_zero, ← hχ0, Real.sqrt_zero, mul_zero]
      · have hgap : 0 < (ρ_w - ‖vstar - h1ToL2 φ₀‖) * Real.sqrt (h1NormSq χ) := mul_pos (by linarith) (Real.sqrt_pos.mpr hχ_pos)
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨N₀, hN₀⟩ := hlim ((ρ_w - ‖vstar - h1ToL2 φ₀‖) * Real.sqrt (h1NormSq χ)) hgap
        refine ⟨N₀, fun n hn => ?_⟩
        have h1 := hN₀ n hn; rw [Real.dist_eq] at h1
        have hcs : |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re| ≤ ‖vstar - h1ToL2 φ₀‖ * Real.sqrt (h1NormSq χ) := by
          calc _ ≤ ‖@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖h1ToL2 χ‖ * ‖vstar - h1ToL2 φ₀‖ := norm_inner_le_norm _ _
            _ = ‖vstar - h1ToL2 φ₀‖ * Real.sqrt (h1NormSq χ) := by
              rw [mul_comm, ← Real.sqrt_sq (norm_nonneg (h1ToL2 χ)), h1ToL2_norm_sq χ]
        have htri : |W0Int (w n) 1 0 0 χ| ≤ |W0Int (w n) 1 0 0 χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re| +
            |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re| := by
          simpa [sub_add_cancel] using abs_add_le (W0Int (w n) 1 0 0 χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re)
            ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ₀)).re)
        linarith only [htri, h1, hcs]
    -- Apply quantitative_rellich_ball_L2 to w!
    obtain ⟨N_rel, hN_rel⟩ := hrellich w hw_E hw_Wbd
    -- Kinetic drop: 4 * π^2 * Re⟨vstar - h1ToL2 φ, h1ToL2 φ⟩ ≥ (3 / 2) * Δ_kin!
    have hkin_lim : Tendsto (fun n => 4 * Real.pi ^ 2 * h1Inner (u (sub n) - φ) φ) atTop
        (𝓝 (4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ)).re)) := by
      have h0 : Tendsto (fun n => @inner ℂ L2R3 _ (h1ToL2 φ) (h1ToL2 (u (sub n))) - @inner ℂ L2R3 _ (h1ToL2 φ) (h1ToL2 φ)) atTop
          (𝓝 (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ))) := by rw [inner_sub_right]; exact (hvstar_lim (h1ToL2 φ)).sub tendsto_const_nhds
      have h1 := ((Complex.continuous_re.tendsto _).comp h0).const_mul (4 * Real.pi ^ 2)
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]; rw [← h1ToL2_inner_re (u (sub n) - φ) φ, h1ToL2_sub, inner_sub_right]
    have hkin_pos : (5 / 4 : ℝ) * Δ_kin ≤ 4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ)).re := by
      have hsub : vstar - h1ToL2 φ = (vstar - h1ToL2 φ₀) + ((σ : ℂ) • h1ToL2 φ₀) := by
        dsimp only [φ]; rw [h1ToL2_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub, inner_add_right, inner_smul_right]
      dsimp only [φ]; rw [h1ToL2_smul, inner_smul_left, inner_smul_left, Complex.conj_ofReal]
      have hself : (@inner ℂ L2R3 _ (h1ToL2 φ₀) (h1ToL2 φ₀)).re = ‖h1ToL2 φ₀‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hre1 : (((1 - σ : ℝ) : ℂ) * @inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀) +
          (σ : ℂ) * (((1 - σ : ℝ) : ℂ) * @inner ℂ L2R3 _ (h1ToL2 φ₀) (h1ToL2 φ₀))).re =
          (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re + σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 := by
        rw [Complex.add_re, Complex.re_ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hself]
      rw [hre1]
      have hcs : |(@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re| ≤ (σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖ := by
        have h1 : δ_fix ≤ σ * ‖vstar‖ / 8 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
        calc _ ≤ ‖@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖h1ToL2 φ₀‖ * ‖vstar - h1ToL2 φ₀‖ := norm_inner_le_norm _ _
          _ = ‖vstar - h1ToL2 φ₀‖ * ‖h1ToL2 φ₀‖ := mul_comm _ _
          _ ≤ (σ * ‖vstar‖ / 8) * ‖h1ToL2 φ₀‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hφ₀_fix.le.trans h1) (norm_nonneg _)
          _ = (σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖ := by ring
      have hre_lb : -((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re :=
        (abs_le.mp hcs).1
      have hφ₀_le2 : ‖h1ToL2 φ₀‖ ≤ (5 / 4 : ℝ) * ‖vstar‖ := by
        have h1 : δ_fix ≤ σ * ‖vstar‖ / 8 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _)
        have htri : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + ‖h1ToL2 φ₀ - vstar‖ := by
          simpa [add_sub_cancel] using norm_add_le vstar (h1ToL2 φ₀ - vstar)
        nlinarith only [htri, hφ₀_fix, h1, hσ_le, hvstar_pos]
      have h1 : (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re + σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 ≥
          (5 / 16 : ℝ) * σ * ‖vstar‖ ^ 2 := by
        have hlow : (3 / 4 : ℝ) * ‖vstar‖ ≤ ‖h1ToL2 φ₀‖ := hφ₀_norm_lo
        have h1σ : (7 / 8 : ℝ) ≤ 1 - σ := by linarith
        have h1σ_nn : 0 ≤ 1 - σ := by linarith
        have hterm1 : -(1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re := by
          have := mul_le_mul_of_nonneg_left hre_lb h1σ_nn; linarith
        have hterm1' : -((5 / 32 : ℝ) * σ * ‖vstar‖ ^ 2) ≤ -(1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) := by
          have h1 : 1 - σ ≤ 1 := by linarith
          have hm : (1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ 1 * ((σ / 8) * ‖vstar‖ * ((5 / 4 : ℝ) * ‖vstar‖)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left hφ₀_le2 (by positivity)) (by positivity) zero_le_one
          linarith only [hm, show 1 * ((σ / 8) * ‖vstar‖ * ((5 / 4 : ℝ) * ‖vstar‖)) = (5 / 32 : ℝ) * σ * ‖vstar‖ ^ 2 by ring]
        have hterm2 : (63 / 128 : ℝ) * σ * ‖vstar‖ ^ 2 ≤ σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 := by
          have hsq : (9 / 16 : ℝ) * ‖vstar‖ ^ 2 ≤ ‖h1ToL2 φ₀‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hlow 2; rw [mul_pow] at this; norm_num at this; linarith
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1σ hσ_pos.le) hsq (by positivity) (by positivity)
          linarith only [hm, show σ * (7 / 8 : ℝ) * ((9 / 16 : ℝ) * ‖vstar‖ ^ 2) = (63 / 128 : ℝ) * σ * ‖vstar‖ ^ 2 by ring]
        have hnn : 0 ≤ σ * ‖vstar‖ ^ 2 := by positivity
        linarith only [hterm1, hterm1', hterm2, hnn]
      have hpi2 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 hpi2
      dsimp only [Δ_kin]; linarith only [hm]
    rw [Metric.tendsto_atTop] at hkin_lim
    obtain ⟨N_kin, hN_kin⟩ := hkin_lim (Δ_kin / 4) (by positivity)
    -- Assemble!
    refine ⟨K, hK_mono, φ, l, x, t, ψ, fun n => ⟨hl₀ (K n), hψ_spec n⟩, Or.inl (fun _ => rfl),
      hφ_h1_lb, hψ_E_lb, hWbd_rem, fun ε hε => ?_⟩
    refine ⟨max N_kin N_rel, fun n hn => ?_⟩
    have hE1 := hE_pull n
    rw [hE1.1, hE1.2.1, hE1.2.2, energy_eq_h1_plus_L6 φ, energy_eq_h1_plus_L6 (u (sub n) - φ), energy_eq_h1_plus_L6 (u (sub n))]
    -- Kinetic part ≤ -Δ_kin
    have hkin_drop : 2 * Real.pi ^ 2 * h1NormSq φ + 2 * Real.pi ^ 2 * h1NormSq (u (sub n) - φ) - 2 * Real.pi ^ 2 * h1NormSq (u (sub n)) ≤ -Δ_kin := by
      have hid : h1NormSq (u (sub n)) = h1NormSq (u (sub n) - φ) + h1NormSq φ + 2 * h1Inner (u (sub n) - φ) φ := by
        have hu_eq : u (sub n) = (u (sub n) - φ) + φ := by abel
        conv_lhs => rw [hu_eq]
        exact h1NormSq_add (u (sub n) - φ) φ
      have hk_near := hN_kin n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq] at hk_near
      have hk_lb : Δ_kin ≤ 4 * Real.pi ^ 2 * h1Inner (u (sub n) - φ) φ := by
        have := (abs_le.mp hk_near.le).1; linarith only [this, hkin_pos]
      have hpi_id : 2 * Real.pi ^ 2 * h1NormSq φ + 2 * Real.pi ^ 2 * h1NormSq (u (sub n) - φ) - 2 * Real.pi ^ 2 * h1NormSq (u (sub n)) =
          -(4 * Real.pi ^ 2 * h1Inner (u (sub n) - φ) φ) := by rw [hid]; ring
      linarith only [hpi_id, hk_lb]
    -- L^6 part ≤ Δ_kin: first perturb φ₀ → φ_fix (error ≤ Δ_kin / 4), then split B_R + B_R^c (error ≤ 3 * Δ_kin / 4)!
    have hdiff_h1 : h1NormSq (φ₀ - φ_fix) ≤ 4 * δ_p ^ 2 := by
      rw [← h1ToL2_norm_sq (φ₀ - φ_fix), h1ToL2_sub]
      have htri : ‖h1ToL2 φ₀ - h1ToL2 φ_fix‖ ≤ ‖h1ToL2 φ₀ - vstar‖ + ‖h1ToL2 φ_fix - vstar‖ := by
        have : h1ToL2 φ₀ - h1ToL2 φ_fix = (h1ToL2 φ₀ - vstar) - (h1ToL2 φ_fix - vstar) := by abel
        rw [this]; exact norm_sub_le _ _
      have hdp : δ_fix ≤ δ_p := min_le_right _ _
      have hle : ‖h1ToL2 φ₀ - h1ToL2 φ_fix‖ ≤ 2 * δ_p := by linarith only [htri, hφ₀_fix, hφfix_dist, hdp]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith only [hsq]
    have hdiff_L6 : ∫ y : R3, ‖((φ₀ - φ_fix : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (64 * δ_p ^ 6) := by
      refine (sobolev_L6_le_h1NormSq (φ₀ - φ_fix)).trans ?_
      have h3 := pow_le_pow_left₀ (h1NormSq_nonneg _) hdiff_h1 3
      dsimp only [C_sob]; nlinarith only [h3, show (4 * δ_p ^ 2) ^ 3 = 64 * δ_p ^ 6 by ring, hCsob_pos]
    have hφfix_L6_le : ∫ y : R3, ‖(φ_fix : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by
      refine (sobolev_L6_le_h1NormSq φ_fix).trans ?_
      have h1 : ‖h1ToL2 φ_fix‖ ≤ ‖vstar‖ + 1 := by
        have hle1 : δ_fix ≤ 1 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)
        have htri : ‖h1ToL2 φ_fix‖ ≤ ‖vstar‖ + ‖h1ToL2 φ_fix - vstar‖ := by
          simpa [add_sub_cancel] using norm_add_le vstar (h1ToL2 φ_fix - vstar)
        linarith only [htri, hφfix_dist, hle1]
      have hh1 : h1NormSq φ_fix ≤ (‖vstar‖ + 1) ^ 2 := by
        rw [← h1ToL2_norm_sq φ_fix]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := pow_le_pow_left₀ (h1NormSq_nonneg _) hh1 3
      dsimp only [C_sob]; nlinarith only [h3, show ((‖vstar‖ + 1) ^ 2) ^ 3 = (‖vstar‖ + 1) ^ 6 by ring, hCsob_pos]
    have hw_L6_le : ∫ y : R3, ‖(w n : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_w := by
      have hE := energy_eq_h1_plus_L6 (w n)
      have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (w n) := mul_nonneg (by positivity) (h1NormSq_nonneg (w n))
      have := hw_E n; linarith only [hE, hkn, this]
    have hu_L6_le : ∫ y : R3, ‖(u (sub n) : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_b := by
      have hE := energy_eq_h1_plus_L6 (u (sub n))
      have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (u (sub n)) := mul_nonneg (by positivity) (h1NormSq_nonneg (u (sub n)))
      have : NLSCritical.energy (u (sub n)) ≤ E_b := by rw [hu_E (sub n)]; exact hgE (K n)
      linarith only [hE, hkn, this]
    have hL6_scal_le : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 →
        ∫ y : R3, ‖(((a : ℂ) • (φ₀ - φ_fix) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (64 * δ_p ^ 6) := fun a ha ha1 => by
      have hpt : (fun y : R3 => ‖(((a : ℂ) • (φ₀ - φ_fix) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) =
          fun y => a ^ 6 * ‖((φ₀ - φ_fix : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 := by
        ext y; change ‖(a : ℂ) * ((φ₀ - φ_fix : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, mul_pow]
      rw [hpt, integral_const_mul]
      have ha6 : a ^ 6 ≤ 1 := by have := pow_le_pow_left₀ ha ha1 6; rwa [one_pow] at this
      exact (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) ha6).trans hdiff_L6
    have hpert_err : 200 * (1 + s_p⁻¹ ^ 30 / 6) * (C_sob * (64 * δ_p ^ 6)) + 200 * (5 * s_p ^ 6 / 6) * B_L6 ≤ Δ_kin / 6 := by
      have h1 : 200 * (1 + s_p⁻¹ ^ 30 / 6) * (C_sob * (64 * δ_p ^ 6)) ≤ Δ_kin / 12 := by
        have hKp_ge : 200 * (1 + s_p⁻¹ ^ 30 / 6) * C_sob ≤ K_p := by dsimp only [K_p]; linarith
        have hδp6 : δ_p ^ 6 = Δ_kin / (768 * K_p) := by
          dsimp only [δ_p]; rw [← Real.rpow_natCast ((Δ_kin / (768 * K_p)) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]; norm_num
        have hm := mul_le_mul_of_nonneg_right hKp_ge (by positivity : 0 ≤ 64 * δ_p ^ 6)
        have heq : K_p * (64 * δ_p ^ 6) = Δ_kin / 12 := by rw [hδp6]; field_simp [hKp_pos.ne']; ring
        linarith only [hm, heq, show 200 * (1 + s_p⁻¹ ^ 30 / 6) * (C_sob * (64 * δ_p ^ 6)) =
          (200 * (1 + s_p⁻¹ ^ 30 / 6) * C_sob) * (64 * δ_p ^ 6) by ring]
      linarith only [h1, hsp6]
    -- Perturb 3 terms: (1-σ)φ₀ vs (1-σ)φ_fix, σφ₀ + w n vs σφ_fix + w n, φ₀ + w n vs φ_fix + w n!
    have hB1 : ∫ y : R3, ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6 ≤ B_L6 := by
      have h1 : (fun y : R3 => ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6) =
          fun y => (1 - σ) ^ 6 * ‖(φ_fix : R3 → ℂ) y‖ ^ 6 := by
        ext y; change ‖((1 - σ : ℝ) : ℂ) * (φ_fix : R3 → ℂ) y‖ ^ 6 = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow]
      rw [h1, integral_const_mul]
      have hle1 : (1 - σ) ^ 6 ≤ 1 := by have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - σ) (by linarith : 1 - σ ≤ 1) 6; rwa [one_pow] at this
      have h2 := (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) hle1).trans hφfix_L6_le
      dsimp only [B_L6]; have hnn_c : 0 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by positivity
      linarith only [h2, hEb, hnn_c]
    have hB2 : ∫ y : R3, ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6 ≤ B_L6 := by
      have h32 : ∀ y : R3, ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6 ≤
          32 * ‖(φ_fix : R3 → ℂ) y‖ ^ 6 + 32 * ‖(w n : R3 → ℂ) y‖ ^ 6 := fun y => by
        change ‖(σ : ℂ) * (φ_fix : R3 → ℂ) y + (w n : R3 → ℂ) y‖ ^ 6 ≤ _
        have h1 := norm_add_pow6_le ((σ : ℂ) * (φ_fix : R3 → ℂ) y) ((w n : R3 → ℂ) y)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, mul_pow] at h1
        have hσ6 : σ ^ 6 ≤ 1 := by have := pow_le_pow_left₀ hσ_pos.le (by linarith : σ ≤ 1) 6; rwa [one_pow] at this
        have hm := mul_le_of_le_one_left (pow_nonneg (norm_nonneg ((φ_fix : R3 → ℂ) y)) 6) hσ6
        linarith only [h1, hm]
      have hw6_i : Integrable (fun y : R3 => ‖(w n : R3 → ℂ) y‖ ^ 6) volume := ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hmono := integral_mono ((((σ : ℂ) • φ_fix + w n).memLp 6 volume).integrable_norm_pow (by norm_num))
        ((hφfix6_int.const_mul 32).add (hw6_i.const_mul 32)) h32
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hφfix6_int.const_mul 32) (hw6_i.const_mul 32), integral_const_mul, integral_const_mul] at hmono
      -- Wait: bound ∫ ‖w n‖^6 ≤ 32 * (6*E_b + C_sob*(‖vstar‖+1)^6) so it fits inside B_L6!
      -- Even simpler: w n = u (sub n) - φ₀, so ∫ ‖w n‖^6 ≤ 32 * (∫ ‖u‖^6 + ∫ ‖φ₀‖^6) ≤ 32 * (6*E_b + C_sob*(‖vstar‖+1)^6),
      -- Wait: 32 * 32 = 1024 > 64! Let's bound B_L6 using 2048 instead! (Actually check below: use `B_L6` in `L6_perturb_le` with `u (sub n)`!)
      have hw_L6_u : ∫ y : R3, ‖(w n : R3 → ℂ) y‖ ^ 6 ≤ 32 * (6 * E_b + C_sob * (‖vstar‖ + 1) ^ 6) := by
        have hu6_i : Integrable (fun y : R3 => ‖(u (sub n) : R3 → ℂ) y‖ ^ 6) volume := ((u (sub n)).memLp 6 volume).integrable_norm_pow (by norm_num)
        have hφ06_i : Integrable (fun y : R3 => ‖(φ₀ : R3 → ℂ) y‖ ^ 6) volume := (φ₀.memLp 6 volume).integrable_norm_pow (by norm_num)
        have hφ0_L6 : ∫ y : R3, ‖(φ₀ : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by
          refine (sobolev_L6_le_h1NormSq φ₀).trans ?_
          have hh1 : h1NormSq φ₀ ≤ (‖vstar‖ + 1) ^ 2 := by rw [← h1ToL2_norm_sq φ₀]; exact pow_le_pow_left₀ (norm_nonneg _) hφ₀_norm_hi 2
          have h3 := pow_le_pow_left₀ (h1NormSq_nonneg _) hh1 3
          dsimp only [C_sob]; nlinarith only [h3, show ((‖vstar‖ + 1) ^ 2) ^ 3 = (‖vstar‖ + 1) ^ 6 by ring, hCsob_pos]
        have hm2 := integral_mono hw6_i ((hu6_i.const_mul 32).add (hφ06_i.const_mul 32)) fun y => by
          dsimp only [w]; change ‖(u (sub n) : R3 → ℂ) y - (φ₀ : R3 → ℂ) y‖ ^ 6 ≤ _
          rw [sub_eq_add_neg]; simpa [norm_neg] using norm_add_pow6_le ((u (sub n) : R3 → ℂ) y) (-(φ₀ : R3 → ℂ) y)
        dsimp only [Pi.add_apply] at hm2
        rw [integral_add (hu6_i.const_mul 32) (hφ06_i.const_mul 32), integral_const_mul, integral_const_mul] at hm2
        linarith only [hm2, hu_L6_le, hφ0_L6]
      -- Bound σ*φ_fix + w n using hw_L6_u and hφfix_L6_le (fits easily inside B_L6 = 2048*(...)+1!)
      dsimp only [B_L6]
      have hnn1 : 0 ≤ 6 * E_b := by positivity
      have hnn2 : 0 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by positivity
      linarith only [hmono, hφfix_L6_le, hw_L6_u, hnn1, hnn2]
    have hB3 : ∫ y : R3, ‖((φ_fix + w n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 ≤ B_L6 := by
      have hw6_i : Integrable (fun y : R3 => ‖(w n : R3 → ℂ) y‖ ^ 6) volume := ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
      have hmono := integral_mono (((φ_fix + w n).memLp 6 volume).integrable_norm_pow (by norm_num))
        ((hφfix6_int.const_mul 32).add (hw6_i.const_mul 32)) fun y => by
          change ‖(φ_fix : R3 → ℂ) y + (w n : R3 → ℂ) y‖ ^ 6 ≤ _
          exact norm_add_pow6_le ((φ_fix : R3 → ℂ) y) ((w n : R3 → ℂ) y)
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hφfix6_int.const_mul 32) (hw6_i.const_mul 32), integral_const_mul, integral_const_mul] at hmono
      have hw_L6_u : ∫ y : R3, ‖(w n : R3 → ℂ) y‖ ^ 6 ≤ 32 * (6 * E_b + C_sob * (‖vstar‖ + 1) ^ 6) := by
        have hu6_i : Integrable (fun y : R3 => ‖(u (sub n) : R3 → ℂ) y‖ ^ 6) volume := ((u (sub n)).memLp 6 volume).integrable_norm_pow (by norm_num)
        have hφ06_i : Integrable (fun y : R3 => ‖(φ₀ : R3 → ℂ) y‖ ^ 6) volume := (φ₀.memLp 6 volume).integrable_norm_pow (by norm_num)
        have hφ0_L6 : ∫ y : R3, ‖(φ₀ : R3 → ℂ) y‖ ^ 6 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by
          refine (sobolev_L6_le_h1NormSq φ₀).trans ?_
          have hh1 : h1NormSq φ₀ ≤ (‖vstar‖ + 1) ^ 2 := by rw [← h1ToL2_norm_sq φ₀]; exact pow_le_pow_left₀ (norm_nonneg _) hφ₀_norm_hi 2
          have h3 := pow_le_pow_left₀ (h1NormSq_nonneg _) hh1 3
          dsimp only [C_sob]; nlinarith only [h3, show ((‖vstar‖ + 1) ^ 2) ^ 3 = (‖vstar‖ + 1) ^ 6 by ring, hCsob_pos]
        have hm2 := integral_mono hw6_i ((hu6_i.const_mul 32).add (hφ06_i.const_mul 32)) fun y => by
          dsimp only [w]; change ‖(u (sub n) : R3 → ℂ) y - (φ₀ : R3 → ℂ) y‖ ^ 6 ≤ _
          rw [sub_eq_add_neg]; simpa [norm_neg] using norm_add_pow6_le ((u (sub n) : R3 → ℂ) y) (-(φ₀ : R3 → ℂ) y)
        dsimp only [Pi.add_apply] at hm2
        rw [integral_add (hu6_i.const_mul 32) (hφ06_i.const_mul 32), integral_const_mul, integral_const_mul] at hm2
        linarith only [hm2, hu_L6_le, hφ0_L6]
      dsimp only [B_L6]
      have hnn1 : 0 ≤ 6 * E_b := by positivity
      have hnn2 : 0 ≤ C_sob * (‖vstar‖ + 1) ^ 6 := by positivity
      linarith only [hmono, hφfix_L6_le, hw_L6_u, hnn1, hnn2]
    have hp1 : |(∫ y : R3, ‖(φ : R3 → ℂ) y‖ ^ 6) - (∫ y : R3, ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6)| ≤ Δ_kin / 6 := by
      have h := L6_perturb_le φ (((1 - σ : ℝ) : ℂ) • φ_fix) hBL6_pos hB1 hsp_pos
      have hd : φ - ((1 - σ : ℝ) : ℂ) • φ_fix = ((1 - σ : ℝ) : ℂ) • (φ₀ - φ_fix) := by
        dsimp only [φ]; rw [smul_sub]
      rw [hd] at h
      have hsc := hL6_scal_le (1 - σ) (by linarith) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 200 * (1 + s_p⁻¹ ^ 30 / 6))
      linarith only [h, hm, hpert_err]
    have hp2 : |(∫ y : R3, ‖((u (sub n) - φ : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) -
        (∫ y : R3, ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6)| ≤ Δ_kin / 6 := by
      have h := L6_perturb_le (u (sub n) - φ) ((σ : ℂ) • φ_fix + w n) hBL6_pos hB2 hsp_pos
      have hd : (u (sub n) - φ) - ((σ : ℂ) • φ_fix + w n) = (σ : ℂ) • (φ₀ - φ_fix) := by
        ext z; dsimp only [φ, w]
        change ((u (sub n) : R3 → ℂ) z - ((1 - σ : ℝ) : ℂ) * (φ₀ : R3 → ℂ) z) -
            ((σ : ℂ) * (φ_fix : R3 → ℂ) z + ((u (sub n) : R3 → ℂ) z - (φ₀ : R3 → ℂ) z)) =
          (σ : ℂ) * ((φ₀ : R3 → ℂ) z - (φ_fix : R3 → ℂ) z)
        push_cast; ring
      rw [hd] at h
      have hsc := hL6_scal_le σ hσ_pos.le (by linarith)
      have hm := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 200 * (1 + s_p⁻¹ ^ 30 / 6))
      linarith only [h, hm, hpert_err]
    have hp3 : |(∫ y : R3, ‖(u (sub n) : R3 → ℂ) y‖ ^ 6) - (∫ y : R3, ‖((φ_fix + w n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6)| ≤ Δ_kin / 6 := by
      have h := L6_perturb_le (u (sub n)) (φ_fix + w n) hBL6_pos hB3 hsp_pos
      have hd : u (sub n) - (φ_fix + w n) = ((1 : ℝ) : ℂ) • (φ₀ - φ_fix) := by
        ext z; dsimp only [w]
        change (u (sub n) : R3 → ℂ) z - ((φ_fix : R3 → ℂ) z + ((u (sub n) : R3 → ℂ) z - (φ₀ : R3 → ℂ) z)) =
          ((1 : ℝ) : ℂ) * ((φ₀ : R3 → ℂ) z - (φ_fix : R3 → ℂ) z)
        push_cast; ring
      rw [hd] at h
      have hsc := hL6_scal_le 1 zero_le_one le_rfl
      have hm := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 200 * (1 + s_p⁻¹ ^ 30 / 6))
      linarith only [h, hm, hpert_err]
    -- Now bound (1 / 6) * ∫ (‖(1-σ)φ_fix‖^6 + ‖σφ_fix + w n‖^6 - ‖φ_fix + w n‖^6) via B_R and B_R^c!
    have hI1 : Integrable (fun y : R3 => ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6) volume :=
      ((((1 - σ : ℝ) : ℂ) • φ_fix).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hI2 : Integrable (fun y : R3 => ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6) volume :=
      (((σ : ℂ) • φ_fix + w n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hI3 : Integrable (fun y : R3 => ‖((φ_fix + w n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) volume :=
      ((φ_fix + w n).memLp 6 volume).integrable_norm_pow (by norm_num)
    let Fdiff : R3 → ℝ := fun y =>
      (1 / 6 : ℝ) * (‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6 +
        ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6 -
        ‖((φ_fix + w n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6)
    have hFdiff_int : Integrable Fdiff volume := ((hI1.add hI2).sub hI3).const_mul (1 / 6 : ℝ)
    have hFdiff_eq : (1 / 6 : ℝ) * (∫ y : R3, ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6) +
        (1 / 6 : ℝ) * (∫ y : R3, ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6) -
        (1 / 6 : ℝ) * (∫ y : R3, ‖((φ_fix + w n : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) =
        ∫ y : R3, Fdiff y := by
      symm; dsimp only [Fdiff]
      have hI12 : Integrable (fun y : R3 => ‖(((1 - σ : ℝ) : ℂ) • φ_fix : SchwartzMap R3 ℂ) y‖ ^ 6 +
          ‖((σ : ℂ) • φ_fix + w n : SchwartzMap R3 ℂ) y‖ ^ 6) volume := hI1.add hI2
      rw [integral_const_mul, integral_sub hI12 hI3, integral_add hI1 hI2]; ring
    have hFdiff_split : ∫ y : R3, Fdiff y =
        (∫ y in Metric.closedBall (0 : R3) R, Fdiff y) + ∫ y in (Metric.closedBall (0 : R3) R)ᶜ, Fdiff y :=
      (integral_add_compl measurableSet_closedBall hFdiff_int).symm
    -- Bound on B_R: ≤ Δ_kin / 4
    have hw2_int : Integrable (fun y : R3 => ‖(w n : R3 → ℂ) y‖ ^ 2) volume := ((w n).memLp 2 volume).norm.integrable_sq
    have hw6_int : Integrable (fun y : R3 => ‖(w n : R3 → ℂ) y‖ ^ 6) volume := ((w n).memLp 6 volume).integrable_norm_pow (by norm_num)
    have hBR_le : ∫ y in Metric.closedBall (0 : R3) R, Fdiff y ≤ Δ_kin / 4 := by
      let Grhs : R3 → ℝ := fun y =>
        (13 * (c_in1 / 2)) * ‖(φ_fix : R3 → ℂ) y‖ ^ 10 +
        (13 * Mφ1 * (3 * c_in2 ^ 4 / 4)) * ‖(w n : R3 → ℂ) y‖ ^ 6 +
        K_L2 * ‖(w n : R3 → ℂ) y‖ ^ 2
      have hGrhs_int : Integrable Grhs volume :=
        ((hφ10_int.const_mul _).add (hw6_int.const_mul _)).add (hw2_int.const_mul _)
      have hpt : ∀ y : R3, Fdiff y ≤ Grhs y := fun y => by
        set a : ℂ := (φ_fix : R3 → ℂ) y
        set b : ℂ := (w n : R3 → ℂ) y
        have hF : Fdiff y = (1 / 6 : ℝ) * (‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 + ‖(σ : ℂ) * a + b‖ ^ 6 - ‖a + b‖ ^ 6) := rfl
        rw [hF]
        have h1 : ‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 = (1 - σ) ^ 6 * ‖a‖ ^ 6 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow]
        have h2 : ‖(σ : ℂ) * a + b‖ ^ 6 ≤ σ ^ 6 * ‖a‖ ^ 6 + ‖b‖ ^ 6 + 62 * (‖a‖ ^ 5 * ‖b‖ + ‖a‖ * ‖b‖ ^ 5) := by
          have hc := norm_add_pow6_cross_le ((σ : ℂ) * a) b
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, mul_pow, mul_pow] at hc
          have hσ5 : σ ^ 5 ≤ 1 := by have := pow_le_pow_left₀ hσ_pos.le (by linarith : σ ≤ 1) 5; rwa [one_pow] at this
          have hm1 : σ ^ 5 * ‖a‖ ^ 5 * ‖b‖ ≤ ‖a‖ ^ 5 * ‖b‖ := by
            have := mul_le_mul_of_nonneg_right hσ5 (by positivity : 0 ≤ ‖a‖ ^ 5 * ‖b‖); linarith
          have hm2 : σ * ‖a‖ * ‖b‖ ^ 5 ≤ ‖a‖ * ‖b‖ ^ 5 := by
            have := mul_le_mul_of_nonneg_right (by linarith : σ ≤ 1) (by positivity : 0 ≤ ‖a‖ * ‖b‖ ^ 5); linarith
          linarith only [hc, hm1, hm2]
        have h3 := norm_add_pow6_ge_sub_cross a b
        have hpow_sum : (1 - σ) ^ 6 + σ ^ 6 ≤ 1 := by
          have ha1 : (1 - σ) ^ 6 ≤ 1 - σ := by
            have h5 : (1 - σ) ^ 5 ≤ 1 := by have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - σ) (by linarith : 1 - σ ≤ 1) 5; rwa [one_pow] at this
            have := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ 1 - σ); linarith
          have hb1 : σ ^ 6 ≤ σ := by
            have h5 : σ ^ 5 ≤ 1 := by have := pow_le_pow_left₀ hσ_pos.le (by linarith : σ ≤ 1) 5; rwa [one_pow] at this
            have := mul_le_mul_of_nonneg_right h5 hσ_pos.le; linarith
          linarith only [ha1, hb1]
        have h4 : (1 / 6 : ℝ) * (‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 + ‖(σ : ℂ) * a + b‖ ^ 6 - ‖a + b‖ ^ 6) ≤
            13 * (‖a‖ ^ 5 * ‖b‖ + ‖a‖ * ‖b‖ ^ 5) := by
          have ha6 := mul_le_mul_of_nonneg_right hpow_sum (pow_nonneg (norm_nonneg a) 6)
          linarith only [h1, h2, h3, ha6]
        have hy1 : ‖a‖ ^ 5 * ‖b‖ ≤ (c_in1 / 2) * ‖a‖ ^ 10 + (1 / (2 * c_in1)) * ‖b‖ ^ 2 := by
          have hsq : 0 ≤ (c_in1 * ‖a‖ ^ 5 - ‖b‖) ^ 2 / (2 * c_in1) := by positivity
          have hid : (c_in1 / 2) * ‖a‖ ^ 10 + (1 / (2 * c_in1)) * ‖b‖ ^ 2 - ‖a‖ ^ 5 * ‖b‖ =
              (c_in1 * ‖a‖ ^ 5 - ‖b‖) ^ 2 / (2 * c_in1) := by field_simp [hci1_pos.ne']; ring
          linarith only [hsq, hid]
        have ha_le : ‖a‖ ≤ Mφ1 := by
          have h := hMφ y
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
          change ‖a‖ ≤ Mφ at h
          dsimp only [Mφ1]; linarith
        have hy2 : ‖a‖ * ‖b‖ ^ 5 ≤ Mφ1 * ((c_in2⁻¹ ^ 12 / 4) * ‖b‖ ^ 2 + (3 * c_in2 ^ 4 / 4) * ‖b‖ ^ 6) := by
          have h1' := mul_le_mul_of_nonneg_right ha_le (pow_nonneg (norm_nonneg b) 5)
          have h2' := mul_le_mul_of_nonneg_left (amgm_pow5_26 (norm_nonneg b) hci2_pos) hMφ1_pos.le
          exact h1'.trans h2'
        have hKL2_ge : 13 * (1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4)) ≤ K_L2 := by dsimp only [K_L2]; linarith
        have hKL2_b := mul_le_mul_of_nonneg_right hKL2_ge (sq_nonneg ‖b‖)
        dsimp only [Grhs]
        linarith only [h4, hy1, hy2, hKL2_b, show 13 * ((1 / (2 * c_in1) + Mφ1 * (c_in2⁻¹ ^ 12 / 4)) * ‖b‖ ^ 2) =
          13 * (1 / (2 * c_in1) * ‖b‖ ^ 2) + 13 * (Mφ1 * (c_in2⁻¹ ^ 12 / 4 * ‖b‖ ^ 2)) by ring]
      have hmono := setIntegral_mono_on (s := Metric.closedBall (0 : R3) R) hFdiff_int.integrableOn hGrhs_int.integrableOn measurableSet_closedBall fun y _ => hpt y
      have hGrhs_eq : ∫ y in Metric.closedBall (0 : R3) R, Grhs y =
          (13 * (c_in1 / 2)) * (∫ y in Metric.closedBall (0 : R3) R, ‖(φ_fix : R3 → ℂ) y‖ ^ 10) +
          (13 * Mφ1 * (3 * c_in2 ^ 4 / 4)) * (∫ y in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) y‖ ^ 6) +
          K_L2 * (∫ y in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) y‖ ^ 2) := by
        dsimp only [Grhs]
        have hG12 : IntegrableOn (fun y : R3 =>
            (13 * (c_in1 / 2)) * ‖(φ_fix : R3 → ℂ) y‖ ^ 10 +
            (13 * Mφ1 * (3 * c_in2 ^ 4 / 4)) * ‖(w n : R3 → ℂ) y‖ ^ 6) (Metric.closedBall (0 : R3) R) volume :=
          (hφ10_int.const_mul _).integrableOn.add (hw6_int.const_mul _).integrableOn
        rw [integral_add hG12 (hw2_int.const_mul _).integrableOn,
          integral_add (hφ10_int.const_mul _).integrableOn (hw6_int.const_mul _).integrableOn,
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hGrhs_eq] at hmono
      have ht1 : (13 * (c_in1 / 2)) * (∫ y in Metric.closedBall (0 : R3) R, ‖(φ_fix : R3 → ℂ) y‖ ^ 10) ≤ Δ_kin / 32 := by
        have h1 := setIntegral_le_integral (s := Metric.closedBall (0 : R3) R) hφ10_int (of_forall fun _ => by positivity)
        have h2 : (13 * (c_in1 / 2)) * Iφ10 ≤ (13 * (c_in1 / 2)) * (Iφ10 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : (13 * (c_in1 / 2)) * (Iφ10 + 1) = Δ_kin / 32 := by
          dsimp only [c_in1]; field_simp [show Iφ10 + 1 ≠ 0 by positivity]; ring
        have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 13 * (c_in1 / 2))
        linarith only [h4, h2, h3]
      have ht2 : (13 * Mφ1 * (3 * c_in2 ^ 4 / 4)) * (∫ y in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) y‖ ^ 6) ≤ Δ_kin / 16 := by
        have h1 := (setIntegral_le_integral (s := Metric.closedBall (0 : R3) R) hw6_int (of_forall fun _ => by positivity)).trans hw_L6_le
        have hc4 : c_in2 ^ 4 = Δ_kin / (1248 * Mφ1 * E_w) := by
          dsimp only [c_in2]
          rw [← Real.rpow_natCast ((Δ_kin / (1248 * Mφ1 * E_w)) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
          norm_num
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 13 * Mφ1 * (3 * c_in2 ^ 4 / 4))
        rw [hc4] at h2 ⊢
        have h3 : 13 * Mφ1 * (3 * (Δ_kin / (1248 * Mφ1 * E_w)) / 4) * (6 * E_w) = (3 / 64 : ℝ) * Δ_kin := by
          field_simp [hMφ1_pos.ne', hEw_pos.ne']; ring
        linarith only [h2, h3, hΔ_pos]
      have ht3 : K_L2 * (∫ y in Metric.closedBall (0 : R3) R, ‖(w n : R3 → ℂ) y‖ ^ 2) ≤ Δ_kin / 8 := by
        have hrel := hN_rel n (le_trans (le_max_right _ _) hn)
        have h1 := mul_le_mul_of_nonneg_left hrel.le hKL2_pos.le
        have h2 : K_L2 * (Δ_kin / (8 * K_L2)) = Δ_kin / 8 := by field_simp [hKL2_pos.ne']
        linarith only [h1, h2]
      linarith only [hmono, ht1, ht2, ht3, hΔ_pos]
    -- Bound on B_R^c: ≤ Δ_kin / 4
    have hBRc_le : ∫ y in (Metric.closedBall (0 : R3) R)ᶜ, Fdiff y ≤ Δ_kin / 4 := by
      let Hrhs : R3 → ℝ := fun y =>
        ((401 / 6 : ℝ) * (1 + s_out⁻¹ ^ 30 / 6)) * ‖(φ_fix : R3 → ℂ) y‖ ^ 6 +
        ((401 / 6 : ℝ) * (5 * s_out ^ 6 / 6)) * ‖(w n : R3 → ℂ) y‖ ^ 6
      have hHrhs_int : Integrable Hrhs volume := (hφfix6_int.const_mul _).add (hw6_int.const_mul _)
      have hpt : ∀ y : R3, Fdiff y ≤ Hrhs y := fun y => by
        set a : ℂ := (φ_fix : R3 → ℂ) y
        set b : ℂ := (w n : R3 → ℂ) y
        have hF : Fdiff y = (1 / 6 : ℝ) * (‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 + ‖(σ : ℂ) * a + b‖ ^ 6 - ‖a + b‖ ^ 6) := rfl
        rw [hF]
        have h1 : ‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 ≤ ‖a‖ ^ 6 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow]
          have hle1 : (1 - σ) ^ 6 ≤ 1 := by have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - σ) (by linarith : 1 - σ ≤ 1) 6; rwa [one_pow] at this
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg a) 6) hle1
        have h2 : ‖(σ : ℂ) * a + b‖ ^ 6 - ‖b‖ ^ 6 ≤ 200 * (‖a‖ ^ 6 + ‖a‖ * ‖b‖ ^ 5) := by
          have hc := (abs_le.mp (norm_pow6_sub_le_cross ((σ : ℂ) * a) b)).2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, mul_pow] at hc
          have hσ6 : σ ^ 6 ≤ 1 := by have := pow_le_pow_left₀ hσ_pos.le (by linarith : σ ≤ 1) 6; rwa [one_pow] at this
          have hm1 : σ ^ 6 * ‖a‖ ^ 6 ≤ ‖a‖ ^ 6 := mul_le_of_le_one_left (pow_nonneg (norm_nonneg a) 6) hσ6
          have hm2 : σ * ‖a‖ * ‖b‖ ^ 5 ≤ ‖a‖ * ‖b‖ ^ 5 := by
            have := mul_le_mul_of_nonneg_right (by linarith : σ ≤ 1) (by positivity : 0 ≤ ‖a‖ * ‖b‖ ^ 5); linarith
          linarith only [hc, hm1, hm2]
        have h3 : ‖b‖ ^ 6 - ‖a + b‖ ^ 6 ≤ 200 * (‖a‖ ^ 6 + ‖a‖ * ‖b‖ ^ 5) := by
          have hc := (abs_le.mp (norm_pow6_sub_le_cross a b)).1
          linarith only [hc]
        have h4 : (1 / 6 : ℝ) * (‖((1 - σ : ℝ) : ℂ) * a‖ ^ 6 + ‖(σ : ℂ) * a + b‖ ^ 6 - ‖a + b‖ ^ 6) ≤
            (401 / 6 : ℝ) * (‖a‖ ^ 6 + ‖a‖ * ‖b‖ ^ 5) := by
          have hnn : 0 ≤ ‖a‖ * ‖b‖ ^ 5 := by positivity
          linarith only [h1, h2, h3, hnn]
        have hy := amgm_pow6_51 (norm_nonneg a) (norm_nonneg b) hsout_pos
        dsimp only [Hrhs]
        linarith only [h4, hy]
      have hmono := setIntegral_mono_on (s := (Metric.closedBall (0 : R3) R)ᶜ) hFdiff_int.integrableOn hHrhs_int.integrableOn measurableSet_closedBall.compl fun y _ => hpt y
      have hHrhs_eq : ∫ y in (Metric.closedBall (0 : R3) R)ᶜ, Hrhs y =
          ((401 / 6 : ℝ) * (1 + s_out⁻¹ ^ 30 / 6)) * (∫ y in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ_fix : R3 → ℂ) y‖ ^ 6) +
          ((401 / 6 : ℝ) * (5 * s_out ^ 6 / 6)) * (∫ y in (Metric.closedBall (0 : R3) R)ᶜ, ‖(w n : R3 → ℂ) y‖ ^ 6) := by
        dsimp only [Hrhs]
        rw [integral_add (hφfix6_int.const_mul _).integrableOn (hw6_int.const_mul _).integrableOn,
          integral_const_mul, integral_const_mul]
      rw [hHrhs_eq] at hmono
      have ht1 : ((401 / 6 : ℝ) * (1 + s_out⁻¹ ^ 30 / 6)) * (∫ y in (Metric.closedBall (0 : R3) R)ᶜ, ‖(φ_fix : R3 → ℂ) y‖ ^ 6) ≤ Δ_kin / 8 := by
        have hKge : (401 / 6 : ℝ) * (1 + s_out⁻¹ ^ 30 / 6) ≤ K_out := by dsimp only [K_out]; linarith
        have h1 := mul_le_mul hKge hR_tail.le (setIntegral_nonneg measurableSet_closedBall.compl fun _ _ => by positivity) hKout_pos.le
        have h2 : K_out * (Δ_kin / (8 * K_out)) = Δ_kin / 8 := by field_simp [hKout_pos.ne']
        linarith only [h1, h2]
      have ht2 : ((401 / 6 : ℝ) * (5 * s_out ^ 6 / 6)) * (∫ y in (Metric.closedBall (0 : R3) R)ᶜ, ‖(w n : R3 → ℂ) y‖ ^ 6) ≤ Δ_kin / 8 := by
        have h1 := (setIntegral_le_integral (s := (Metric.closedBall (0 : R3) R)ᶜ) hw6_int (of_forall fun _ => by positivity)).trans hw_L6_le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (401 / 6 : ℝ) * (5 * s_out ^ 6 / 6))
        exact h2.trans hsout6
      linarith only [hmono, ht1, ht2]
    have hp1' := (abs_le.mp hp1).2
    have hp2' := (abs_le.mp hp2).2
    have hp3' := (abs_le.mp hp3).1
    linarith only [hkin_drop, hp1', hp2', hp3', hFdiff_eq, hFdiff_split, hBR_le, hBRc_le, hΔ_pos, hε]
  · -- =====================================================================
    -- CASE 2: |l₀^2 * t₀| → ∞ -> dispersive L^6 vanishing!
    -- =====================================================================
    push Not at hbdd
    have habs_inf : ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ |l₀ n ^ 2 * t₀ n| := fun M => by
      have hM : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
      have hnf := hbdd (max M 1) hM
      rw [Filter.eventually_atTop] at hnf
      obtain ⟨N₀, hN₀⟩ := hnf
      refine ⟨N₀, fun n hn => ?_⟩
      have hgt : max M 1 < |l₀ n ^ 2 * t₀ n| := hN₀ n hn
      exact (le_max_left M 1).trans hgt.le
    -- Extract k_base with signed divergence to +∞ or -∞
    have hex_base : ∃ k_base : ℕ → ℕ, StrictMono k_base ∧
        ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ l₀ (k_base n) ^ 2 * t₀ (k_base n)) ∨
          (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, l₀ (k_base n) ^ 2 * t₀ (k_base n) ≤ -M)) := by
      by_cases hpos_freq : ∃ᶠ n in atTop, 0 ≤ l₀ n ^ 2 * t₀ n
      · obtain ⟨kb, hkb_mono, hkb_nn⟩ := Filter.extraction_of_frequently_atTop hpos_freq
        refine ⟨kb, hkb_mono, Or.inl fun M => ?_⟩
        obtain ⟨N₀, hN₀⟩ := habs_inf M
        refine ⟨N₀, fun n hn => ?_⟩
        have h1 := hN₀ (kb n) (le_trans hn (hkb_mono.id_le n))
        rwa [abs_of_nonneg (hkb_nn n)] at h1
      · rw [Filter.not_frequently, Filter.eventually_atTop] at hpos_freq
        obtain ⟨N₁, hN₁⟩ := hpos_freq
        refine ⟨id, strictMono_id, Or.inr fun M => ?_⟩
        obtain ⟨N₂, hN₂⟩ := habs_inf M
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have hneg : l₀ n ^ 2 * t₀ n < 0 := not_le.mp (hN₁ n (le_trans (le_max_left _ _) hn))
        have h1 := hN₂ n (le_trans (le_max_right _ _) hn)
        rw [abs_of_neg hneg] at h1
        dsimp only [id]; linarith only [h1]
    obtain ⟨k_base, hk_base_mono, hdiv_base⟩ := hex_base
    let v : ℕ → L2R3 := fun n => framePullL2 (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) (t₀ (k_base n))
    have hv_bd : ∀ n, ‖v n‖ ≤ Real.sqrt E_b := fun n => by
      have h1 : ‖v n‖ ^ 2 ≤ E_b := by
        dsimp only [v]
        rw [framePullL2_norm_sq (g (k_base n)) (hl₀ (k_base n)) (x₀ (k_base n)) (t₀ (k_base n))]
        exact (plancherel_kinetic_le_energy_lp (g (k_base n))).trans (hgE (k_base n))
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt h1
    obtain ⟨sub, vstar, hsub_mono, hvstar_bd, hvstar_lim⟩ :=
      hilbert_weak_subseq v (Real.sqrt_pos.mpr hEb) hv_bd (h1ToL2 χ₀)
    have hvstar_lb : c ≤ ‖@inner ℂ L2R3 _ (h1ToL2 χ₀) vstar‖ := by
      refine ge_of_tendsto (hvstar_lim (h1ToL2 χ₀)).norm (of_forall fun n => ?_)
      dsimp only [v]
      rw [framePullL2_inner_h1ToL2 (g (k_base (sub n))) χ₀ (hl₀ (k_base (sub n))) (x₀ (k_base (sub n))) (t₀ (k_base (sub n)))]
      exact hpair_lb (k_base (sub n))
    have hvstar_norm_sq : 16 * η ≤ ‖vstar‖ ^ 2 := by
      have hcs : c ≤ Real.sqrt H₀ * ‖vstar‖ := by
        calc c ≤ ‖@inner ℂ L2R3 _ (h1ToL2 χ₀) vstar‖ := hvstar_lb
          _ ≤ ‖h1ToL2 χ₀‖ * ‖vstar‖ := norm_inner_le_norm (h1ToL2 χ₀) vstar
          _ = Real.sqrt H₀ * ‖vstar‖ := by rw [← Real.sqrt_sq (norm_nonneg _), h1ToL2_norm_sq χ₀]
      have hsq := pow_le_pow_left₀ hc.le hcs 2
      rw [mul_pow, Real.sq_sqrt hχ₀.le] at hsq
      dsimp only [η]
      rw [show 16 * (c ^ 2 / (16 * H₀)) = c ^ 2 / H₀ by field_simp [hχ₀.ne']]
      exact (div_le_iff₀ hχ₀).mpr (by linarith only [hsq])
    have hvstar_pos : 0 < ‖vstar‖ := by
      have h1 : 0 < ‖vstar‖ ^ 2 := by linarith only [hvstar_norm_sq, hη]
      by_contra h0; push Not at h0
      have h2 : ‖vstar‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h2, zero_pow two_ne_zero] at h1; linarith
    set σ : ℝ := min (1 / 8 : ℝ) (Real.sqrt η / (16 * (‖vstar‖ + 1)))
    have hσ_pos : 0 < σ := lt_min (by norm_num) (by positivity)
    have hσ_le : σ ≤ 1 / 8 := min_le_left _ _
    set Δ_kin : ℝ := Real.pi ^ 2 * σ * ‖vstar‖ ^ 2
    have hΔ_pos : 0 < Δ_kin := by positivity
    set δ₀ : ℝ := min (min 1 (σ * ‖vstar‖ / 8)) (Real.sqrt η / 16)
    have hδ₀_pos : 0 < δ₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
    obtain ⟨φ₀, hφ₀_supp, hφ₀_dist⟩ := density_compact_fourier_in_L2 vstar hδ₀_pos
    let φ : SchwartzMap R3 ℂ := ((1 - σ : ℝ) : ℂ) • φ₀
    have hφ_supp : HasCompactSupport (FourierTransform.fourier (φ : R3 → ℂ)) := by
      have heq : FourierTransform.fourier (φ : R3 → ℂ) = fun ξ => ((1 - σ : ℝ) : ℂ) * FourierTransform.fourier (φ₀ : R3 → ℂ) ξ :=
        funext fun ξ => fourier_schwartz_smul ((1 - σ : ℝ) : ℂ) φ₀ ξ
      rw [heq]; exact hφ₀_supp.mul_left
    let K : ℕ → ℕ := k_base ∘ sub
    have hK_mono : StrictMono K := hk_base_mono.comp hsub_mono
    let l : ℕ → ℝ := fun n => l₀ (K n)
    let x : ℕ → R3 := fun n => x₀ (K n)
    let t : ℕ → ℝ := fun n => t₀ (K n)
    have hex_ψ : ∀ n, ∃ ψn : SchwartzMap R3 ℂ, ∀ y : R3, (ψn : R3 → ℂ) y =
        Ufree (-(t n)) (fun z => ((Real.sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) y := fun n =>
      construct_profile_schwartz φ hφ_supp (hl₀ (K n)) (x n) (t n)
    choose ψ hψ_spec using hex_ψ
    have hdiv : (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ l n ^ 2 * t n) ∨
        (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, l n ^ 2 * t n ≤ -M) := by
      rcases hdiv_base with hp | hn
      · left; intro M; obtain ⟨N₀, hN₀⟩ := hp M
        exact ⟨N₀, fun n h => hN₀ (sub n) (le_trans h (hsub_mono.id_le n))⟩
      · right; intro M; obtain ⟨N₀, hN₀⟩ := hn M
        exact ⟨N₀, fun n h => hN₀ (sub n) (le_trans h (hsub_mono.id_le n))⟩
    have hφ₀_norm_lo : (3 / 4 : ℝ) * ‖vstar‖ ≤ ‖h1ToL2 φ₀‖ := by
      have h1 : δ₀ ≤ σ * ‖vstar‖ / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 : ‖h1ToL2 φ₀ - vstar‖ ≤ ‖vstar‖ / 4 := by nlinarith only [hφ₀_dist, h1, hσ_le, hvstar_pos]
      have htri : ‖vstar‖ - ‖h1ToL2 φ₀‖ ≤ ‖h1ToL2 φ₀ - vstar‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le vstar (h1ToL2 φ₀)
      linarith only [h2, htri]
    have hφ₀_norm_hi : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + 1 := by
      have h1 : δ₀ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have htri : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + ‖h1ToL2 φ₀ - vstar‖ := by
        simpa [add_sub_cancel] using norm_add_le vstar (h1ToL2 φ₀ - vstar)
      linarith only [htri, hφ₀_dist, h1]
    have hφ_h1_lb : η ≤ h1NormSq φ := by
      rw [← h1ToL2_norm_sq φ]
      have h1 : ‖h1ToL2 φ‖ = (1 - σ) * ‖h1ToL2 φ₀‖ := by
        dsimp only [φ]; rw [h1ToL2_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h1, mul_pow]
      have h1σ : (7 / 8 : ℝ) ^ 2 ≤ (1 - σ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have hlo2 : (9 / 16 : ℝ) * ‖vstar‖ ^ 2 ≤ ‖h1ToL2 φ₀‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hφ₀_norm_lo 2; rw [mul_pow] at this; norm_num at this; linarith
      have hm := mul_le_mul h1σ hlo2 (by positivity) (by positivity)
      nlinarith only [hm, hvstar_norm_sq, hη]
    have hψ_E_lb : ∀ n, η ≤ NLSCritical.energy (ψ n) := fun n => by
      rw [energy_eq_h1_plus_L6 (ψ n), h1NormSq_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n)]
      have h6nn : 0 ≤ ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6 := integral_nonneg fun _ => by positivity
      have hpi : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith only [hφ_h1_lb, h6nn, hpi, hη]
    have hv_φ_dist : ‖vstar - h1ToL2 φ‖ < Real.sqrt η / 4 := by
      have hsub : vstar - h1ToL2 φ = (vstar - h1ToL2 φ₀) + ((σ : ℂ) • h1ToL2 φ₀) := by
        dsimp only [φ]; rw [h1ToL2_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub]
      have htri := norm_add_le (vstar - h1ToL2 φ₀) ((σ : ℂ) • h1ToL2 φ₀)
      rw [norm_sub_rev, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at htri
      have h1 : ‖h1ToL2 φ₀ - vstar‖ < Real.sqrt η / 16 := lt_of_lt_of_le hφ₀_dist (min_le_right _ _)
      have h2 : σ * ‖h1ToL2 φ₀‖ ≤ Real.sqrt η / 16 := by
        have hσ_r : σ ≤ Real.sqrt η / (16 * (‖vstar‖ + 1)) := min_le_right _ _
        calc σ * ‖h1ToL2 φ₀‖ ≤ (Real.sqrt η / (16 * (‖vstar‖ + 1))) * (‖vstar‖ + 1) :=
              mul_le_mul hσ_r hφ₀_norm_hi (norm_nonneg _) (by positivity)
          _ = Real.sqrt η / 16 := by field_simp [show ‖vstar‖ + 1 ≠ 0 by positivity]
      have hsr_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      linarith only [htri, h1, h2, hsr_pos]
    have hWbd_rem : WbdSeq (fun n => g (K n) - ψ n) l x t (Real.sqrt η / 4) := by
      set ρ' : ℝ := (‖vstar - h1ToL2 φ‖ + Real.sqrt η / 4) / 2
      have hρ'_lt : ρ' < Real.sqrt η / 4 := by dsimp only [ρ']; linarith
      have hρ'_gt : ‖vstar - h1ToL2 φ‖ < ρ' := by dsimp only [ρ']; linarith
      refine ⟨ρ', hρ'_lt, fun χ => ?_⟩
      have hlim : Tendsto (fun n => W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ) atTop
          (𝓝 ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)) := by
        have h0 : Tendsto (fun n => @inner ℂ L2R3 _ (h1ToL2 χ) (v (sub n)) - @inner ℂ L2R3 _ (h1ToL2 χ) (h1ToL2 φ)) atTop
            (𝓝 (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ))) := by rw [inner_sub_right]; exact (hvstar_lim (h1ToL2 χ)).sub tendsto_const_nhds
        have h1 := (Complex.continuous_re.tendsto _).comp h0
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_apply, v]
        rw [← framePullL2_inner_re (g (K n) - ψ n) χ (hl₀ (K n)) (x n) (t n),
          framePullL2_sub (g (K n)) (ψ n) (hl₀ (K n)) (x n) (t n),
          framePullL2_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n),
          inner_sub_right]
        rfl
      rcases eq_or_lt_of_le (h1NormSq_nonneg χ) with hχ0 | hχ_pos
      · have hL2_0 : h1ToL2 χ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [h1ToL2_norm_sq χ, ← hχ0]))
        refine ⟨0, fun n _ => ?_⟩
        rw [← framePullL2_inner_re (g (K n) - ψ n) χ (hl₀ (K n)) (x n) (t n), hL2_0, inner_zero_left,
          Complex.zero_re, abs_zero, ← hχ0, Real.sqrt_zero, mul_zero]
      · have hgap : 0 < (ρ' - ‖vstar - h1ToL2 φ‖) * Real.sqrt (h1NormSq χ) := mul_pos (by linarith) (Real.sqrt_pos.mpr hχ_pos)
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨N₀, hN₀⟩ := hlim ((ρ' - ‖vstar - h1ToL2 φ‖) * Real.sqrt (h1NormSq χ)) hgap
        refine ⟨N₀, fun n hn => ?_⟩
        have h1 := hN₀ n hn; rw [Real.dist_eq] at h1
        have hcs : |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| ≤ ‖vstar - h1ToL2 φ‖ * Real.sqrt (h1NormSq χ) := by
          calc _ ≤ ‖@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)‖ := Complex.abs_re_le_norm _
            _ ≤ ‖h1ToL2 χ‖ * ‖vstar - h1ToL2 φ‖ := norm_inner_le_norm _ _
            _ = ‖vstar - h1ToL2 φ‖ * Real.sqrt (h1NormSq χ) := by
              rw [mul_comm, ← Real.sqrt_sq (norm_nonneg (h1ToL2 χ)), h1ToL2_norm_sq χ]
        have htri : |W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ| ≤
            |W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| +
            |(@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re| := by
          simpa [sub_add_cancel] using abs_add_le (W0Int (g (K n) - ψ n) (l n) (x n) (t n) χ - (@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)
            ((@inner ℂ L2R3 _ (h1ToL2 χ) (vstar - h1ToL2 φ)).re)
        linarith only [htri, h1, hcs]
    -- Kinetic drop via framePullL2 isometry + weak limit!
    have hkin_lim : Tendsto (fun n => 4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (v (sub n) - h1ToL2 φ)).re) atTop
        (𝓝 (4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ)).re)) := by
      have h0 : Tendsto (fun n => @inner ℂ L2R3 _ (h1ToL2 φ) (v (sub n)) - @inner ℂ L2R3 _ (h1ToL2 φ) (h1ToL2 φ)) atTop
          (𝓝 (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ))) := by rw [inner_sub_right]; exact (hvstar_lim (h1ToL2 φ)).sub tendsto_const_nhds
      have h1 := ((Complex.continuous_re.tendsto _).comp h0).const_mul (4 * Real.pi ^ 2)
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]; rw [inner_sub_right]
    have hkin_pos : (5 / 4 : ℝ) * Δ_kin ≤ 4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (vstar - h1ToL2 φ)).re := by
      have hsub : vstar - h1ToL2 φ = (vstar - h1ToL2 φ₀) + ((σ : ℂ) • h1ToL2 φ₀) := by
        dsimp only [φ]; rw [h1ToL2_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      rw [hsub, inner_add_right, inner_smul_right]
      dsimp only [φ]; rw [h1ToL2_smul, inner_smul_left, inner_smul_left, Complex.conj_ofReal]
      have hself : (@inner ℂ L2R3 _ (h1ToL2 φ₀) (h1ToL2 φ₀)).re = ‖h1ToL2 φ₀‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hre1 : (((1 - σ : ℝ) : ℂ) * @inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀) +
          (σ : ℂ) * (((1 - σ : ℝ) : ℂ) * @inner ℂ L2R3 _ (h1ToL2 φ₀) (h1ToL2 φ₀))).re =
          (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re + σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 := by
        rw [Complex.add_re, Complex.re_ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hself]
      rw [hre1]
      have hcs : |(@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re| ≤ (σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖ := by
        have h1 : δ₀ ≤ σ * ‖vstar‖ / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
        calc _ ≤ ‖@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖h1ToL2 φ₀‖ * ‖vstar - h1ToL2 φ₀‖ := norm_inner_le_norm _ _
          _ = ‖vstar - h1ToL2 φ₀‖ * ‖h1ToL2 φ₀‖ := mul_comm _ _
          _ ≤ (σ * ‖vstar‖ / 8) * ‖h1ToL2 φ₀‖ := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hφ₀_dist.le.trans h1) (norm_nonneg _)
          _ = (σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖ := by ring
      have hre_lb : -((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re :=
        (abs_le.mp hcs).1
      have hφ₀_le2 : ‖h1ToL2 φ₀‖ ≤ (5 / 4 : ℝ) * ‖vstar‖ := by
        have h1 : δ₀ ≤ σ * ‖vstar‖ / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
        have htri : ‖h1ToL2 φ₀‖ ≤ ‖vstar‖ + ‖h1ToL2 φ₀ - vstar‖ := by
          simpa [add_sub_cancel] using norm_add_le vstar (h1ToL2 φ₀ - vstar)
        nlinarith only [htri, hφ₀_dist, h1, hσ_le, hvstar_pos]
      have h1 : (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re + σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 ≥
          (5 / 16 : ℝ) * σ * ‖vstar‖ ^ 2 := by
        have h1σ : (7 / 8 : ℝ) ≤ 1 - σ := by linarith
        have h1σ_nn : 0 ≤ 1 - σ := by linarith
        have hterm1 : -(1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ (1 - σ) * (@inner ℂ L2R3 _ (h1ToL2 φ₀) (vstar - h1ToL2 φ₀)).re := by
          have := mul_le_mul_of_nonneg_left hre_lb h1σ_nn; linarith
        have hterm1' : -((5 / 32 : ℝ) * σ * ‖vstar‖ ^ 2) ≤ -(1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) := by
          have hm : (1 - σ) * ((σ / 8) * ‖vstar‖ * ‖h1ToL2 φ₀‖) ≤ 1 * ((σ / 8) * ‖vstar‖ * ((5 / 4 : ℝ) * ‖vstar‖)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hφ₀_le2 (by positivity)) (by positivity) zero_le_one
          linarith only [hm, show 1 * ((σ / 8) * ‖vstar‖ * ((5 / 4 : ℝ) * ‖vstar‖)) = (5 / 32 : ℝ) * σ * ‖vstar‖ ^ 2 by ring]
        have hterm2 : (63 / 128 : ℝ) * σ * ‖vstar‖ ^ 2 ≤ σ * (1 - σ) * ‖h1ToL2 φ₀‖ ^ 2 := by
          have hsq : (9 / 16 : ℝ) * ‖vstar‖ ^ 2 ≤ ‖h1ToL2 φ₀‖ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hφ₀_norm_lo 2; rw [mul_pow] at this; norm_num at this; linarith
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1σ hσ_pos.le) hsq (by positivity) (by positivity)
          linarith only [hm, show σ * (7 / 8 : ℝ) * ((9 / 16 : ℝ) * ‖vstar‖ ^ 2) = (63 / 128 : ℝ) * σ * ‖vstar‖ ^ 2 by ring]
        have hnn : 0 ≤ σ * ‖vstar‖ ^ 2 := by positivity
        linarith only [hterm1, hterm1', hterm2, hnn]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.pi ^ 2)
      dsimp only [Δ_kin]; linarith only [hm]
    rw [Metric.tendsto_atTop] at hkin_lim
    obtain ⟨N_kin, hN_kin⟩ := hkin_lim (Δ_kin / 4) (by positivity)
    -- Dispersive L^6 vanishing of ψ n!
    have hψ_L6_lim := L6_profile_dispersive_tendsto_zero φ ψ l x t (fun n => ⟨hl₀ (K n), hψ_spec n⟩) hdiv
    set s_d : ℝ := (Δ_kin / (2000 * (6 * E_b))) ^ (1 / 6 : ℝ)
    have hsd_pos : 0 < s_d := by positivity
    set K_d : ℝ := 1 + 200 * (1 + s_d⁻¹ ^ 30 / 6)
    have hKd_pos : 0 < K_d := by positivity
    rw [Metric.tendsto_atTop] at hψ_L6_lim
    obtain ⟨N_disp, hN_disp⟩ := hψ_L6_lim (Δ_kin / (2 * K_d)) (by positivity)
    refine ⟨K, hK_mono, φ, l, x, t, ψ, fun n => ⟨hl₀ (K n), hψ_spec n⟩, Or.inr hdiv,
      hφ_h1_lb, hψ_E_lb, hWbd_rem, fun ε hε => ?_⟩
    refine ⟨max N_kin N_disp, fun n hn => ?_⟩
    have hrem_coe : ((g (K n) : R3 → ℂ) - (ψ n : R3 → ℂ)) = ((g (K n) - ψ n : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
    rw [hrem_coe, energy_eq_h1_plus_L6 (ψ n), energy_eq_h1_plus_L6 (g (K n) - ψ n), energy_eq_h1_plus_L6 (g (K n))]
    -- Kinetic part ≤ -Δ_kin via L2R3 norm-square identity!
    have hkin_drop : 2 * Real.pi ^ 2 * h1NormSq (ψ n) + 2 * Real.pi ^ 2 * h1NormSq (g (K n) - ψ n) -
        2 * Real.pi ^ 2 * h1NormSq (g (K n)) ≤ -Δ_kin := by
      have hg_sq : h1NormSq (g (K n)) = ‖v (sub n)‖ ^ 2 :=
        (framePullL2_norm_sq (g (K n)) (hl₀ (K n)) (x n) (t n)).symm
      have hψ_sq : h1NormSq (ψ n) = ‖h1ToL2 φ‖ ^ 2 := by
        rw [h1NormSq_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n), h1ToL2_norm_sq φ]
      have hrem_sq : h1NormSq (g (K n) - ψ n) = ‖v (sub n) - h1ToL2 φ‖ ^ 2 := by
        rw [← framePullL2_norm_sq (g (K n) - ψ n) (hl₀ (K n)) (x n) (t n),
          framePullL2_sub (g (K n)) (ψ n) (hl₀ (K n)) (x n) (t n),
          framePullL2_profile_eq φ (ψ n) (hl₀ (K n)) (x n) (t n) (hψ_spec n)]; rfl
      have hnorm_id : ‖v (sub n)‖ ^ 2 = ‖h1ToL2 φ‖ ^ 2 + ‖v (sub n) - h1ToL2 φ‖ ^ 2 +
          2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (v (sub n) - h1ToL2 φ)).re := by
        have hadd : v (sub n) = h1ToL2 φ + (v (sub n) - h1ToL2 φ) := by abel
        conv_lhs => rw [hadd]
        rw [norm_add_sq (𝕜 := ℂ)]; simp only [RCLike.re_to_complex]; ring
      have hk_near := hN_kin n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq] at hk_near
      have hk_lb : Δ_kin ≤ 4 * Real.pi ^ 2 * (@inner ℂ L2R3 _ (h1ToL2 φ) (v (sub n) - h1ToL2 φ)).re := by
        have := (abs_le.mp hk_near.le).1; linarith only [this, hkin_pos]
      rw [hg_sq, hψ_sq, hrem_sq, hnorm_id]
      linarith only [hk_lb]
    -- L^6 part ≤ Δ_kin via L6_perturb_le + hN_disp!
    have hg_L6 : ∫ y : R3, ‖(g (K n) : R3 → ℂ) y‖ ^ 6 ≤ 6 * E_b := by
      have hE := energy_eq_h1_plus_L6 (g (K n))
      have hkn : 0 ≤ 2 * Real.pi ^ 2 * h1NormSq (g (K n)) := mul_nonneg (by positivity) (h1NormSq_nonneg _)
      have := hgE (K n); linarith only [hE, hkn, this]
    have hpert := L6_perturb_le (g (K n) - ψ n) (g (K n)) (by positivity : 0 < 6 * E_b) hg_L6 hsd_pos
    have hneg_eq : ∫ y : R3, ‖(((g (K n) - ψ n) - g (K n) : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6 =
        ∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6 := by
      refine integral_congr_ae (of_forall fun y => ?_)
      change ‖((g (K n) : R3 → ℂ) y - (ψ n : R3 → ℂ) y) - (g (K n) : R3 → ℂ) y‖ ^ 6 = _
      rw [sub_sub_cancel_left, norm_neg]
    rw [hneg_eq] at hpert
    have hpert' := (abs_le.mp hpert).2
    have hdisp := hN_disp n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hdisp
    have hterm1 : K_d * (∫ y : R3, ‖(ψ n : R3 → ℂ) y‖ ^ 6) ≤ Δ_kin / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hdisp.le hKd_pos.le
      have h2 : K_d * (Δ_kin / (2 * K_d)) = Δ_kin / 2 := by field_simp [hKd_pos.ne']
      linarith only [h1, h2]
    have hterm2 : 200 * (5 * s_d ^ 6 / 6) * (6 * E_b) ≤ Δ_kin / 2 := by
      have hsd6 : s_d ^ 6 = Δ_kin / (2000 * (6 * E_b)) := by
        dsimp only [s_d]
        rw [← Real.rpow_natCast ((Δ_kin / (2000 * (6 * E_b))) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hsd6]
      have heq : 200 * (5 * (Δ_kin / (2000 * (6 * E_b))) / 6) * (6 * E_b) = Δ_kin / 12 := by
        field_simp [hEb.ne']; ring
      linarith only [heq, hΔ_pos]
    dsimp only [K_d] at hterm1
    linarith only [hkin_drop, hpert', hterm1, hterm2, hΔ_pos, hε]

end KeraaniH2Proof

end NLSCriticalKeraaniH1R1H2


theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro χ₀ hχ₀ E_b c hEb hc
  obtain ⟨η, hη, h⟩ := NLSCriticalKeraaniH1R1H2.weak_bubble_extraction χ₀ hχ₀ E_b c hEb hc
  exact ⟨η, hη, h⟩

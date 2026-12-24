import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2`
(Killip-Visan 2012, Corollary 5.2 eq. (5.9): nonlinear frequency split and high-frequency energy bound).
Credit: @ssydyc2
-/

namespace OMA.Energy3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

abbrev R3 := EuclideanSpace ℝ (Fin 3)


noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)


noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)


lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]


lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const


lemma sol_contDiff_space {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ fun x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp


noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)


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
  -- Convert lintegrals to Bochner integrals and finish algebraically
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


lemma lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
    ∫ x : R3, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (fun x : R3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlint : ∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖g x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)).symm
  have hel : eLpNorm g 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.toReal_ofNat, ← ofReal_norm_eq_enorm (g x),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hnorm : ‖g‖ = (∫ x : R3, ‖g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, hel, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num


lemma c0h1_grad_L2_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hint_lhs : Integrable (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) volume := by
    have heq : (fun x : R3 => pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
        fun x => (schwartzPdc j (f₁ - f₂)) x := by
      ext x
      have hsub : (fun y : R3 => (f₁ - f₂) y) = fun y => s.u t₁ y - s.u t₂ y := by
        ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
      change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (fun y => (f₁ - f₂) y) x (e3 j)
      rw [hsub]
      have hd1 := (sol_contDiff_space s ht₁).differentiable (by simp) x
      have hd2 := (sol_contDiff_space s ht₂).differentiable (by simp) x
      rw [fderiv_fun_sub hd1 hd2]; rfl
    have heq2 : (fun x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) =
        fun x => ‖(schwartzPdc j (f₁ - f₂)) x‖ ^ 2 := by
      ext x; rw [congrFun heq x]
    rw [heq2]
    exact schwartz_integrable_pow (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
  have hint_rhs : Integrable (fun x : R3 => ‖(v t₁ - v t₂) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
      (Lp.memLp (v t₁ - v t₂))
  rw [← lp_norm_sq_eq_integral (v t₁ - v t₂)]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hv t₁ ht₁, hv t₂ ht₂, Lp.coeFn_sub (v t₁) (v t₂)] with x hx1 hx2 hsub
  have hle : ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ≤ ‖(v t₁ - v t₂) x‖ := by
    have heq : pdc j (s.u t₁) x - pdc j (s.u t₂) x = ((v t₁ - v t₂) x) (e3 j) := by
      dsimp only [pdc]
      rw [hx1, hx2, hsub, Pi.sub_apply, ContinuousLinearMap.sub_apply]
    rw [heq]
    calc ‖((v t₁ - v t₂) x) (e3 j)‖ ≤ ‖(v t₁ - v t₂) x‖ * ‖e3 j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(v t₁ - v t₂) x‖ := by rw [norm_e3, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2


lemma c0h1_u_diff_L6_le {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) :
    ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 ≤ 4096 * (3 * ‖v t₁ - v t₂‖ ^ 2) ^ 3 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hsob := sobolev_L6_le_H1 (f₁ - f₂)
  have hfeq : ∀ x : R3, (f₁ - f₂) x = s.u t₁ x - s.u t₂ x := fun x => by
    change f₁ x - f₂ x = s.u t₁ x - s.u t₂ x; rw [hf₁, hf₂]
  have hpdc_eq : ∀ j : Fin 3, ∀ x : R3,
      pdc j (⇑(f₁ - f₂)) x = pdc j (s.u t₁) x - pdc j (s.u t₂) x := fun j x => by
    have hfun : (⇑(f₁ - f₂) : R3 → ℂ) = fun y => s.u t₁ y - s.u t₂ y := funext hfeq
    change fderiv ℝ (⇑(f₁ - f₂)) x (e3 j) = _
    rw [hfun, fderiv_fun_sub ((sol_contDiff_space s ht₁).differentiable (by simp) x)
      ((sol_contDiff_space s ht₂).differentiable (by simp) x)]
    rfl
  have hL : (∫ x : R3, ‖(f₁ - f₂) x‖ ^ 6) = ∫ x : R3, ‖s.u t₁ x - s.u t₂ x‖ ^ 6 :=
    integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hfeq x])
  have hR : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (⇑(f₁ - f₂)) x‖ ^ 2) =
      ∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hpdc_eq j x])
  rw [hL, hR] at hsob
  have hsum_le : (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) ≤
      3 * ‖v t₁ - v t₂‖ ^ 2 := by
    calc (∑ j : Fin 3, ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2)
        ≤ ∑ _j : Fin 3, ‖v t₁ - v t₂‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => c0h1_grad_L2_le s hv ht₁ ht₂ j
      _ = 3 * ‖v t₁ - v t₂‖ ^ 2 := by simp
  exact hsob.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum_le 3)
    (by norm_num))


end OMA.Energy3D


/-!
Reusable Littlewood-Paley, Bernstein, Plancherel, Young, Schur, `L:4infty`, and `Phi` Riesz-Thorin
toolkit for the Killip-Visan (2012) formalization.
-/

namespace OMA.LPToolkit

open MeasureTheory Set Filter Topology FourierTransform NLSCritical
open scoped ENNReal NNReal ContDiff

abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

/-! ### Section 1: Smooth Littlewood-Paley bumps and Schwartz multipliers -/

noncomputable def φBump (ξ : R3) : ℝ := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)

noncomputable def ψBump (ξ : R3) : ℝ := φBump ξ - φBump ((2 : ℝ) • ξ)

noncomputable def ψFatBump (ξ : R3) : ℝ := φBump ((2 : ℝ)⁻¹ • ξ) - φBump ((4 : ℝ) • ξ)

lemma φBump_nonneg (ξ : R3) : 0 ≤ φBump ξ := Real.smoothTransition.nonneg _

lemma φBump_le_one (ξ : R3) : φBump ξ ≤ 1 := Real.smoothTransition.le_one _

lemma φBump_eq_one {ξ : R3} (h : ‖ξ‖ ≤ 1) : φBump ξ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
  linarith

lemma φBump_eq_zero {ξ : R3} (h : 2 ≤ ‖ξ‖) : φBump ξ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  linarith

lemma φBump_antitone_norm {ξ η : R3} (h : ‖ξ‖ ≤ ‖η‖) : φBump η ≤ φBump ξ := by
  apply Real.smoothTransition.monotone
  have hsq : ‖ξ‖ ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) h 2
  linarith

lemma φBump_le_of_scale_le {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (ξ : R3) :
    φBump (M₁⁻¹ • ξ) ≤ φBump (M₂⁻¹ • ξ) := by
  apply φBump_antitone_norm
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hM₁.trans_le hM₁₂).le),
    Real.norm_of_nonneg (inv_nonneg.mpr hM₁.le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hM₁ hM₁₂) (norm_nonneg ξ)

lemma ψBump_nonneg (ξ : R3) : 0 ≤ ψBump ξ := by
  unfold ψBump
  have h : φBump ((2 : ℝ) • ξ) ≤ φBump ξ := by
    apply φBump_antitone_norm
    rw [norm_smul, Real.norm_ofNat]
    linarith [norm_nonneg ξ]
  linarith

lemma ψBump_le_one (ξ : R3) : ψBump ξ ≤ 1 := by
  unfold ψBump
  linarith [φBump_le_one ξ, φBump_nonneg ((2 : ℝ) • ξ)]

lemma ψBump_eq_zero_of_le {ξ : R3} (h : ‖ξ‖ ≤ 1 / 2) : ψBump ξ = 0 := by
  unfold ψBump
  have h1 : φBump ξ = 1 := φBump_eq_one (by linarith)
  have h2 : φBump ((2 : ℝ) • ξ) = 1 := by
    apply φBump_eq_one
    rw [norm_smul, Real.norm_ofNat]
    linarith
  linarith

lemma ψBump_eq_zero_of_ge {ξ : R3} (h : 2 ≤ ‖ξ‖) : ψBump ξ = 0 := by
  unfold ψBump
  have h1 : φBump ξ = 0 := φBump_eq_zero h
  have h2 : φBump ((2 : ℝ) • ξ) = 0 := by
    apply φBump_eq_zero
    rw [norm_smul, Real.norm_ofNat]
    linarith
  linarith

lemma ψFatBump_eq_one {ξ : R3} (hlo : 1 / 2 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 2) : ψFatBump ξ = 1 := by
  unfold ψFatBump
  have h1 : φBump ((2 : ℝ)⁻¹ • ξ) = 1 := by
    apply φBump_eq_one
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 : φBump ((4 : ℝ) • ξ) = 0 := by
    apply φBump_eq_zero
    rw [norm_smul, Real.norm_ofNat]
    linarith
  linarith

lemma ψFatBump_eq_zero_of_le {ξ : R3} (h : ‖ξ‖ ≤ 1 / 4) : ψFatBump ξ = 0 := by
  unfold ψFatBump
  have h1 : φBump ((2 : ℝ)⁻¹ • ξ) = 1 := by
    apply φBump_eq_one
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 : φBump ((4 : ℝ) • ξ) = 1 := by
    apply φBump_eq_one
    rw [norm_smul, Real.norm_ofNat]
    linarith
  linarith

lemma ψFatBump_eq_zero_of_ge {ξ : R3} (h : 4 ≤ ‖ξ‖) : ψFatBump ξ = 0 := by
  unfold ψFatBump
  have h1 : φBump ((2 : ℝ)⁻¹ • ξ) = 0 := by
    apply φBump_eq_zero
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 : φBump ((4 : ℝ) • ξ) = 0 := by
    apply φBump_eq_zero
    rw [norm_smul, Real.norm_ofNat]
    linarith
  linarith

lemma ψFatBump_mul_ψBump (ξ : R3) : ψFatBump ξ * ψBump ξ = ψBump ξ := by
  by_cases hlo : ‖ξ‖ ≤ 1 / 2
  · rw [ψBump_eq_zero_of_le hlo, mul_zero]
  · by_cases hhi : 2 ≤ ‖ξ‖
    · rw [ψBump_eq_zero_of_ge hhi, mul_zero]
    · rw [ψFatBump_eq_one (by linarith) (by linarith), one_mul]

lemma contDiff_norm_sq_R3 : ContDiff ℝ ∞ (fun ξ : R3 => ‖ξ‖ ^ 2) := by
  have h : (fun ξ : R3 => ‖ξ‖ ^ 2) = fun ξ => inner ℝ ξ ξ := by
    ext ξ; exact (real_inner_self_eq_norm_sq ξ).symm
  rw [h]
  exact contDiff_id.inner ℝ contDiff_id

lemma contDiff_φBump : ContDiff ℝ ∞ φBump := by
  unfold φBump
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_norm_sq_R3).div_const 3)

lemma hasCompactSupport_φBump : HasCompactSupport φBump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hξ (φBump_eq_zero hlt.le)

lemma contDiff_φBump_scaled (c : ℝ) : ContDiff ℝ ∞ (fun ξ : R3 => φBump (c • ξ)) :=
  contDiff_φBump.comp (contDiff_const_smul c)

lemma hasCompactSupport_φBump_scaled {c : ℝ} (hc : c ≠ 0) :
    HasCompactSupport (fun ξ : R3 => φBump (c • ξ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 / |c|)) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  have h1 : 2 ≤ ‖c • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have := (div_lt_iff₀ hcpos).mp hlt
    linarith
  exact hξ (φBump_eq_zero h1)

noncomputable def mkCompactSchwartz {f : R3 → ℂ} (hcs : HasCompactSupport f)
    (hcd : ContDiff ℝ ∞ f) : SchwartzMap R3 ℂ :=
  hcs.toSchwartzMap hcd

noncomputable def φSchwartz : SchwartzMap R3 ℂ :=
  mkCompactSchwartz
    (hasCompactSupport_φBump.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp contDiff_φBump)

lemma φSchwartz_apply (ξ : R3) : (φSchwartz : R3 → ℂ) ξ = (φBump ξ : ℂ) := rfl

noncomputable def φScaledS (M : ℝ) (hM : 0 < M) : SchwartzMap R3 ℂ :=
  mkCompactSchwartz
    ((hasCompactSupport_φBump_scaled (inv_ne_zero hM.ne')).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (contDiff_φBump_scaled M⁻¹))

lemma φScaledS_apply (M : ℝ) (hM : 0 < M) (ξ : R3) :
    (φScaledS M hM : R3 → ℂ) ξ = (φBump (M⁻¹ • ξ) : ℂ) := rfl

noncomputable def ψSchwartz : SchwartzMap R3 ℂ :=
  φSchwartz - φScaledS (1 / 2) (by positivity)

lemma ψSchwartz_apply (ξ : R3) : (ψSchwartz : R3 → ℂ) ξ = (ψBump ξ : ℂ) := by
  simp only [ψSchwartz, SchwartzMap.sub_apply, φSchwartz_apply, φScaledS_apply,
    one_div, inv_inv, ψBump, Complex.ofReal_sub]

noncomputable def ψScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
  φScaledS ((2 : ℝ) ^ k) (by positivity) - φScaledS ((2 : ℝ) ^ (k - 1)) (by positivity)

lemma ψScaledS_apply (k : ℤ) (ξ : R3) :
    (ψScaledS k : R3 → ℂ) ξ =
      ((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) := by
  simp only [ψScaledS, SchwartzMap.sub_apply, φScaledS_apply, Complex.ofReal_sub]

lemma ψScaledS_eq_comp (k : ℤ) (ξ : R3) :
    (ψScaledS k : R3 → ℂ) ξ = (ψSchwartz : R3 → ℂ) (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  rw [ψScaledS_apply, ψSchwartz_apply, ψBump]
  congr 2
  rw [smul_smul]
  congr 1
  have h1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [h1]; field_simp

noncomputable def ψFatSchwartz : SchwartzMap R3 ℂ :=
  φScaledS 2 (by positivity) - φScaledS (1 / 4) (by positivity)

lemma ψFatSchwartz_apply (ξ : R3) : (ψFatSchwartz : R3 → ℂ) ξ = (ψFatBump ξ : ℂ) := by
  simp only [ψFatSchwartz, SchwartzMap.sub_apply, φScaledS_apply,
    one_div, inv_inv, ψFatBump, Complex.ofReal_sub]

noncomputable def ψFatScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
  φScaledS ((2 : ℝ) ^ (k + 1)) (by positivity) - φScaledS ((2 : ℝ) ^ (k - 2)) (by positivity)

lemma ψFatScaledS_eq_comp (k : ℤ) (ξ : R3) :
    (ψFatScaledS k : R3 → ℂ) ξ = (ψFatSchwartz : R3 → ℂ) (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  simp only [ψFatScaledS, SchwartzMap.sub_apply, φScaledS_apply, ψFatSchwartz_apply, ψFatBump,
    Complex.ofReal_sub]
  congr 2
  · rw [smul_smul]; congr 1
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; field_simp
  · rw [smul_smul]; congr 1
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show ((2 : ℝ) ^ (2 : ℤ)) = 4 by norm_num]; field_simp

lemma ψFatScaledS_mul_ψScaledS (k : ℤ) (ξ : R3) :
    (ψFatScaledS k : R3 → ℂ) ξ * (ψScaledS k : R3 → ℂ) ξ = (ψScaledS k : R3 → ℂ) ξ := by
  rw [ψFatScaledS_eq_comp, ψScaledS_eq_comp, ψFatSchwartz_apply, ψSchwartz_apply,
    ← Complex.ofReal_mul, ψFatBump_mul_ψBump]

/-! ### Section 2: Inverse-derivative multiplier on the dyadic annulus -/

noncomputable def invDerivFun (j : Fin 3) (ξ : R3) : ℂ :=
  if ‖ξ‖ ≤ 1 / 8 then 0
  else (-Complex.I * (ξ j : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * (ψFatBump ξ : ℂ)

lemma invDerivFun_eq_zero_of_le (j : Fin 3) {ξ : R3} (h : ‖ξ‖ ≤ 1 / 4) :
    invDerivFun j ξ = 0 := by
  unfold invDerivFun
  split_ifs with h8
  · rfl
  · rw [ψFatBump_eq_zero_of_le h, Complex.ofReal_zero, mul_zero]

lemma invDerivFun_eq_zero_of_ge (j : Fin 3) {ξ : R3} (h : 4 ≤ ‖ξ‖) :
    invDerivFun j ξ = 0 := by
  unfold invDerivFun
  split_ifs with h8
  · rfl
  · rw [ψFatBump_eq_zero_of_ge h, Complex.ofReal_zero, mul_zero]

lemma contDiff_invDerivFun (j : Fin 3) : ContDiff ℝ ∞ (invDerivFun j) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ‖ξ‖ < 1 / 4
  · have hopen : IsOpen {η : R3 | ‖η‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const
    have hev : invDerivFun j =ᶠ[𝓝 ξ] (fun _ => (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds h] with η hη
      exact invDerivFun_eq_zero_of_le j hη.le
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · push_neg at h
    have hopen : IsOpen {η : R3 | 1 / 8 < ‖η‖} := isOpen_lt continuous_const continuous_norm
    have hξ8 : (1 / 8 : ℝ) < ‖ξ‖ := by linarith
    have hev : invDerivFun j =ᶠ[𝓝 ξ]
        (fun η : R3 => (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η : ℝ) : ℂ))) := by
      filter_upwards [hopen.mem_nhds hξ8] with η hη
      unfold invDerivFun
      rw [if_neg (not_le.mpr hη)]
      push_cast; ring
    have hden_ne : (2 * Real.pi * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hcoord : ContDiff ℝ ∞ (fun η : R3 => η j) := (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff
    have hden : ContDiff ℝ ∞ (fun η : R3 => 2 * Real.pi * ‖η‖ ^ 2) :=
      contDiff_const.mul contDiff_norm_sq_R3
    have hfat : ContDiff ℝ ∞ ψFatBump :=
      (contDiff_φBump_scaled (2 : ℝ)⁻¹).sub (contDiff_φBump_scaled 4)
    have hreal : ContDiffAt ℝ ∞ (fun η : R3 => η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η) ξ :=
      (hcoord.contDiffAt.div hden.contDiffAt hden_ne).mul hfat.contDiffAt
    have hcd : ContDiffAt ℝ ∞
        (fun η : R3 => (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η : ℝ) : ℂ))) ξ :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hreal)
    exact hcd.congr_of_eventuallyEq hev

lemma hasCompactSupport_invDerivFun (j : Fin 3) : HasCompactSupport (invDerivFun j) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 4) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push_neg at hlt
  exact hξ (invDerivFun_eq_zero_of_ge j hlt.le)

noncomputable def invDerivS (j : Fin 3) : SchwartzMap R3 ℂ :=
  mkCompactSchwartz (hasCompactSupport_invDerivFun j) (contDiff_invDerivFun j)

lemma sum_invDerivS_mul (ξ : R3) :
    ∑ j : Fin 3, (invDerivS j : R3 → ℂ) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
      (ψFatBump ξ : ℂ) := by
  by_cases h : ‖ξ‖ ≤ 1 / 4
  · rw [ψFatBump_eq_zero_of_le h, Complex.ofReal_zero]
    exact Finset.sum_eq_zero fun j _ => by
      change invDerivFun j ξ * _ = 0
      rw [invDerivFun_eq_zero_of_le j h, zero_mul]
  · push_neg at h
    have h8 : ¬ ‖ξ‖ ≤ 1 / 8 := by linarith
    have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ‖ξ‖ ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast this.ne'
    have hterm : ∀ j : Fin 3,
        (invDerivS j : R3 → ℂ) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
          (((ξ j) ^ 2 : ℝ) : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (ψFatBump ξ : ℂ) := fun j => by
      change invDerivFun j ξ * _ = _
      unfold invDerivFun
      rw [if_neg h8]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hsq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = (‖ξ‖ : ℂ) ^ 2 := by push_cast; rfl
      have hsqj : (((ξ j) ^ 2 : ℝ) : ℂ) = (ξ j : ℂ) ^ 2 := by push_cast; rfl
      rw [hsqj]
      field_simp [hnorm_ne, hpi_ne]
      linear_combination -(ξ j : ℂ) ^ 2 * (ψFatBump ξ : ℂ) * hI
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hsum_sq : ∑ j : Fin 3, (((ξ j) ^ 2 : ℝ) : ℂ) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_sq, div_self hnorm_ne, one_mul]

/-! ### Section 3: Fourier multiplier operators, convolution representation, and scaling -/

noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)

lemma schwartzPdc_apply (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    (schwartzPdc j f : R3 → ℂ) x = fderiv ℝ (f : R3 → ℂ) x (e3 j) := rfl

lemma fourier_schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier ((schwartzPdc j f : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (f : R3 → ℂ) ξ := by
  have hline : LineDeriv.lineDerivOp (e3 j) f = schwartzPdc j f := rfl
  have h := congr_arg (fun g : SchwartzMap R3 ℂ => g ξ) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j))
  rw [hline] at h
  have h1 : (fourier (schwartzPdc j f) : SchwartzMap R3 ℂ) ξ =
      fourier ((schwartzPdc j f : SchwartzMap R3 ℂ) : R3 → ℂ) ξ :=
    congrFun (SchwartzMap.fourier_coe (schwartzPdc j f)) ξ
  have h2 : (inner ℝ ξ (e3 j) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
  have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (e3 j)) :=
    ((innerSL ℝ).flip (e3 j)).hasTemperateGrowth
  rw [← h1, h]
  simp only [SchwartzMap.smul_apply, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe f) ξ, Complex.real_smul]
  ring

noncomputable def multOp (m f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  fourierInv (SchwartzMap.smulLeftCLM ℂ (m : R3 → ℂ) (fourier f))

lemma multOp_coe (m f : SchwartzMap R3 ℂ) (x : R3) :
    (multOp m f : R3 → ℂ) x = fourierInv (fun ξ : R3 => m ξ * fourier (f : R3 → ℂ) ξ) x := by
  unfold multOp
  rw [congrFun (SchwartzMap.fourierInv_coe _) x]
  refine congr_arg (fun h : R3 → ℂ => fourierInv h x) (funext fun ξ => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
    congrFun (SchwartzMap.fourier_coe f) ξ]

lemma fourier_multOp (m f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (multOp m f : R3 → ℂ) ξ = m ξ * fourier (f : R3 → ℂ) ξ := by
  unfold multOp
  set g : SchwartzMap R3 ℂ := SchwartzMap.smulLeftCLM ℂ (m : R3 → ℂ) (fourier f)
  have h1 : fourier ((fourierInv g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = g ξ := by
    rw [← congrFun (SchwartzMap.fourier_coe (fourierInv g)) ξ]
    exact congr_arg (fun h : SchwartzMap R3 ℂ => h ξ) (FourierTransform.fourier_fourierInv_eq g)
  rw [h1]
  change (SchwartzMap.smulLeftCLM ℂ (m : R3 → ℂ) (fourier f)) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
    congrFun (SchwartzMap.fourier_coe f) ξ]

lemma multOp_ext {m₁ m₂ f : SchwartzMap R3 ℂ} (h : ∀ ξ, m₁ ξ * fourier (f : R3 → ℂ) ξ = m₂ ξ * fourier (f : R3 → ℂ) ξ) :
    multOp m₁ f = multOp m₂ f := by
  refine SchwartzMap.ext fun x => ?_
  change (multOp m₁ f : R3 → ℂ) x = (multOp m₂ f : R3 → ℂ) x
  rw [multOp_coe, multOp_coe]
  exact congr_arg (fun g : R3 → ℂ => fourierInv g x) (funext h)

lemma multOp_comp (m₁ m₂ f : SchwartzMap R3 ℂ) :
    multOp m₁ (multOp m₂ f) = multOp (SchwartzMap.smulLeftCLM ℂ (m₁ : R3 → ℂ) m₂) f := by
  refine SchwartzMap.ext fun x => ?_
  change (multOp m₁ (multOp m₂ f) : R3 → ℂ) x = _
  rw [multOp_coe, multOp_coe]
  refine congr_arg (fun g : R3 → ℂ => fourierInv g x) (funext fun ξ => ?_)
  rw [fourier_multOp, SchwartzMap.smulLeftCLM_apply_apply m₁.hasTemperateGrowth, smul_eq_mul, mul_assoc]

lemma schwartzPdc_multOp (j : Fin 3) (m f : SchwartzMap R3 ℂ) :
    schwartzPdc j (multOp m f) = multOp m (schwartzPdc j f) := by
  refine SchwartzMap.ext fun x => ?_
  have hF : ∀ ξ : R3, fourier ((schwartzPdc j (multOp m f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      fourier ((multOp m (schwartzPdc j f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
    rw [fourier_schwartzPdc, fourier_multOp, fourier_multOp, fourier_schwartzPdc]
    ring
  have hL : (fourierInv (fourier (schwartzPdc j (multOp m f))) : SchwartzMap R3 ℂ) x =
      (schwartzPdc j (multOp m f)) x :=
    congr_arg (fun h : SchwartzMap R3 ℂ => h x) (FourierTransform.fourierInv_fourier_eq _)
  have hR : (fourierInv (fourier (multOp m (schwartzPdc j f))) : SchwartzMap R3 ℂ) x =
      (multOp m (schwartzPdc j f)) x :=
    congr_arg (fun h : SchwartzMap R3 ℂ => h x) (FourierTransform.fourierInv_fourier_eq _)
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (fun g : R3 → ℂ => fourierInv g x) (funext hF)

/-- Convolution representation: `multOp m f x = ∫ y, fourierInv m (x - y) * f y`. -/
lemma multOp_eq_conv (m f : SchwartzMap R3 ℂ) (x : R3) :
    (multOp m f : R3 → ℂ) x = ∫ y : R3, fourierInv (m : R3 → ℂ) (x - y) * (f : R3 → ℂ) y := by
  rw [multOp_coe]
  simp only [Real.fourierInv_eq, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  have h1 : ∀ ξ : R3,
      (Real.fourierChar (inner ℝ ξ x) : ℂ) * (m ξ * ∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y) =
      ∫ y : R3, ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y := fun ξ => by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext y
    have hchar : (Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ) =
        (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) := by
      have hadd : inner ℝ ξ x + -inner ℝ y ξ = inner ℝ ξ (x - y) := by
        rw [inner_sub_right, real_inner_comm y ξ]; ring
      rw [← hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
    calc (Real.fourierChar (inner ℝ ξ x) : ℂ) * (m ξ * ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y))
        = ((Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ)) * m ξ * f y := by ring
      _ = (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ * f y := by rw [hchar]
  simp_rw [h1]
  have hint_prod : Integrable (Function.uncurry fun ξ y : R3 =>
      ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y) (volume.prod volume) := by
    have hmaj : Integrable (Function.uncurry fun ξ y : R3 => ‖m ξ‖ * ‖f y‖) (volume.prod volume) :=
      m.integrable.norm.mul_prod f.integrable.norm
    refine hmaj.mono' ?_ (ae_of_all _ fun ⟨ξ, y⟩ => ?_)
    · have hcont : Continuous (fun p : R3 × R3 =>
          ((Real.fourierChar (inner ℝ p.1 (x - p.2)) : ℂ) * m p.1) * f p.2) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · change ‖((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y‖ ≤ ‖m ξ‖ * ‖f y‖
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
  rw [integral_integral_swap hint_prod]
  congr 1; ext y
  rw [integral_mul_const]

/-- Scaling of inverse Fourier transform: `𝓕⁻ (m (M⁻¹ • ·)) z = M^3 * (𝓕⁻ m) (M • z)`. -/
lemma fourierInv_comp_smul (m : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) (z : R3) :
    fourierInv (fun ξ : R3 => (m : R3 → ℂ) (M⁻¹ • ξ)) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (m : R3 → ℂ) (M • z) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hsub : (∫ ξ : R3, (Real.fourierChar (inner ℝ ξ z) : ℂ) * m (M⁻¹ • ξ)) =
      (M ^ 3 : ℝ) • ∫ η : R3, (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η := by
    have hch := Measure.integral_comp_smul volume
      (fun η : R3 => (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η) M⁻¹
    have habs : |(M⁻¹ ^ Module.finrank ℝ R3)⁻¹| = M ^ 3 := by
      have hfin : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
      rw [hfin, inv_pow, inv_inv, abs_of_pos (by positivity : 0 < M ^ 3)]
    rw [habs] at hch
    rw [← hch]
    congr 1; ext ξ
    have hinner : inner ℝ (M⁻¹ • ξ) (M • z) = inner ℝ ξ z := by
      rw [inner_smul_left, inner_smul_right]; simp [hM.ne']
    rw [hinner]
  rw [hsub, Complex.real_smul]

/-- Integral of a scaled kernel's p-th power on R3. -/
lemma integral_scaled_norm_rpow {K : R3 → ℂ} {M p : ℝ} (hM : 0 < M) :
    ∫ z : R3, ‖((M ^ 3 : ℝ) : ℂ) * K (M • z)‖ ^ p =
      M ^ (3 * p - 3) * ∫ w : R3, ‖K w‖ ^ p := by
  have hch : ∫ z : R3, ‖K (M • z)‖ ^ p = (M ^ 3)⁻¹ * ∫ w : R3, ‖K w‖ ^ p := by
    have h := Measure.integral_comp_smul volume (fun w : R3 => ‖K w‖ ^ p) M
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
    have habs : |(M ^ 3)⁻¹| = (M ^ 3)⁻¹ := abs_of_pos (by positivity)
    simpa only [habs] using h
  have hfun : (fun z : R3 => ‖((M ^ 3 : ℝ) : ℂ) * K (M • z)‖ ^ p) =
      fun z : R3 => (M ^ 3) ^ p * ‖K (M • z)‖ ^ p := by
    ext z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [hfun, integral_const_mul, hch, ← mul_assoc]
  congr 1
  have h1 : (M ^ 3) ^ p = M ^ (3 * p) := by
    rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM.le]; simp
  have h2 : (M ^ 3)⁻¹ = M ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast M 3, ← Real.rpow_neg hM.le]; simp
  rw [h1, h2, ← Real.rpow_add hM]
  rfl

/-! ### Section 4: Young's convolution inequality on R3 -/

/-- `L^1 * L^p -> L^p` Young's inequality in ENNReal (unconditional Tonelli + Hölder). -/
lemma young_L1_Lp_ennreal {K g : R3 → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hK : Measurable K) (hg : Measurable g) :
    ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p ≤
      (∫⁻ z : R3, K z) ^ p * ∫⁻ y : R3, (g y) ^ p := by
  have hp0 : 0 < p := by linarith
  have hK_shift : ∀ x : R3, ∫⁻ y : R3, K (x - y) = ∫⁻ z : R3, K z := fun x =>
    lintegral_sub_left_eq_self K x
  have hpt : ∀ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p ≤
      (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, K (x - y) * (g y) ^ p := fun x => by
    by_cases hp1 : p = 1
    · subst hp1; simp
    · have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      set q : ℝ := p / (p - 1)
      have hconj : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hpgt, ?_⟩
        dsimp only [q]
        field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
        ring
      have hKx : AEMeasurable (fun y : R3 => K (x - y)) volume :=
        (hK.comp (measurable_const.sub measurable_id)).aemeasurable
      have h1 : (∫⁻ y : R3, K (x - y) * g y) =
          ∫⁻ y : R3, (K (x - y) ^ (1 / p) * g y) * (K (x - y) ^ (1 / q)) := by
        refine lintegral_congr fun y => ?_
        have hq0 : 0 ≤ 1 / q := by have := hconj.symm.pos; positivity
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (x := K (x - y)) (1 / p) (1 / q) (by positivity) hq0]
        simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      rw [h1]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        ((hKx.pow_const (1 / p)).mul hg.aemeasurable) (hKx.pow_const (1 / q))
      simp only [Pi.mul_apply] at hhold
      have hA : (∫⁻ y : R3, (K (x - y) ^ (1 / p) * g y) ^ p) = ∫⁻ y : R3, K (x - y) * (g y) ^ p := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
      have hB : (∫⁻ y : R3, (K (x - y) ^ (1 / q)) ^ q) = ∫⁻ z : R3, K z := by
        rw [← hK_shift x]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
      rw [hA, hB] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
      have hp1' : 1 / p * p = 1 := by field_simp [hp0.ne']
      have hqp : 1 / q * p = p - 1 := by dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
      rw [hp1', ENNReal.rpow_one, hqp, mul_comm] at hpow
      exact hpow
  have hmeas_prod : Measurable (fun r : R3 × R3 => K (r.1 - r.2) * (g r.2) ^ p) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const p)
  calc ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p
      ≤ ∫⁻ x : R3, (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, K (x - y) * (g y) ^ p :=
        lintegral_mono hpt
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ x : R3, ∫⁻ y : R3, K (x - y) * (g y) ^ p :=
        lintegral_const_mul _ (hmeas_prod.lintegral_prod_right')
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, ∫⁻ x : R3, K (x - y) * (g y) ^ p := by
        congr 1; exact lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, (∫⁻ z : R3, K z) * (g y) ^ p := by
        congr 1; refine lintegral_congr fun y => ?_
        have hm : Measurable (fun x : R3 => K (x - y)) := hK.comp (measurable_id.sub_const y)
        rw [lintegral_mul_const (g y ^ p) hm, lintegral_sub_right_eq_self K y]
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ((∫⁻ z : R3, K z) * ∫⁻ y : R3, (g y) ^ p) := by
        congr 1; exact lintegral_const_mul _ (hg.pow_const p)
    _ = (∫⁻ z : R3, K z) ^ p * ∫⁻ y : R3, (g y) ^ p := by
        rw [← mul_assoc]
        congr 1
        have h1 : (∫⁻ z : R3, K z) ^ (p - 1) * (∫⁻ z : R3, K z) =
            (∫⁻ z : R3, K z) ^ (p - 1) * (∫⁻ z : R3, K z) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        rw [h1, ← ENNReal.rpow_add_of_nonneg (x := ∫⁻ z : R3, K z) (p - 1) 1 (by linarith) zero_le_one]
        congr 1; ring

/-- `L^1 * L^p -> L^p` Young's inequality for complex functions (Schwartz / measurable). -/
lemma young_L1_Lp {K g : R3 → ℂ} {p : ℝ} (hp : 1 ≤ p)
    (hK : Integrable K volume) (hKm : Measurable K)
    (hg : Integrable (fun y => ‖g y‖ ^ p) volume) (hgm : Measurable g)
    (hconv_m : AEStronglyMeasurable (fun x : R3 => ∫ y : R3, K (x - y) * g y) volume) :
    Integrable (fun x : R3 => ‖∫ y : R3, K (x - y) * g y‖ ^ p) volume ∧
    ∫ x : R3, ‖∫ y : R3, K (x - y) * g y‖ ^ p ≤
      (∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 := young_L1_Lp_ennreal hp hKm.enorm hgm.enorm
  have hK_eq : ∫⁻ z : R3, ‖K z‖ₑ = ENNReal.ofReal (∫ z : R3, ‖K z‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hK]
  have hg_eq : ∫⁻ y : R3, ‖g y‖ₑ ^ p = ENNReal.ofReal (∫ y : R3, ‖g y‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hle_lin : ∫⁻ x : R3, ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p ≤
      ENNReal.ofReal ((∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p) := by
    calc ∫⁻ x : R3, ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p
        ≤ ∫⁻ x : R3, (∫⁻ y : R3, ‖K (x - y)‖ₑ * ‖g y‖ₑ) ^ p := by
          refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hp0.le
          refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
          refine lintegral_congr fun y => enorm_mul _ _
      _ ≤ (∫⁻ z : R3, ‖K z‖ₑ) ^ p * ∫⁻ y : R3, ‖g y‖ₑ ^ p := h1
      _ = ENNReal.ofReal ((∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p) := by
          rw [hK_eq, hg_eq, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _) hp0.le]
  have hint : Integrable (fun x : R3 => ‖∫ y : R3, K (x - y) * g y‖ ^ p) volume := by
    refine ⟨(hconv_m.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun x : R3 => ‖‖∫ y : R3, K (x - y) * g y‖ ^ p‖ₑ) =
        fun x : R3 => ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p := by
      ext x
      rw [Real.enorm_eq_ofReal (by positivity), ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hEq]
    exact lt_of_le_of_lt hle_lin ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
  have hEq : (fun x : R3 => ENNReal.ofReal (‖∫ y : R3, K (x - y) * g y‖ ^ p)) =
      fun x : R3 => ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p := by
    ext x
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hEq]
  exact hle_lin

/-- General Young's inequality in ENNReal: `1 ≤ p ≤ q`, `1/r = 1 + 1/q - 1/p`. -/
lemma young_Lr_Lp_Lq_ennreal {K g : R3 → ℝ≥0∞} {p q r : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hhr : 1 / r = 1 + 1 / q - 1 / p)
    (hK : Measurable K) (hg : Measurable g) :
    (∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q) ^ (1 / q) ≤
      (∫⁻ z : R3, (K z) ^ r) ^ (1 / r) * (∫⁻ y : R3, (g y) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hpeq : p = q
  · subst hpeq
    have hr1 : r = 1 := by
      have h1 : 1 / r = 1 := by linarith
      rw [one_div] at h1; exact inv_eq_one.mp h1
    subst hr1
    simp only [ENNReal.rpow_one, div_self (by norm_num : (1 : ℝ) ≠ 0)]
    have h1 := ENNReal.rpow_le_rpow (young_L1_Lp_ennreal hp hK hg) (by positivity : 0 ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
    exact h1
  · have hpltq : p < q := lt_of_le_of_ne hpq hpeq
    have hr_inv_pos : 0 < 1 / r := by
      have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
      have : 0 < 1 / q := by positivity
      linarith
    have hr0 : 0 < r := by
      have := inv_pos.mpr hr_inv_pos; simpa [one_div] using this
    have hr_le_q : r ≤ q := by
      have : 1 / q ≤ 1 / r := by
        have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
        linarith
      exact (one_div_le_one_div hq0 hr0).mp this
    -- Three-factor Hölder with exponents `a = q`, `b = 1 / (1/p - 1/q)`, `c = 1 / (1 - 1/r)`
    -- Equivalently, two binary Hölders: first split `K * g = (K^(r/q) * g^(p/q)) * (K^(r*(1/p - 1/q)) * g^(p*(1 - 1/r)))`
    -- with `q` and `q' = q / (q - 1)`, then Hölder inside `q'` with `s₁ = (1 - 1/q)/(1/p - 1/q)` and `s₂ = (1 - 1/q)/(1 - 1/r)`!
    have hq1 : 1 < q := lt_of_le_of_lt hp hpltq
    set q' : ℝ := q / (q - 1)
    have hconj_q : q.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq1, ?_⟩
      dsimp only [q']; field_simp [hq0.ne', show q - 1 ≠ 0 by linarith]; ring
    have hq'_pos : 0 < q' := hconj_q.symm.pos
    have h1pq : 0 < 1 / p - 1 / q := sub_pos.mpr ((one_div_lt_one_div hq0 hp0).mpr hpltq)
    have h1p : 0 ≤ 1 - 1 / p := by
      have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
      linarith
    have hqq' : 1 / q + 1 / q' = 1 := by
      simpa [one_div] using hconj_q.inv_add_inv_eq_one
    have hsum_inv : (1 - 1 / p) + (1 / p - 1 / q) = 1 / q' := by linarith
    have hK_shift : ∀ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r = ∫⁻ z : R3, (K z) ^ r := fun x =>
      lintegral_sub_left_eq_self (fun z => (K z) ^ r) x
    have hpt : ∀ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q ≤
        (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
        (∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) *
        (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q)) := fun x => by
      have hKx : AEMeasurable (fun y : R3 => K (x - y)) volume :=
        (hK.comp (measurable_const.sub measurable_id)).aemeasurable
      have hsplit : ∀ y : R3, K (x - y) * g y =
          (K (x - y) ^ (r / q) * g y ^ (p / q)) *
          (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) := fun y => by
        have hKe : r / q + r * (1 - 1 / p) = 1 := by
          have : r / q + r * (1 - 1 / p) = r * (1 + 1 / q - 1 / p) := by ring
          rw [this, ← hhr]; field_simp [hr0.ne']
        have hge : p / q + p * (1 / p - 1 / q) = 1 := by
          field_simp [hp0.ne', hq0.ne']; ring
        have h1 : K (x - y) = K (x - y) ^ (r / q) * K (x - y) ^ (r * (1 - 1 / p)) := by
          rw [← ENNReal.rpow_add_of_nonneg (x := K (x - y)) (r / q) (r * (1 - 1 / p)) (by positivity) (by positivity),
            hKe, ENNReal.rpow_one]
        have h2 : g y = g y ^ (p / q) * g y ^ (p * (1 / p - 1 / q)) := by
          rw [← ENNReal.rpow_add_of_nonneg (x := g y) (p / q) (p * (1 / p - 1 / q)) (by positivity) (by positivity),
            hge, ENNReal.rpow_one]
        conv_lhs => rw [h1, h2]
        ring
      simp_rw [hsplit]
      have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_q
        ((hKx.pow_const (r / q)).mul (hg.aemeasurable.pow_const (p / q)))
        ((hKx.pow_const (r * (1 - 1 / p))).mul (hg.aemeasurable.pow_const (p * (1 / p - 1 / q))))
      simp only [Pi.mul_apply] at hH1
      have hA : ∫⁻ y : R3, (K (x - y) ^ (r / q) * g y ^ (p / q)) ^ q =
          ∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          div_mul_cancel₀ _ hq0.ne', div_mul_cancel₀ _ hq0.ne']
      have hB : (∫⁻ y : R3, (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ^ q') ^ (1 / q') ≤
          (∫⁻ z : R3, (K z) ^ r) ^ (1 - 1 / p) * (∫⁻ y : R3, (g y) ^ p) ^ (1 / p - 1 / q) := by
        by_cases hp1 : p = 1
        · subst hp1
          simp only [div_one, sub_self, mul_zero, ENNReal.rpow_zero, one_mul]
          have h1 : (1 - 1 / q) * q' = 1 := by
            have : 1 - 1 / q = 1 / q' := by linarith
            rw [this, one_div_mul_cancel hq'_pos.ne']
          have hB1 : ∫⁻ y : R3, (g y ^ (1 - 1 / q)) ^ q' = ∫⁻ y : R3, (g y) ^ (1 : ℝ) := by
            refine lintegral_congr fun y => ?_
            rw [← ENNReal.rpow_mul, h1]
          rw [hB1, show (1 - 1 / q : ℝ) = 1 / q' by linarith]
        · have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
          have h1p_pos : 0 < 1 - 1 / p := by
            have : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp_gt1
            linarith
          set α : ℝ := (1 / q') / (1 - 1 / p)
          set β : ℝ := (1 / q') / (1 / p - 1 / q)
          have hconj_ab : α.HolderConjugate β := by
            rw [Real.holderConjugate_iff]
            have hα1 : 1 < α := by dsimp only [α]; rw [one_lt_div h1p_pos]; linarith
            refine ⟨hα1, ?_⟩
            dsimp only [α, β]
            rw [inv_div, inv_div, ← add_div, hsum_inv, div_self (by positivity)]
          have hB0 : ∫⁻ y : R3, (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ^ q' =
              ∫⁻ y : R3, (K (x - y) ^ (r * (1 - 1 / p) * q')) * (g y ^ (p * (1 / p - 1 / q) * q')) := by
            refine lintegral_congr fun y => ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          rw [hB0]
          have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_ab
            (hKx.pow_const (r * (1 - 1 / p) * q')) (hg.aemeasurable.pow_const (p * (1 / p - 1 / q) * q'))
          have hB1 : ∫⁻ y : R3, (K (x - y) ^ (r * (1 - 1 / p) * q')) ^ α = ∫⁻ z : R3, (K z) ^ r := by
            rw [← hK_shift x]
            refine lintegral_congr fun y => ?_
            rw [← ENNReal.rpow_mul]
            congr 1; dsimp only [α]; field_simp [hq'_pos.ne', h1p_pos.ne']
          have hB2 : ∫⁻ y : R3, (g y ^ (p * (1 / p - 1 / q) * q')) ^ β = ∫⁻ y : R3, (g y) ^ p := by
            refine lintegral_congr fun y => ?_
            rw [← ENNReal.rpow_mul]
            congr 1; dsimp only [β]; field_simp [hq'_pos.ne', h1pq.ne']
          rw [hB1, hB2] at hH2
          have hH2' := ENNReal.rpow_le_rpow hH2 (by positivity : 0 ≤ 1 / q')
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hH2'
          have he1 : 1 / α * (1 / q') = 1 - 1 / p := by dsimp only [α]; field_simp [hq'_pos.ne', h1p_pos.ne']
          have he2 : 1 / β * (1 / q') = 1 / p - 1 / q := by dsimp only [β]; field_simp [hq'_pos.ne', h1pq.ne']
          rw [he1, he2] at hH2'
          exact hH2'
      rw [hA] at hH1
      have hH3 : ∫⁻ y : R3, K (x - y) ^ (r / q) * g y ^ (p / q) *
            (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) ≤
          (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) ^ (1 / q) *
            ((∫⁻ z : R3, (K z) ^ r) ^ (1 - 1 / p) * (∫⁻ y : R3, (g y) ^ p) ^ (1 / p - 1 / q)) :=
        hH1.trans (mul_le_mul_right hB _)
      have hpow := ENNReal.rpow_le_rpow hH3 hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hpow
      have hrew : (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
          ((∫⁻ z : R3, (K z) ^ r) ^ ((1 - 1 / p) * q) * (∫⁻ y : R3, (g y) ^ p) ^ ((1 / p - 1 / q) * q)) =
          (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
          (∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) *
          (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q)) := by
        rw [mul_comm (1 - 1 / p) q, mul_comm (1 / p - 1 / q) q, mul_assoc]
      exact hpow.trans_eq hrew
    have hmeas_prod : Measurable (fun w : R3 × R3 => (K (w.1 - w.2)) ^ r * (g w.2) ^ p) :=
      ((hK.comp (measurable_fst.sub measurable_snd)).pow_const r).mul ((hg.comp measurable_snd).pow_const p)
    have hint_q : ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q ≤
        (∫⁻ z : R3, (K z) ^ r) ^ (q / r) * (∫⁻ y : R3, (g y) ^ p) ^ (q / p) := by
      have hswap : ∫⁻ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p =
          (∫⁻ z : R3, (K z) ^ r) * ∫⁻ y : R3, (g y) ^ p := by
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
        have hinner : ∀ y : R3, ∫⁻ x : R3, (K (x - y)) ^ r * (g y) ^ p =
            (∫⁻ z : R3, (K z) ^ r) * (g y) ^ p := fun y => by
          have hm : Measurable (fun x : R3 => (K (x - y)) ^ r) :=
            (hK.comp (measurable_id.sub_const y)).pow_const r
          rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self (fun z => (K z) ^ r) y]
        simp_rw [hinner]
        exact lintegral_const_mul _ (hg.pow_const p)
      calc ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q
          ≤ ∫⁻ x : R3, (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
              ((∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
            lintegral_mono fun x => by rw [← mul_assoc]; exact hpt x
        _ = (∫⁻ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
              ((∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
            lintegral_mul_const _ hmeas_prod.lintegral_prod_right'
        _ = ((∫⁻ z : R3, (K z) ^ r) * (∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p))) *
              ((∫⁻ y : R3, (g y) ^ p) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) := by
            rw [hswap]; ring
        _ = (∫⁻ z : R3, (K z) ^ r) ^ (q / r) * (∫⁻ y : R3, (g y) ^ p) ^ (q / p) := by
            have hmul : ∀ a : ℝ≥0∞, ∀ s : ℝ, 0 ≤ s → a * a ^ s = a ^ (1 + s) := fun a s hs => by
              conv_lhs => lhs; rw [← ENNReal.rpow_one a]
              exact (ENNReal.rpow_add_of_nonneg (x := a) 1 s zero_le_one hs).symm
            congr 1
            · rw [hmul _ _ (by positivity)]
              congr 1
              have : 1 + q * (1 - 1 / p) = q * (1 + 1 / q - 1 / p) := by field_simp [hq0.ne']; ring
              rw [this, ← hhr]; ring
            · rw [hmul _ _ (by positivity)]
              congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hfin := ENNReal.rpow_le_rpow hint_q (by positivity : 0 ≤ 1 / q)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hfin
    have he1 : q / r * (1 / q) = 1 / r := by field_simp [hq0.ne', hr0.ne']
    have he2 : q / p * (1 / q) = 1 / p := by field_simp [hq0.ne', hp0.ne']
    rw [he1, he2] at hfin
    exact hfin

/-! ### Section 5: Littlewood-Paley operators, Plancherel, and Bernstein inequalities -/

noncomputable def P_leS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  multOp (φScaledS M hM) f

noncomputable def P_gtS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  f - P_leS M hM f

noncomputable def P_dyS (k : ℤ) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  multOp (ψScaledS k) f

lemma P_leS_coe (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 => ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) x :=
  multOp_coe (φScaledS M hM) f x

lemma P_gtS_coe (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_gtS M hM f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 => ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) x := by
  have h1 : (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x - (P_leS M hM f : R3 → ℂ) x := rfl
  rw [h1, P_leS_coe]
  have hf_inv : (f : R3 → ℂ) x = fourierInv (fourier (f : R3 → ℂ)) x := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe f]; exact (fourier f).integrable
    exact (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
  rw [hf_inv]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hint1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 → ℂ) ξ) volume := by
    refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]; exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul (fourier f).continuous).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
  have hint2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * (((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ)) volume := by
    refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]
      have hc : Continuous (fun ξ : R3 => ((φBump (M⁻¹ • ξ) : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.continuous).comp (contDiff_φBump_scaled M⁻¹).continuous
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul (hc.mul (fourier f).continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (φBump_nonneg _), ← congrFun (SchwartzMap.fourier_coe f) ξ]
      exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext ξ; push_cast; ring

lemma P_dyS_coe (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_dyS k f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 =>
        ((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) *
          fourier (f : R3 → ℂ) ξ) x := by
  rw [P_dyS, multOp_coe]
  exact congr_arg (fun g : R3 → ℂ => fourierInv g x) (funext fun ξ => by rw [ψScaledS_apply])

lemma fourier_P_leS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_leS M hM f : R3 → ℂ) ξ = ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ :=
  fourier_multOp (φScaledS M hM) f ξ

lemma fourier_P_gtS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_gtS M hM f : R3 → ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ := by
  have hsub : (fourier (P_gtS M hM f) : SchwartzMap R3 ℂ) ξ =
      (fourier f : SchwartzMap R3 ℂ) ξ - (fourier (P_leS M hM f) : SchwartzMap R3 ℂ) ξ := by
    change (SchwartzMap.fourierTransformCLM ℂ (f - P_leS M hM f)) ξ = _
    rw [map_sub]; rfl
  rw [← congrFun (SchwartzMap.fourier_coe (P_gtS M hM f)) ξ, hsub,
    congrFun (SchwartzMap.fourier_coe f) ξ, congrFun (SchwartzMap.fourier_coe (P_leS M hM f)) ξ,
    fourier_P_leS]
  push_cast; ring

lemma fourier_P_dyS (k : ℤ) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_dyS k f : R3 → ℂ) ξ =
      ((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) *
        fourier (f : R3 → ℂ) ξ := by
  rw [P_dyS, fourier_multOp, ψScaledS_apply]

lemma P_dyS_reproducing (k : ℤ) (f : SchwartzMap R3 ℂ) :
    P_dyS k f = multOp (ψFatScaledS k) (P_dyS k f) := by
  refine SchwartzMap.ext fun x => ?_
  have h1 : (multOp (ψFatScaledS k) (P_dyS k f) : R3 → ℂ) x =
      fourierInv (fun ξ : R3 => (ψFatScaledS k : R3 → ℂ) ξ * fourier (P_dyS k f : R3 → ℂ) ξ) x :=
    multOp_coe _ _ x
  rw [h1, P_dyS, multOp_coe]
  refine congr_arg (fun g : R3 → ℂ => fourierInv g x) (funext fun ξ => ?_)
  rw [fourier_multOp, ← mul_assoc, ψFatScaledS_mul_ψScaledS]

lemma P_leS_sub_eq_sum_P_dyS {m n : ℤ} (hmn : m ≤ n) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x -
    (P_leS ((2 : ℝ) ^ m) (by positivity) f : R3 → ℂ) x =
    ∑ k ∈ Finset.Ioc m n, (P_dyS k f : R3 → ℂ) x := by
  have hsum : P_leS ((2 : ℝ) ^ n) (by positivity) f - P_leS ((2 : ℝ) ^ m) (by positivity) f =
      ∑ k ∈ Finset.Ioc m n, P_dyS k f := by
    have htele : φScaledS ((2 : ℝ) ^ n) (by positivity) - φScaledS ((2 : ℝ) ^ m) (by positivity) =
        ∑ k ∈ Finset.Ioc m n, ψScaledS k := by
      refine SchwartzMap.ext fun ξ => ?_
      change (φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ) - (φBump (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ) =
        (∑ k ∈ Finset.Ioc m n, ψScaledS k : SchwartzMap R3 ℂ) ξ
      rw [SchwartzMap.sum_apply]
      have hterm : ∀ k : ℤ, (ψScaledS k : R3 → ℂ) ξ =
          (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ) - (φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℂ) := fun k => by
        rw [ψScaledS_apply]; push_cast; rfl
      simp_rw [hterm]
      have htele_int : ∀ (g : ℤ → ℂ) (d : ℕ),
          ∑ k ∈ Finset.Ioc m (m + (d : ℤ)), (g k - g (k - 1)) = g (m + (d : ℤ)) - g m := fun g d => by
        induction d with
        | zero => simp
        | succ d ih =>
          have hset : Finset.Ioc m (m + ((d + 1 : ℕ) : ℤ)) =
              insert (m + (d : ℤ) + 1) (Finset.Ioc m (m + (d : ℤ))) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
          have hcast : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
          rw [hcast, add_sub_cancel_right]; ring
      have hd := htele_int (fun k : ℤ => (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ)) (n - m).toNat
      have hnm : m + ((n - m).toNat : ℤ) = n := by omega
      rw [hnm] at hd; exact hd.symm
    have hlin : ∀ S : Finset ℤ, (∑ k ∈ S, P_dyS k f) = multOp (∑ k ∈ S, ψScaledS k) f := fun S => by
      induction S using Finset.cons_induction with
      | empty =>
        refine SchwartzMap.ext fun y => ?_
        simp [multOp_coe, Real.fourierInv_eq]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        refine SchwartzMap.ext fun y => ?_
        change (P_dyS a f : R3 → ℂ) y + (multOp (∑ k ∈ s, ψScaledS k) f : R3 → ℂ) y =
          (multOp (ψScaledS a + ∑ k ∈ s, ψScaledS k) f : R3 → ℂ) y
        rw [P_dyS, multOp_coe, multOp_coe, multOp_coe]
        simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.add_apply]
        have hint : ∀ m : SchwartzMap R3 ℂ,
            Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) * (m ξ * fourier (f : R3 → ℂ) ξ)) volume := fun m => by
          obtain ⟨C, hC⟩ := m.decay' 0 0
          refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun ξ => ?_)
          · rw [← SchwartzMap.fourier_coe f]
            exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
              (m.continuous.mul (fourier f).continuous)).aestronglyMeasurable
          · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
            have hm0 : ‖m ξ‖ ≤ C := by change ‖m.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
            exact mul_le_mul_of_nonneg_right (hm0.trans (le_max_left _ _)) (norm_nonneg _)
        rw [← integral_add (hint _) (hint _)]
        congr 1; ext ξ; ring
    rw [hlin, ← htele]
    refine SchwartzMap.ext fun y => ?_
    change (P_leS ((2 : ℝ) ^ n) _ f : R3 → ℂ) y - (P_leS ((2 : ℝ) ^ m) _ f : R3 → ℂ) y = _
    rw [P_leS, P_leS, multOp_coe, multOp_coe, multOp_coe]
    simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.sub_apply]
    have hint : ∀ g : SchwartzMap R3 ℂ,
        Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) * (g ξ * fourier (f : R3 → ℂ) ξ)) volume := fun g => by
      obtain ⟨C, hC⟩ := g.decay' 0 0
      refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · rw [← SchwartzMap.fourier_coe f]
        exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
          (g.continuous.mul (fourier f).continuous)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
        have hg0 : ‖g ξ‖ ≤ C := by change ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
        exact mul_le_mul_of_nonneg_right (hg0.trans (le_max_left _ _)) (norm_nonneg _)
    rw [← integral_sub (hint _) (hint _)]
    congr 1; ext ξ; ring
  have hx := congr_arg (fun g : SchwartzMap R3 ℂ => g x) hsum
  simpa only [SchwartzMap.sub_apply, SchwartzMap.sum_apply] using hx

lemma tendsto_P_leS_neg_infty (f : SchwartzMap R3 ℂ) (x : R3) :
    Tendsto (fun m : ℕ => (P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 → ℂ) x) atTop (nhds 0) := by
  have hnorm : ∀ m : ℕ, ‖(P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 → ℂ) x‖ ≤
      ∫ ξ : R3, (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 → ℂ) ξ‖ else 0) := fun m => by
    rw [P_leS_coe]
    simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint1 : Integrable (fun ξ : R3 => ‖(Real.fourierChar (inner ℝ ξ x) : ℂ) *
        (((φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ)‖) volume := by
      refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · rw [← SchwartzMap.fourier_coe f]
        have hc : Continuous (fun ξ : R3 => ((φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.continuous.comp (contDiff_φBump_scaled _).continuous
        exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
          (hc.mul (fourier f).continuous)).norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), ← congrFun (SchwartzMap.fourier_coe f) ξ]
        exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
    have hint2 : Integrable (fun ξ : R3 =>
        if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 → ℂ) ξ‖ else 0) volume := by
      refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
          (measurableSet_le continuous_norm.measurable
            (measurable_const (a := 2 * (2 : ℝ) ^ (-(m : ℤ)))))).congr
          (ae_of_all _ fun ξ => by
            rw [Set.indicator_apply, congrFun (SchwartzMap.fourier_coe f) ξ]
            change (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 → ℂ) ξ‖ else 0) = _
            rfl)
      · rw [← congrFun (SchwartzMap.fourier_coe f) ξ]
        split_ifs <;> simp [norm_nonneg]
    refine integral_mono hint1 hint2 fun ξ => ?_
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (φBump_nonneg _)]
    split_ifs with hle
    · exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
    · push_neg at hle
      have hge2 : 2 ≤ ‖((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
      rw [φBump_eq_zero hge2, zero_mul]
  have htend : Tendsto (fun m : ℕ =>
      ∫ ξ : R3, if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 → ℂ) ξ‖ else 0) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : R3, (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖(fourier f : SchwartzMap R3 ℂ) ξ‖) ?_
      (fourier f).integrable.norm ?_ ?_
    · intro m
      exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
        (measurableSet_le continuous_norm.measurable
          (measurable_const (a := 2 * (2 : ℝ) ^ (-(m : ℤ)))))).congr
        (ae_of_all _ fun ξ => by
          rw [Set.indicator_apply, congrFun (SchwartzMap.fourier_coe f) ξ]
          change (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 → ℂ) ξ‖ else 0) = _
          rfl)
    · intro m
      exact ae_of_all _ fun ξ => by
        rw [congrFun (SchwartzMap.fourier_coe f) ξ]
        split_ifs <;> simp [norm_nonneg]
    · have hae : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with ξ hξ
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have h2tend : Tendsto (fun m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) atTop (nhds 0) := by
        have h1 : (fun m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ => 2 * ((1 / 2 : ℝ) ^ m) := by
          ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [h1]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      have hev : ∀ᶠ m : ℕ in atTop, ¬ ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        filter_upwards [h2tend.eventually (gt_mem_nhds hξpos)] with m hm
        exact not_le.mpr hm
      exact tendsto_const_nhds.congr' (hev.mono fun m hm => (if_neg hm).symm)
  exact squeeze_zero_norm hnorm htend

/- Section 6: Plancherel, Bernstein inequalities, Schur's test, and L:4infty -/

lemma plancherel_L2 (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
  simpa [SchwartzMap.fourier_coe] using (SchwartzMap.integral_norm_sq_fourier f).symm

lemma freq_kin_integrable (f : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
  set g : SchwartzMap R3 ℂ := fourier f
  have hfg : ∀ ξ : R3, fourier (f : R3 → ℂ) ξ = g ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  simp_rw [hfg]
  obtain ⟨C, hC⟩ := g.decay' 2 0
  refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ max C 0 := by
    have h0 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ C := by
      change ‖ξ‖ ^ 2 * ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
    exact h0.trans (le_max_left _ _)
  calc ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖g ξ‖) * ‖g ξ‖ := by ring
    _ ≤ max C 0 * ‖g ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma plancherel_kinetic_exact (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
  have hint_norm2 := freq_kin_integrable f
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]
      exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier f).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
    have hm := (schwartzPdc j f).memLp 2 volume
    simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    change ∫ x : R3, ‖(schwartzPdc j f : R3 → ℂ) x‖ ^ 2 = _
    rw [plancherel_L2 (schwartzPdc j f)]
    have hfun : (fun ξ : R3 => ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ : R3 => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ
      rw [fourier_schwartzPdc, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
  simp_rw [hterm]
  rw [← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ fun j _ => hint_j j]
  congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma schwartz_integrable_norm_rpow (f : SchwartzMap R3 ℂ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ p) volume := by
  have hp0 : 0 < p := by linarith
  have hm : MemLp (f : R3 → ℂ) (ENNReal.ofReal p) volume := f.memLp (ENNReal.ofReal p) volume
  have h1 := hm.integrable_norm_rpow (by positivity) (by simp)
  simpa only [ENNReal.toReal_ofReal hp0.le] using h1

/-- Universal Schwartz kernel constants. -/
noncomputable def C_Kφ : ℝ := ∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖
noncomputable def C_Kψ : ℝ := ∫ z : R3, ‖fourierInv (ψSchwartz : R3 → ℂ) z‖
noncomputable def C_Kfat (r : ℝ) : ℝ := (∫ z : R3, ‖fourierInv (ψFatSchwartz : R3 → ℂ) z‖ ^ r) ^ (1 / r)
noncomputable def C_Kinv : ℝ := ∑ j : Fin 3, ∫ z : R3, ‖fourierInv (invDerivS j : R3 → ℂ) z‖

lemma C_Kφ_nonneg : 0 ≤ C_Kφ := integral_nonneg fun _ => norm_nonneg _
lemma C_Kψ_nonneg : 0 ≤ C_Kψ := integral_nonneg fun _ => norm_nonneg _
lemma C_Kfat_nonneg (r : ℝ) : 0 ≤ C_Kfat r := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
lemma C_Kinv_nonneg : 0 ≤ C_Kinv := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

/-- `P_le` is uniformly bounded on `L^p` for all `1 ≤ p`. -/
lemma bernstein_P_le_Lp {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(P_leS M hM f : R3 → ℂ) x‖ ^ p ≤ C_Kφ ^ p * ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ p := by
  have hconv : ∀ x : R3, (P_leS M hM f : R3 → ℂ) x =
      ∫ y : R3, fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (f : R3 → ℂ) y :=
    multOp_eq_conv (φScaledS M hM) f
  simp_rw [hconv]
  have hKi : Integrable (fourierInv (φScaledS M hM : R3 → ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).integrable
  have hKm : Measurable (fourierInv (φScaledS M hM : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
  have hcm : AEStronglyMeasurable (fun x : R3 => ∫ y : R3, fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (f : R3 → ℂ) y) volume := by
    simp_rw [← hconv]; exact (P_leS M hM f).continuous.aestronglyMeasurable
  have hy := (young_L1_Lp hp hKi hKm (schwartz_integrable_norm_rpow f hp) f.continuous.measurable hcm).2
  have hKnorm : ∫ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ = C_Kφ := by
    have hscale : ∀ z : R3, fourierInv (φScaledS M hM : R3 → ℂ) z =
        ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 → ℂ) (M • z) := fun z =>
      fourierInv_comp_smul φSchwartz hM z
    simp_rw [hscale]
    have h1 := integral_scaled_norm_rpow (K := fourierInv (φSchwartz : R3 → ℂ)) (p := 1) hM
    simpa [C_Kφ] using h1
  rwa [hKnorm] at hy

/-- General Bernstein `L^p -> L^q` on a dyadic block `P_dyS k f` (`1 ≤ p ≤ q < ∞`). -/
lemma bernstein_Pdy_Lq_from_Lp {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhr : 1 / r = 1 + 1 / q - 1 / p) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ q) ^ (1 / q) ≤
      C_Kfat r * ((2 : ℝ) ^ k) ^ (3 / p - 3 / q) * (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr_inv_pos : 0 < 1 / r := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    have : 0 < 1 / q := by positivity
    linarith
  have hr0 : 0 < r := by simpa [one_div] using inv_pos.mpr hr_inv_pos
  have hr1 : 1 ≤ r := by
    have : 1 / r ≤ 1 := by
      have : 1 / q ≤ 1 / p := (one_div_le_one_div hq0 hp0).mpr hpq
      linarith
    exact (div_le_one hr0).mp this
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hrep : ∀ x : R3, (P_dyS k f : R3 → ℂ) x =
      ∫ y : R3, fourierInv (ψFatScaledS k : R3 → ℂ) (x - y) * (P_dyS k f : R3 → ℂ) y := fun x => by
    conv_lhs => rw [P_dyS_reproducing k f]
    exact multOp_eq_conv (ψFatScaledS k) (P_dyS k f) x
  have hKm : Measurable (fourierInv (ψFatScaledS k : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψFatScaledS k)).continuous.measurable
  have hY := young_Lr_Lp_Lq_ennreal hp hpq hhr hKm.enorm (P_dyS k f).continuous.measurable.enorm
  have hscale : ∀ z : R3, fourierInv (ψFatScaledS k : R3 → ℂ) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (ψFatSchwartz : R3 → ℂ) (M • z) := fun z => by
    have hfun : (ψFatScaledS k : R3 → ℂ) = fun ξ : R3 => (ψFatSchwartz : R3 → ℂ) (M⁻¹ • ξ) :=
      funext (ψFatScaledS_eq_comp k)
    rw [hfun]
    exact fourierInv_comp_smul ψFatSchwartz hM z
  have hKr_int : Integrable (fun z : R3 => ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ ^ r) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact schwartz_integrable_norm_rpow (fourierInv (ψFatScaledS k)) hr1
  have hKr_val : (∫ z : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ ^ r) ^ (1 / r) =
      C_Kfat r * M ^ (3 / p - 3 / q) := by
    simp_rw [hscale]
    rw [integral_scaled_norm_rpow hM, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
      ← Real.rpow_mul hM.le, mul_comm]
    congr 2
    have hexp : (3 * r - 3) * (1 / r) = 3 * (1 - 1 / r) := by field_simp [hr0.ne']
    rw [hexp, hhr]; ring
  have h_eq_lin : ∀ (g : SchwartzMap R3 ℂ) (s : ℝ), 1 ≤ s →
      (∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ s) ^ (1 / s) =
        ENNReal.ofReal ((∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ s) ^ (1 / s)) := fun g s hs => by
    have hs0 : 0 < s := by linarith
    have hint := schwartz_integrable_norm_rpow g hs
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
  have h_eq_K : (∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ₑ ^ r) ^ (1 / r) =
      ENNReal.ofReal (C_Kfat r * M ^ (3 / p - 3 / q)) := by
    rw [← hKr_val, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hKr_int (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  have hCnn : 0 ≤ C_Kfat r * M ^ (3 / p - 3 / q) := mul_nonneg (C_Kfat_nonneg r) (by positivity)
  have hfnn : 0 ≤ (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCnn hfnn)]
  rw [ENNReal.ofReal_mul hCnn, ← h_eq_lin (P_dyS k f) q (hp.trans hpq),
    ← h_eq_lin (P_dyS k f) p hp, ← h_eq_K]
  refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans hY
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hq0.le
  rw [hrep x]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  refine lintegral_congr fun y => enorm_mul _ _

/-- Bernstein `L^p -> L^∞` on a dyadic block `P_dyS k f` for `1 < p`. -/
lemma bernstein_Pdy_Linf_from_Lp {p : ℝ} (hp : 1 < p) (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 → ℂ) x‖ ≤
      C_Kfat (p / (p - 1)) * ((2 : ℝ) ^ k) ^ (3 / p) * (∫ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩; dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]; ring
  have hq0 : 0 < q := hconj.symm.pos
  have hq1 : 1 ≤ q := hconj.symm.lt.le
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hrep : (P_dyS k f : R3 → ℂ) x =
      ∫ y : R3, fourierInv (ψFatScaledS k : R3 → ℂ) (x - y) * (P_dyS k f : R3 → ℂ) y := by
    conv_lhs => rw [P_dyS_reproducing k f]
    exact multOp_eq_conv (ψFatScaledS k) (P_dyS k f) x
  rw [hrep]
  have hscale : ∀ z : R3, fourierInv (ψFatScaledS k : R3 → ℂ) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (ψFatSchwartz : R3 → ℂ) (M • z) := fun z => by
    have hfun : (ψFatScaledS k : R3 → ℂ) = fun ξ : R3 => (ψFatSchwartz : R3 → ℂ) (M⁻¹ • ξ) :=
      funext (ψFatScaledS_eq_comp k)
    rw [hfun]; exact fourierInv_comp_smul ψFatSchwartz hM z
  have hKm : Measurable (fourierInv (ψFatScaledS k : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψFatScaledS k)).continuous.measurable
  have hKq_int : Integrable (fun z : R3 => ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ ^ q) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact schwartz_integrable_norm_rpow (fourierInv (ψFatScaledS k)) hq1
  have hKq_val : (∫ z : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ ^ q) ^ (1 / q) =
      C_Kfat q * M ^ (3 / p) := by
    simp_rw [hscale]
    rw [integral_scaled_norm_rpow hM, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
      ← Real.rpow_mul hM.le, mul_comm]
    congr 2
    have hexp : (3 * q - 3) * (1 / q) = 3 * (1 - 1 / q) := by field_simp [hq0.ne']
    have h1q : 1 - 1 / q = 1 / p := by
      have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith
    rw [hexp, h1q]; ring
  have hCnn : 0 ≤ C_Kfat q * M ^ (3 / p) := mul_nonneg (C_Kfat_nonneg q) (by positivity)
  have hfnn : 0 ≤ (∫ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCnn hfnn)]
  rw [ofReal_norm, ENNReal.ofReal_mul hCnn]
  have hKxm : Measurable (fun y : R3 => ‖fourierInv (ψFatScaledS k : R3 → ℂ) (x - y)‖ₑ) :=
    (hKm.comp (measurable_const.sub measurable_id)).enorm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
    hKxm.aemeasurable (P_dyS k f).continuous.measurable.enorm.aemeasurable
  have hshift : ∫⁻ y : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) (x - y)‖ₑ ^ q =
      ∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ₑ ^ q :=
    lintegral_sub_left_eq_self (fun z => ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ₑ ^ q) x
  rw [hshift] at hH
  have hlin_K : (∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 → ℂ) z‖ₑ ^ q) ^ (1 / q) =
      ENNReal.ofReal (C_Kfat q * M ^ (3 / p)) := by
    rw [← hKq_val, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hKq_int (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  have hlin_f : (∫⁻ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ₑ ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∫ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ ^ p) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow (P_dyS k f) hp.le)
      (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [← hlin_K, ← hlin_f]
  refine ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => enorm_mul _ _)).trans hH

/-- Inverse Bernstein: `‖P_dy k f‖_{L^p} ≤ C_Kinv * (2^k)⁻¹ * ∑_j ‖∂_j P_dy k f‖_{L^p}` for `1 ≤ p`. -/
lemma bernstein_Pdy_Lp_from_grad_Lp {p : ℝ} (hp : 1 ≤ p) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
      C_Kinv * ((2 : ℝ) ^ k)⁻¹ *
        ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  -- Scaled inverse-derivative multiplier `invDerivScaled j k`
  let invSc (j : Fin 3) : SchwartzMap R3 ℂ :=
    mkCompactSchwartz
      ((hasCompactSupport_invDerivFun j).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero hM.ne')))
      ((contDiff_invDerivFun j).comp (contDiff_const_smul M⁻¹))
  have hinv_eq : ∀ x : R3, (P_dyS k f : R3 → ℂ) x =
      ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x := fun x => by
    have hsumF : ∀ ξ : R3,
        fourier (P_dyS k f : R3 → ℂ) ξ =
        ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (invSc j : R3 → ℂ) ξ * fourier (schwartzPdc j (P_dyS k f) : R3 → ℂ) ξ := fun ξ => by
      have h1 : fourier (P_dyS k f : R3 → ℂ) ξ = (ψFatScaledS k : R3 → ℂ) ξ * fourier (P_dyS k f : R3 → ℂ) ξ := by
        rw [P_dyS, fourier_multOp, ← mul_assoc, ψFatScaledS_mul_ψScaledS]
      rw [h1, ψFatScaledS_eq_comp, ψFatSchwartz_apply, ← sum_invDerivS_mul (M⁻¹ • ξ), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fourier_schwartzPdc]
      have hcoord : (M⁻¹ • ξ) j = M⁻¹ * ξ j := rfl
      change (invDerivFun j (M⁻¹ • ξ) * (2 * Real.pi * Complex.I * ((M⁻¹ • ξ) j : ℂ))) * fourier (P_dyS k f : R3 → ℂ) ξ =
        ((M⁻¹ : ℝ) : ℂ) * (invDerivFun j (M⁻¹ • ξ) * ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (P_dyS k f : R3 → ℂ) ξ))
      rw [hcoord]; push_cast; ring
    have hS : P_dyS k f = ((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) := by
      refine SchwartzMap.ext fun y => ?_
      have hF : ∀ ξ : R3, fourier (P_dyS k f : R3 → ℂ) ξ =
          fourier ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
        rw [hsumF ξ]
        have hlin : (fourier (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))) : SchwartzMap R3 ℂ) ξ =
            ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (fourier (multOp (invSc j) (schwartzPdc j (P_dyS k f))) : SchwartzMap R3 ℂ) ξ := by
          change (SchwartzMap.fourierTransformCLM ℂ (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)))) ξ = _
          rw [map_smul, map_sum, SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul]; rfl
        rw [← congrFun (SchwartzMap.fourier_coe _) ξ, hlin]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [congrFun (SchwartzMap.fourier_coe _) ξ, fourier_multOp]
      have hfi1 : Integrable (fourier (P_dyS k f : R3 → ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier (P_dyS k f)).integrable
      have hfi2 : Integrable (fourier ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 → ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]
        exact (FourierTransform.fourier (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)))).integrable
      have hL := congrFun ((P_dyS k f).continuous.fourierInv_fourier_eq (P_dyS k f).integrable hfi1) y
      have hR := congrFun ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))).continuous.fourierInv_fourier_eq
        (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))).integrable hfi2) y
      change (P_dyS k f : R3 → ℂ) y = ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 → ℂ) y
      rw [← hL, ← hR]
      exact congr_arg (fun g : R3 → ℂ => fourierInv g y) (funext hF)
    have hx := congr_arg (fun g : SchwartzMap R3 ℂ => g x) hS
    simpa only [SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul] using hx
  -- Bound each summand by Young L^1 * L^p -> L^p and combine via triangle inequality in L^p
  have hterm : ∀ j : Fin 3,
      (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
        (∫ z : R3, ‖fourierInv (invDerivS j : R3 → ℂ) z‖) *
          (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := fun j => by
    have hconv : ∀ x : R3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x =
        ∫ y : R3, fourierInv (invSc j : R3 → ℂ) (x - y) * (schwartzPdc j (P_dyS k f) : R3 → ℂ) y :=
      multOp_eq_conv (invSc j) (schwartzPdc j (P_dyS k f))
    have hKi : Integrable (fourierInv (invSc j : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invSc j)).integrable
    have hKm : Measurable (fourierInv (invSc j : R3 → ℂ)) := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invSc j)).continuous.measurable
    have hcm : AEStronglyMeasurable (fun x : R3 => ∫ y : R3, fourierInv (invSc j : R3 → ℂ) (x - y) * (schwartzPdc j (P_dyS k f) : R3 → ℂ) y) volume := by
      simp_rw [← hconv]; exact (multOp (invSc j) (schwartzPdc j (P_dyS k f))).continuous.aestronglyMeasurable
    have hy := (young_L1_Lp hp hKi hKm (schwartz_integrable_norm_rpow (schwartzPdc j (P_dyS k f)) hp)
      (schwartzPdc j (P_dyS k f)).continuous.measurable hcm).2
    have hKnorm : ∫ z : R3, ‖fourierInv (invSc j : R3 → ℂ) z‖ = ∫ z : R3, ‖fourierInv (invDerivS j : R3 → ℂ) z‖ := by
      have hsc : ∀ z : R3, fourierInv (invSc j : R3 → ℂ) z =
          ((M ^ 3 : ℝ) : ℂ) * fourierInv (invDerivS j : R3 → ℂ) (M • z) := fun z =>
        fourierInv_comp_smul (invDerivS j) hM z
      simp_rw [hsc]
      simpa using integral_scaled_norm_rpow (K := fourierInv (invDerivS j : R3 → ℂ)) (p := 1) hM
    rw [hKnorm] at hy
    simp_rw [← hconv] at hy
    have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ => norm_nonneg _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
    simpa only [schwartzPdc_apply] using hpow
  -- Triangle inequality in L^p (`eLpNorm_add_le`) via `Lp` norm on Fin 3
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hnorm_toLp : ∀ g : SchwartzMap R3 ℂ,
      ‖g.toLp (ENNReal.ofReal p) volume‖ = (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ p) ^ (1 / p) := fun g => by
    rw [Lp.norm_def, eLpNorm_congr_ae (g.coeFn_toLp (ENNReal.ofReal p) volume),
      eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp)]
    simp only [ENNReal.toReal_ofReal hp0.le]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
    congr 2
    rw [ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow g hp) (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hsum_Lp : (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
      M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by
    rw [← hnorm_toLp (P_dyS k f)]
    have heq : (P_dyS k f).toLp (ENNReal.ofReal p) volume =
        ((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume := by
      apply Lp.ext
      have h1 := (P_dyS k f).coeFn_toLp (ENNReal.ofReal p) volume
      have h2 := Lp.coeFn_smul ((M⁻¹ : ℝ) : ℂ) (∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
      have h3 : (↑(∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume) : R3 → ℂ) =ᵐ[volume]
          fun x => ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x := by
        simp only [Fin.sum_univ_three]
        have ha1 := Lp.coeFn_add
          ((multOp (invSc 0) (schwartzPdc 0 (P_dyS k f))).toLp (ENNReal.ofReal p) volume +
           (multOp (invSc 1) (schwartzPdc 1 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
          ((multOp (invSc 2) (schwartzPdc 2 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
        have ha2 := Lp.coeFn_add
          ((multOp (invSc 0) (schwartzPdc 0 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
          ((multOp (invSc 1) (schwartzPdc 1 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
        have h4 : ∀ j : Fin 3, ((multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume : R3 → ℂ) =ᵐ[volume]
            (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) :=
          fun j => (multOp (invSc j) (schwartzPdc j (P_dyS k f))).coeFn_toLp (ENNReal.ofReal p) volume
        filter_upwards [ha1, ha2, h4 0, h4 1, h4 2] with x hxa1 hxa2 h0 h1' h2'
        simp only [Pi.add_apply] at hxa1 hxa2
        rw [hxa1, hxa2, h0, h1', h2']
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, hx3, hinv_eq x, smul_eq_mul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM.le)
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => hnorm_toLp _
  refine hsum_Lp.trans ?_
  calc M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 → ℂ) x‖ ^ p) ^ (1 / p)
      ≤ M⁻¹ * ∑ j : Fin 3, (∫ z : R3, ‖fourierInv (invDerivS j : R3 → ℂ) z‖) *
          (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ∑ j : Fin 3, C_Kinv * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hM.le)
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
        exact Finset.single_le_sum (f := fun i : Fin 3 => ∫ z : R3, ‖fourierInv (invDerivS i : R3 → ℂ) z‖)
          (fun i _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ j)
    _ = C_Kinv * M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
        rw [← Finset.mul_sum]; ring

/-- Finite-sum Schur's test for exponential decay `2^(-α |k - m|)`. -/
lemma schur_test_finset (S : Finset ℤ) {α : ℝ} (hα : 0 < α) (a b : ℤ → ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k) (hb : ∀ m ∈ S, 0 ≤ b m) :
    ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m ≤
      (2 / (1 - (2 : ℝ) ^ (-α))) *
        (∑ k ∈ S, (a k) ^ 2) ^ (1 / 2 : ℝ) * (∑ m ∈ S, (b m) ^ 2) ^ (1 / 2 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  have hrow : ∀ k : ℤ, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 2 / (1 - r) := fun k => by
    -- Split S into `{m ∈ S | m ≥ k}` and `{m ∈ S | m < k}` and bound each by `∑_{n=0}^N r^n ≤ 1/(1-r)`
    have hsplit : ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
        (∑ m ∈ S.filter (fun m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) +
        (∑ m ∈ S.filter (fun m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) :=
      (Finset.sum_filter_add_sum_filter_not S (fun m => k ≤ m) _).symm
    rw [hsplit]
    have hge : ∑ m ∈ S.filter (fun m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 1 / (1 - r) := by
      let f : ℤ → ℕ := fun m => (m - k).toNat
      have hinj : Set.InjOn f (S.filter (fun m => k ≤ m) : Set ℤ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1 : ((m₁ - k).toNat : ℤ) = m₁ - k := Int.toNat_of_nonneg (by linarith)
        have h2 : ((m₂ - k).toNat : ℤ) = m₂ - k := Int.toNat_of_nonneg (by linarith)
        dsimp only [f] at heq
        omega
      have hsum_eq : ∑ m ∈ S.filter (fun m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
          ∑ n ∈ (S.filter (fun m => k ≤ m)).image f, r ^ n := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        have hnat : ((f m : ℕ) : ℝ) = (m - k : ℝ) := by
          dsimp only [f]
          have h1 : ((m - k).toNat : ℤ) = m - k := Int.toNat_of_nonneg (by linarith)
          exact_mod_cast h1
        have habs : |(k - m : ℝ)| = (m - k : ℝ) := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, ← hnat, ← Real.rpow_natCast r (f m)]
        dsimp only [r]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hsum_eq]
      set T := (S.filter (fun m => k ≤ m)).image f
      set N := T.sup id + 1
      have hsub : T ⊆ Finset.range N := fun n hn => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
    have hlt : ∑ m ∈ S.filter (fun m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 1 / (1 - r) := by
      let f : ℤ → ℕ := fun m => (k - m).toNat
      have hinj : Set.InjOn f (S.filter (fun m => ¬ k ≤ m) : Set ℤ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1 : ((k - m₁).toNat : ℤ) = k - m₁ := Int.toNat_of_nonneg (by linarith)
        have h2 : ((k - m₂).toNat : ℤ) = k - m₂ := Int.toNat_of_nonneg (by linarith)
        dsimp only [f] at heq
        omega
      have hsum_eq : ∑ m ∈ S.filter (fun m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
          ∑ n ∈ (S.filter (fun m => ¬ k ≤ m)).image f, r ^ n := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        have hnat : ((f m : ℕ) : ℝ) = (k - m : ℝ) := by
          dsimp only [f]
          have h1 : ((k - m).toNat : ℤ) = k - m := Int.toNat_of_nonneg (by linarith)
          exact_mod_cast h1
        have habs : |(k - m : ℝ)| = (k - m : ℝ) := abs_of_nonneg (by linarith)
        rw [habs, ← hnat, ← Real.rpow_natCast r (f m)]
        dsimp only [r]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hsum_eq]
      set T := (S.filter (fun m => ¬ k ≤ m)).image f
      set N := T.sup id + 1
      have hsub : T ⊆ Finset.range N := fun n hn => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
    have h2r : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
    linarith
  set A := (∑ k ∈ S, (a k) ^ 2) ^ (1 / 2 : ℝ)
  set B := (∑ m ∈ S, (b m) ^ 2) ^ (1 / 2 : ℝ)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  by_cases hAzero : A = 0
  · have ha0 : ∀ k ∈ S, a k = 0 := fun k hk => by
      have hsq : ∑ i ∈ S, (a i) ^ 2 = 0 := by
        have h1 : A ^ 2 = ∑ i ∈ S, (a i) ^ 2 := by
          dsimp only [A]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          norm_num
        rw [← h1, hAzero]; norm_num
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp hsq k hk
      exact sq_eq_zero_iff.mp hk0
    have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m = 0 :=
      Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun m _ => by rw [ha0 k hk, mul_zero, zero_mul]
    rw [hL0, hAzero]; simp
  · by_cases hBzero : B = 0
    · have hb0 : ∀ m ∈ S, b m = 0 := fun m hm => by
        have hsq : ∑ i ∈ S, (b i) ^ 2 = 0 := by
          have h1 : B ^ 2 = ∑ i ∈ S, (b i) ^ 2 := by
            dsimp only [B]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            norm_num
          rw [← h1, hBzero]; norm_num
        have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hsq m hm
        exact sq_eq_zero_iff.mp hm0
      have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m hm => by rw [hb0 m hm, mul_zero]
      rw [hL0, hBzero]; simp
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
      have hpt : ∀ k ∈ S, ∀ m ∈ S,
          (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m ≤
          (1 / 2) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) := fun k _ m _ => by
        have hw : 0 ≤ (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) := by positivity
        have hsq : 0 ≤ (Real.sqrt (B / A) * a k - Real.sqrt (A / B) * b m) ^ 2 := sq_nonneg _
        have hab : a k * b m ≤ (1 / 2) * ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) := by
          have h1 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
            rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hApos.ne', div_self hBpos.ne', Real.sqrt_one]
          have h2 : (Real.sqrt (B / A)) ^ 2 = B / A := Real.sq_sqrt (by positivity)
          have h3 : (Real.sqrt (A / B)) ^ 2 = A / B := Real.sq_sqrt (by positivity)
          have hexp : (Real.sqrt (B / A) * a k - Real.sqrt (A / B) * b m) ^ 2 =
              (B / A) * (a k) ^ 2 - 2 * (a k * b m) + (A / B) * (b m) ^ 2 := by
            linear_combination (a k) ^ 2 * h2 + (b m) ^ 2 * h3 - 2 * a k * b m * h1
          linarith only [hsq, hexp]
        nlinarith [mul_le_mul_of_nonneg_left hab hw]
      have hsum1 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2) ≤
          (2 / (1 - r)) * (A * B) := by
        have hA2 : ∑ k ∈ S, (a k) ^ 2 = A ^ 2 := by
          dsimp only [A]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          norm_num
        calc ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)
            = ∑ k ∈ S, (∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) * ((B / A) * (a k) ^ 2) := by
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ k ∈ S, (2 / (1 - r)) * ((B / A) * (a k) ^ 2) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hrow k) (by positivity)
          _ = (2 / (1 - r)) * (B / A) * ∑ k ∈ S, (a k) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (2 / (1 - r)) * (A * B) := by rw [hA2]; field_simp [hApos.ne']
      have hsum2 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2) ≤
          (2 / (1 - r)) * (A * B) := by
        have hB2 : ∑ m ∈ S, (b m) ^ 2 = B ^ 2 := by
          dsimp only [B]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          norm_num
        rw [Finset.sum_comm]
        have hsymm : ∀ m k : ℤ, |(k - m : ℝ)| = |(m - k : ℝ)| := fun m k => by rw [abs_sub_comm]
        simp_rw [hsymm]
        calc ∑ m ∈ S, ∑ k ∈ S, (2 : ℝ) ^ (-(α * |(m - k : ℝ)|)) * ((A / B) * (b m) ^ 2)
            = ∑ m ∈ S, (∑ k ∈ S, (2 : ℝ) ^ (-(α * |(m - k : ℝ)|))) * ((A / B) * (b m) ^ 2) := by
              refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ m ∈ S, (2 / (1 - r)) * ((A / B) * (b m) ^ 2) :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hrow m) (by positivity)
          _ = (2 / (1 - r)) * (A / B) * ∑ m ∈ S, (b m) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = (2 / (1 - r)) * (A * B) := by rw [hB2]; field_simp [hBpos.ne']
      calc ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m
          ≤ ∑ k ∈ S, ∑ m ∈ S, (1 / 2) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) *
              ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => hpt k hk m hm
        _ = (1 / 2) * ((∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)) +
              (∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2))) := by
            have h1 : ∀ k m : ℤ, (1 / 2 : ℝ) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) *
                ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) =
                (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)) +
                (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2)) := fun k m => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ (1 / 2) * ((2 / (1 - r)) * (A * B) + (2 / (1 - r)) * (A * B)) := by linarith [hsum1, hsum2]
        _ = (2 / (1 - r)) * A * B := by ring

/- Section 7: Derivative Bernstein, L:4infty, and Gaussian PhiOp -/

noncomputable def derivMultFun (i : Fin 3) (ξ : R3) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) * (ψFatBump ξ : ℂ)

lemma contDiff_derivMultFun (i : Fin 3) : ContDiff ℝ ∞ (derivMultFun i) := by
  unfold derivMultFun
  have h1 : ContDiff ℝ ∞ (fun ξ : R3 => (ξ i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun ξ : R3 => (ψFatBump ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_φBump_scaled (2 : ℝ)⁻¹).sub (contDiff_φBump_scaled 4))
  exact (contDiff_const.mul h1).mul h2

lemma hasCompactSupport_derivMultFun (i : Fin 3) : HasCompactSupport (derivMultFun i) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 4) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push_neg at hlt
  exact hξ (by unfold derivMultFun; rw [ψFatBump_eq_zero_of_ge hlt.le, Complex.ofReal_zero, mul_zero])

noncomputable def derivMultS (i : Fin 3) : SchwartzMap R3 ℂ :=
  mkCompactSchwartz (hasCompactSupport_derivMultFun i) (contDiff_derivMultFun i)

noncomputable def C_Kgrad : ℝ := ∑ i : Fin 3, ∫ z : R3, ‖fourierInv (derivMultS i : R3 → ℂ) z‖

lemma C_Kgrad_nonneg : 0 ≤ C_Kgrad := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

/-- Forward Bernstein for derivatives on a dyadic block: `‖∂_i P_dy k f‖_{L^p} ≤ C_Kgrad * 2^k * ‖P_dy k f‖_{L^p}`. -/
lemma bernstein_grad_Pdy_Lp {p : ℝ} (hp : 1 ≤ p) (i : Fin 3) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 i)‖ ^ p) ^ (1 / p) ≤
      C_Kgrad * (2 : ℝ) ^ k * (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  let dSc : SchwartzMap R3 ℂ :=
    mkCompactSchwartz
      ((hasCompactSupport_derivMultFun i).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero hM.ne')))
      ((contDiff_derivMultFun i).comp (contDiff_const_smul M⁻¹))
  have hS : schwartzPdc i (P_dyS k f) = (M : ℂ) • multOp dSc (P_dyS k f) := by
    refine SchwartzMap.ext fun y => ?_
    have hF : ∀ ξ : R3, fourier (schwartzPdc i (P_dyS k f) : R3 → ℂ) ξ =
        fourier (((M : ℂ) • multOp dSc (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
      rw [fourier_schwartzPdc]
      have hrep : fourier (P_dyS k f : R3 → ℂ) ξ = (ψFatScaledS k : R3 → ℂ) ξ * fourier (P_dyS k f : R3 → ℂ) ξ := by
        rw [P_dyS, fourier_multOp, ← mul_assoc, ψFatScaledS_mul_ψScaledS]
      have hlin : fourier (((M : ℂ) • multOp dSc (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
          (M : ℂ) * ((dSc : R3 → ℂ) ξ * fourier (P_dyS k f : R3 → ℂ) ξ) := by
        rw [← congrFun (SchwartzMap.fourier_coe _) ξ]
        change (SchwartzMap.fourierTransformCLM ℂ ((M : ℂ) • multOp dSc (P_dyS k f))) ξ = _
        rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul, SchwartzMap.fourierTransformCLM_apply,
          congrFun (SchwartzMap.fourier_coe _) ξ, fourier_multOp]
      rw [hlin]
      conv_lhs => rw [hrep]
      rw [ψFatScaledS_eq_comp, ψFatSchwartz_apply]
      change (2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) * ((ψFatBump (M⁻¹ • ξ) : ℂ) * fourier (P_dyS k f : R3 → ℂ) ξ) =
        (M : ℂ) * (derivMultFun i (M⁻¹ • ξ) * fourier (P_dyS k f : R3 → ℂ) ξ)
      unfold derivMultFun
      have hcoord : ((M⁻¹ • ξ) i : ℂ) = (M : ℂ)⁻¹ * (ξ i : ℂ) := by
        change ((M⁻¹ * ξ i : ℝ) : ℂ) = _; push_cast; rfl
      rw [hcoord]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp [hMne]
    have hfi1 : Integrable (fourier (schwartzPdc i (P_dyS k f) : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (FourierTransform.fourier (schwartzPdc i (P_dyS k f))).integrable
    have hfi2 : Integrable (fourier (((M : ℂ) • multOp dSc (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (FourierTransform.fourier ((M : ℂ) • multOp dSc (P_dyS k f))).integrable
    have hL := congrFun ((schwartzPdc i (P_dyS k f)).continuous.fourierInv_fourier_eq (schwartzPdc i (P_dyS k f)).integrable hfi1) y
    have hR := congrFun (((M : ℂ) • multOp dSc (P_dyS k f)).continuous.fourierInv_fourier_eq ((M : ℂ) • multOp dSc (P_dyS k f)).integrable hfi2) y
    change (schwartzPdc i (P_dyS k f) : R3 → ℂ) y = (((M : ℂ) • multOp dSc (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ) y
    rw [← hL, ← hR]
    exact congr_arg (fun g : R3 → ℂ => fourierInv g y) (funext hF)
  have hconv : ∀ x : R3, (multOp dSc (P_dyS k f) : R3 → ℂ) x =
      ∫ y : R3, fourierInv (dSc : R3 → ℂ) (x - y) * (P_dyS k f : R3 → ℂ) y :=
    multOp_eq_conv dSc (P_dyS k f)
  have hKi : Integrable (fourierInv (dSc : R3 → ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv dSc).integrable
  have hKm : Measurable (fourierInv (dSc : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv dSc).continuous.measurable
  have hcm : AEStronglyMeasurable (fun x : R3 => ∫ y : R3, fourierInv (dSc : R3 → ℂ) (x - y) * (P_dyS k f : R3 → ℂ) y) volume := by
    simp_rw [← hconv]; exact (multOp dSc (P_dyS k f)).continuous.aestronglyMeasurable
  have hy := (young_L1_Lp hp hKi hKm (schwartz_integrable_norm_rpow (P_dyS k f) hp)
    (P_dyS k f).continuous.measurable hcm).2
  have hKnorm : ∫ z : R3, ‖fourierInv (dSc : R3 → ℂ) z‖ = ∫ z : R3, ‖fourierInv (derivMultS i : R3 → ℂ) z‖ := by
    have hsc : ∀ z : R3, fourierInv (dSc : R3 → ℂ) z =
        ((M ^ 3 : ℝ) : ℂ) * fourierInv (derivMultS i : R3 → ℂ) (M • z) := fun z =>
      fourierInv_comp_smul (derivMultS i) hM z
    simp_rw [hsc]
    simpa using integral_scaled_norm_rpow (K := fourierInv (derivMultS i : R3 → ℂ)) (p := 1) hM
  rw [hKnorm] at hy; simp_rw [← hconv] at hy
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
    ← Real.rpow_mul (integral_nonneg fun _ => norm_nonneg _), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at hpow
  have hpt : ∀ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 i)‖ ^ p =
      M ^ p * ‖(multOp dSc (P_dyS k f) : R3 → ℂ) x‖ ^ p := fun x => by
    change ‖(schwartzPdc i (P_dyS k f) : R3 → ℂ) x‖ ^ p = _
    rw [hS, SchwartzMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hM.le, Real.mul_rpow hM.le (norm_nonneg _)]
  simp_rw [hpt, integral_const_mul]
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
    ← Real.rpow_mul hM.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hCi : ∫ z : R3, ‖fourierInv (derivMultS i : R3 → ℂ) z‖ ≤ C_Kgrad :=
    Finset.single_le_sum (f := fun j : Fin 3 => ∫ z : R3, ‖fourierInv (derivMultS j : R3 → ℂ) z‖)
      (fun j _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ i)
  calc M * (∫ x : R3, ‖(multOp dSc (P_dyS k f) : R3 → ℂ) x‖ ^ p) ^ (1 / p)
      ≤ M * ((∫ z : R3, ‖fourierInv (derivMultS i : R3 → ℂ) z‖) *
          (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hpow hM.le
    _ ≤ M * (C_Kgrad * (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCi (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)) hM.le
    _ = C_Kgrad * M * (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by ring

/-- Pointwise `L^∞` bound on a dyadic block from its `L^2` gradient. -/
lemma bernstein_Pdy_Linf_from_grad_L2 (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 → ℂ) x‖ ≤
      (C_Kfat 2 * C_Kinv * Real.sqrt 3) * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) *
        (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 := bernstein_Pdy_Linf_from_Lp (p := 2) (by norm_num) k f x
  have h2 := bernstein_Pdy_Lp_from_grad_Lp (p := 2) (by norm_num) k f
  have hdiv : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [hdiv] at h1
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hsum : ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 3 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin 3 => (1 : ℝ))
      (fun j : Fin 3 => (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    have h1s : ∑ _j : Fin 3, (1 : ℝ) ^ 2 = 3 := by norm_num
    have h2s : ∑ j : Fin 3, ((∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
      norm_num
    rw [h1s, h2s] at hcs
    simpa [Real.sqrt_eq_rpow] using hcs
  have hMexp : M ^ (3 / 2 : ℝ) * M⁻¹ = M ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; congr 1; norm_num
  calc ‖(P_dyS k f : R3 → ℂ) x‖
      ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (∫ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h1
    _ ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (C_Kfat_nonneg 2) (by positivity))
    _ ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          (Real.sqrt 3 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (mul_nonneg C_Kinv_nonneg (by positivity)))
          (mul_nonneg (C_Kfat_nonneg 2) (by positivity))
    _ = (C_Kfat 2 * C_Kinv * Real.sqrt 3) * (M ^ (3 / 2 : ℝ) * M⁻¹) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = (C_Kfat 2 * C_Kinv * Real.sqrt 3) * M ^ (1 / 2 : ℝ) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by rw [hMexp]

/-- Pointwise `L^∞` bound on a dyadic block from its `L^6` gradient. -/
lemma bernstein_Pdy_Linf_from_grad_L6 (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 → ℂ) x‖ ≤
      (C_Kfat (6 / 5) * C_Kinv) * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) *
        ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by
  have h1 := bernstein_Pdy_Linf_from_Lp (p := 6) (by norm_num) k f x
  have h2 := bernstein_Pdy_Lp_from_grad_Lp (p := 6) (by norm_num) k f
  have hdiv : (6 : ℝ) / (6 - 1) = 6 / 5 := by norm_num
  have h36 : (3 : ℝ) / 6 = 1 / 2 := by norm_num
  rw [hdiv, h36] at h1
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hMexp : M ^ (1 / 2 : ℝ) * M⁻¹ = M ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; congr 1; norm_num
  have h6eq : ∀ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ (6 : ℝ)) =
      ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 6 := fun j => by
    congr 1; ext y; exact Real.rpow_natCast _ 6
  simp_rw [h6eq] at h2
  calc ‖(P_dyS k f : R3 → ℂ) x‖
      ≤ C_Kfat (6 / 5) * M ^ (1 / 2 : ℝ) * (∫ y : R3, ‖(P_dyS k f : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := h1
    _ ≤ C_Kfat (6 / 5) * M ^ (1 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (C_Kfat_nonneg _) (by positivity))
    _ = (C_Kfat (6 / 5) * C_Kinv) * (M ^ (1 / 2 : ℝ) * M⁻¹) *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by ring
    _ = (C_Kfat (6 / 5) * C_Kinv) * M ^ (-1 / 2 : ℝ) *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by rw [hMexp]

/-- `‖∇ P_dy k f‖_{L^2} ≤ ‖∇ P_le (2^n) f‖_{L^2}` whenever `k ≤ n`. -/
lemma grad_L2_Pdy_le_P_le {k n : ℤ} (hkn : k ≤ n) (f : SchwartzMap R3 ℂ) :
    (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) ≤
      ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) y (e3 j)‖ ^ 2 := by
  have hint_L : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (P_dyS k f : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
    simpa [schwartzPdc_apply, Real.rpow_two] using
      ((schwartzPdc j (P_dyS k f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_R : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) y (e3 j)‖ ^ 2) volume := fun j => by
    simpa [schwartzPdc_apply, Real.rpow_two] using
      ((schwartzPdc j (P_leS ((2 : ℝ) ^ n) (by positivity) f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  rw [← integral_finsetSum Finset.univ fun j _ => hint_L j,
    ← integral_finsetSum Finset.univ fun j _ => hint_R j,
    plancherel_kinetic_exact, plancherel_kinetic_exact]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (freq_kin_integrable _) (freq_kin_integrable _) fun ξ => ?_
  rw [fourier_P_dyS, fourier_P_leS, norm_mul, norm_mul, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkn
  have h2km1_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hdiff_nn : 0 ≤ φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) := by
    linarith [φBump_le_of_scale_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1)) h2km1_le ξ]
  have hdiff_le : φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) ≤ φBump (((2 : ℝ) ^ n)⁻¹ • ξ) := by
    have h1 := φBump_le_of_scale_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le ξ
    linarith [φBump_nonneg (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)]
  simp only [Complex.norm_real, Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg (φBump_nonneg _)]
  exact pow_le_pow_left₀ hdiff_nn hdiff_le 2


/- Section 11: Killip-Visan `L:4infty` and `L^6` Lipschitz continuity helpers -/

noncomputable def C_inf2 : ℝ := C_Kfat 2 * C_Kinv * Real.sqrt 3
noncomputable def C_inf6 : ℝ := C_Kfat (6 / 5) * C_Kinv

lemma C_inf2_nonneg : 0 ≤ C_inf2 :=
  mul_nonneg (mul_nonneg (C_Kfat_nonneg 2) C_Kinv_nonneg) (Real.sqrt_nonneg 3)

lemma C_inf6_nonneg : 0 ≤ C_inf6 :=
  mul_nonneg (C_Kfat_nonneg (6 / 5)) C_Kinv_nonneg

/-- 12-pair max/2nd-max decoupling for `(∑ k ∈ S, c k) ^ 4`. -/
lemma sum_pow_four_le_twelve (S : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ k ∈ S, 0 ≤ c k) :
    (∑ k ∈ S, c k) ^ 4 ≤
      12 * ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j) ^ 2 * c k₃ * c k₄ := by
  let I : ℤ → ℤ → ℤ → ℤ → ℝ := fun a b d e => if (a ≤ d ∧ b ≤ d ∧ d ≤ e) then 1 else 0
  let Q : ℝ := ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j) ^ 2 * c k₃ * c k₄
  have hQ_eq : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) = Q := by
    have h1 : ∀ d e : ℤ, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
        (if d ≤ e then 1 else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) := fun d e => by
      by_cases hde : d ≤ e
      · rw [if_pos hde, one_mul]
        have hinner : ∀ a : ℤ, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
            (if a ≤ d then 1 else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) := fun a => by
          by_cases had : a ≤ d
          · rw [if_pos had, one_mul]
            have hrew : ∀ b ∈ S, I a b d e * (c a * c b * c d * c e) =
                if b ≤ d then c a * c b * c d * c e else 0 := fun b _ => by
              dsimp only [I]
              by_cases hbd : b ≤ d
              · rw [if_pos ⟨had, hbd, hde⟩, if_pos hbd, one_mul]
              · rw [if_neg (fun h => hbd h.2.1), if_neg hbd, zero_mul]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            have hfac : ∀ j ∈ S.filter (· ≤ d), c a * c j * c d * c e = (c a * c d * c e) * c j := fun j _ => by ring
            rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]; ring
          · rw [if_neg had, zero_mul]
            refine Finset.sum_eq_zero fun b _ => ?_
            dsimp only [I]; rw [if_neg (fun h => had h.1), zero_mul]
        simp_rw [hinner]
        have hrew2 : ∀ a ∈ S, (if a ≤ d then (1 : ℝ) else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) =
            if a ≤ d then c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e else 0 := fun a _ => by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew2, ← Finset.sum_filter]
        have hfac2 : ∀ j ∈ S.filter (· ≤ d), c j * (∑ i ∈ S.filter (· ≤ d), c i) * c d * c e =
            ((∑ i ∈ S.filter (· ≤ d), c i) * c d * c e) * c j := fun j _ => by ring
        rw [Finset.sum_congr rfl hfac2, ← Finset.mul_sum]; ring
      · rw [if_neg hde, zero_mul]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        dsimp only [I]; rw [if_neg (fun h => hde h.2.2), zero_mul]
    have hswap1 : ∀ a : ℤ, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) =
        ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := fun a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    have hswap2 : ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
        ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    calc ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e)
        = ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) :=
            Finset.sum_congr rfl fun a _ => hswap1 a
      _ = ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := hswap2
      _ = ∑ d ∈ S, ∑ e ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) :=
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => h1 d e
      _ = ∑ e ∈ S, ∑ d ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) :=
            Finset.sum_comm
      _ = Q := by
            dsimp only [Q]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hrew : ∀ d ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) =
                if d ≤ e then (∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e else 0 := fun d _ => by
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
  have h12 : ∀ x₀ x₁ x₂ x₃ : ℤ,
      (1 : ℝ) ≤ I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
                I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
                I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
                I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃ := fun x₀ x₁ x₂ x₃ => by
    have hnn : ∀ a b d e, (0 : ℝ) ≤ I a b d e := fun a b d e => by dsimp only [I]; split_ifs <;> norm_num
    have hone : ∀ a b d e, a ≤ d → b ≤ d → d ≤ e → I a b d e = 1 := fun a b d e h1 h2 h3 => by
      dsimp only [I]; rw [if_pos ⟨h1, h2, h3⟩]
    have hmax : (x₁ ≤ x₀ ∧ x₂ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₂ ≤ x₁ ∧ x₃ ≤ x₁) ∨
        (x₀ ≤ x₂ ∧ x₁ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₀ ≤ x₃ ∧ x₁ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
    rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h2nd : (x₂ ≤ x₁ ∧ x₃ ≤ x₁) ∨ (x₁ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₁ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
      rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · linarith [hone x₂ x₃ x₁ x₀ a b h1, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀, hnn x₂ x₃ x₀ x₁,
          hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₁ x₃ x₂ x₀ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₂ x₃ x₀, hnn x₂ x₃ x₀ x₁,
          hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₁ x₂ x₃ x₀ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₂ x₃ x₀ x₁,
          hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
    · have h2nd : (x₂ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₂ ∧ x₃ ≤ x₂) ∨ (x₀ ≤ x₃ ∧ x₂ ≤ x₃) := by omega
      rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · linarith [hone x₂ x₃ x₀ x₁ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₃ x₂ x₁ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₂ x₃ x₁ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
    · have h2nd : (x₁ ≤ x₀ ∧ x₃ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₃ ≤ x₁) ∨ (x₀ ≤ x₃ ∧ x₁ ≤ x₃) := by omega
      rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · linarith [hone x₁ x₃ x₀ x₂ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₀ x₃ x₁ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₃ x₁ x₂ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₁ x₃ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₁ x₃ x₂ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
          hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
    · have h2nd : (x₁ ≤ x₀ ∧ x₂ ≤ x₀) ∨ (x₀ ≤ x₁ ∧ x₂ ≤ x₁) ∨ (x₀ ≤ x₂ ∧ x₁ ≤ x₂) := by omega
      rcases h2nd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · linarith [hone x₁ x₂ x₀ x₃ a b h1, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
          hnn x₀ x₁ x₃ x₂, hnn x₀ x₂ x₁ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₂ x₁ x₃ a b h2, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
          hnn x₀ x₁ x₃ x₂, hnn x₁ x₂ x₀ x₃, hnn x₀ x₁ x₂ x₃]
      · linarith [hone x₀ x₁ x₂ x₃ a b h3, hnn x₂ x₃ x₁ x₀, hnn x₁ x₃ x₂ x₀, hnn x₁ x₂ x₃ x₀,
          hnn x₂ x₃ x₀ x₁, hnn x₀ x₃ x₂ x₁, hnn x₀ x₂ x₃ x₁, hnn x₁ x₃ x₀ x₂, hnn x₀ x₃ x₁ x₂,
          hnn x₀ x₁ x₃ x₂, hnn x₁ x₂ x₀ x₃, hnn x₀ x₂ x₁ x₃]
  have hexpand : (∑ k ∈ S, c k) ^ 4 =
      ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, c x₀ * c x₁ * c x₂ * c x₃ := by
    have h4 : ∀ a : ℝ, a ^ 4 = a * (a * (a * a)) := fun a => by ring
    rw [h4]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hexpand]
  have hterm_le : ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, c x₀ * c x₁ * c x₂ * c x₃ ≤
      ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        (I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
         I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
         I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
         I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃) * (c x₀ * c x₁ * c x₂ * c x₃) := by
    refine Finset.sum_le_sum fun x₀ h₀ => Finset.sum_le_sum fun x₁ h₁ =>
      Finset.sum_le_sum fun x₂ h₂ => Finset.sum_le_sum fun x₃ h₃ => ?_
    have hcp : 0 ≤ c x₀ * c x₁ * c x₂ * c x₃ :=
      mul_nonneg (mul_nonneg (mul_nonneg (hc x₀ h₀) (hc x₁ h₁)) (hc x₂ h₂)) (hc x₃ h₃)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (h12 x₀ x₁ x₂ x₃) hcp
  have hQ_prod : ∀ σ : Equiv.Perm (Fin 4),
      ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
          (c x₀ * c x₁ * c x₂ * c x₃) = Q := fun σ => by
    let P : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => S
    have htoPi : ∀ F : (Fin 4 → ℤ) → ℝ,
        ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] = ∑ v ∈ P, F v := fun F => by
      let e : (((ℤ × ℤ) × ℤ) × ℤ) ≃ (Fin 4 → ℤ) :=
        { toFun := fun p => ![p.1.1.1, p.1.1.2, p.1.2, p.2]
          invFun := fun v => (((v 0, v 1), v 2), v 3)
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun v => by ext i; fin_cases i <;> rfl }
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      have hcard : ∀ p : ((ℤ × ℤ) × ℤ) × ℤ, p ∈ ((S ×ˢ S) ×ˢ S) ×ˢ S ↔ e p ∈ P := fun ⟨⟨⟨a, b⟩, d⟩, f⟩ => by
        simp only [Finset.mem_product, P, Fintype.mem_piFinset, e]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hd⟩, hf⟩ i
          fin_cases i <;> assumption
        · intro h
          exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
      refine Finset.sum_nbij e (fun p hp => (hcard p).mp hp)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, (hcard _).mpr (by rw [e.apply_symm_apply]; exact hv), e.apply_symm_apply v⟩)
        (fun _ _ => rfl)
    have hprod_perm : ∀ v : Fin 4 → ℤ, c (v 0) * c (v 1) * c (v 2) * c (v 3) =
        c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) := fun v => by
      have h1 : c (v 0) * c (v 1) * c (v 2) * c (v 3) = ∏ i : Fin 4, c (v i) := by
        simp [Fin.prod_univ_four, mul_assoc]
      have h2 : c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) = ∏ i : Fin 4, c (v (σ i)) := by
        simp [Fin.prod_univ_four, mul_assoc]
      rw [h1, h2]
      exact (Equiv.prod_comp σ fun i => c (v i)).symm
    have hrew_L : (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
          (c x₀ * c x₁ * c x₂ * c x₃)) =
        ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) :=
      htoPi (fun v => I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))
    rw [hrew_L]
    have hbij : ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) =
        ∑ v ∈ P, I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) := by
      refine Finset.sum_nbij (fun v i => v (σ i))
        (fun v hv => Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hv (σ i))
        (fun u _ v _ huv => funext fun i => by
          have := congrFun huv (σ.symm i); simpa using this)
        (fun w hw => ⟨fun i => w (σ.symm i),
          Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hw (σ.symm i),
          funext fun i => by simp⟩)
        (fun v _ => by rw [hprod_perm v])
    rw [hbij, ← htoPi (fun v => I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))]
    exact hQ_eq
  refine hterm_le.trans_eq ?_
  simp only [add_mul, Finset.sum_add_distrib]
  have hP : ∀ (i₀ i₁ i₂ i₃ : Fin 4),
      ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) = Finset.univ →
      (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] i₀) (![x₀, x₁, x₂, x₃] i₁) (![x₀, x₁, x₂, x₃] i₂) (![x₀, x₁, x₂, x₃] i₃) *
          (c x₀ * c x₁ * c x₂ * c x₃)) = Q := fun i₀ i₁ i₂ i₃ hsurj => by
    let f : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
    have hsur : Function.Surjective f := fun y => by
      have hy : y ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) := by rw [hsurj]; exact Finset.mem_univ y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact hQ_prod (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩)
  have e1 := hP 2 3 1 0 (by decide)
  have e2 := hP 1 3 2 0 (by decide)
  have e3 := hP 1 2 3 0 (by decide)
  have e4 := hP 2 3 0 1 (by decide)
  have e5 := hP 0 3 2 1 (by decide)
  have e6 := hP 0 2 3 1 (by decide)
  have e7 := hP 1 3 0 2 (by decide)
  have e8 := hP 0 3 1 2 (by decide)
  have e9 := hP 0 1 3 2 (by decide)
  have e10 := hP 1 2 0 3 (by decide)
  have e11 := hP 0 2 1 3 (by decide)
  have e12 := hP 0 1 2 3 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  ring

/-- Geometric sum `∑_{j ∈ Ioc m k₃} 2^{j/2} ≤ 4 * 2^{k₃/2}`. -/
lemma geom_rpow_half_sum_le (m k₃ : ℤ) :
    ∑ j ∈ Finset.Ioc m k₃, (2 : ℝ) ^ ((j : ℝ) / 2) ≤ 4 * (2 : ℝ) ^ ((k₃ : ℝ) / 2) := by
  by_cases hmk : k₃ ≤ m
  · have hemp : Finset.Ioc m k₃ = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hmk)
    rw [hemp, Finset.sum_empty]; positivity
  · push_neg at hmk
    have hq_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      have h1 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      calc ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 3 / 4 := by norm_num
    have hgeom : ∀ d : ℕ, ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r ≤ 4 := fun d => by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
    have hbij : ∑ j ∈ Finset.Ioc m k₃, (2 : ℝ) ^ ((j : ℝ) / 2) =
        (2 : ℝ) ^ ((k₃ : ℝ) / 2) * ∑ r ∈ Finset.range (k₃ - m).toNat, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun j => (k₃ - j).toNat)
        (fun j hj => by simp only [Finset.mem_Ioc] at hj; simp only [Finset.mem_range]; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega)
        (fun r hr => ⟨k₃ - (r : ℤ), by simp only [Finset.mem_coe, Finset.mem_range] at hr; simp only [Finset.mem_coe, Finset.mem_Ioc]; omega,
          by simp only [Finset.mem_coe, Finset.mem_range] at hr; dsimp only; omega⟩)
        (fun j hj => by
          simp only [Finset.mem_Ioc] at hj
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hcast : (((k₃ - j).toNat : ℕ) : ℝ) = (k₃ : ℝ) - (j : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ k₃ - j))
          rw [hcast]; ring)
    rw [hbij, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgeom _) (by positivity)

/-- Geometric sum `∑_{k ∈ Ioc m n} (2^k)^2 ≤ (4/3) * (2^n)^2`. -/
lemma geom_zpow_sq_sum_le (m n : ℤ) :
    ∑ k ∈ Finset.Ioc m n, ((2 : ℝ) ^ k) ^ 2 ≤ (4 / 3) * ((2 : ℝ) ^ n) ^ 2 := by
  by_cases hmn : n ≤ m
  · have hemp : Finset.Ioc m n = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hmn)
    rw [hemp, Finset.sum_empty]; positivity
  · push_neg at hmn
    have hgeom : ∀ d : ℕ, ∑ r ∈ Finset.range d, ((1 / 4 : ℝ)) ^ r ≤ 4 / 3 := fun d => by
      induction d with
      | zero => norm_num
      | succ d ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        linarith
    have hbij : ∑ k ∈ Finset.Ioc m n, ((2 : ℝ) ^ k) ^ 2 =
        ((2 : ℝ) ^ n) ^ 2 * ∑ r ∈ Finset.range (n - m).toNat, ((1 / 4 : ℝ)) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => (n - k).toNat)
        (fun k hk => by simp only [Finset.mem_Ioc] at hk; simp only [Finset.mem_range]; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega)
        (fun r hr => ⟨n - (r : ℤ), by simp only [Finset.mem_coe, Finset.mem_range] at hr; simp only [Finset.mem_coe, Finset.mem_Ioc]; omega,
          by simp only [Finset.mem_coe, Finset.mem_range] at hr; dsimp only; omega⟩)
        (fun k hk => by
          simp only [Finset.mem_Ioc] at hk
          have hk_eq : k = n - ((n - k).toNat : ℤ) := by omega
          conv_lhs => rw [hk_eq]
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_pow, div_eq_mul_inv,
            ← pow_mul, mul_comm _ 2, pow_mul, ← inv_pow]
          norm_num)
    rw [hbij, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgeom _) (by positivity)


/-- Explicit constant for Killip-Visan `L:4infty`. -/
noncomputable def C_4infty : ℝ :=
  12 * (24 * C_inf2) ^ 2 * (3 * C_inf6 ^ 2) * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))

lemma C_4infty_nonneg : 0 ≤ C_4infty := by
  unfold C_4infty
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := sub_pos.mpr h1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (div_nonneg (by norm_num) h2.le)

/-- Killip-Visan Lemma `L:4infty`: `‖P_{\le 2^n} u‖_{L^4_t L^\infty_x}^4 ≤ C_4infty * η^2 * A^2`. -/
lemma lemma_L4_Linfty_P_le {a b : ℝ} (hab : a ≤ b) (n : ℤ) (u : ℝ → SchwartzMap R3 ℂ)
    {η A2 : ℝ} (hη : 0 ≤ η) (hA2 : 0 ≤ A2)
    (hgrad : ∀ t ∈ Icc a b, ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ η ^ 2)
    (hcont : ∀ k ≤ n, ∀ j : Fin 3,
      ContinuousOn (fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) (Icc a b))
    (hLTS : ∀ m : ℤ, m ≤ n →
      ∑ k ∈ Finset.Ioc m n, ∑ j : Fin 3,
        ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ A2) :
    ∫⁻ t in Icc a b, (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) ≤
      ENNReal.ofReal (C_4infty * η ^ 2 * A2) := by
  let g : ℤ → ℝ → ℝ := fun k t =>
    ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)
  let c : ℤ → ℝ → ℝ := fun k t =>
    min (C_inf2 * (2 : ℝ) ^ ((k : ℝ) / 2) * (6 * η)) (C_inf6 * (2 : ℝ) ^ (-(k : ℝ) / 2) * g k t)
  have hg_nn : ∀ k t, 0 ≤ g k t := fun k t =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hc_nn : ∀ k t, 0 ≤ c k t := fun k t =>
    le_min (mul_nonneg (mul_nonneg C_inf2_nonneg (by positivity)) (by positivity))
      (mul_nonneg (mul_nonneg C_inf6_nonneg (by positivity)) (hg_nn k t))
  have hc_cont : ∀ k ≤ n, ContinuousOn (c k) (Icc a b) := fun k hkn =>
    (continuous_fst.min continuous_snd).comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hcont k hkn j)))
  have hPdy_le_c : ∀ t ∈ Icc a b, ∀ k ≤ n, ∀ x : R3, ‖(P_dyS k (u t) : R3 → ℂ) x‖ ≤ c k t := fun t ht k hkn x => by
    have h2p : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have h2m : ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    refine le_min ?_ ?_
    · have hb2 := bernstein_Pdy_Linf_from_grad_L2 k (u t) x
      rw [h2p] at hb2
      refine hb2.trans ?_
      change C_inf2 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ _
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C_inf2_nonneg (by positivity))
      have hsum3 : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) y (e3 j)‖ ^ 2 ≤ (6 * η) ^ 2 := by
        have h1 : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) y (e3 j)‖ ^ 2 ≤
            ∑ _j : Fin 3, η ^ 2 := (grad_L2_Pdy_le_P_le hkn (u t)).trans (Finset.sum_le_sum fun j _ => hgrad t ht j)
        have h2 : ∑ _j : Fin 3, η ^ 2 = 3 * η ^ 2 := by simp
        nlinarith [sq_nonneg η]
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) hsum3 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (6 * η) 2, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow; exact hpow
    · have hb6 := bernstein_Pdy_Linf_from_grad_L6 k (u t) x
      rw [h2m] at hb6; exact hb6
  let F : ℕ → ℝ → ℝ≥0∞ := fun N t =>
    ENNReal.ofReal ((∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ^ 4)
  have hF_mono : Monotone F := fun N₁ N₂ hN t => by
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hc_nn k t) ?_ 4)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hc_nn k t)
    simp only [Finset.mem_Ioc] at hk ⊢; omega
  have hF_aem : ∀ N : ℕ, AEMeasurable (F N) (volume.restrict (Icc a b)) := fun N => by
    have hcsum : ContinuousOn (fun t : ℝ => (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ^ 4) (Icc a b) :=
      (continuousOn_finsetSum _ fun k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcsum).aemeasurable measurableSet_Icc
  have hpt : ∀ t ∈ Icc a b,
      (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) ≤ ⨆ N : ℕ, F N t := fun t ht => by
    have hsup : (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ) ≤
        ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) := by
      refine iSup_le fun x => ?_
      have htend := tendsto_P_leS_neg_infty (u t) x
      have htend_shift : Filter.Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x)
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at htend ⊢
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := htend ε hε
        refine ⟨(N₀ + n.natAbs + 1), fun N hN => ?_⟩
        have hm : ∃ M : ℕ, n - (N : ℤ) = -(M : ℤ) ∧ N₀ ≤ M :=
          ⟨(N - n).toNat, by omega, by omega⟩
        obtain ⟨M, hMeq, hMge⟩ := hm
        have h1 := hN₀ M hMge
        simpa only [← hMeq] using h1
      have hle_N : ∀ N : ℕ, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ ≤
          ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t := fun N => by
        rw [P_leS_sub_eq_sum_P_dyS (by omega : n - (N : ℤ) ≤ n) (u t) x]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hPdy_le_c t ht k (Finset.mem_Ioc.mp hk).2 x)
      have hle_e : ∀ N : ℕ, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ ≤
          ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ₑ +
          ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t) := fun N => by
        have htri : ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ ≤
            ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ₑ +
            ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x -
              (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ₑ := by
          have heq : (P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x =
              (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x +
              ((P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x -
                (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x) := by ring
          conv_lhs => rw [heq]
          exact enorm_add_le _ _
        refine htri.trans (add_le_add le_rfl ?_)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hle_N N)).trans
          (le_iSup (fun M : ℕ => ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) N)
      have htend_e1 : Filter.Tendsto (fun N : ℕ => ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ₑ)
          Filter.atTop (nhds 0) := by
        simpa only [enorm_zero] using htend_shift.enorm
      have htend_e : Filter.Tendsto (fun N : ℕ => ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 → ℂ) x‖ₑ +
          ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t))
          Filter.atTop (nhds (0 + ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t))) :=
        htend_e1.add tendsto_const_nhds
      have hlim := ge_of_tendsto htend_e (Filter.Eventually.of_forall hle_e)
      simpa only [zero_add] using hlim
    have hpow := ENNReal.rpow_le_rpow hsup (by norm_num : (0 : ℝ) ≤ 4)
    refine hpow.trans ?_
    have hmono_rpow : Monotone (fun y : ℝ≥0∞ => y ^ (4 : ℝ)) := fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
    have hiSup_pow : (⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) =
        ⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) := by
      refine le_antisymm ?_ (iSup_le fun N => hmono_rpow (le_iSup (fun M : ℕ => ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) N))
      have hle4 : ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ≤
          (⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        refine iSup_le fun N => ?_
        have h1 : (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) ≤
            ⨆ M : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) ^ (4 : ℝ) :=
          le_iSup (fun M : ℕ => (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) ^ (4 : ℝ)) N
        have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
        exact h2
      have h3 := ENNReal.rpow_le_rpow hle4 (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * (4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h3
      exact h3
    rw [hiSup_pow]
    refine iSup_mono fun N => le_of_eq ?_
    dsimp only [F]
    rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun k _ => hc_nn k t),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  calc ∫⁻ t in Icc a b, (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)
      ≤ ∫⁻ t in Icc a b, ⨆ N : ℕ, F N t :=
        setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun t ht => hpt t ht)
    _ = ⨆ N : ℕ, ∫⁻ t in Icc a b, F N t :=
        lintegral_iSup' hF_aem (ae_of_all _ fun t N₁ N₂ hN => hF_mono hN t)
    _ ≤ ENNReal.ofReal (C_4infty * η ^ 2 * A2) := by
        refine iSup_le fun N => ?_
        set m : ℤ := n - (N : ℤ)
        set S : Finset ℤ := Finset.Ioc m n
        have hcont_F : ContinuousOn (fun t : ℝ => (∑ k ∈ S, c k t) ^ 4) (Icc a b) :=
          (continuousOn_finsetSum S fun k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
        have hint_F : IntegrableOn (fun t : ℝ => (∑ k ∈ S, c k t) ^ 4) (Icc a b) volume :=
          hcont_F.integrableOn_Icc
        rw [← ofReal_integral_eq_lintegral_ofReal hint_F (ae_of_all _ fun t => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt_12 : ∀ t ∈ Icc a b, (∑ k ∈ S, c k t) ^ 4 ≤
            12 * (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
              ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t) := fun t _ => by
          refine (sum_pow_four_le_twelve S (fun k => c k t) fun k _ => hc_nn k t).trans ?_
          have hinner : ∀ k₄ ∈ S, ∀ k₃ ∈ S.filter (· ≤ k₄),
              (∑ j ∈ S.filter (· ≤ k₃), c j t) ^ 2 * c k₃ t * c k₄ t ≤
                (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
                  ((2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t)) := fun k₄ _ k₃ _ => by
            have hsum_j : ∑ j ∈ S.filter (· ≤ k₃), c j t ≤ (24 * C_inf2 * η) * (2 : ℝ) ^ ((k₃ : ℝ) / 2) := by
              have hsub : S.filter (· ≤ k₃) ⊆ Finset.Ioc m k₃ := fun j hj => by
                simp only [Finset.mem_filter, Finset.mem_Ioc, S] at hj ⊢; omega
              calc ∑ j ∈ S.filter (· ≤ k₃), c j t
                  ≤ ∑ j ∈ S.filter (· ≤ k₃), C_inf2 * (2 : ℝ) ^ ((j : ℝ) / 2) * (6 * η) :=
                    Finset.sum_le_sum fun j _ => min_le_left _ _
                _ ≤ ∑ j ∈ Finset.Ioc m k₃, C_inf2 * (2 : ℝ) ^ ((j : ℝ) / 2) * (6 * η) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                      mul_nonneg (mul_nonneg C_inf2_nonneg (by positivity)) (by positivity)
                _ = (6 * C_inf2 * η) * ∑ j ∈ Finset.Ioc m k₃, (2 : ℝ) ^ ((j : ℝ) / 2) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                _ ≤ (6 * C_inf2 * η) * (4 * (2 : ℝ) ^ ((k₃ : ℝ) / 2)) :=
                    mul_le_mul_of_nonneg_left (geom_rpow_half_sum_le m k₃) (mul_nonneg (mul_nonneg (by norm_num) C_inf2_nonneg) hη)
                _ = (24 * C_inf2 * η) * (2 : ℝ) ^ ((k₃ : ℝ) / 2) := by ring
            have hsq : (∑ j ∈ S.filter (· ≤ k₃), c j t) ^ 2 ≤ (24 * C_inf2 * η) ^ 2 * (2 : ℝ) ^ (k₃ : ℝ) := by
              have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hc_nn _ _) hsum_j 2
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k₃ : ℝ) / 2)) 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
              have h2 : ((k₃ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k₃ : ℝ) := by norm_num
              rwa [h2] at h1
            have hk3 : c k₃ t ≤ C_inf6 * (2 : ℝ) ^ (-(k₃ : ℝ) / 2) * g k₃ t := min_le_right _ _
            have hk4 : c k₄ t ≤ C_inf6 * (2 : ℝ) ^ (-(k₄ : ℝ) / 2) * g k₄ t := min_le_right _ _
            have hmul1 : (∑ j ∈ S.filter (· ≤ k₃), c j t) ^ 2 * c k₃ t * c k₄ t ≤
                ((24 * C_inf2 * η) ^ 2 * (2 : ℝ) ^ (k₃ : ℝ)) *
                (C_inf6 * (2 : ℝ) ^ (-(k₃ : ℝ) / 2) * g k₃ t) *
                (C_inf6 * (2 : ℝ) ^ (-(k₄ : ℝ) / 2) * g k₄ t) :=
              mul_le_mul (mul_le_mul hsq hk3 (hc_nn k₃ t) (by positivity)) hk4 (hc_nn k₄ t)
                (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg C_inf6_nonneg (by positivity)) (hg_nn k₃ t)))
            refine hmul1.trans_eq ?_
            have hexp : (2 : ℝ) ^ (k₃ : ℝ) * (2 : ℝ) ^ (-(k₃ : ℝ) / 2) * (2 : ℝ) ^ (-(k₄ : ℝ) / 2) =
                (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            calc ((24 * C_inf2 * η) ^ 2 * (2 : ℝ) ^ (k₃ : ℝ)) *
                  (C_inf6 * (2 : ℝ) ^ (-(k₃ : ℝ) / 2) * g k₃ t) *
                  (C_inf6 * (2 : ℝ) ^ (-(k₄ : ℝ) / 2) * g k₄ t)
                = (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
                  (((2 : ℝ) ^ (k₃ : ℝ) * (2 : ℝ) ^ (-(k₃ : ℝ) / 2) * (2 : ℝ) ^ (-(k₄ : ℝ) / 2)) * (g k₃ t * g k₄ t)) := by ring
              _ = (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 * ((2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t)) := by
                  rw [hexp]
          have hsum_le := Finset.sum_le_sum fun k₄ hk₄ => Finset.sum_le_sum fun k₃ hk₃ => hinner k₄ hk₄ k₃ hk₃
          simp_rw [← Finset.mul_sum] at hsum_le
          have h12 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 12)
          linarith
        have hint_gg : ∀ k₃ ∈ S, ∀ k₄ ∈ S, IntegrableOn (fun t : ℝ => g k₃ t * g k₄ t) (Icc a b) volume := fun k₃ hk₃ k₄ hk₄ =>
          ((continuousOn_finsetSum _ fun j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).mul
           (continuousOn_finsetSum _ fun j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j)).integrableOn_Icc
        have hint_RHS : IntegrableOn (fun t : ℝ => 12 * (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
            ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t)) (Icc a b) volume :=
          (integrable_finsetSum S fun k₄ hk₄ =>
            integrable_finsetSum (S.filter (· ≤ k₄)) fun k₃ hk₃ =>
              (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _).const_mul _
        have hint_mono := setIntegral_mono_on hint_F hint_RHS measurableSet_Icc hpt_12
        rw [integral_const_mul, integral_finsetSum S fun k₄ hk₄ =>
          integrable_finsetSum (S.filter (· ≤ k₄)) fun k₃ hk₃ =>
            (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _] at hint_mono
        have hsum_swap : ∑ k₄ ∈ S, ∫ t in Icc a b, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t) =
            ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t := by
          refine Finset.sum_congr rfl fun k₄ hk₄ => ?_
          rw [integral_finsetSum (S.filter (· ≤ k₄)) fun k₃ hk₃ =>
            (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _]
          refine Finset.sum_congr rfl fun k₃ _ => integral_const_mul _ _
        rw [hsum_swap] at hint_mono
        let an : ℤ → ℝ := fun k => (∫ t in Icc a b, (g k t) ^ 2) ^ (1 / 2 : ℝ)
        have han_nn : ∀ k, 0 ≤ an k := fun k => Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
        have hcs : ∀ k₃ ∈ S, ∀ k₄ ∈ S, ∫ t in Icc a b, g k₃ t * g k₄ t ≤ an k₃ * an k₄ := fun k₃ hk₃ k₄ hk₄ => by
          have h2_3 : IntegrableOn (fun t : ℝ => (g k₃ t) ^ 2) (Icc a b) volume :=
            ((continuousOn_finsetSum _ fun j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).pow 2).integrableOn_Icc
          have h2_4 : IntegrableOn (fun t : ℝ => (g k₄ t) ^ 2) (Icc a b) volume :=
            ((continuousOn_finsetSum _ fun j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j).pow 2).integrableOn_Icc
          by_cases h3z : an k₃ = 0
          · have hI3 : ∫ t in Icc a b, (g k₃ t) ^ 2 = 0 := by
              have hsq : an k₃ ^ 2 = ∫ t in Icc a b, (g k₃ t) ^ 2 := by
                dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
              rw [← hsq, h3z]; norm_num
            have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h2_3).mp hI3
            have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
              refine integral_eq_zero_of_ae ?_
              filter_upwards [hae] with t ht
              have : g k₃ t = 0 := eq_zero_of_pow_eq_zero ht
              simp [this]
            rw [hzero, h3z, zero_mul]
          · by_cases h4z : an k₄ = 0
            · have hI4 : ∫ t in Icc a b, (g k₄ t) ^ 2 = 0 := by
                have hsq : an k₄ ^ 2 = ∫ t in Icc a b, (g k₄ t) ^ 2 := by
                  dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
                rw [← hsq, h4z]; norm_num
              have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h2_4).mp hI4
              have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
                refine integral_eq_zero_of_ae ?_
                filter_upwards [hae] with t ht
                have : g k₄ t = 0 := eq_zero_of_pow_eq_zero ht
                simp [this]
              rw [hzero, h4z, mul_zero]
            · have h3p : 0 < an k₃ := lt_of_le_of_ne (han_nn k₃) (Ne.symm h3z)
              have h4p : 0 < an k₄ := lt_of_le_of_ne (han_nn k₄) (Ne.symm h4z)
              have hpt_amgm : ∀ t ∈ Icc a b, g k₃ t * g k₄ t ≤
                  (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t) ^ 2 := fun t _ => by
                have hsq : 0 ≤ (an k₄ * g k₃ t - an k₃ * g k₄ t) ^ 2 := sq_nonneg _
                have hmul : 2 * (an k₃ * an k₄) * (g k₃ t * g k₄ t) ≤
                    an k₄ ^ 2 * (g k₃ t) ^ 2 + an k₃ ^ 2 * (g k₄ t) ^ 2 := by linarith
                have hdiv := div_le_div_of_nonneg_right hmul (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos h3p h4p)).le
                have hL : 2 * (an k₃ * an k₄) * (g k₃ t * g k₄ t) / (2 * (an k₃ * an k₄)) = g k₃ t * g k₄ t := by
                  field_simp [h3p.ne', h4p.ne']
                have hR : (an k₄ ^ 2 * (g k₃ t) ^ 2 + an k₃ ^ 2 * (g k₄ t) ^ 2) / (2 * (an k₃ * an k₄)) =
                    (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t) ^ 2 := by
                  field_simp [h3p.ne', h4p.ne']
                rwa [hL, hR] at hdiv
              have hint_amgm : IntegrableOn (fun t : ℝ => (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 +
                  (1 / 2) * (an k₃ / an k₄) * (g k₄ t) ^ 2) (Icc a b) volume :=
                (h2_3.const_mul _).add (h2_4.const_mul _)
              calc ∫ t in Icc a b, g k₃ t * g k₄ t
                  ≤ ∫ t in Icc a b, (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t) ^ 2 :=
                    setIntegral_mono_on (hint_gg k₃ hk₃ k₄ hk₄) hint_amgm measurableSet_Icc hpt_amgm
                _ = (1 / 2) * (an k₄ / an k₃) * (∫ t in Icc a b, (g k₃ t) ^ 2) +
                    (1 / 2) * (an k₃ / an k₄) * (∫ t in Icc a b, (g k₄ t) ^ 2) := by
                    have hadd := integral_add (h2_3.const_mul ((1 / 2) * (an k₄ / an k₃))) (h2_4.const_mul ((1 / 2) * (an k₃ / an k₄)))
                    rw [hadd, integral_const_mul, integral_const_mul]
                _ = an k₃ * an k₄ := by
                    have hI3 : ∫ t in Icc a b, (g k₃ t) ^ 2 = an k₃ ^ 2 := by
                      dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
                    have hI4 : ∫ t in Icc a b, (g k₄ t) ^ 2 = an k₄ ^ 2 := by
                      dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
                    rw [hI3, hI4]; field_simp [h3p.ne', h4p.ne']; ring
        have hschur : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) ≤
            (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * ∑ k ∈ S, (an k) ^ 2 := by
          have hle_schur := schur_test_finset S (α := 1 / 2) (by norm_num) an an (fun k _ => han_nn k) (fun k _ => han_nn k)
          have hsq_half : (∑ k ∈ S, (an k) ^ 2) ^ (1 / 2 : ℝ) * (∑ k ∈ S, (an k) ^ 2) ^ (1 / 2 : ℝ) =
              ∑ k ∈ S, (an k) ^ 2 := by
            by_cases hz : ∑ k ∈ S, (an k) ^ 2 = 0
            · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
            · have hpos : 0 < ∑ k ∈ S, (an k) ^ 2 :=
                lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
              rw [← Real.rpow_add hpos]; norm_num
          rw [mul_assoc, hsq_half] at hle_schur
          have hrew : ∀ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) ≤
              ∑ k₃ ∈ S, (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ := fun k₄ _ => by
            calc ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄)
                = ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ := by
                  refine Finset.sum_congr rfl fun k₃ hk₃ => ?_
                  have hle : (k₃ : ℝ) ≤ (k₄ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk₃).2
                  rw [abs_of_nonpos (sub_nonpos.mpr hle), mul_assoc]
                  congr 2; push_cast; ring
              _ ≤ ∑ k₃ ∈ S, (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (han_nn _)) (han_nn _)
          exact ((Finset.sum_le_sum hrew).trans_eq Finset.sum_comm).trans hle_schur
        have han_sum_le : ∑ k ∈ S, (an k) ^ 2 ≤ 3 * A2 := by
          have hk_bound : ∀ k ∈ S, (an k) ^ 2 ≤
              3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := fun k hk => by
            have hsq : (an k) ^ 2 = ∫ t in Icc a b, (g k t) ^ 2 := by
              dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
            rw [hsq]
            have hpt3 : ∀ t ∈ Icc a b, (g k t) ^ 2 ≤
                3 * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := fun t _ => by
              dsimp only [g]
              simp only [Fin.sum_univ_three]
              have hsq6 : ∀ j : Fin 3,
                  ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 =
                    (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := fun j => by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
              rw [← hsq6 0, ← hsq6 1, ← hsq6 2]
              nlinarith [sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ))]
            have hint_j : ∀ j : Fin 3, IntegrableOn (fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)) (Icc a b) volume := fun j => by
              have hcont2 := (hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2
              have heq : (fun t : ℝ => ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2) =
                  fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                ext t; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
              rw [← heq]; exact hcont2.integrableOn_Icc
            have hint_g2 : IntegrableOn (fun t : ℝ => (g k t) ^ 2) (Icc a b) volume :=
              ((continuousOn_finsetSum _ fun j _ => hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2).integrableOn_Icc
            calc ∫ t in Icc a b, (g k t) ^ 2
                ≤ ∫ t in Icc a b, 3 * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
                  setIntegral_mono_on hint_g2 ((integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul 3) measurableSet_Icc hpt3
              _ = 3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j]
          calc ∑ k ∈ S, (an k) ^ 2
              ≤ ∑ k ∈ S, 3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
                Finset.sum_le_sum hk_bound
            _ = 3 * ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ 3 * A2 := mul_le_mul_of_nonneg_left (hLTS m (by omega)) (by norm_num)
        have hstep1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
            (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * (3 * A2) := by
          have h1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
              ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) :=
            Finset.sum_le_sum fun k₄ hk₄ => Finset.sum_le_sum fun k₃ hk₃ =>
              mul_le_mul_of_nonneg_left (hcs k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          have hpos_c : 0 ≤ 2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
            have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              exact inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
            exact div_nonneg (by norm_num) (sub_pos.mpr hlt).le
          exact (h1.trans hschur).trans (mul_le_mul_of_nonneg_left han_sum_le hpos_c)
        refine hint_mono.trans ((mul_le_mul_of_nonneg_left hstep1
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))).trans_eq ?_)
        unfold C_4infty; ring

/-- `L^6` Lipschitz bound for `∂_j P_dyS k` in terms of `L^2` gradient difference. -/
noncomputable def C_B26 : ℝ := C_Kfat (3 / 2)

lemma C_B26_nonneg : 0 ≤ C_B26 := C_Kfat_nonneg (3 / 2)

lemma diff_grad_Pdy_L6_le (k : ℤ) (j : Fin 3) (f g : SchwartzMap R3 ℂ) :
    |(∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) -
     (∫ x : R3, ‖fderiv ℝ (P_dyS k g : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)| ≤
      C_B26 * (2 : ℝ) ^ k * (∫ x : R3, ‖fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hnorm6 : ∀ h : SchwartzMap R3 ℂ,
      (∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) = (eLpNorm (h : R3 → ℂ) 6 volume).toReal := fun h => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
    congr 2
    have hint : Integrable (fun x : R3 => ‖(h : R3 → ℂ) x‖ ^ 6) volume := by
      simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow h (p := 6) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hsub_sch : schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) = P_dyS k (schwartzPdc j (f - g)) := by
    unfold P_dyS
    rw [schwartzPdc_multOp, schwartzPdc_multOp]
    refine SchwartzMap.ext fun x => ?_
    change (multOp (ψScaledS k) (schwartzPdc j f) : R3 → ℂ) x - (multOp (ψScaledS k) (schwartzPdc j g) : R3 → ℂ) x =
      (multOp (ψScaledS k) (schwartzPdc j (f - g)) : R3 → ℂ) x
    have hlin : schwartzPdc j (f - g) = schwartzPdc j f - schwartzPdc j g := by
      refine SchwartzMap.ext fun y => ?_
      change fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) y (e3 j) =
        fderiv ℝ (f : R3 → ℂ) y (e3 j) - fderiv ℝ (g : R3 → ℂ) y (e3 j)
      have hf := (f.smooth 2).differentiable (by norm_num) y
      have hg := (g.smooth 2).differentiable (by norm_num) y
      have heq : ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) = (f : R3 → ℂ) - (g : R3 → ℂ) := rfl
      rw [heq, fderiv_sub hf hg]; rfl
    rw [hlin, multOp_eq_conv, multOp_eq_conv, multOp_eq_conv]
    have hKi : Integrable (fourierInv (ψScaledS k : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).integrable
    have hint_c : ∀ h : SchwartzMap R3 ℂ, Integrable (fun y : R3 => fourierInv (ψScaledS k : R3 → ℂ) (x - y) * (h : R3 → ℂ) y) volume := fun h => by
      obtain ⟨C, hC⟩ := h.decay' 0 0
      have hmaj : Integrable (fun y : R3 => ‖fourierInv (ψScaledS k : R3 → ℂ) (x - y)‖) volume :=
        (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hKi.norm
      refine (hmaj.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hc1 : Continuous (fourierInv (ψScaledS k : R3 → ℂ)) := by
          rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).continuous
        exact ((hc1.comp (continuous_const.sub continuous_id)).mul h.continuous).aestronglyMeasurable
      · rw [norm_mul, mul_comm]
        have hb : ‖(h : R3 → ℂ) y‖ ≤ max C 0 :=
          (by change ‖h.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖(h : R3 → ℂ) y‖ ≤ C).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    have hrew : (fun y : R3 => fourierInv (ψScaledS k : R3 → ℂ) (x - y) * ((schwartzPdc j f - schwartzPdc j g : SchwartzMap R3 ℂ) : R3 → ℂ) y) =
        fun y : R3 => fourierInv (ψScaledS k : R3 → ℂ) (x - y) * (schwartzPdc j f : R3 → ℂ) y -
          fourierInv (ψScaledS k : R3 → ℂ) (x - y) * (schwartzPdc j g : R3 → ℂ) y := by
      ext y; change _ * ((schwartzPdc j f : R3 → ℂ) y - (schwartzPdc j g : R3 → ℂ) y) = _; ring
    rw [hrew, integral_sub (hint_c _) (hint_c _)]
  have htri : |(∫ x : R3, ‖(schwartzPdc j (P_dyS k f) : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) -
      (∫ x : R3, ‖(schwartzPdc j (P_dyS k g) : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)| ≤
      (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
    rw [hnorm6, hnorm6, hnorm6, abs_sub_le_iff]
    have hstep : ∀ u v : SchwartzMap R3 ℂ,
        (eLpNorm (u : R3 → ℂ) 6 volume).toReal - (eLpNorm (v : R3 → ℂ) 6 volume).toReal ≤
          (eLpNorm ((u - v : SchwartzMap R3 ℂ) : R3 → ℂ) 6 volume).toReal := fun u v => by
      have h1 : eLpNorm (u : R3 → ℂ) 6 volume ≤ eLpNorm (v : R3 → ℂ) 6 volume + eLpNorm ((u - v : SchwartzMap R3 ℂ) : R3 → ℂ) 6 volume := by
        have heq : (u : R3 → ℂ) = (v : R3 → ℂ) + ((u - v : SchwartzMap R3 ℂ) : R3 → ℂ) := by
          ext x; change (u : R3 → ℂ) x = (v : R3 → ℂ) x + ((u : R3 → ℂ) x - (v : R3 → ℂ) x); ring
        conv_lhs => rw [heq]
        exact eLpNorm_add_le (v.memLp 6 volume).aestronglyMeasurable ((u - v).memLp 6 volume).aestronglyMeasurable (by norm_num)
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(v.memLp 6 volume).eLpNorm_ne_top, ((u - v).memLp 6 volume).eLpNorm_ne_top⟩) h1
      rw [ENNReal.toReal_add (v.memLp 6 volume).eLpNorm_ne_top ((u - v).memLp 6 volume).eLpNorm_ne_top] at hto
      linarith
    constructor
    · rw [← hsub_sch]; exact hstep _ _
    · have hneg : eLpNorm ((schwartzPdc j (P_dyS k g) - schwartzPdc j (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ) 6 volume =
          eLpNorm ((schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) : SchwartzMap R3 ℂ) : R3 → ℂ) 6 volume := by
        have heq : ((schwartzPdc j (P_dyS k g) - schwartzPdc j (P_dyS k f) : SchwartzMap R3 ℂ) : R3 → ℂ) =
            -(((schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) : SchwartzMap R3 ℂ) : R3 → ℂ)) := by
          ext x; change (schwartzPdc j (P_dyS k g) : R3 → ℂ) x - (schwartzPdc j (P_dyS k f) : R3 → ℂ) x =
            -((schwartzPdc j (P_dyS k f) : R3 → ℂ) x - (schwartzPdc j (P_dyS k g) : R3 → ℂ) x); ring
        rw [heq, eLpNorm_neg]
      rw [← hsub_sch, ← hneg]; exact hstep _ _
  refine htri.trans ?_
  have hb := bernstein_Pdy_Lq_from_Lp (p := 2) (q := 6) (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num) k (schwartzPdc j (f - g))
  have h3 : (3 : ℝ) / 2 - 3 / 6 = 1 := by norm_num
  rw [h3, Real.rpow_one] at hb
  have hrew6 : (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 → ℂ) x‖ ^ (6 : ℝ)) =
      ∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 → ℂ) x‖ ^ 6 := by
    congr 1; ext x; exact Real.rpow_natCast _ 6
  have hL2_le : (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 → ℂ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∫ x : R3, ‖fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
    have h2eq : ∀ h : SchwartzMap R3 ℂ, ∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ (2 : ℝ) = ∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 2 := fun h => by
      congr 1; ext x; exact Real.rpow_natCast _ 2
    rw [h2eq, plancherel_L2]
    change _ ≤ ∫ x : R3, ‖(schwartzPdc j (f - g) : R3 → ℂ) x‖ ^ 2
    rw [plancherel_L2 (schwartzPdc j (f - g))]
    have hint_L : Integrable (fun ξ : R3 => ‖fourier (P_dyS k (schwartzPdc j (f - g)) : R3 → ℂ) ξ‖ ^ 2) volume := by
      have := ((fourier (P_dyS k (schwartzPdc j (f - g)))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
    have hint_R : Integrable (fun ξ : R3 => ‖fourier (schwartzPdc j (f - g) : R3 → ℂ) ξ‖ ^ 2) volume := by
      have := ((fourier (schwartzPdc j (f - g))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
    refine integral_mono hint_L hint_R fun ξ => ?_
    rw [P_dyS, fourier_multOp, ψScaledS_eq_comp, ψSchwartz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ψBump_nonneg _), mul_pow]
    have hle1 : ψBump (((2 : ℝ) ^ k)⁻¹ • ξ) ^ 2 ≤ 1 := by
      have h0 := ψBump_nonneg (((2 : ℝ) ^ k)⁻¹ • ξ)
      have h1 := ψBump_le_one (((2 : ℝ) ^ k)⁻¹ • ξ)
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hle1
  rw [hrew6] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hL2_le (mul_nonneg C_B26_nonneg (by positivity)))

end OMA.LPToolkit


namespace OMA.KVCor52Split

open Set Filter Topology MeasureTheory FourierTransform NLSCritical
open OMA.LPToolkit
open OMA.Energy3D (schwartz_integrable_pow)
open scoped ENNReal NNReal BigOperators ContDiff Laplacian InnerProductSpace RealInnerProductSpace

private lemma hasTemperateGrowth_norm_sq_schwartz (f : SchwartzMap R3 ℂ) :
    Function.HasTemperateGrowth (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2) :=
  (Function.hasTemperateGrowth_norm_sq ℂ).comp f.hasTemperateGrowth


private noncomputable def quinticS (u : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : R3 => ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ)) u

private lemma quinticS_apply (u : SchwartzMap R3 ℂ) (x : R3) :
    (quinticS u : R3 → ℂ) x = ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x := by
  have hg4 : Function.HasTemperateGrowth (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4) := by
    have heq : (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4) = (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 2) ^ 2 := by
      ext y; simp only [Pi.pow_apply]; ring
    rw [heq]; exact (hasTemperateGrowth_norm_sq_schwartz u).pow 2
  have hg : Function.HasTemperateGrowth (fun y : R3 => ((‖(u : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg4
  simpa [quinticS, smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hg u x


private lemma hasDerivAt_norm_sq_schwartz (f : SchwartzMap R3 ℂ) (x : R3) :
    HasFDerivAt (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ ((f : R3 → ℂ) x)).comp (fderiv ℝ (f : R3 → ℂ) x))) x := by
  have hf : HasFDerivAt (f : R3 → ℂ) (fderiv ℝ (f : R3 → ℂ) x) x :=
    ((f.smooth 2).differentiable (by norm_num) x).hasFDerivAt
  have hsq : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ ((f : R3 → ℂ) x)) ((f : R3 → ℂ) x) := by
    have h1 := (hasFDerivAt_id ((f : R3 → ℂ) x)).inner ℝ (hasFDerivAt_id ((f : R3 → ℂ) x))
    have hfun : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => @inner ℝ ℂ _ z z := by ext z; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine h1.congr_fderiv ?_
    ext v; simp [real_inner_comm, two_mul]
  exact (hsq.comp x hf).congr_fderiv (by ext v; simp)


private lemma s_u_pdc_joint_continuousOn {l a b : ℝ} (hl : 0 < l) (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (j : Fin 3) :
    ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (s.u p.1) p.2 (e3 j)) (Icc a b ×ˢ univ) := by
  set S : Set (ℝ × R3) := Icc (-l) l ×ˢ univ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (by linarith : -l < l)).prod uniqueDiffOn_univ
  have hfc : ContinuousOn (fderivWithin ℝ (fun p : ℝ × R3 => s.u p.1 p.2) S) S :=
    s.smooth.continuousOn_fderivWithin hU (by norm_num)
  have heval : ContinuousOn (fun p : ℝ × R3 => fderivWithin ℝ (fun q : ℝ × R3 => s.u q.1 q.2) S p (0, e3 j)) S :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), e3 j)).continuous.comp_continuousOn hfc
  have hsub : Icc a b ×ˢ (univ : Set R3) ⊆ S := Set.prod_mono (Icc_subset_Icc ha hb) Subset.rfl
  refine (heval.mono hsub).congr fun p hp => ?_
  have hpS : p ∈ S := hsub hp
  have hF : HasFDerivWithinAt (fun q : ℝ × R3 => s.u q.1 q.2)
      (fderivWithin ℝ (fun q : ℝ × R3 => s.u q.1 q.2) S p) S p :=
    (s.smooth.differentiableOn (by norm_num) p hpS).hasFDerivWithinAt
  have hg : HasFDerivWithinAt (fun y : R3 => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hmaps : MapsTo (fun y : R3 => (p.1, y)) univ S := fun y _ => ⟨hpS.1, trivial⟩
  have hcomp0 : HasFDerivWithinAt ((fun q : ℝ × R3 => s.u q.1 q.2) ∘ fun y : R3 => (p.1, y))
      ((fderivWithin ℝ (fun q : ℝ × R3 => s.u q.1 q.2) S p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) univ p.2 :=
    hF.comp p.2 hg hmaps
  have hcomp : HasFDerivAt (s.u p.1) ((fderivWithin ℝ (fun q : ℝ × R3 => s.u q.1 q.2) S p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 :=
    hasFDerivWithinAt_univ.mp hcomp0
  rw [hcomp.fderiv]; rfl

private lemma tendsto_P_leS_pos_infty (f : SchwartzMap R3 ℂ) (x : R3) :
    Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (N : ℤ)) (by positivity) f : R3 → ℂ) x) atTop (nhds ((f : R3 → ℂ) x)) := by
  have hinv : (f : R3 → ℂ) x = ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 → ℂ) ξ := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    have h1 : fourierInv (fourier (f : R3 → ℂ)) x = (f : R3 → ℂ) x :=
      congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x
    rw [← h1, Real.fourierInv_eq]; simp only [Circle.smul_def, smul_eq_mul]
  have hPeq : ∀ N : ℕ, (P_leS ((2 : ℝ) ^ (N : ℤ)) (by positivity) f : R3 → ℂ) x =
      ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ x) : ℂ) *
        (((φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) := fun N => by
    rw [P_leS, multOp_coe, Real.fourierInv_eq]; simp only [Circle.smul_def, smul_eq_mul, φScaledS_apply]
  simp_rw [hPeq]; rw [hinv]
  have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
  have hcF : Continuous (fourier (f : R3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ : R3 => ‖fourier (f : R3 → ℂ) ξ‖) ?_ hfi.norm ?_ ?_
  · intro N
    have hc1 : Continuous (fun ξ : R3 => ((φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_norm.pow 2)).div_const 3)).comp
          (continuous_id.const_smul (((2 : ℝ) ^ (N : ℤ))⁻¹)))
    exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
      (hc1.mul hcF)).aestronglyMeasurable
  · intro N
    refine ae_of_all _ fun ξ => ?_
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
  · refine ae_of_all _ fun ξ => ?_
    have h1 : ∀ᶠ N : ℕ in atTop, φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) = 1 := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖ξ‖
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      refine φBump_eq_one ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      have h2N : (N : ℝ) ≤ (2 : ℝ) ^ (N : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have hNle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with N hφ
    rw [hφ]; simp

private lemma P_leS_add_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x + (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x := by
  have h : (P_leS M hM f + P_gtS M hM f : SchwartzMap R3 ℂ) = f := by
    dsimp only [P_gtS]; exact add_sub_cancel _ _
  exact congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) x) h

private lemma P_gtS_eq_fourierInv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    (P_gtS M hM f : R3 → ℂ) =
      fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) := by
  ext x
  have h1 : (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x - (P_leS M hM f : R3 → ℂ) x := rfl
  rw [h1, P_leS, multOp_coe]
  have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
  have hinv : (f : R3 → ℂ) x = fourierInv (fourier (f : R3 → ℂ)) x :=
    (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
  rw [hinv, Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  have hcF : Continuous (fourier (f : R3 → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
  have hint1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 → ℂ) ξ) volume := by
    refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => by rw [norm_mul, Circle.norm_coe, one_mul])
    exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul hcF).aestronglyMeasurable
  have hint2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((φScaledS M hM : R3 → ℂ) ξ * fourier (f : R3 → ℂ) ξ)) volume := by
    refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
        ((φScaledS M hM).continuous.mul hcF)).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, φScaledS_apply, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext ξ; rw [φScaledS_apply, φBump]; push_cast; ring

private lemma P_dyS_eq_fourierInv (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (P_dyS k f : R3 → ℂ) =
      fourierInv (fun ξ : R3 =>
        ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
          Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (f : R3 → ℂ) ξ) := by
  ext x; rw [P_dyS, multOp_coe]
  refine congrArg (fun g : R3 → ℂ => fourierInv g x) ?_
  ext ξ; rw [ψScaledS_apply]; rfl

private lemma schwartzPdc_P_leS {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
    schwartzPdc j (P_leS M hM f) = P_leS M hM (schwartzPdc j f) := by
  have hF : fourier (schwartzPdc j (P_leS M hM f)) = fourier (P_leS M hM (schwartzPdc j f)) := by
    refine SchwartzMap.ext fun ξ => ?_
    change fourier (schwartzPdc j (P_leS M hM f) : R3 → ℂ) ξ = fourier (P_leS M hM (schwartzPdc j f) : R3 → ℂ) ξ
    rw [fourier_schwartzPdc, fourier_P_leS, fourier_P_leS, fourier_schwartzPdc]; ring
  have h1 := congrArg (fourierInv : SchwartzMap R3 ℂ → SchwartzMap R3 ℂ) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using h1

private lemma grad_L2_P_leS_le {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖fderiv ℝ (P_leS M hM f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
      ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
  have h1 : (fun x : R3 => ‖fderiv ℝ (P_leS M hM f : R3 → ℂ) x (e3 j)‖ ^ 2) =
      fun x : R3 => ‖(P_leS M hM (schwartzPdc j f) : R3 → ℂ) x‖ ^ 2 := by
    ext x; rw [← schwartzPdc_apply, schwartzPdc_P_leS]
  have h2 : (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) =
      fun x : R3 => ‖(schwartzPdc j f : R3 → ℂ) x‖ ^ 2 := by ext x; rw [schwartzPdc_apply]
  rw [h1, h2, plancherel_L2 (P_leS M hM (schwartzPdc j f)), plancherel_L2 (schwartzPdc j f)]
  refine integral_mono
    (by simpa [Real.rpow_two, SchwartzMap.fourier_coe] using schwartz_integrable_norm_rpow (fourier (P_leS M hM (schwartzPdc j f))) (p := 2) (by norm_num))
    (by simpa [Real.rpow_two, SchwartzMap.fourier_coe] using schwartz_integrable_norm_rpow (fourier (schwartzPdc j f)) (p := 2) (by norm_num)) fun ξ => ?_
  rw [fourier_P_leS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)])

private lemma grad_L2_P_gtS_le {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖fderiv ℝ (P_gtS M hM f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
      ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
  have h1 : (fun x : R3 => ‖fderiv ℝ (P_gtS M hM f : R3 → ℂ) x (e3 j)‖ ^ 2) =
      fun x : R3 => ‖(P_gtS M hM (schwartzPdc j f) : R3 → ℂ) x‖ ^ 2 := by
    ext x
    have hgt : schwartzPdc j (P_gtS M hM f) = P_gtS M hM (schwartzPdc j f) := by
      refine SchwartzMap.ext fun y => ?_
      have heq : (P_gtS M hM f : R3 → ℂ) = (f : R3 → ℂ) - (P_leS M hM f : R3 → ℂ) := rfl
      rw [schwartzPdc_apply, heq, fderiv_sub ((f.smooth 2).differentiable (by norm_num) y)
        (((P_leS M hM f).smooth 2).differentiable (by norm_num) y)]
      simp only [ContinuousLinearMap.sub_apply]
      change _ - (schwartzPdc j (P_leS M hM f) : R3 → ℂ) y = (schwartzPdc j f : R3 → ℂ) y - (P_leS M hM (schwartzPdc j f) : R3 → ℂ) y
      rw [schwartzPdc_P_leS, schwartzPdc_apply]
    rw [← schwartzPdc_apply, hgt]
  have h2 : (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) =
      fun x : R3 => ‖(schwartzPdc j f : R3 → ℂ) x‖ ^ 2 := by ext x; rw [schwartzPdc_apply]
  rw [h1, h2, plancherel_L2 (P_gtS M hM (schwartzPdc j f)), plancherel_L2 (schwartzPdc j f)]
  refine integral_mono
    (by simpa [Real.rpow_two, SchwartzMap.fourier_coe] using schwartz_integrable_norm_rpow (fourier (P_gtS M hM (schwartzPdc j f))) (p := 2) (by norm_num))
    (by simpa [Real.rpow_two, SchwartzMap.fourier_coe] using schwartz_integrable_norm_rpow (fourier (schwartzPdc j f)) (p := 2) (by norm_num)) fun ξ => ?_
  have hF : fourier (P_gtS M hM (schwartzPdc j f) : R3 → ℂ) ξ =
      ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (schwartzPdc j f : R3 → ℂ) ξ := by
    have hlin : fourier (P_gtS M hM (schwartzPdc j f)) = fourier (schwartzPdc j f) - fourier (P_leS M hM (schwartzPdc j f)) := by
      dsimp only [P_gtS]; exact map_sub _ _ _
    have hval := congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) ξ) hlin
    simp only [SchwartzMap.fourier_coe, SchwartzMap.sub_apply] at hval
    rw [hval, fourier_P_leS]; push_cast; ring
  rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)])

private lemma grad_diff_L2_coord_le {l : ℝ} (s : LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
    {f₁ f₂ : SchwartzMap R3 ℂ} (hf₁ : s.u t₁ = (f₁ : R3 → ℂ)) (hf₂ : s.u t₂ = (f₂ : R3 → ℂ)) (j : Fin 3) :
    ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ dist (v t₁) (v t₂) ^ 2 := by
  have h1 := OMA.Energy3D.c0h1_grad_L2_le s hv ht₁ ht₂ j
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) h1
  congr 1; ext x
  have heq : ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) = (f₁ : R3 → ℂ) - (f₂ : R3 → ℂ) := rfl
  rw [heq, fderiv_sub ((f₁.smooth 2).differentiable (by norm_num) x) ((f₂.smooth 2).differentiable (by norm_num) x)]
  simp only [ContinuousLinearMap.sub_apply, OMA.Energy3D.pdc, hf₁, hf₂]; rfl

private lemma u_diff_L6_le {l : ℝ} (s : LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
    {f₁ f₂ : SchwartzMap R3 ℂ} (hf₁ : s.u t₁ = (f₁ : R3 → ℂ)) (hf₂ : s.u t₂ = (f₂ : R3 → ℂ)) :
    ∫ x : R3, ‖((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x‖ ^ 6 ≤ 110592 * dist (v t₁) (v t₂) ^ 6 := by
  have hsob := OMA.Energy3D.sobolev_L6_le_H1 (f₁ - f₂)
  have hsum : ∑ i : Fin 3, ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 i)‖ ^ 2 ≤ 3 * dist (v t₁) (v t₂) ^ 2 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => grad_diff_L2_coord_le s hv ht₁ ht₂ hf₁ hf₂ i
    simpa using h
  have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum 3
  calc ∫ x : R3, ‖((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x‖ ^ 6
      ≤ 4096 * (∑ i : Fin 3, ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 i)‖ ^ 2) ^ 3 := hsob
    _ ≤ 4096 * (3 * dist (v t₁) (v t₂) ^ 2) ^ 3 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 110592 * dist (v t₁) (v t₂) ^ 6 := by ring

private lemma P_leS_eq_rescaled_conv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x = ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (f : R3 → ℂ) (x - M⁻¹ • z) := by
  rw [P_leS, multOp_eq_conv]
  have hsc : ∀ w : R3, fourierInv (φScaledS M hM : R3 → ℂ) w =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 → ℂ) (M • w) := fun w => by
    have h1 : (φScaledS M hM : R3 → ℂ) = fun ξ => (φSchwartz : R3 → ℂ) (M⁻¹ • ξ) := by
      ext ξ; rw [φScaledS_apply, φSchwartz_apply]
    rw [h1]; exact fourierInv_comp_smul φSchwartz hM w
  have hsub : ∫ y : R3, fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (f : R3 → ℂ) y =
      ∫ w : R3, fourierInv (φScaledS M hM : R3 → ℂ) w * (f : R3 → ℂ) (x - w) := by
    have h1 := integral_sub_left_eq_self (fun y => fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (f : R3 → ℂ) y) volume x
    simpa [sub_sub_cancel] using h1.symm
  rw [hsub]
  simp_rw [hsc]
  have hsmul := Measure.integral_comp_smul volume
    (fun z : R3 => fourierInv (φSchwartz : R3 → ℂ) z * (f : R3 → ℂ) (x - M⁻¹ • z)) M
  have hfin : Module.finrank ℝ R3 = 3 := by simp [R3]
  rw [hfin, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M ^ 3)⁻¹),
    show ((M ^ 3)⁻¹ : ℝ) • ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (f : R3 → ℂ) (x - M⁻¹ • z) =
      (((M ^ 3)⁻¹ : ℝ) : ℂ) * ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (f : R3 → ℂ) (x - M⁻¹ • z) by
        rw [Complex.real_smul]] at hsmul
  have hmul : ∫ w : R3, ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 → ℂ) (M • w) * (f : R3 → ℂ) (x - w) =
      ((M ^ 3 : ℝ) : ℂ) * ∫ w : R3, fourierInv (φSchwartz : R3 → ℂ) (M • w) * (f : R3 → ℂ) (x - M⁻¹ • (M • w)) := by
    rw [← integral_const_mul]; congr 1; ext w
    rw [inv_smul_smul₀ hM.ne']; ring
  rw [hmul, hsmul, ← mul_assoc]
  have hc : ((M ^ 3 : ℝ) : ℂ) * (((M ^ 3)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]; simp
  rw [hc, one_mul]

private lemma P_leS_fixed_joint_continuousAt (f : SchwartzMap R3 ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : R3) :
    ContinuousAt (fun p : ℝ × R3 => ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (f : R3 → ℂ) (p.2 - p.1⁻¹ • z)) (r₀, x₀) := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have hC0 : ∀ y : R3, ‖(f : R3 → ℂ) y‖ ≤ max C 0 := fun y =>
    (by change ‖f.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖(f : R3 → ℂ) y‖ ≤ C).trans (le_max_left _ _)
  have hKi : Integrable (fourierInv (φSchwartz : R3 → ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv φSchwartz).integrable
  have hKc : Continuous (fourierInv (φSchwartz : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv φSchwartz).continuous
  refine MeasureTheory.continuousAt_of_dominated (bound := fun z : R3 => ‖fourierInv (φSchwartz : R3 → ℂ) z‖ * max C 0) ?_ ?_ (hKi.norm.mul_const _) ?_
  · refine Filter.Eventually.of_forall fun p => ?_
    exact (hKc.mul (f.continuous.comp (continuous_const.sub (continuous_id.const_smul p.1⁻¹)))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ae_of_all _ fun z => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC0 _) (norm_nonneg _)
  · refine ae_of_all _ fun z => ?_
    have hinv_c : ContinuousAt (fun p : ℝ × R3 => p.1⁻¹) (r₀, x₀) :=
      continuousAt_fst.inv₀ hr₀.ne'
    exact continuousAt_const.mul (f.continuous.continuousAt.comp (continuousAt_snd.sub (hinv_c.smul continuousAt_const)))

private lemma P_leS_eval_L6_bound {M : ℝ} (hM : 0 < M) (d : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_leS M hM d : R3 → ℂ) x‖ ≤
      (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) *
        M ^ (1 / 2 : ℝ) * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) := by
  rw [P_leS, multOp_eq_conv]
  set K_L65 : ℝ := (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
  have hK_nn : 0 ≤ K_L65 := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have h6c : (6 / 5 : ℝ).HolderConjugate 6 := by rw [Real.holderConjugate_iff]; norm_num
  have hKm : Measurable (fourierInv (φScaledS M hM : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h6c
    (hKm.comp ((measurable_const (a := x)).sub measurable_id)).enorm.aemeasurable d.continuous.enorm.aemeasurable
  have hK_sc : (∫⁻ y : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) (x - y)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) =
      ENNReal.ofReal (K_L65 * M ^ (1 / 2 : ℝ)) := by
    rw [lintegral_sub_left_eq_self (fun z => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (6 / 5 : ℝ)) x]
    have hint_K : Integrable (fun z : R3 => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) volume := by
      simpa [SchwartzMap.fourierInv_coe] using schwartz_integrable_norm_rpow (fourierInv (φScaledS M hM)) (p := 6 / 5) (by norm_num)
    have hK_eq : ∫ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (6 / 5 : ℝ) =
        M ^ (3 / 5 : ℝ) * ∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ (6 / 5 : ℝ) := by
      have hsc : ∀ z : R3, fourierInv (φScaledS M hM : R3 → ℂ) z =
          ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 → ℂ) (M • z) := fun z => by
        have h1 : (φScaledS M hM : R3 → ℂ) = fun ξ => (φSchwartz : R3 → ℂ) (M⁻¹ • ξ) := by
          ext ξ; rw [φScaledS_apply, φSchwartz_apply]
        rw [h1]; exact fourierInv_comp_smul φSchwartz hM z
      simp_rw [hsc]
      simpa [show (3 : ℝ) * (6 / 5 : ℝ) - 3 = 3 / 5 by norm_num] using
        integral_scaled_norm_rpow (K := fourierInv (φSchwartz : R3 → ℂ)) (p := 6 / 5) hM
    have hli : ∫⁻ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (6 / 5 : ℝ) =
        ENNReal.ofReal (∫ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ fun _ => by positivity)]
      exact lintegral_congr fun z => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hli, hK_eq, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)) (by norm_num)]
    congr 1
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
      ← Real.rpow_mul hM.le, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num,
      show (3 / 5 : ℝ) * (5 / 6 : ℝ) = 1 / 2 by norm_num, mul_comm]
  have hd_sc : (∫⁻ y : R3, ‖(d : R3 → ℂ) y‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
      ENNReal.ofReal ((∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ)) := by
    have hd6 : Integrable (fun y : R3 => ‖(d : R3 → ℂ) y‖ ^ 6) volume := by
      simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow d (p := 6) (by norm_num)
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hd6 (ae_of_all _ fun _ => by positivity)]
    congr 1; exact lintegral_congr fun y => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hKM_nn : 0 ≤ K_L65 * M ^ (1 / 2 : ℝ) := mul_nonneg hK_nn (by positivity)
  have hd_nn : 0 ≤ (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKM_nn hd_nn), ofReal_norm,
    ENNReal.ofReal_mul hKM_nn, ← hK_sc, ← hd_sc]
  exact ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => enorm_mul _ _)).trans hH

private lemma P_leS_eval_L2_bound {M : ℝ} (hM : 0 < M) (d : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_leS M hM d : R3 → ℂ) x‖ ≤
      (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ 2) ^ (1 / 2 : ℝ) *
        M ^ (3 / 2 : ℝ) * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [P_leS, multOp_eq_conv]
  set K_L2 : ℝ := (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ 2) ^ (1 / 2 : ℝ)
  have hK_nn : 0 ≤ K_L2 := Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
  have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hKm : Measurable (fourierInv (φScaledS M hM : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c
    (hKm.comp ((measurable_const (a := x)).sub measurable_id)).enorm.aemeasurable d.continuous.enorm.aemeasurable
  have hK_sc : (∫⁻ y : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (K_L2 * M ^ (3 / 2 : ℝ)) := by
    rw [lintegral_sub_left_eq_self (fun z => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (2 : ℝ)) x]
    have hint_K : Integrable (fun z : R3 => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (2 : ℝ)) volume := by
      simpa [SchwartzMap.fourierInv_coe] using schwartz_integrable_norm_rpow (fourierInv (φScaledS M hM)) (p := 2) (by norm_num)
    have hK_eq : ∫ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (2 : ℝ) =
        M ^ (3 : ℝ) * ∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ 2 := by
      have hsc : ∀ z : R3, fourierInv (φScaledS M hM : R3 → ℂ) z =
          ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 → ℂ) (M • z) := fun z => by
        have h1 : (φScaledS M hM : R3 → ℂ) = fun ξ => (φSchwartz : R3 → ℂ) (M⁻¹ • ξ) := by
          ext ξ; rw [φScaledS_apply, φSchwartz_apply]
        rw [h1]; exact fourierInv_comp_smul φSchwartz hM z
      simp_rw [hsc]
      have h0 := integral_scaled_norm_rpow (K := fourierInv (φSchwartz : R3 → ℂ)) (p := 2) hM
      simpa [Real.rpow_two, show (3 : ℝ) * 2 - 3 = 3 by norm_num] using h0
    have hli : ∫⁻ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (2 : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ fun _ => by positivity)]
      exact lintegral_congr fun z => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hli, hK_eq, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (by norm_num)]
    congr 1
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => sq_nonneg _),
      ← Real.rpow_mul hM.le, show (3 : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num, mul_comm]
  have hd_sc : (∫⁻ y : R3, ‖(d : R3 → ℂ) y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    have hd2 : Integrable (fun y : R3 => ‖(d : R3 → ℂ) y‖ ^ 2) volume := by
      simpa [Real.rpow_two] using schwartz_integrable_norm_rpow d (p := 2) (by norm_num)
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hd2 (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1; exact lintegral_congr fun y => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hKM_nn : 0 ≤ K_L2 * M ^ (3 / 2 : ℝ) := mul_nonneg hK_nn (by positivity)
  have hd_nn : 0 ≤ (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKM_nn hd_nn), ofReal_norm,
    ENNReal.ofReal_mul hKM_nn, ← hK_sc, ← hd_sc]
  exact ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => enorm_mul _ _)).trans hH

private lemma P_leS_joint_continuousOn_L6 {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ))
    (Rpos : ℝ → ℝ) (hRpos : ∀ t : ℝ, 0 < Rpos t) (hR_cont : ContinuousOn Rpos (Icc a b)) :
    ContinuousOn (fun p : ℝ × R3 => (P_leS (Rpos p.1) (hRpos p.1) (uS p.1) : R3 → ℂ) p.2) (Icc a b ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  obtain ⟨v, hv⟩ := s.C0H1
  have hvc := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  have hRc := Metric.continuousOn_iff.mp hR_cont t₀ ht₀ 1 one_pos
  obtain ⟨δ_R, hδR, hRclose⟩ := hRc
  set K_L65 : ℝ := (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
  have hK_nn : 0 ≤ K_L65 := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set C_v : ℝ := K_L65 * (Rpos t₀ + 1) ^ (1 / 2 : ℝ) * (110592 : ℝ) ^ (1 / 6 : ℝ) + 1
  have hCv : 0 < C_v := by have := hRpos t₀; positivity
  obtain ⟨δ_v, hδv, hvclose⟩ := hvc (ε / (2 * C_v)) (div_pos hε (by positivity))
  have hfix : ContinuousAt (fun p : ℝ × R3 => ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (uS t₀ : R3 → ℂ) (p.2 - p.1⁻¹ • z))
      (Rpos t₀, x₀) := P_leS_fixed_joint_continuousAt (uS t₀) (hRpos t₀) x₀
  have hcomp : ContinuousOn (fun p : ℝ × R3 => ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (uS t₀ : R3 → ℂ) (p.2 - (Rpos p.1)⁻¹ • z))
      (Icc a b ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℝ × R3 => (Rpos p.1, p.2)) (Icc a b ×ˢ univ) :=
      (hR_cont.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
    intro p hp
    exact (P_leS_fixed_joint_continuousAt (uS t₀) (hRpos p.1) p.2).comp_continuousWithinAt
      (f := fun q : ℝ × R3 => (Rpos q.1, q.2)) (hmap p hp)
  obtain ⟨δ_f, hδf, hfclose⟩ := Metric.continuousOn_iff.mp hcomp (t₀, x₀) ⟨ht₀, trivial⟩ (ε / 2) (half_pos hε)
  refine ⟨min δ_R (min δ_v δ_f), lt_min hδR (lt_min hδv hδf), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdt : dist t t₀ < min δ_R (min δ_v δ_f) := (le_max_left _ _).trans_lt hdist
  have hRt_le : Rpos t ≤ Rpos t₀ + 1 := by
    have h1 := hRclose t ht (hdt.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hsub1 : (P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x - (P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x =
      (P_leS (Rpos t) (hRpos t) (uS t - uS t₀) : R3 → ℂ) x := by
    have hlin : P_leS (Rpos t) (hRpos t) (uS t - uS t₀) = P_leS (Rpos t) (hRpos t) (uS t) - P_leS (Rpos t) (hRpos t) (uS t₀) := by
      refine SchwartzMap.ext fun y => ?_
      simp only [P_leS, multOp_coe, SchwartzMap.sub_apply]
      have hfl : fourier (uS t - uS t₀) = fourier (uS t) - fourier (uS t₀) := map_sub _ _ _
      have hflx : ∀ ξ, fourier ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
          fourier (uS t : R3 → ℂ) ξ - fourier (uS t₀ : R3 → ℂ) ξ := fun ξ => by
        have := congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) ξ) hfl
        simpa [SchwartzMap.fourier_coe, SchwartzMap.sub_apply] using this
      rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
      simp only [Circle.smul_def, smul_eq_mul]
      have hint : ∀ h : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) *
          ((φScaledS (Rpos t) (hRpos t) : R3 → ℂ) ξ * fourier (h : R3 → ℂ) ξ)) volume := fun h => by
        have hfi : Integrable (fourier (h : R3 → ℂ)) volume := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).integrable
        have hcF : Continuous (fourier (h : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).continuous
        refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
        · exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
            ((φScaledS (Rpos t) (hRpos t)).continuous.mul hcF)).aestronglyMeasurable
        · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, φScaledS_apply, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
      rw [← integral_sub (hint (uS t)) (hint (uS t₀))]
      congr 1; ext ξ; rw [hflx ξ]; ring
    exact (congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) x) hlin).symm
  have hT1 : ‖(P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x - (P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x‖ < ε / 2 := by
    rw [hsub1]
    have h6 := u_diff_L6_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      (huS_eq t ht) (huS_eq t₀ ht₀)
    have h6p : (∫ y : R3, ‖((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) ≤
        (110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀) := by
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg,
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    have hRp : (Rpos t) ^ (1 / 2 : ℝ) ≤ (Rpos t₀ + 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hRpos t).le hRt_le (by norm_num)
    have hvlt := hvclose (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc ‖(P_leS (Rpos t) (hRpos t) (uS t - uS t₀) : R3 → ℂ) x‖
        ≤ K_L65 * (Rpos t) ^ (1 / 2 : ℝ) * (∫ y : R3, ‖((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) :=
          P_leS_eval_L6_bound (hRpos t) (uS t - uS t₀) x
      _ ≤ K_L65 * (Rpos t₀ + 1) ^ (1 / 2 : ℝ) * ((110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRp hK_nn) h6p (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
            (mul_nonneg hK_nn (by have := hRpos t₀; positivity))
      _ = (K_L65 * (Rpos t₀ + 1) ^ (1 / 2 : ℝ) * (110592 : ℝ) ^ (1 / 6 : ℝ)) * dist (v t) (v t₀) := by ring
      _ ≤ C_v * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_v]; linarith) dist_nonneg
      _ < C_v * (ε / (2 * C_v)) := mul_lt_mul_of_pos_left hvlt hCv
      _ = ε / 2 := by field_simp [hCv.ne']
  have hT2 : ‖(P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x - (P_leS (Rpos t₀) (hRpos t₀) (uS t₀) : R3 → ℂ) x₀‖ < ε / 2 := by
    rw [P_leS_eq_rescaled_conv (hRpos t) (uS t₀) x, P_leS_eq_rescaled_conv (hRpos t₀) (uS t₀) x₀, ← dist_eq_norm]
    exact hfclose (t, x) ⟨ht, trivial⟩ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm]
  calc ‖(P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x - (P_leS (Rpos t₀) (hRpos t₀) (uS t₀) : R3 → ℂ) x₀‖
      = ‖((P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x - (P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x) +
          ((P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x - (P_leS (Rpos t₀) (hRpos t₀) (uS t₀) : R3 → ℂ) x₀)‖ := by ring_nf
    _ ≤ ‖(P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x - (P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x‖ +
        ‖(P_leS (Rpos t) (hRpos t) (uS t₀) : R3 → ℂ) x - (P_leS (Rpos t₀) (hRpos t₀) (uS t₀) : R3 → ℂ) x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hT1 hT2
    _ = ε := add_halves ε

private lemma P_leS_pdc_joint_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ))
    (Rpos : ℝ → ℝ) (hRpos : ∀ t : ℝ, 0 < Rpos t) (hR_cont : ContinuousOn Rpos (Icc a b)) (j : Fin 3) :
    ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (P_leS (Rpos p.1) (hRpos p.1) (uS p.1) : R3 → ℂ) p.2 (e3 j)) (Icc a b ×ˢ univ) := by
  have heq : (fun p : ℝ × R3 => fderiv ℝ (P_leS (Rpos p.1) (hRpos p.1) (uS p.1) : R3 → ℂ) p.2 (e3 j)) =
      fun p : ℝ × R3 => (P_leS (Rpos p.1) (hRpos p.1) (schwartzPdc j (uS p.1)) : R3 → ℂ) p.2 := by
    ext p; rw [← schwartzPdc_apply, schwartzPdc_P_leS]
  rw [heq, Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  obtain ⟨v, hv⟩ := s.C0H1
  have hvc := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  obtain ⟨δ_R, hδR, hRclose⟩ := Metric.continuousOn_iff.mp hR_cont t₀ ht₀ 1 one_pos
  set K_L2 : ℝ := (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ 2) ^ (1 / 2 : ℝ)
  have hK_nn : 0 ≤ K_L2 := Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
  set C_v : ℝ := K_L2 * (Rpos t₀ + 1) ^ (3 / 2 : ℝ) + 1
  have hCv : 0 < C_v := by have := hRpos t₀; positivity
  obtain ⟨δ_v, hδv, hvclose⟩ := hvc (ε / (2 * C_v)) (div_pos hε (by positivity))
  have hcomp : ContinuousOn (fun p : ℝ × R3 => ∫ z : R3, fourierInv (φSchwartz : R3 → ℂ) z * (schwartzPdc j (uS t₀) : R3 → ℂ) (p.2 - (Rpos p.1)⁻¹ • z))
      (Icc a b ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℝ × R3 => (Rpos p.1, p.2)) (Icc a b ×ˢ univ) :=
      (hR_cont.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
    intro p hp
    exact (P_leS_fixed_joint_continuousAt (schwartzPdc j (uS t₀)) (hRpos p.1) p.2).comp_continuousWithinAt
      (f := fun q : ℝ × R3 => (Rpos q.1, q.2)) (hmap p hp)
  obtain ⟨δ_f, hδf, hfclose⟩ := Metric.continuousOn_iff.mp hcomp (t₀, x₀) ⟨ht₀, trivial⟩ (ε / 2) (half_pos hε)
  refine ⟨min δ_R (min δ_v δ_f), lt_min hδR (lt_min hδv hδf), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdt : dist t t₀ < min δ_R (min δ_v δ_f) := (le_max_left _ _).trans_lt hdist
  have hRt_le : Rpos t ≤ Rpos t₀ + 1 := by
    have h1 := hRclose t ht (hdt.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have hsub1 : (P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t)) : R3 → ℂ) x -
      (P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) : R3 → ℂ) x =
      (P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t - uS t₀)) : R3 → ℂ) x := by
    have hpdc_sub : schwartzPdc j (uS t - uS t₀) = schwartzPdc j (uS t) - schwartzPdc j (uS t₀) := by
      refine SchwartzMap.ext fun y => ?_
      simp only [schwartzPdc_apply, SchwartzMap.sub_apply]
      have h0 : ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) = (uS t : R3 → ℂ) - (uS t₀ : R3 → ℂ) := rfl
      rw [h0, fderiv_sub (((uS t).smooth 2).differentiable (by norm_num) y) (((uS t₀).smooth 2).differentiable (by norm_num) y)]
      rfl
    rw [hpdc_sub]
    have hlin : P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t) - schwartzPdc j (uS t₀)) =
        P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t)) - P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) := by
      refine SchwartzMap.ext fun y => ?_
      simp only [P_leS, multOp_coe, SchwartzMap.sub_apply]
      have hfl : fourier (schwartzPdc j (uS t) - schwartzPdc j (uS t₀)) = fourier (schwartzPdc j (uS t)) - fourier (schwartzPdc j (uS t₀)) := map_sub _ _ _
      have hflx : ∀ ξ, fourier ((schwartzPdc j (uS t) - schwartzPdc j (uS t₀) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
          fourier (schwartzPdc j (uS t) : R3 → ℂ) ξ - fourier (schwartzPdc j (uS t₀) : R3 → ℂ) ξ := fun ξ => by
        have := congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) ξ) hfl
        simpa [SchwartzMap.fourier_coe, SchwartzMap.sub_apply] using this
      rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
      simp only [Circle.smul_def, smul_eq_mul]
      have hint : ∀ h : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) *
          ((φScaledS (Rpos t) (hRpos t) : R3 → ℂ) ξ * fourier (h : R3 → ℂ) ξ)) volume := fun h => by
        have hfi : Integrable (fourier (h : R3 → ℂ)) volume := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).integrable
        have hcF : Continuous (fourier (h : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).continuous
        refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
        · exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
            ((φScaledS (Rpos t) (hRpos t)).continuous.mul hcF)).aestronglyMeasurable
        · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, φScaledS_apply, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
      rw [← integral_sub (hint (schwartzPdc j (uS t))) (hint (schwartzPdc j (uS t₀)))]
      congr 1; ext ξ; rw [hflx ξ]; ring
    exact (congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) x) hlin).symm
  have hT1 : ‖(P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t)) : R3 → ℂ) x -
      (P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) : R3 → ℂ) x‖ < ε / 2 := by
    rw [hsub1]
    have h2 := grad_diff_L2_coord_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      (huS_eq t ht) (huS_eq t₀ ht₀) j
    have h2p : (∫ y : R3, ‖(schwartzPdc j (uS t - uS t₀) : R3 → ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ) ≤ dist (v t) (v t₀) := by
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (dist (v t) (v t₀)) 2, ← Real.rpow_mul dist_nonneg,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      simpa [schwartzPdc_apply] using hp
    have hRp : (Rpos t) ^ (3 / 2 : ℝ) ≤ (Rpos t₀ + 1) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (hRpos t).le hRt_le (by norm_num)
    have hvlt := hvclose (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc ‖(P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t - uS t₀)) : R3 → ℂ) x‖
        ≤ K_L2 * (Rpos t) ^ (3 / 2 : ℝ) * (∫ y : R3, ‖(schwartzPdc j (uS t - uS t₀) : R3 → ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ) :=
          P_leS_eval_L2_bound (hRpos t) (schwartzPdc j (uS t - uS t₀)) x
      _ ≤ K_L2 * (Rpos t₀ + 1) ^ (3 / 2 : ℝ) * dist (v t) (v t₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRp hK_nn) h2p (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
            (mul_nonneg hK_nn (by have := hRpos t₀; positivity))
      _ ≤ C_v * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_v]; linarith) dist_nonneg
      _ < C_v * (ε / (2 * C_v)) := mul_lt_mul_of_pos_left hvlt hCv
      _ = ε / 2 := by field_simp [hCv.ne']
  have hT2 : ‖(P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) : R3 → ℂ) x -
      (P_leS (Rpos t₀) (hRpos t₀) (schwartzPdc j (uS t₀)) : R3 → ℂ) x₀‖ < ε / 2 := by
    rw [P_leS_eq_rescaled_conv (hRpos t) (schwartzPdc j (uS t₀)) x,
      P_leS_eq_rescaled_conv (hRpos t₀) (schwartzPdc j (uS t₀)) x₀, ← dist_eq_norm]
    exact hfclose (t, x) ⟨ht, trivial⟩ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm]
  calc _ = ‖((P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t)) : R3 → ℂ) x - (P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) : R3 → ℂ) x) +
            ((P_leS (Rpos t) (hRpos t) (schwartzPdc j (uS t₀)) : R3 → ℂ) x - (P_leS (Rpos t₀) (hRpos t₀) (schwartzPdc j (uS t₀)) : R3 → ℂ) x₀)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hT1 hT2
    _ = ε := add_halves ε

private lemma P_leS_sup_aemeasurable {l a b M : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ)) :
    AEMeasurable (fun t : ℝ => ⨆ x : R3, ‖(P_leS M hM (uS t) : R3 → ℂ) x‖ₑ) (volume.restrict (Icc a b)) := by
  have hjoint := P_leS_joint_continuousOn_L6 ha hb s uS huS_eq (fun _ => M) (fun _ => hM) continuousOn_const
  have hcont_x : ∀ x : R3, ContinuousOn (fun t : ℝ => ‖(P_leS M hM (uS t) : R3 → ℂ) x‖ₑ) (Icc a b) := fun x =>
    (hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, trivial⟩).enorm
  have hsup_eq : ∀ t : ℝ, (⨆ x : R3, ‖(P_leS M hM (uS t) : R3 → ℂ) x‖ₑ) =
      ⨆ m : ℕ, ‖(P_leS M hM (uS t) : R3 → ℂ) (TopologicalSpace.denseSeq R3 m)‖ₑ := fun t => by
    refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun m => le_iSup (fun y : R3 => ‖(P_leS M hM (uS t) : R3 → ℂ) y‖ₑ) _)
    set L : ℝ≥0∞ := ⨆ m : ℕ, ‖(P_leS M hM (uS t) : R3 → ℂ) (TopologicalSpace.denseSeq R3 m)‖ₑ
    have hcl : IsClosed {y : R3 | ‖(P_leS M hM (uS t) : R3 → ℂ) y‖ₑ ≤ L} :=
      isClosed_Iic.preimage (P_leS M hM (uS t)).continuous.enorm
    have hsub : Set.range (TopologicalSpace.denseSeq R3) ⊆ {y : R3 | ‖(P_leS M hM (uS t) : R3 → ℂ) y‖ₑ ≤ L} := by
      rintro _ ⟨m, rfl⟩; exact le_iSup (fun m' : ℕ => ‖(P_leS M hM (uS t) : R3 → ℂ) (TopologicalSpace.denseSeq R3 m')‖ₑ) m
    have hall := hcl.closure_subset_iff.mpr hsub
    rw [(TopologicalSpace.denseRange_denseSeq R3).closure_eq] at hall
    exact hall (Set.mem_univ x)
  simp_rw [hsup_eq]
  exact AEMeasurable.iSup fun m => (hcont_x (TopologicalSpace.denseSeq R3 m)).aemeasurable measurableSet_Icc

private lemma P_dyS_L8_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ)) (k : ℤ) :
    ContinuousOn (fun t : ℝ => (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) (Icc a b) := by
  have h1 : ContinuousOn (fun t : ℝ => (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ)) (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨v, hv⟩ := s.C0H1
    have hvc := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
    set C_k : ℝ := C_Kfat (24 / 23) * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) * (2 * C_Kφ) * (110592 : ℝ) ^ (1 / 6 : ℝ) + 1
    have hCk : 0 < C_k := by have := C_Kfat_nonneg (24 / 23); have := C_Kφ_nonneg; positivity
    obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_k) (div_pos hε hCk)
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    set d : SchwartzMap R3 ℂ := uS t - uS t₀
    have hdiff_eq : ∀ y : R3, (P_dyS k (uS t) : R3 → ℂ) y - (P_dyS k (uS t₀) : R3 → ℂ) y = (P_dyS k d : R3 → ℂ) y := fun y => by
      have hlin : P_dyS k d = P_dyS k (uS t) - P_dyS k (uS t₀) := by
        refine SchwartzMap.ext fun z => ?_
        simp only [P_dyS, multOp_coe, SchwartzMap.sub_apply]
        have hfl : fourier (uS t - uS t₀) = fourier (uS t) - fourier (uS t₀) := map_sub _ _ _
        have hflx : ∀ ξ, fourier (d : R3 → ℂ) ξ = fourier (uS t : R3 → ℂ) ξ - fourier (uS t₀ : R3 → ℂ) ξ := fun ξ => by
          have := congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) ξ) hfl
          simpa [d, SchwartzMap.fourier_coe, SchwartzMap.sub_apply] using this
        rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
        simp only [Circle.smul_def, smul_eq_mul]
        have hint : ∀ h : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ z) : ℂ) *
            ((ψScaledS k : R3 → ℂ) ξ * fourier (h : R3 → ℂ) ξ)) volume := fun h => by
          have hfi : Integrable (fourier (h : R3 → ℂ)) volume := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).integrable
          have hcF : Continuous (fourier (h : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).continuous
          refine (hfi.norm.const_mul 2).mono' ?_ (ae_of_all _ fun ξ => ?_)
          · exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
              ((ψScaledS k).continuous.mul hcF)).aestronglyMeasurable
          · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, ψScaledS_apply, Complex.norm_real, Real.norm_eq_abs]
            have hle2 : |φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)| ≤ 2 := by
              rw [abs_le]; constructor <;> linarith [φBump_nonneg (((2 : ℝ) ^ k)⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ k)⁻¹ • ξ),
                φBump_nonneg (((2 : ℝ) ^ (k - 1))⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)]
            exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
        rw [← integral_sub (hint (uS t)) (hint (uS t₀))]
        congr 1; ext ξ; rw [hflx ξ]; ring
      exact (congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) y) hlin).symm
    have htri : |(∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) -
        (∫ y : R3, ‖(P_dyS k (uS t₀) : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ)| ≤
        (∫ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
      have hof : ∀ g : SchwartzMap R3 ℂ, ENNReal.ofReal ((∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ)) =
          (∫⁻ y : R3, ‖(g : R3 → ℂ) y‖ₑ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := fun g => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow g (p := 8) (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun y => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      have hle_sub : ∀ g₁ g₂ g₃ : SchwartzMap R3 ℂ, (∀ y, ‖(g₁ : R3 → ℂ) y‖ ≤ ‖(g₂ : R3 → ℂ) y‖ + ‖(g₃ : R3 → ℂ) y‖) →
          (∫ y : R3, ‖(g₁ : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
          (∫ y : R3, ‖(g₂ : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) + (∫ y : R3, ‖(g₃ : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := fun g₁ g₂ g₃ hpt => by
        rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
          (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)),
          ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
            (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _), hof, hof, hof]
        have h1 : ∫⁻ y : R3, ‖(g₁ : R3 → ℂ) y‖ₑ ^ (8 : ℝ) ≤ ∫⁻ y : R3, (‖(g₂ : R3 → ℂ) y‖ₑ + ‖(g₃ : R3 → ℂ) y‖ₑ) ^ (8 : ℝ) :=
          lintegral_mono fun y => ENNReal.rpow_le_rpow (by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hpt y)) (by norm_num)
        exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans
          (ENNReal.lintegral_Lp_add_le g₂.continuous.enorm.aemeasurable g₃.continuous.enorm.aemeasurable (by norm_num))
      rw [abs_le]; constructor
      · linarith [hle_sub (P_dyS k (uS t₀)) (P_dyS k (uS t)) (P_dyS k d) fun y => by
          have := norm_sub_le ((P_dyS k (uS t) : R3 → ℂ) y) ((P_dyS k d : R3 → ℂ) y)
          have heq : (P_dyS k (uS t) : R3 → ℂ) y - (P_dyS k d : R3 → ℂ) y = (P_dyS k (uS t₀) : R3 → ℂ) y := by
            rw [← hdiff_eq y]; ring
          rwa [heq] at this]
      · linarith [hle_sub (P_dyS k (uS t)) (P_dyS k (uS t₀)) (P_dyS k d) fun y => by
          have := norm_add_le ((P_dyS k (uS t₀) : R3 → ℂ) y) ((P_dyS k d : R3 → ℂ) y)
          have heq : (P_dyS k (uS t₀) : R3 → ℂ) y + (P_dyS k d : R3 → ℂ) y = (P_dyS k (uS t) : R3 → ℂ) y := by
            rw [← hdiff_eq y]; ring
          rwa [heq] at this]
    have hb := bernstein_Pdy_Lq_from_Lp (p := 6) (q := 8) (r := 24 / 23) (by norm_num) (by norm_num) (by norm_num) k d
    have hPdy_L6 : (∫ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        (2 * C_Kφ) * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
      have hsub_eq : ∀ y : R3, (P_dyS k d : R3 → ℂ) y =
          (P_leS ((2 : ℝ) ^ k) (by positivity) d : R3 → ℂ) y - (P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) d : R3 → ℂ) y := fun y => by
        have h := P_leS_sub_eq_sum_P_dyS (m := k - 1) (n := k) (by omega) d y
        have hI : Finset.Ioc (k - 1) k = {k} := by ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hI, Finset.sum_singleton] at h; exact h.symm
      have hof6 : ∀ g : SchwartzMap R3 ℂ, ENNReal.ofReal ((∫ y : R3, ‖(g : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) =
          (∫⁻ y : R3, ‖(g : R3 → ℂ) y‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := fun g => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow g (p := 6) (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun y => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      have htri6 : (∫ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          (∫ y : R3, ‖(P_leS ((2 : ℝ) ^ k) (by positivity) d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) +
          (∫ y : R3, ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
        rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
          (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)),
          ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
            (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _), hof6, hof6, hof6]
        have h1 : ∫⁻ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ₑ ^ (6 : ℝ) ≤
            ∫⁻ y : R3, (‖(P_leS ((2 : ℝ) ^ k) (by positivity) d : R3 → ℂ) y‖ₑ +
              ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) d : R3 → ℂ) y‖ₑ) ^ (6 : ℝ) :=
          lintegral_mono fun y => ENNReal.rpow_le_rpow (by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), hsub_eq y]
            exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)) (by norm_num)
        exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans
          (ENNReal.lintegral_Lp_add_le (P_leS ((2 : ℝ) ^ k) (by positivity) d).continuous.enorm.aemeasurable
            (P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) d).continuous.enorm.aemeasurable (by norm_num))
      have htake : ∀ M : ℝ, (hM : 0 < M) →
          (∫ y : R3, ‖(P_leS M hM d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
            C_Kφ * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := fun M hM => by
        have h1 := bernstein_P_le_Lp (M := M) (p := 6) hM (by norm_num) d
        have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [Real.mul_rpow (by have := C_Kφ_nonneg; positivity) (integral_nonneg fun _ => by positivity),
          ← Real.rpow_mul C_Kφ_nonneg, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        exact hp
      have hb_a := htake ((2 : ℝ) ^ k) (by positivity)
      have hb_b := htake ((2 : ℝ) ^ (k - 1)) (by positivity)
      calc (∫ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
          ≤ (∫ y : R3, ‖(P_leS ((2 : ℝ) ^ k) (by positivity) d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) +
            (∫ y : R3, ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := htri6
        _ ≤ C_Kφ * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) +
            C_Kφ * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := add_le_add hb_a hb_b
        _ = (2 * C_Kφ) * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by ring
    have h6 := u_diff_L6_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      (huS_eq t ht) (huS_eq t₀ ht₀)
    have h6p : (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ (110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀) := by
      have h6eq : ∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ (6 : ℝ) = ∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6 := by congr 1; ext y; exact Real.rpow_ofNat _ 6
      rw [h6eq]
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg,
        show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    rw [show (3 : ℝ) / 6 - 3 / 8 = 1 / 8 by norm_num] at hb
    rw [Real.dist_eq]
    calc _ ≤ (∫ y : R3, ‖(P_dyS k d : R3 → ℂ) y‖ ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := htri
      _ ≤ C_Kfat (24 / 23) * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) * ((2 * C_Kφ) * ((110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀))) :=
          hb.trans (mul_le_mul_of_nonneg_left (hPdy_L6.trans (mul_le_mul_of_nonneg_left h6p (by have := C_Kφ_nonneg; positivity)))
            (mul_nonneg (C_Kfat_nonneg _) (by positivity)))
      _ = (C_Kfat (24 / 23) * ((2 : ℝ) ^ k) ^ (1 / 8 : ℝ) * (2 * C_Kφ) * (110592 : ℝ) ^ (1 / 6 : ℝ)) * dist (v t) (v t₀) := by ring
      _ ≤ C_k * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_k]; linarith) dist_nonneg
      _ < C_k * (ε / C_k) := mul_lt_mul_of_pos_left (hclose hdist) hCk
      _ = ε := by field_simp [hCk.ne']
  have hsq := h1.pow 2
  refine hsq.congr fun t _ => ?_
  dsimp only [Pi.pow_apply]
  have h8eq : ∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ (8 : ℝ) = ∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8 := by
    congr 1; ext y; exact Real.rpow_ofNat _ 8
  rw [h8eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

private lemma P_dyS_grad_L6_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ)) (k : ℤ) (j : Fin 3) :
    ContinuousOn (fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨v, hv⟩ := s.C0H1
  have hvc := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀))
  set C_k : ℝ := C_B26 * (2 : ℝ) ^ k + 1
  have hCk : 0 < C_k := by have := C_B26_nonneg; positivity
  obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_k) (div_pos hε hCk)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  rw [Real.dist_eq]
  have hL2 := grad_diff_L2_coord_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    (huS_eq t ht) (huS_eq t₀ ht₀) j
  have h1 := diff_grad_Pdy_L6_le k j (uS t) (uS t₀)
  have hL2_s : (∫ x : R3, ‖fderiv ℝ ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ dist (v t) (v t₀) := by
    have hp := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (dist (v t) (v t₀)) 2, ← Real.rpow_mul dist_nonneg,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  calc _ ≤ C_B26 * (2 : ℝ) ^ k * dist (v t) (v t₀) :=
        h1.trans (mul_le_mul_of_nonneg_left hL2_s (mul_nonneg C_B26_nonneg (by positivity)))
    _ ≤ C_k * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_k]; linarith) dist_nonneg
    _ < C_k * (ε / C_k) := mul_lt_mul_of_pos_left (hclose hdist) hCk
    _ = ε := by field_simp [hCk.ne']

private noncomputable def C_para : ℝ :=
  6 * 4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3

private lemma C_para_nonneg : 0 ≤ C_para := by
  unfold C_para
  have h1m : 0 < 1 - (2 : ℝ) ^ (-3 / 8 : ℝ) := by
    have hlt : (2 : ℝ) ^ (-3 / 8 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hK := C_Kfat_nonneg (24 / 13)
  have hKi := C_Kinv_nonneg
  positivity

private lemma P_dyS_sum_grad_L2_le (m M : ℤ) (hmM : m ≤ M) (f : SchwartzMap R3 ℂ) :
    ∑ k ∈ Finset.Icc m M, ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
      ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hrew : ∀ k : ℤ, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2 =
      ∫ ξ : R3, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) ^ 2 *
        ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2 := fun k => by
    have h1 : (fun x : R3 => ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) =
        fun x : R3 => ‖(schwartzPdc j (P_dyS k f) : R3 → ℂ) x‖ ^ 2 := by ext x; rw [schwartzPdc_apply]
    rw [h1, plancherel_L2 (schwartzPdc j (P_dyS k f))]
    congr 1; ext ξ
    rw [fourier_schwartzPdc, fourier_P_dyS, mul_left_comm, ← fourier_schwartzPdc,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hrew_f : ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 =
      ∫ ξ : R3, ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2 := by
    have h1 : (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) =
        fun x : R3 => ‖(schwartzPdc j f : R3 → ℂ) x‖ ^ 2 := by ext x; rw [schwartzPdc_apply]
    rw [h1, plancherel_L2 (schwartzPdc j f)]
  simp_rw [hrew]; rw [hrew_f]
  have hint_f : Integrable (fun ξ : R3 => ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2) volume := by
    simpa [Real.rpow_two, SchwartzMap.fourier_coe] using schwartz_integrable_norm_rpow (fourier (schwartzPdc j f)) (p := 2) (by norm_num)
  have hint_k : ∀ k : ℤ, Integrable (fun ξ : R3 => (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) ^ 2 *
      ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2) volume := fun k => by
    refine (hint_f.const_mul 4).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc1 : Continuous (fun ξ : R3 => φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) :=
        (contDiff_φBump_scaled _).continuous.sub (contDiff_φBump_scaled _).continuous
      have hcF : Continuous (fourier (schwartzPdc j f : R3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier (schwartzPdc j f)).continuous
      exact ((hc1.pow 2).mul (hcF.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hbd : |φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [φBump_nonneg (((2 : ℝ) ^ k)⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ k)⁻¹ • ξ),
          φBump_nonneg (((2 : ℝ) ^ (k - 1))⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)]
      have hsq : (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) ^ 2 ≤ 4 := by
        nlinarith [sq_abs (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)), abs_nonneg (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [← integral_finset_sum _ fun k _ => hint_k k]
  refine integral_mono (integrable_finset_sum _ fun k _ => hint_k k) hint_f fun ξ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  have hnonneg : ∀ k : ℤ, 0 ≤ φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) := fun k => by
    unfold φBump
    have hpow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ (k - 1))⁻¹ := inv_anti₀ (by positivity) hpow
    have hnorm : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ≤ ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg ξ)
    have hsq : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2 ≤ ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hmono := Real.smoothTransition.monotone (show (4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3 ≤ (4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3 by linarith)
    linarith
  have hle1 : ∀ k : ℤ, φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) ≤ 1 := fun k => by
    linarith [φBump_nonneg (((2 : ℝ) ^ (k - 1))⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ k)⁻¹ • ξ)]
  have hsq_le : ∑ k ∈ Finset.Icc m M, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) ^ 2 ≤
      ∑ k ∈ Finset.Icc m M, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) :=
    Finset.sum_le_sum fun k _ => by nlinarith [hnonneg k, hle1 k]
  have htele : ∑ k ∈ Finset.Icc m M, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) =
      φBump (((2 : ℝ) ^ M)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) := by
    have hN : ∀ d : ℕ, ∑ k ∈ Finset.Icc m (m + (d : ℤ)), (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) =
        φBump (((2 : ℝ) ^ (m + (d : ℤ)))⁻¹ • ξ) - φBump (((2 : ℝ) ^ (m - 1))⁻¹ • ξ) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        have hsplit : Finset.Icc m (m + ((d + 1 : ℕ) : ℤ)) = insert (m + ((d + 1 : ℕ) : ℤ)) (Finset.Icc m (m + (d : ℤ))) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        have heq : m + ((d + 1 : ℕ) : ℤ) - 1 = m + (d : ℤ) := by omega
        rw [heq]; ring
    have hd := hN (M - m).toNat
    have heq : m + ((M - m).toNat : ℤ) = M := by omega
    rwa [heq] at hd
  linarith [hsq_le, htele, φBump_nonneg (((2 : ℝ) ^ (m - 1))⁻¹ • ξ), φBump_le_one (((2 : ℝ) ^ M)⁻¹ • ξ)]

private lemma bernstein_Pdy_L2_from_grad (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ k)⁻¹ *
        (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hb := bernstein_Pdy_Lp_from_grad_Lp (p := 2) (by norm_num) k f
  have hcs : ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 3 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hsq : (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ≤
        3 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      set s0 := (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 0)‖ ^ 2) ^ (1 / 2 : ℝ)
      set s1 := (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 1)‖ ^ 2) ^ (1 / 2 : ℝ)
      set s2 := (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 2)‖ ^ 2) ^ (1 / 2 : ℝ)
      have h0 : s0 ^ 2 = ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 0)‖ ^ 2 := by
        dsimp only [s0]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
      have h1 : s1 ^ 2 = ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 1)‖ ^ 2 := by
        dsimp only [s1]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
      have h2 : s2 ^ 2 = ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 2)‖ ^ 2 := by
        dsimp only [s2]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]; norm_num
      rw [← h0, ← h1, ← h2]
      nlinarith [sq_nonneg (s0 - s1), sq_nonneg (s1 - s2), sq_nonneg (s2 - s0)]
    have hp := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _),
      ← Real.sqrt_eq_rpow] at hp
    exact hp
  have heq2 : ∀ g : R3 → ℂ, ∫ x : R3, ‖g x‖ ^ (2 : ℝ) = ∫ x : R3, ‖g x‖ ^ 2 := fun g => by
    congr 1; ext x; exact Real.rpow_two _
  simp_rw [heq2] at hb
  calc (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)
      ≤ C_Kinv * ((2 : ℝ) ^ k)⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := hb
    _ ≤ C_Kinv * ((2 : ℝ) ^ k)⁻¹ * (Real.sqrt 3 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg C_Kinv_nonneg (by positivity))
    _ = C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ k)⁻¹ * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by ring

private lemma bernstein_Pdy_L24_from_grad (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ 24) ^ (1 / 24 : ℝ) ≤
      C_Kfat (24 / 13) * C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ k) ^ (3 / 8 : ℝ) *
        (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hb1 := bernstein_Pdy_Lq_from_Lp (p := 2) (q := 24) (r := 24 / 13) (by norm_num) (by norm_num) (by norm_num) k f
  have h24 : ∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ (24 : ℝ) = ∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ 24 := by
    congr 1; ext x; exact Real.rpow_ofNat _ 24
  have h2 : ∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ (2 : ℝ) = ∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ 2 := by
    congr 1; ext x; exact Real.rpow_two _
  rw [h24, h2, show (3 : ℝ) / 2 - 3 / 24 = 11 / 8 by norm_num] at hb1
  have hb2 := bernstein_Pdy_L2_from_grad k f
  refine (hb1.trans (mul_le_mul_of_nonneg_left hb2 (mul_nonneg (C_Kfat_nonneg _) (by positivity)))).trans_eq ?_
  have hpow : ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ k) ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_neg_one ((2 : ℝ) ^ k), ← Real.rpow_add (by positivity)]; norm_num
  calc C_Kfat (24 / 13) * ((2 : ℝ) ^ k) ^ (11 / 8 : ℝ) *
        (C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ k)⁻¹ * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ))
      = C_Kfat (24 / 13) * C_Kinv * Real.sqrt 3 * (((2 : ℝ) ^ k) ^ (11 / 8 : ℝ) * ((2 : ℝ) ^ k)⁻¹) *
        (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [hpow]

private lemma triple_L32_holder (f g h : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, (‖(f : R3 → ℂ) x‖ₑ * ‖(g : R3 → ℂ) x‖ₑ * ‖(h : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 8) ^ (1 / 8 : ℝ) *
        (∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 24) ^ (1 / 24 : ℝ)) := by
  have h43 : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hH10 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43
    (f.continuous.enorm.aemeasurable.pow_const (3 / 2 : ℝ))
    ((g.continuous.enorm.aemeasurable.pow_const (3 / 2 : ℝ)).mul (h.continuous.enorm.aemeasurable.pow_const (3 / 2 : ℝ)))
  have hH1 : ∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * (‖(g : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ≤
      (∫⁻ x : R3, (‖(f : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
      (∫⁻ x : R3, (‖(g : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := hH10
  have hH20 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43
    (g.continuous.enorm.aemeasurable.pow_const (6 : ℝ))
    (h.continuous.enorm.aemeasurable.pow_const (6 : ℝ))
  have hH2 : ∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ (6 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (6 : ℝ) ≤
      (∫⁻ x : R3, (‖(g : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
      (∫⁻ x : R3, (‖(h : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := hH20
  have hlhs_eq : ∫⁻ x : R3, (‖(f : R3 → ℂ) x‖ₑ * ‖(g : R3 → ℂ) x‖ₑ * ‖(h : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ) =
      ∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * (‖(g : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) :=
    lintegral_congr fun x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
  have hf2 : ∫⁻ x : R3, (‖(f : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) := by
    have hi : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2) volume := by
      simpa [Real.rpow_two] using schwartz_integrable_norm_rpow f (p := 2) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => by
      rw [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (4 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hgh6 : ∫⁻ x : R3, (‖(g : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ) =
      ∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ (6 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (6 : ℝ) :=
    lintegral_congr fun x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
  have hg8 : ∫⁻ x : R3, (‖(g : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (4 / 3 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 8) := by
    have hi : Integrable (fun x : R3 => ‖(g : R3 → ℂ) x‖ ^ 8) volume := by
      simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow g (p := 8) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by
      rw [← ENNReal.rpow_mul, show (6 : ℝ) * (4 / 3 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hh24 : ∫⁻ x : R3, (‖(h : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (4 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 24) := by
    have hi : Integrable (fun x : R3 => ‖(h : R3 → ℂ) x‖ ^ 24) volume := by
      simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow h (p := 24) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by
      rw [← ENNReal.rpow_mul, show (6 : ℝ) * (4 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlhs_eq]
  have hcomb : ∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * (‖(g : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(h : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2) ^ (3 / 4 : ℝ) *
      (ENNReal.ofReal (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 8) ^ (3 / 16 : ℝ) *
       ENNReal.ofReal (∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 24) ^ (1 / 16 : ℝ)) := by
    rw [hf2, hgh6, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] at hH1
    rw [hg8, hh24, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] at hH2
    have hH2p := ENNReal.rpow_le_rpow hH2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (3 / 4 : ℝ) * (1 / 4 : ℝ) = 3 / 16 by norm_num,
      show (1 / 4 : ℝ) * (1 / 4 : ℝ) = 1 / 16 by norm_num] at hH2p
    exact hH1.trans (mul_le_mul' le_rfl hH2p)
  have hp := ENNReal.rpow_le_rpow hcomb (by norm_num : (0 : ℝ) ≤ 2 / 3)
  refine hp.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 by norm_num,
    show (3 / 16 : ℝ) * (2 / 3 : ℝ) = 1 / 8 by norm_num,
    show (1 / 16 : ℝ) * (2 / 3 : ℝ) = 1 / 24 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
    ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))]

private lemma geom_sum_58_le (m₁ m₃ : ℤ) (S_H : Finset ℤ) :
    ∑ m₂ ∈ S_H.filter (fun k => m₃ ≤ k ∧ k ≤ m₁), (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) ≤ 4 := by
  set T := S_H.filter (fun k => m₃ ≤ k ∧ k ≤ m₁)
  let f : ℤ → ℕ := fun k => (m₁ - k).toNat
  have hinj : Set.InjOn f (T : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_filter] at hk₁ hk₂
    dsimp only [f] at heq
    omega
  set r : ℝ := (2 : ℝ) ^ (-5 / 8 : ℝ)
  have hr_le : r ≤ 3 / 4 := by
    have hpow : (2 : ℝ) ^ (-5 : ℝ) ≤ (3 / 4 : ℝ) ^ (8 : ℝ) := by norm_num
    have hp := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      show (-5 : ℝ) * (1 / 8 : ℝ) = -5 / 8 by norm_num, show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    exact hp
  have hsum_eq : ∑ m₂ ∈ T, (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) = ∑ d ∈ T.image f, r ^ d := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
    simp only [T, Finset.mem_filter] at hm₂
    have hnat : ((f m₂ : ℕ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by
      dsimp only [f]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m₁ - m₂)
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hnat]
    congr 1; ring
  rw [hsum_eq]
  have hle_34 : ∑ d ∈ T.image f, r ^ d ≤ ∑ d ∈ T.image f, (3 / 4 : ℝ) ^ d :=
    Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) hr_le d
  let K : ℕ := (T.image f).sup id + 1
  have hsub : T.image f ⊆ Finset.range K := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))
  have hle_range : ∑ d ∈ T.image f, (3 / 4 : ℝ) ^ d ≤ ∑ d ∈ Finset.range K, (3 / 4 : ℝ) ^ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hgeom : ∑ d ∈ Finset.range K, (3 / 4 : ℝ) ^ d = (1 - (3 / 4 : ℝ) ^ K) / (1 - 3 / 4) := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have h1 : ((3 / 4 : ℝ) ^ K - 1) / (3 / 4 - 1) = (1 - (3 / 4 : ℝ) ^ K) / (1 - 3 / 4) := by ring
    exact h1
  have hbd : (1 - (3 / 4 : ℝ) ^ K) / (1 - 3 / 4) ≤ 4 := by
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ K := by positivity
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 3 / 4)]
    linarith
  calc ∑ d ∈ T.image f, r ^ d ≤ ∑ d ∈ T.image f, (3 / 4 : ℝ) ^ d := hle_34
    _ ≤ ∑ d ∈ Finset.range K, (3 / 4 : ℝ) ^ d := hle_range
    _ = (1 - (3 / 4 : ℝ) ^ K) / (1 - 3 / 4) := hgeom
    _ ≤ 4 := hbd

private lemma lintegral_Lp_finset_sum_le {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (f : ι → R3 → ℝ≥0∞) (hf : ∀ i ∈ T, AEMeasurable (f i) volume) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x : R3, (∑ i ∈ T, f i x) ^ p) ^ (1 / p) ≤ ∑ i ∈ T, (∫⁻ x : R3, (f i x) ^ p) ^ (1 / p) := by
  induction T using Finset.induction_on with
  | empty =>
    have hp0 : 0 < p := by linarith
    have h1p : 0 < 1 / p := one_div_pos.mpr hp0
    simp [hp0, h1p]
  | insert a s ha ih =>
    have hfa : AEMeasurable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : AEMeasurable (fun x : R3 => ∑ i ∈ s, f i x) volume := by
      have heq : (fun x : R3 => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp only [Finset.sum_apply]
      rw [heq]; exact Finset.aemeasurable_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := ENNReal.lintegral_Lp_add_le hfa hfs hp
    have heq_ins : (fun x : R3 => (∑ i ∈ insert a s, f i x) ^ p) =
        fun x : R3 => (f a x + ∑ i ∈ s, f i x) ^ p := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq_ins, Finset.sum_insert ha]
    exact hadd.trans (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma paratripleprod_L32 {E : ℝ} (hE : 0 < E) (n : ℤ) (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E) :
    (∫⁻ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal (C_para * (3 * E)) *
        (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
          ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) := by
  set S_sup : ℝ≥0∞ := ⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
    ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))
  let S_H : ℕ → Finset ℤ := fun N => Finset.Icc (n + 1) (n + 1 + (N : ℤ))
  let S_all : ℕ → Finset ℤ := fun N => Finset.Icc (n - (N : ℤ)) (n + 1 + (N : ℤ))
  let gN : ℕ → R3 → ℝ≥0∞ := fun N x =>
    ((∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) * (∑ k ∈ S_all N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ)) ^ (3 / 2 : ℝ)
  have hliminf : ∀ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ) ≤
      liminf (fun N : ℕ => gN N x) atTop := fun x => by
    have hhi : Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x)
        atTop (nhds ((u : R3 → ℂ) x)) := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ ((Int.toNat (n + 1 + (N : ℤ)) : ℕ) : ℤ)) (by positivity) u : R3 → ℂ) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-n)
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have heq : ((Int.toNat (n + 1 + (N : ℤ)) : ℕ) : ℤ) = n + 1 + (N : ℤ) := Int.toNat_of_nonneg (by omega)
        simp_rw [heq]
      refine ((tendsto_P_leS_pos_infty u x).comp ?_).congr' (hev.mono fun _ h => h.symm)
      rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + Int.toNat (-n), fun N hN => by omega⟩
    have hlo : Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x)
        atTop (nhds (0 : ℂ)) := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (-((Int.toNat (-(n - (N : ℤ) - 1)) : ℕ) : ℤ))) (by positivity) u : R3 → ℂ) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge n
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have heq : -((Int.toNat (-(n - (N : ℤ) - 1)) : ℕ) : ℤ) = n - (N : ℤ) - 1 := by omega
        simp_rw [heq]
      refine ((tendsto_P_leS_neg_infty u x).comp ?_).congr' (hev.mono fun _ h => h.symm)
      rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + Int.toNat n, fun N hN => by omega⟩
    have ht_H : Tendsto (fun N : ℕ => ∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x)
        atTop (nhds ((P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x)) := by
      have heq : ∀ N : ℕ, ∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x := fun N => by
        have hI : S_H N = Finset.Ioc n (n + 1 + (N : ℤ)) := by ext k; simp only [S_H, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hI, ← P_leS_sub_eq_sum_P_dyS (by omega) u x]
      simp_rw [heq]
      exact hhi.sub tendsto_const_nhds
    have ht_all : Tendsto (fun N : ℕ => ∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x)
        atTop (nhds ((u : R3 → ℂ) x)) := by
      have heq : ∀ N : ℕ, ∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x := fun N => by
        have hI : S_all N = Finset.Ioc (n - (N : ℤ) - 1) (n + 1 + (N : ℤ)) := by ext k; simp only [S_all, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hI, ← P_leS_sub_eq_sum_P_dyS (by omega) u x]
      simp_rw [heq]
      simpa only [sub_zero] using hhi.sub hlo
    have ht_prod : Tendsto (fun N : ℕ => (‖∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) *
        ‖∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ))
        atTop (nhds ((‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ))) := by
      have h1 : Tendsto (fun N : ℕ => ‖∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) atTop
          (nhds (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ))) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp (continuous_enorm.continuousAt.tendsto.comp ht_H)
      have h2 : Tendsto (fun N : ℕ => ‖∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x‖ₑ) atTop (nhds (‖(u : R3 → ℂ) x‖ₑ)) :=
        continuous_enorm.continuousAt.tendsto.comp ht_all
      have h3 : Tendsto (fun N : ℕ => ‖∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x‖ₑ)
          atTop (nhds (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)) :=
        ENNReal.Tendsto.mul h1 (Or.inr ENNReal.coe_ne_top) h2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
      exact (ENNReal.continuous_rpow_const (y := (3 / 2 : ℝ))).continuousAt.tendsto.comp h3
    rw [← ht_prod.liminf_eq]
    refine liminf_le_liminf (Filter.Eventually.of_forall fun N => ?_)
    refine ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.rpow_le_rpow (enorm_sum_le _ _) (by norm_num)) (enorm_sum_le _ _)) (by norm_num)
  have hmeas_gN : ∀ N : ℕ, Measurable (gN N) := fun N => by
    have h1 : Measurable (fun x : R3 => ∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) :=
      Finset.measurable_sum _ fun k _ => (P_dyS k u).continuous.enorm.measurable
    have h2 : Measurable (fun x : R3 => ∑ k ∈ S_all N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) :=
      Finset.measurable_sum _ fun k _ => (P_dyS k u).continuous.enorm.measurable
    exact ((h1.pow_const (2 : ℝ)).mul h2).pow_const (3 / 2 : ℝ)
  have hN_bound : ∀ N : ℕ, (∫⁻ x : R3, gN N x) ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal (C_para * (3 * E)) * S_sup := fun N => by
    set M_N : ℝ := (S_H N).sup' ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
    have hMN_nn : 0 ≤ M_N := le_trans
      (mul_nonneg (by positivity) (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
      (Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : n + 1 ∈ S_H N))
    have hMN_le : ENNReal.ofReal M_N ≤ S_sup := le_iSup (fun K : ℕ => ENNReal.ofReal _) N
    -- Expand gN N x into a Finset sum over S_H N ×ˢ S_H N ×ˢ S_all N
    set T := (S_H N) ×ˢ ((S_H N) ×ˢ (S_all N))
    have hgN_eq : ∀ x : R3, gN N x =
        (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ) := fun x => by
      dsimp only [gN, T]; congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq, Finset.sum_product]
      simp_rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
    simp_rw [hgN_eq]
    have hmink : (∫⁻ x : R3, (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ∑ t ∈ T, (∫⁻ x : R3, (‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      have h := lintegral_Lp_finset_sum_le T
        (fun t x => ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ)
        (fun t _ => ((P_dyS t.1 u).continuous.enorm.aemeasurable.mul (P_dyS t.2.1 u).continuous.enorm.aemeasurable).mul
          (P_dyS t.2.2 u).continuous.enorm.aemeasurable)
        (p := 3 / 2) (by norm_num)
      rwa [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h
    let Fval : ℤ → ℤ → ℤ → ℝ≥0∞ := fun k₁ k₂ k₃ =>
      (∫⁻ x : R3, (‖(P_dyS k₁ u : R3 → ℂ) x‖ₑ * ‖(P_dyS k₂ u : R3 → ℂ) x‖ₑ * ‖(P_dyS k₃ u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
    have hF_sym12 : ∀ a b c, Fval a b c = Fval b a c := fun a b c => by
      dsimp only [Fval]; congr 2; ext x; ring_nf
    have hF_sym23 : ∀ a b c, Fval a b c = Fval a c b := fun a b c => by
      dsimp only [Fval]; congr 2; ext x; ring_nf
    -- Bound triple sum over T by 6 * sorted sum over m₁ ∈ S_all N, m₃ ∈ S_all N, m₂ ∈ S_H N with m₃ ≤ m₂ ≤ m₁
    set SortedSum : ℝ≥0∞ :=
      ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁), Fval m₁ m₂ m₃
    have h6perm : ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 ≤ 6 * SortedSum := by
      have hSH_sub : S_H N ⊆ S_all N := fun k hk => by
        simp only [S_H, S_all, Finset.mem_Icc] at hk ⊢; omega
      have hsum_T : ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 =
          ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, Fval k₁ k₂ k₃ := by
        dsimp only [T]; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_product _ _ _
      rw [hsum_T]
      have hpt6 : ∀ k₁ k₂ k₃ : ℤ, Fval k₁ k₂ k₃ ≤
          (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) +
          (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) +
          (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) +
          (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) +
          (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) +
          (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) := fun k₁ k₂ k₃ => by
        rcases le_total k₁ k₂ with h12 | h21
        · rcases le_total k₂ k₃ with h23 | h32
          · have : (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) = Fval k₁ k₂ k₃ := by
              rw [if_pos ⟨h12, h23⟩, hF_sym12 k₃ k₂ k₁, hF_sym23 k₂ k₃ k₁, hF_sym12 k₂ k₁ k₃]
            rw [this]; exact le_add_left le_rfl
          · rcases le_total k₁ k₃ with h13 | h31
            · have : (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h13, h32⟩, hF_sym23 k₂ k₃ k₁, hF_sym12 k₂ k₁ k₃]
              calc Fval k₁ k₂ k₃ = (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_left le_rfl))
            · have : (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h31, h12⟩, hF_sym12 k₂ k₁ k₃]
              calc Fval k₁ k₂ k₃ = (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))
        · rcases le_total k₁ k₃ with h13 | h31
          · have : (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) = Fval k₁ k₂ k₃ := by
              rw [if_pos ⟨h21, h13⟩, hF_sym12 k₃ k₁ k₂, hF_sym23 k₁ k₃ k₂]
            calc Fval k₁ k₂ k₃ = (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) := this.symm
              _ ≤ _ := le_add_right (le_add_left le_rfl)
          · rcases le_total k₂ k₃ with h23 | h32
            · have : (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h23, h31⟩, hF_sym23 k₁ k₃ k₂]
              calc Fval k₁ k₂ k₃ = (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
            · have : (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) = Fval k₁ k₂ k₃ := if_pos ⟨h32, h21⟩
              calc Fval k₁ k₂ k₃ = (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
      -- Bound each of the 6 sums by SortedSum
      have hS_eq : SortedSum = ∑ m₁ ∈ S_all N, ∑ m₂ ∈ S_H N, ∑ m₃ ∈ S_all N, if m₃ ≤ m₂ ∧ m₂ ≤ m₁ then Fval m₁ m₂ m₃ else 0 := by
        dsimp only [SortedSum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₃ _ => ?_
        rw [Finset.sum_filter]
      have hsub_le : ∀ {A B C : Finset ℤ}, A ⊆ S_all N → B ⊆ S_H N → C ⊆ S_all N →
          (∑ m₁ ∈ A, ∑ m₂ ∈ B, ∑ m₃ ∈ C, if m₃ ≤ m₂ ∧ m₂ ≤ m₁ then Fval m₁ m₂ m₃ else 0) ≤ SortedSum := fun hA hB hC => by
        rw [hS_eq]
        exact Finset.sum_le_sum_of_subset hA |>.trans (Finset.sum_le_sum fun m₁ _ =>
          (Finset.sum_le_sum_of_subset hB).trans (Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum_of_subset hC))
      have hb1 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) ≤ SortedSum :=
        hsub_le hSH_sub Subset.rfl Subset.rfl
      have hb2 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) ≤ SortedSum := by
        calc _ = ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_all N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ ≤ ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_H N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0 := by
              refine Finset.sum_le_sum fun k₁ hk₁ => ?_
              rw [← Finset.sum_subset hSH_sub]
              intro k₃ hk₃ hk₃_not
              refine Finset.sum_eq_zero fun k₂ hk₂ => if_neg fun h => hk₃_not ?_
              simp only [S_H, S_all, Finset.mem_Icc] at hk₁ hk₂ hk₃ ⊢; omega
          _ ≤ SortedSum := hsub_le hSH_sub Subset.rfl hSH_sub
      have hb3 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hsub_le hSH_sub Subset.rfl Subset.rfl
      have hb4 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hb2
      have hb5 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) ≤ SortedSum := by
        calc _ = ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_all N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k₃ ∈ S_all N, ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0 := Finset.sum_comm
          _ ≤ SortedSum := hsub_le Subset.rfl Subset.rfl hSH_sub
      have hb6 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hb5
      calc ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, Fval k₁ k₂ k₃
          ≤ ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N,
              ((if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) +
               (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) +
               (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) +
               (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) +
               (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) +
               (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0)) :=
            Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => Finset.sum_le_sum fun k₃ _ => hpt6 k₁ k₂ k₃
        _ ≤ SortedSum + SortedSum + SortedSum + SortedSum + SortedSum + SortedSum := by
            simp only [Finset.sum_add_distrib]
            exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5) hb6
        _ = 6 * SortedSum := by ring
    -- Bound SortedSum using triple_L32_holder + Bernstein + geom_sum_58_le + schur_test_finset!
    let ak : ℤ → ℝ := fun k => (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k u : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ)
    have hak_nn : ∀ k : ℤ, 0 ≤ ak k := fun k => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) _
    have hSorted_bd : SortedSum ≤ ENNReal.ofReal (4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N) := by
      have hterm : ∀ m₁ ∈ S_all N, ∀ m₃ ∈ S_all N, ∀ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
          Fval m₁ m₂ m₃ ≤ ENNReal.ofReal (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
            (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
            (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := fun m₁ _ m₃ _ m₂ hm₂ => by
        have hm₂_mem : m₂ ∈ S_H N := (Finset.mem_filter.mp hm₂).1
        have hm321 : m₃ ≤ m₂ ∧ m₂ ≤ m₁ := (Finset.mem_filter.mp hm₂).2
        have h1 := triple_L32_holder (P_dyS m₁ u) (P_dyS m₂ u) (P_dyS m₃ u)
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hb1 := bernstein_Pdy_L2_from_grad m₁ u
        have hb2 : (∫ y : R3, ‖(P_dyS m₂ u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ) ≤ ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * M_N := by
          have hsup := Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) hm₂_mem
          have hmul := mul_le_mul_of_nonneg_left hsup (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ))
          rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₂),
            show (5 / 8 : ℝ) + (-5 / 8 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul] at hmul
          exact hmul
        have hb3 := bernstein_Pdy_L24_from_grad m₃ u
        have hprod := mul_le_mul
          (mul_le_mul hb1 hb2 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by have := C_Kinv_nonneg; positivity))
          hb3 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by have := C_Kinv_nonneg; positivity)
        refine hprod.trans_eq ?_
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hpow_eq : ((2 : ℝ) ^ m₁)⁻¹ * ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ) =
            (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) * (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) := by
          have hm13 : (m₃ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (hm321.1.trans hm321.2)
          rw [abs_of_nonneg (sub_nonneg.mpr hm13), ← Real.rpow_intCast (2 : ℝ) m₁, ← Real.rpow_intCast (2 : ℝ) m₂,
            ← Real.rpow_intCast (2 : ℝ) m₃, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hre : C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ m₁)⁻¹ * ak m₁ * (((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * M_N) *
            (C_Kfat (24 / 13) * C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ) * ak m₃) =
            C_Kfat (24 / 13) * C_Kinv ^ 2 * (Real.sqrt 3 * Real.sqrt 3) * M_N *
              (((2 : ℝ) ^ m₁)⁻¹ * ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ)) * ak m₁ * ak m₃ := by ring
        rw [hre, hsq3, hpow_eq]; ring
      have hle1 : SortedSum ≤ ENNReal.ofReal (∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N,
          ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
            C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m₁ _ => Finset.sum_nonneg fun m₃ _ => Finset.sum_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        refine Finset.sum_le_sum fun m₁ hm₁ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun m₃ _ => Finset.sum_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        refine Finset.sum_le_sum fun m₃ hm₃ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        exact Finset.sum_le_sum fun m₂ hm₂ => hterm m₁ hm₁ m₃ hm₃ m₂ hm₂
      refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_m2 : ∀ m₁ ∈ S_all N, ∀ m₃ ∈ S_all N,
          ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
            C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ ≤
          4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
            ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := fun m₁ _ m₃ _ => by
        have hfac : ∀ m₂ : ℤ, C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ =
            (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N * ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃)) *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) := fun m₂ => by ring
        simp_rw [hfac, ← Finset.mul_sum]
        have h4 := geom_sum_58_le m₁ m₃ (S_H N)
        have hnn : 0 ≤ C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N * ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity
        have := mul_le_mul_of_nonneg_left h4 hnn
        linarith
      have hschur := schur_test_finset (S_all N) (α := 3 / 8) (by norm_num) ak ak (fun k _ => hak_nn k) (fun k _ => hak_nn k)
      have hak_sq : ∑ k ∈ S_all N, (ak k) ^ 2 ≤ 3 * E := by
        have heq_sq : ∀ k : ℤ, (ak k) ^ 2 = ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k u : R3 → ℂ) x (e3 j)‖ ^ 2 := fun k => by
          dsimp only [ak]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
          norm_num
        simp_rw [heq_sq]
        exact (P_dyS_sum_grad_L2_le (n - (N : ℤ)) (n + 1 + (N : ℤ)) (by omega) u).trans hgrad_u
      have hschur2 : ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ ≤
          (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * (3 * E) := by
        have h1m : 0 < 1 - (2 : ℝ) ^ (-3 / 8 : ℝ) := by
          have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num : (-3 / 8 : ℝ) < 0); linarith
        have hsq : (∑ k ∈ S_all N, (ak k) ^ 2) ^ (1 / 2 : ℝ) * (∑ m ∈ S_all N, (ak m) ^ 2) ^ (1 / 2 : ℝ) = ∑ k ∈ S_all N, (ak k) ^ 2 := by
          rw [← Real.rpow_add' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        rw [mul_assoc, hsq, show -(3 / 8 : ℝ) = -3 / 8 by norm_num] at hschur
        exact hschur.trans (mul_le_mul_of_nonneg_left hak_sq (by positivity : (0 : ℝ) ≤ 2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))))
      calc ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
              C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
                (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
                (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃
          ≤ ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N,
              4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
                ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) :=
            Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₃ hm₃ => hsum_m2 m₁ hm₁ m₃ hm₃
        _ = 4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
              ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) * ((2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * (3 * E)) :=
            mul_le_mul_of_nonneg_left hschur2 (by have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; positivity)
        _ = 4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N := by ring
    calc (∫⁻ x : R3, (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
        ≤ ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 := hmink
      _ ≤ 6 * SortedSum := h6perm
      _ ≤ 6 * ENNReal.ofReal (4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N) :=
          mul_le_mul' le_rfl hSorted_bd
      _ = ENNReal.ofReal (C_para * (3 * E)) * ENNReal.ofReal M_N := by
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (mul_nonneg C_para_nonneg (by positivity))]
          congr 1; unfold C_para; ring
      _ ≤ ENNReal.ofReal (C_para * (3 * E)) * S_sup := mul_le_mul' le_rfl hMN_le
  -- Conclude via Fatou's lemma
  have hfatou : ∫⁻ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ) ≤
      liminf (fun N : ℕ => ∫⁻ x : R3, gN N x) atTop :=
    (lintegral_mono hliminf).trans (lintegral_liminf_le hmeas_gN)
  have hlim_le : liminf (fun N : ℕ => ∫⁻ x : R3, gN N x) atTop ≤ (ENNReal.ofReal (C_para * (3 * E)) * S_sup) ^ (3 / 2 : ℝ) := by
    refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun N => ?_)
    have hp := ENNReal.rpow_le_rpow (hN_bound N) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hp
  have hp23 := ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rwa [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hp23


private lemma stronglyMeasurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {S : Set α} (hS : MeasurableSet S) {g : α → ℝ} (hg : ContinuousOn g S) :
    StronglyMeasurable (S.indicator g) := by
  classical
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU => ?_)
  obtain ⟨V, hV, hSV⟩ := continuousOn_iff'.mp hg U hU
  have heq : (S.indicator g) ⁻¹' U = (S ∩ V) ∪ (Sᶜ ∩ if (0 : ℝ) ∈ U then univ else ∅) := by
    ext x; by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, hx, not_true_eq_false, false_and, or_false, true_and]
      have h1 : x ∈ g ⁻¹' U ∩ S ↔ x ∈ V ∩ S := by rw [hSV]
      simpa only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] using h1
    · simp only [Set.mem_preimage, Set.indicator_of_notMem hx, Set.mem_union, Set.mem_inter_iff,
        hx, false_and, false_or, Set.mem_compl_iff, not_false_eq_true, true_and]
      split_ifs with h0 <;> simp [h0]
  rw [heq]
  refine (hS.inter hV.measurableSet).union (hS.compl.inter ?_)
  split_ifs <;> simp

private lemma integrableOn_and_le_of_joint_cont {a b p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (f : ℝ → R3 → ℂ) (hf_cont : ContinuousOn (fun z : ℝ × R3 => f z.1 z.2) (Icc a b ×ˢ univ))
    (hle : ∫⁻ t in Icc a b, ENNReal.ofReal ((∫ x : R3, ‖f t x‖ ^ p) ^ q) ≤ ENNReal.ofReal C) :
    IntegrableOn (fun t : ℝ => (∫ x : R3, ‖f t x‖ ^ p) ^ q) (Icc a b) ∧
      ∫ t in Icc a b, (∫ x : R3, ‖f t x‖ ^ p) ^ q ≤ C := by
  have hsm : StronglyMeasurable (fun z : ℝ × R3 =>
      (Icc a b ×ˢ (univ : Set R3)).indicator (fun w : ℝ × R3 => ‖f w.1 w.2‖ ^ p) z) :=
    stronglyMeasurable_indicator_of_continuousOn (measurableSet_Icc.prod MeasurableSet.univ)
      (hf_cont.norm.rpow_const fun _ _ => Or.inr hp.le)
  have hmeas1 : StronglyMeasurable (fun t : ℝ => ∫ x : R3,
      (Icc a b ×ˢ (univ : Set R3)).indicator (fun w : ℝ × R3 => ‖f w.1 w.2‖ ^ p) (t, x)) :=
    hsm.integral_prod_right'
  have haesm : AEStronglyMeasurable (fun t : ℝ => (∫ x : R3, ‖f t x‖ ^ p) ^ q) (volume.restrict (Icc a b)) := by
    refine (hmeas1.measurable.pow_const q).stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine congrArg (fun r : ℝ => r ^ q) (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨ht, Set.mem_univ x⟩) _
  have hfin : HasFiniteIntegral (fun t : ℝ => (∫ x : R3, ‖f t x‖ ^ p) ^ q) (volume.restrict (Icc a b)) := by
    unfold HasFiniteIntegral
    have heq : ∫⁻ t in Icc a b, ‖(∫ x : R3, ‖f t x‖ ^ p) ^ q‖ₑ =
        ∫⁻ t in Icc a b, ENNReal.ofReal ((∫ x : R3, ‖f t x‖ ^ p) ^ q) :=
      lintegral_congr fun t => by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    rw [heq]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun t : ℝ => (∫ x : R3, ‖f t x‖ ^ p) ^ q) (Icc a b) := ⟨haesm, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  exact hle



/-- `G_0(uL, uH) = |uL|^4 uL + 3 |uL|^4 uH + 2 |uL|^2 uL^2 conj(uH)` as a `SchwartzMap`. -/
private noncomputable def G0_schwartz (uL uH : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  quinticS uL +
  (3 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : R3 => ((‖(uL : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ)) uH +
  (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
    (fun x : R3 => ((‖(uL : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) * (uL : R3 → ℂ) x * starRingEnd ℂ ((uH : R3 → ℂ) x)) uL

private lemma G0_schwartz_apply (uL uH : SchwartzMap R3 ℂ) (x : R3) :
    (G0_schwartz uL uH : R3 → ℂ) x =
      ((‖(uL : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (uL : R3 → ℂ) x +
      3 * ((‖(uL : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (uH : R3 → ℂ) x +
      2 * ((‖(uL : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) * ((uL : R3 → ℂ) x) ^ 2 * starRingEnd ℂ ((uH : R3 → ℂ) x) := by
  have hg2 : Function.HasTemperateGrowth (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_norm_sq_schwartz uL)
  have hg4 : Function.HasTemperateGrowth (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) := by
    have heq : (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) =
        (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
      ext y; simp only [Pi.pow_apply]; push_cast; ring
    rw [heq]; exact hg2.pow 2
  have hconj : Function.HasTemperateGrowth (fun y : R3 => starRingEnd ℂ ((uH : R3 → ℂ) y)) :=
    Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp uH.hasTemperateGrowth
  have hprod : Function.HasTemperateGrowth
      (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ) * (uL : R3 → ℂ) y * starRingEnd ℂ ((uH : R3 → ℂ) y)) :=
    (hg2.mul uL.hasTemperateGrowth).mul hconj
  unfold G0_schwartz
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, quinticS_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hg4 uH x, SchwartzMap.smulLeftCLM_apply_apply hprod uL x]
  simp only [smul_eq_mul]; ring

/-- Algebraic bound on `F_0 = |u|^4 u - G_0(uL, uH)` when `u = uL + uH`:
every term has at least two factors of `uH`. -/
private lemma norm_F0_alg_le (u uL uH : ℂ) (hsum : u = uL + uH) :
    ‖((‖u‖ ^ 4 : ℝ) : ℂ) * u -
      (((‖uL‖ ^ 4 : ℝ) : ℂ) * uL + 3 * ((‖uL‖ ^ 4 : ℝ) : ℂ) * uH +
        2 * ((‖uL‖ ^ 2 : ℝ) : ℂ) * uL ^ 2 * starRingEnd ℂ uH)‖ ≤
    40 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by
  have hrew : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) * z = z ^ 3 * (starRingEnd ℂ z) ^ 2 := fun z => by
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have h2 : ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    rw [h2, h1]; ring
  have hrew2 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  set cL := starRingEnd ℂ uL
  set cH := starRingEnd ℂ uH
  have hcsum : starRingEnd ℂ u = cL + cH := by rw [hsum, map_add]
  have hrew4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 2 * (starRingEnd ℂ z) ^ 2 := fun z => by
    have h2 : ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
    rw [h2, hrew2 z]; ring
  have hid : ((‖u‖ ^ 4 : ℝ) : ℂ) * u -
      (((‖uL‖ ^ 4 : ℝ) : ℂ) * uL + 3 * ((‖uL‖ ^ 4 : ℝ) : ℂ) * uH +
        2 * ((‖uL‖ ^ 2 : ℝ) : ℂ) * uL ^ 2 * cH) =
      uH ^ 2 * (3 * uL * cL ^ 2 + uH * cL ^ 2) +
      cH ^ 2 * (uL + uH) ^ 3 +
      2 * uH * cH * (3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL) := by
    rw [hrew u, hrew uL, hrew4 uL, hrew2 uL, hsum, map_add]
    simp only [cL, cH]
    ring
  rw [hid]
  have hncL : ‖cL‖ = ‖uL‖ := RCLike.norm_conj uL
  have hncH : ‖cH‖ = ‖uH‖ := RCLike.norm_conj uH
  have h1 : ‖uH ^ 2 * (3 * uL * cL ^ 2 + uH * cL ^ 2)‖ ≤ 3 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by
    rw [norm_mul, norm_pow]
    have hsub : ‖3 * uL * cL ^ 2 + uH * cL ^ 2‖ ≤ 3 * (‖uL‖ + ‖uH‖) ^ 3 := by
      calc ‖3 * uL * cL ^ 2 + uH * cL ^ 2‖
          ≤ ‖3 * uL * cL ^ 2‖ + ‖uH * cL ^ 2‖ := norm_add_le _ _
        _ = 3 * ‖uL‖ * ‖uL‖ ^ 2 + ‖uH‖ * ‖uL‖ ^ 2 := by
            simp only [norm_mul, norm_pow, hncL, Complex.norm_ofNat]
        _ ≤ 3 * (‖uL‖ + ‖uH‖) ^ 3 := by nlinarith [norm_nonneg uL, norm_nonneg uH, sq_nonneg ‖uL‖, sq_nonneg ‖uH‖]
    calc ‖uH‖ ^ 2 * ‖3 * uL * cL ^ 2 + uH * cL ^ 2‖
        ≤ ‖uH‖ ^ 2 * (3 * (‖uL‖ + ‖uH‖) ^ 3) := mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ = 3 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by ring
  have h2 : ‖cH ^ 2 * (uL + uH) ^ 3‖ ≤ ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by
    rw [norm_mul, norm_pow, norm_pow, hncH]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le uL uH) 3) (sq_nonneg _)
  have h3 : ‖2 * uH * cH * (3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL)‖ ≤
      14 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hncH]
    have hsub : ‖3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL‖ ≤ 7 * (‖uL‖ + ‖uH‖) ^ 3 := by
      calc ‖3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL‖
          ≤ ‖3 * uL ^ 2 * cL + 3 * uL * uH * cL‖ + ‖uH ^ 2 * cL‖ := norm_add_le _ _
        _ ≤ ‖3 * uL ^ 2 * cL‖ + ‖3 * uL * uH * cL‖ + ‖uH ^ 2 * cL‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = 3 * ‖uL‖ ^ 2 * ‖uL‖ + 3 * ‖uL‖ * ‖uH‖ * ‖uL‖ + ‖uH‖ ^ 2 * ‖uL‖ := by
            simp only [norm_mul, norm_pow, hncL, Complex.norm_ofNat]
        _ ≤ 7 * (‖uL‖ + ‖uH‖) ^ 3 := by nlinarith [norm_nonneg uL, norm_nonneg uH, sq_nonneg ‖uL‖, sq_nonneg ‖uH‖]
    calc 2 * ‖uH‖ * ‖uH‖ * ‖3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL‖
        ≤ 2 * ‖uH‖ * ‖uH‖ * (7 * (‖uL‖ + ‖uH‖) ^ 3) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 14 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by ring
  calc ‖uH ^ 2 * (3 * uL * cL ^ 2 + uH * cL ^ 2) + cH ^ 2 * (uL + uH) ^ 3 +
        2 * uH * cH * (3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL)‖
      ≤ ‖uH ^ 2 * (3 * uL * cL ^ 2 + uH * cL ^ 2) + cH ^ 2 * (uL + uH) ^ 3‖ +
        ‖2 * uH * cH * (3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL)‖ := norm_add_le _ _
    _ ≤ ‖uH ^ 2 * (3 * uL * cL ^ 2 + uH * cL ^ 2)‖ + ‖cH ^ 2 * (uL + uH) ^ 3‖ +
        ‖2 * uH * cH * (3 * uL ^ 2 * cL + 3 * uL * uH * cL + uH ^ 2 * cL)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 3 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 + ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 + 14 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 :=
        add_le_add (add_le_add h1 h2) h3
    _ ≤ 40 * ‖uH‖ ^ 2 * (‖uL‖ + ‖uH‖) ^ 3 := by nlinarith [sq_nonneg ‖uH‖, pow_nonneg (add_nonneg (norm_nonneg uL) (norm_nonneg uH)) 3]

set_option maxHeartbeats 600000 in
/-- Derivative bound on `G0_schwartz uL uH`. -/
private lemma norm_fderiv_G0_schwartz_le (uL uH : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    ‖fderiv ℝ (G0_schwartz uL uH : R3 → ℂ) x (e3 j)‖ ≤
      30 * ‖(uL : R3 → ℂ) x‖ ^ 2 * (‖(uL : R3 → ℂ) x‖ + ‖(uH : R3 → ℂ) x‖) ^ 2 *
        (‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖) := by
  have hdL : HasFDerivAt (uL : R3 → ℂ) (fderiv ℝ (uL : R3 → ℂ) x) x := (uL.smooth 2).differentiable (by norm_num) x |>.hasFDerivAt
  have hdH : HasFDerivAt (uH : R3 → ℂ) (fderiv ℝ (uH : R3 → ℂ) x) x := (uH.smooth 2).differentiable (by norm_num) x |>.hasFDerivAt
  have hd_nsqL := hasDerivAt_norm_sq_schwartz uL x
  have hd_nsqLc : HasFDerivAt (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 : ℝ) • (innerSL ℝ ((uL : R3 → ℂ) x)).comp (fderiv ℝ (uL : R3 → ℂ) x))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd_nsqL
  have hd_n4c : HasFDerivAt (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ))
      ((2 * ((‖(uL : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) •
        (Complex.ofRealCLM.comp ((2 : ℝ) • (innerSL ℝ ((uL : R3 → ℂ) x)).comp (fderiv ℝ (uL : R3 → ℂ) x)))) x := by
    have hpow := hd_nsqLc.pow 2
    have heq : (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 2 : ℝ) : ℂ) ^ 2) =
        (fun y : R3 => ((‖(uL : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) := by ext y; push_cast; ring
    rw [heq] at hpow
    refine hpow.congr_fderiv ?_
    ext v; simp [mul_comm, mul_assoc]
  have hd_cH : HasFDerivAt (fun y : R3 => starRingEnd ℂ ((uH : R3 → ℂ) y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (uH : R3 → ℂ) x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hdH
  have hd_uL2 : HasFDerivAt (fun y : R3 => ((uL : R3 → ℂ) y) ^ 2)
      ((2 * (uL : R3 → ℂ) x) • fderiv ℝ (uL : R3 → ℂ) x) x := by
    refine (hdL.pow 2).congr_fderiv ?_; ext v; simp [mul_comm, mul_assoc]
  have h1 := hd_n4c.mul hdL
  have h2 := (hd_n4c.const_mul (3 : ℂ)).mul hdH
  have h3 := (((hd_nsqLc.const_mul (2 : ℂ)).mul hd_uL2).mul hd_cH)
  have hall := (h1.add h2).add h3
  have hall' : HasFDerivAt (G0_schwartz uL uH : R3 → ℂ) _ x :=
    hall.congr_of_eventuallyEq (Eventually.of_forall fun y => G0_schwartz_apply uL uH y)
  rw [hall'.fderiv]
  set a := (uL : R3 → ℂ) x
  set b := (uH : R3 → ℂ) x
  set da := fderiv ℝ (uL : R3 → ℂ) x (e3 j)
  set db := fderiv ℝ (uH : R3 → ℂ) x (e3 j)
  have hre_bd : ‖((2 * ⟪a, da⟫_ℝ : ℝ) : ℂ)‖ ≤ 2 * ‖a‖ * ‖da‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪a, da⟫_ℝ| ≤ 2 * (‖a‖ * ‖da‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a da) (by norm_num)
      _ = 2 * ‖a‖ * ‖da‖ := by ring
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Pi.mul_apply, ContinuousLinearEquiv.coe_coe, Complex.ofRealCLM_apply, innerSL_apply_apply,
    Complex.conjCLE_apply, smul_eq_mul, mul_assoc]
  have hnorm_sum : ‖((‖a‖ ^ 4 : ℝ) : ℂ) * da + 2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (⟪a, da⟫_ℝ : ℂ) * a)) +
      (3 * (((‖a‖ ^ 4 : ℝ) : ℂ) * db) + 3 * (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (⟪a, da⟫_ℝ : ℂ) * b)))) +
      (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (a ^ 2 * (starRingEnd ℂ) db)) +
        (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (a * (da * (starRingEnd ℂ) b)))) +
          2 * (2 * ((⟪a, da⟫_ℝ : ℂ) * (a ^ 2 * (starRingEnd ℂ) b)))))‖ ≤
      30 * ‖a‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 * (‖da‖ + ‖db‖) := by
    have hna : 0 ≤ ‖a‖ := norm_nonneg a
    have hnb : 0 ≤ ‖b‖ := norm_nonneg b
    have hnda : 0 ≤ ‖da‖ := norm_nonneg da
    have hndb : 0 ≤ ‖db‖ := norm_nonneg db
    have hin : ‖(⟪a, da⟫_ℝ : ℂ)‖ ≤ ‖a‖ * ‖da‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_real_inner_le_norm a da
    have hinR : ‖⟪a, da⟫_ℝ‖ ≤ ‖a‖ * ‖da‖ := abs_real_inner_le_norm a da
    have hb1 : ‖((‖a‖ ^ 4 : ℝ) : ℂ) * da‖ ≤ ‖a‖ ^ 4 * ‖da‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb2 : ‖2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * ((⟪a, da⟫_ℝ : ℂ) * a)))‖ ≤ 4 * ‖a‖ ^ 4 * ‖da‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖a‖)]
      have : 2 * (‖a‖ ^ 2 * (2 * (‖⟪a, da⟫_ℝ‖ * ‖a‖))) ≤ 2 * (‖a‖ ^ 2 * (2 * (‖a‖ * ‖da‖ * ‖a‖))) := by gcongr
      refine this.trans_eq ?_; ring
    have hb3 : ‖3 * (((‖a‖ ^ 4 : ℝ) : ℂ) * db)‖ ≤ 3 * ‖a‖ ^ 4 * ‖db‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ 4)]
      exact le_of_eq (by ring)
    have hb4 : ‖3 * (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * ((⟪a, da⟫_ℝ : ℂ) * b))))‖ ≤ 12 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖a‖)]
      have : 3 * (2 * (‖a‖ ^ 2 * (2 * (‖⟪a, da⟫_ℝ‖ * ‖b‖)))) ≤ 3 * (2 * (‖a‖ ^ 2 * (2 * (‖a‖ * ‖da‖ * ‖b‖)))) := by gcongr
      refine this.trans_eq ?_; ring
    have hb5 : ‖2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (a ^ 2 * (starRingEnd ℂ) db))‖ ≤ 2 * ‖a‖ ^ 4 * ‖db‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖a‖), RCLike.norm_conj]
      exact le_of_eq (by ring)
    have hb6 : ‖2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (a * (da * (starRingEnd ℂ) b))))‖ ≤ 4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖a‖), RCLike.norm_conj]
      exact le_of_eq (by ring)
    have hb7 : ‖2 * (2 * ((⟪a, da⟫_ℝ : ℂ) * (a ^ 2 * (starRingEnd ℂ) b)))‖ ≤ 4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, RCLike.norm_conj]
      have : 2 * (2 * (‖(⟪a, da⟫_ℝ : ℂ)‖ * (‖a‖ ^ 2 * ‖b‖))) ≤ 2 * (2 * (‖a‖ * ‖da‖ * (‖a‖ ^ 2 * ‖b‖))) := by gcongr
      refine this.trans_eq ?_; ring
    have htri : ‖((‖a‖ ^ 4 : ℝ) : ℂ) * da + 2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (⟪a, da⟫_ℝ : ℂ) * a)) +
        (3 * (((‖a‖ ^ 4 : ℝ) : ℂ) * db) + 3 * (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (⟪a, da⟫_ℝ : ℂ) * b)))) +
        (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (a ^ 2 * (starRingEnd ℂ) db)) +
          (2 * (((‖a‖ ^ 2 : ℝ) : ℂ) * (2 * (a * (da * (starRingEnd ℂ) b)))) +
            2 * (2 * ((⟪a, da⟫_ℝ : ℂ) * (a ^ 2 * (starRingEnd ℂ) b)))))‖ ≤
        ‖a‖ ^ 4 * ‖da‖ + 4 * ‖a‖ ^ 4 * ‖da‖ + (3 * ‖a‖ ^ 4 * ‖db‖ + 12 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖) +
        (2 * ‖a‖ ^ 4 * ‖db‖ + (4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖ + 4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖)) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hb1 (by simpa [mul_assoc] using hb2)))
        ((norm_add_le _ _).trans (add_le_add hb3 (by simpa [mul_assoc] using hb4)))))
        ((norm_add_le _ _).trans (add_le_add hb5
          ((norm_add_le _ _).trans (add_le_add hb6 hb7)))))
    refine htri.trans ?_
    have hquad : 5 * ‖a‖ ^ 2 + 20 * ‖a‖ * ‖b‖ ≤ 30 * (‖a‖ + ‖b‖) ^ 2 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    have hquad2 : 5 * ‖a‖ ^ 2 ≤ 30 * (‖a‖ + ‖b‖) ^ 2 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    have hfac : ‖a‖ ^ 4 * ‖da‖ + 4 * ‖a‖ ^ 4 * ‖da‖ + (3 * ‖a‖ ^ 4 * ‖db‖ + 12 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖) +
        (2 * ‖a‖ ^ 4 * ‖db‖ + (4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖ + 4 * ‖a‖ ^ 3 * ‖b‖ * ‖da‖)) =
        ‖a‖ ^ 2 * ((5 * ‖a‖ ^ 2 + 20 * ‖a‖ * ‖b‖) * ‖da‖ + (5 * ‖a‖ ^ 2) * ‖db‖) := by ring
    rw [hfac]
    have hinner : (5 * ‖a‖ ^ 2 + 20 * ‖a‖ * ‖b‖) * ‖da‖ + (5 * ‖a‖ ^ 2) * ‖db‖ ≤ 30 * (‖a‖ + ‖b‖) ^ 2 * (‖da‖ + ‖db‖) := by
      calc _ ≤ (30 * (‖a‖ + ‖b‖) ^ 2) * ‖da‖ + (30 * (‖a‖ + ‖b‖) ^ 2) * ‖db‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hquad hnda) (mul_le_mul_of_nonneg_right hquad2 hndb)
        _ = _ := by ring
    calc ‖a‖ ^ 2 * ((5 * ‖a‖ ^ 2 + 20 * ‖a‖ * ‖b‖) * ‖da‖ + (5 * ‖a‖ ^ 2) * ‖db‖)
        ≤ ‖a‖ ^ 2 * (30 * (‖a‖ + ‖b‖) ^ 2 * (‖da‖ + ‖db‖)) := mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ = 30 * ‖a‖ ^ 2 * (‖a‖ + ‖b‖) ^ 2 * (‖da‖ + ‖db‖) := by ring
  refine (le_trans (le_of_eq (congrArg norm ?_)) hnorm_sum).trans_eq (by ring)
  push_cast [a, b, da, db]; ring

/-- Bernstein inequality for `P_{> 2^n}` in `L^{6/5}` from gradient in `L^{6/5}`:
`(∫ ‖P_gtS (2^n) f‖^(6/5))^(5/6) ≤ C_Kinv * (2^n)⁻¹ * ∑ j, (∫ ‖∂_j f‖^(6/5))^(5/6)`. -/
private lemma bernstein_P_gt_L65_from_grad (n : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
      (C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ n)⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
  set p : ℝ := 6 / 5
  have hp1 : 1 ≤ p := by norm_num [p]
  have hp0 : 0 < p := by norm_num [p]
  set Gsum : ℝ := ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p)
  have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  -- Sum over S_N = Ioc n (n + N) and take N → ∞ via Fatou
  let SN : ℕ → Finset ℤ := fun N => Finset.Ioc n (n + (N : ℤ))
  have hliminf : ∀ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x‖ₑ ^ p ≤
      liminf (fun N : ℕ => ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) atTop := fun x => by
    have hhi : Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n + (N : ℤ))) (by positivity) f : R3 → ℂ) x)
        atTop (nhds ((f : R3 → ℂ) x)) := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (P_leS ((2 : ℝ) ^ (n + (N : ℤ))) (by positivity) f : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ ((Int.toNat (n + (N : ℤ)) : ℕ) : ℤ)) (by positivity) f : R3 → ℂ) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-n)
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have heq : ((Int.toNat (n + (N : ℤ)) : ℕ) : ℤ) = n + (N : ℤ) := Int.toNat_of_nonneg (by omega)
        simp_rw [heq]
      refine ((tendsto_P_leS_pos_infty f x).comp ?_).congr' (hev.mono fun _ h => h.symm)
      rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + Int.toNat (-n), fun N hN => by omega⟩
    have ht : Tendsto (fun N : ℕ => ∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x)
        atTop (nhds ((P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x)) := by
      have heq : ∀ N : ℕ, ∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (n + (N : ℤ))) (by positivity) f : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x := fun N =>
        (P_leS_sub_eq_sum_P_dyS (by omega : n ≤ n + (N : ℤ)) f x).symm
      simp_rw [heq]
      have hgt : (P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x =
          (f : R3 → ℂ) x - (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x := by
        have := P_leS_add_P_gtS (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) f x
        linear_combination this
      rw [hgt]; exact hhi.sub tendsto_const_nhds
    have ht_enorm := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
      (continuous_enorm.continuousAt.tendsto.comp ht)
    exact le_of_eq ht_enorm.liminf_eq.symm
  have hPdy_Lp : ∀ (k : ℤ) (g : SchwartzMap R3 ℂ),
      (∫ x : R3, ‖(P_dyS k g : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
        (2 * C_Kφ) * (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ p) ^ (1 / p) := fun k g => by
    have hsub : ∀ x : R3, (P_dyS k g : R3 → ℂ) x =
        (P_leS ((2 : ℝ) ^ k) (by positivity) g : R3 → ℂ) x -
        (P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) g : R3 → ℂ) x := fun x => by
      have h1 := P_leS_sub_eq_sum_P_dyS (m := k - 1) (n := k) (by omega) g x
      have hIoc : Finset.Ioc (k - 1) k = {k} := by ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hIoc, Finset.sum_singleton] at h1; exact h1.symm
    have htri_e : (∫⁻ x : R3, ‖(P_dyS k g : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        (∫⁻ x : R3, ‖(P_leS ((2 : ℝ) ^ k) (by positivity) g : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) +
        (∫⁻ x : R3, ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) g : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
      have h1 : ∫⁻ x : R3, ‖(P_dyS k g : R3 → ℂ) x‖ₑ ^ p ≤
          ∫⁻ x : R3, (‖(P_leS ((2 : ℝ) ^ k) (by positivity) g : R3 → ℂ) x‖ₑ +
            ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) g : R3 → ℂ) x‖ₑ) ^ p :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (by rw [hsub x]; exact enorm_sub_le) hp0.le
      exact (ENNReal.rpow_le_rpow h1 (by positivity)).trans
        (ENNReal.lintegral_Lp_add_le (P_leS ((2 : ℝ) ^ k) (by positivity) g).continuous.enorm.aemeasurable
          (P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) g).continuous.enorm.aemeasurable hp1)
    have hconv : ∀ h : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(h : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) =
        ENNReal.ofReal ((∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ p) ^ (1 / p)) := fun h => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
        ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow h hp1) (ae_of_all _ fun _ => by positivity)]
      congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hle_k : (∫ x : R3, ‖(P_leS ((2 : ℝ) ^ k) (by positivity) g : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
        C_Kφ * (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (bernstein_P_le_Lp (M := (2 : ℝ) ^ k) (by positivity) hp1 g) (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow (Real.rpow_nonneg C_Kφ_nonneg _) (integral_nonneg fun _ => by positivity),
        ← Real.rpow_mul C_Kφ_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    have hle_km1 : (∫ x : R3, ‖(P_leS ((2 : ℝ) ^ (k - 1)) (by positivity) g : R3 → ℂ) x‖ ^ p) ^ (1 / p) ≤
        C_Kφ * (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ p) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (bernstein_P_le_Lp (M := (2 : ℝ) ^ (k - 1)) (by positivity) hp1 g) (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow (Real.rpow_nonneg C_Kφ_nonneg _) (integral_nonneg fun _ => by positivity),
        ← Real.rpow_mul C_Kφ_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
    rw [hconv, hconv, hconv, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at htri_e
    linarith
  have hN_bd : ∀ N : ℕ,
      (∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ n)⁻¹ * Gsum) := by
    intro N
    have htri : (∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ∑ k ∈ SN N, (∫⁻ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
      have h1 : ∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p ≤
          ∫⁻ x : R3, (∑ k ∈ SN N, ‖(P_dyS k f : R3 → ℂ) x‖ₑ) ^ p :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_sum_le _ _) hp0.le
      exact (ENNReal.rpow_le_rpow h1 (by positivity)).trans
        (lintegral_Lp_finset_sum_le (SN N) (fun k x => ‖(P_dyS k f : R3 → ℂ) x‖ₑ)
          (fun k _ => (P_dyS k f).continuous.enorm.aemeasurable) hp1)
    have hterm : ∀ k ∈ SN N, (∫⁻ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ k)⁻¹ * Gsum) := fun k _ => by
      have hint := schwartz_integrable_norm_rpow (P_dyS k f) hp1
      have hlint : ∫⁻ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ₑ ^ p =
          ENNReal.ofReal (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := bernstein_Pdy_Lp_from_grad_Lp hp1 k f
      have hsum_le : ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) ≤ (2 * C_Kφ) * Gsum := by
        dsimp only [Gsum]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hcomm : ∀ x : R3, fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j) = (P_dyS k (schwartzPdc j f) : R3 → ℂ) x := fun x => by
          change (schwartzPdc j (P_dyS k f) : R3 → ℂ) x = _
          rw [P_dyS, schwartzPdc_multOp]; rfl
        simp_rw [hcomm]
        exact hPdy_Lp k (schwartzPdc j f)
      calc (∫ x : R3, ‖(P_dyS k f : R3 → ℂ) x‖ ^ p) ^ (1 / p)
          ≤ C_Kinv * ((2 : ℝ) ^ k)⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := hb
        _ ≤ C_Kinv * ((2 : ℝ) ^ k)⁻¹ * ((2 * C_Kφ) * Gsum) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg C_Kinv_nonneg (by positivity))
        _ = (C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ k)⁻¹ * Gsum := by ring
    have hgeom : ∑ k ∈ SN N, ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
      let φ : ℤ → ℕ := fun k => (k - (n + 1)).toNat
      have hinj : Set.InjOn φ (SN N : Set ℤ) := fun k1 hk1 k2 hk2 heq => by
        have h1 : n + 1 ≤ k1 := Int.add_one_le_of_lt (Finset.mem_Ioc.mp hk1).1
        have h2 : n + 1 ≤ k2 := Int.add_one_le_of_lt (Finset.mem_Ioc.mp hk2).1
        dsimp only [φ] at heq
        have a1 : ((k1 - (n + 1)).toNat : ℤ) = k1 - (n + 1) := Int.toNat_of_nonneg (by omega)
        have a2 : ((k2 - (n + 1)).toNat : ℤ) = k2 - (n + 1) := Int.toNat_of_nonneg (by omega)
        omega
      have heq_sum : ∑ k ∈ SN N, ((2 : ℝ) ^ k)⁻¹ =
          ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ k ∈ SN N, ((1 / 2 : ℝ)) ^ (φ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : n + 1 ≤ k := Int.add_one_le_of_lt (Finset.mem_Ioc.mp hk).1
        have hφ : (φ k : ℤ) = k - (n + 1) := Int.toNat_of_nonneg (by omega)
        have hpow : ((2 : ℝ) ^ k)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ * ((1 / 2 : ℝ)) ^ (φ k) := by
          rw [one_div, inv_pow, ← zpow_natCast, hφ, ← mul_inv, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2; omega
        exact hpow
      rw [heq_sum, ← Finset.sum_image hinj]
      have hsub : (SN N).image φ ⊆ Finset.range N := by
        intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; dsimp only [φ]; omega
      calc ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ m ∈ (SN N).image φ, (1 / 2 : ℝ) ^ m
          ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (n + 1))⁻¹ * ((1 - (1 / 2 : ℝ) ^ N) / (1 - 1 / 2 : ℝ)) := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), ← neg_div_neg_eq]; ring
        _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (1 - (1 / 2 : ℝ) ^ N) / (1 - 1 / 2 : ℝ) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
        _ = ((2 : ℝ) ^ n)⁻¹ := by rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_inv]; field_simp
    have hCnn : 0 ≤ C_Kinv * (2 * C_Kφ) := mul_nonneg C_Kinv_nonneg (by linarith [C_Kφ_nonneg])
    calc (∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) ^ (1 / p)
        ≤ ∑ k ∈ SN N, ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ k)⁻¹ * Gsum) := htri.trans (Finset.sum_le_sum hterm)
      _ = ENNReal.ofReal (∑ k ∈ SN N, (C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ k)⁻¹ * Gsum) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg hCnn (by positivity)) hGsum_nn).symm
      _ ≤ ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ n)⁻¹ * Gsum) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hfac : ∑ k ∈ SN N, (C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ k)⁻¹ * Gsum =
              (C_Kinv * (2 * C_Kφ)) * (∑ k ∈ SN N, ((2 : ℝ) ^ k)⁻¹) * Gsum := by
            rw [← Finset.sum_mul]; refine congrArg (· * Gsum) ?_; rw [Finset.mul_sum]
          rw [hfac]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hCnn) hGsum_nn
  have hfatou : ∫⁻ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x‖ₑ ^ p ≤
      liminf (fun N : ℕ => ∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) atTop := by
    refine (lintegral_mono hliminf).trans (lintegral_liminf_le' fun N => ?_)
    have hc : Continuous (fun x : R3 => ∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x) :=
      continuous_finset_sum _ fun k _ => (P_dyS k f).continuous
    exact hc.enorm.aemeasurable.pow_const p
  have hCnn : 0 ≤ C_Kinv * (2 * C_Kφ) := mul_nonneg C_Kinv_nonneg (by linarith [C_Kφ_nonneg])
  have hlim_le : (liminf (fun N : ℕ => ∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) atTop) ^ (1 / p) ≤
      ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ n)⁻¹ * Gsum) := by
    have hpow : liminf (fun N : ℕ => ∫⁻ x : R3, ‖∑ k ∈ SN N, (P_dyS k f : R3 → ℂ) x‖ₑ ^ p) atTop ≤
        (ENNReal.ofReal ((C_Kinv * (2 * C_Kφ)) * ((2 : ℝ) ^ n)⁻¹ * Gsum)) ^ p := by
      refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun N => ?_).frequently
      have h1 := ENNReal.rpow_le_rpow (hN_bd N) hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1
    have h2 := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hfinal := (ENNReal.rpow_le_rpow hfatou (by positivity : 0 ≤ 1 / p)).trans hlim_le
  have hint_gt := schwartz_integrable_norm_rpow (P_gtS ((2 : ℝ) ^ n) (by positivity) f) hp1
  have hlint_gt : ∫⁻ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x‖ₑ ^ p =
      ENNReal.ofReal (∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 → ℂ) x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_gt (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlint_gt, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hCnn (by positivity)) hGsum_nn)] at hfinal
  have h56 : (1 : ℝ) / p = 5 / 6 := by dsimp only [p]; norm_num
  simpa only [p, Gsum, h56] using hfinal

private lemma paratripleprod_L32_cube {E : ℝ} (hE : 0 < E) (n : ℤ) (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E) :
    (∫⁻ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal (C_para * (3 * E)) *
        (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
          ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) := by
  set S_sup : ℝ≥0∞ := ⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
    ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))
  let S_H : ℕ → Finset ℤ := fun N => Finset.Icc (n + 1) (n + 1 + (N : ℤ))
  let S_all : ℕ → Finset ℤ := fun N => Finset.Icc (n - (N : ℤ)) (n + 1 + (N : ℤ))
  let gN : ℕ → R3 → ℝ≥0∞ := fun N x =>
    ((∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) * (∑ k ∈ S_all N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ)) ^ (3 / 2 : ℝ)
  have hliminf : ∀ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      liminf (fun N : ℕ => gN N x) atTop := fun x => by
    have hhi : Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x)
        atTop (nhds ((u : R3 → ℂ) x)) := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ ((Int.toNat (n + 1 + (N : ℤ)) : ℕ) : ℤ)) (by positivity) u : R3 → ℂ) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-n)
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have heq : ((Int.toNat (n + 1 + (N : ℤ)) : ℕ) : ℤ) = n + 1 + (N : ℤ) := Int.toNat_of_nonneg (by omega)
        simp_rw [heq]
      refine ((tendsto_P_leS_pos_infty u x).comp ?_).congr' (hev.mono fun _ h => h.symm)
      rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + Int.toNat (-n), fun N hN => by omega⟩
    have hlo : Tendsto (fun N : ℕ => (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x)
        atTop (nhds (0 : ℂ)) := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (-((Int.toNat (-(n - (N : ℤ) - 1)) : ℕ) : ℤ))) (by positivity) u : R3 → ℂ) x := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge n
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        have heq : -((Int.toNat (-(n - (N : ℤ) - 1)) : ℕ) : ℤ) = n - (N : ℤ) - 1 := by omega
        simp_rw [heq]
      refine ((tendsto_P_leS_neg_infty u x).comp ?_).congr' (hev.mono fun _ h => h.symm)
      rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨b + Int.toNat n, fun N hN => by omega⟩
    have ht_H : Tendsto (fun N : ℕ => ∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x)
        atTop (nhds ((P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x)) := by
      have heq : ∀ N : ℕ, ∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x := fun N => by
        have hI : S_H N = Finset.Ioc n (n + 1 + (N : ℤ)) := by ext k; simp only [S_H, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hI, ← P_leS_sub_eq_sum_P_dyS (by omega) u x]
      simp_rw [heq]
      exact hhi.sub tendsto_const_nhds
    have ht_all : Tendsto (fun N : ℕ => ∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x)
        atTop (nhds ((u : R3 → ℂ) x)) := by
      have heq : ∀ N : ℕ, ∑ k ∈ S_all N, (P_dyS k u : R3 → ℂ) x =
          (P_leS ((2 : ℝ) ^ (n + 1 + (N : ℤ))) (by positivity) u : R3 → ℂ) x -
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ) - 1)) (by positivity) u : R3 → ℂ) x := fun N => by
        have hI : S_all N = Finset.Ioc (n - (N : ℤ) - 1) (n + 1 + (N : ℤ)) := by ext k; simp only [S_all, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hI, ← P_leS_sub_eq_sum_P_dyS (by omega) u x]
      simp_rw [heq]
      simpa only [sub_zero] using hhi.sub hlo
    have ht_prod : Tendsto (fun N : ℕ => (‖∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (3 / 2 : ℝ))
        atTop (nhds ((‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (3 / 2 : ℝ))) :=
      (ENNReal.continuous_rpow_const (y := (3 / 2 : ℝ))).continuousAt.tendsto.comp
        ((ENNReal.continuous_rpow_const (y := (3 : ℝ))).continuousAt.tendsto.comp
          (continuous_enorm.continuousAt.tendsto.comp ht_H))
    rw [← ht_prod.liminf_eq]
    refine liminf_le_liminf (Filter.Eventually.of_forall fun N => ?_)
    have hsub : S_H N ⊆ S_all N := fun k hk => by simp only [S_H, S_all, Finset.mem_Icc] at hk ⊢; omega
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ‖∑ k ∈ S_H N, (P_dyS k u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)
        ≤ (∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) ^ (3 : ℝ) := ENNReal.rpow_le_rpow (enorm_sum_le _ _) (by norm_num)
      _ = (∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) * (∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast, pow_succ]
      _ ≤ (∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) * (∑ k ∈ S_all N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum_of_subset hsub)
  have hmeas_gN : ∀ N : ℕ, Measurable (gN N) := fun N => by
    have h1 : Measurable (fun x : R3 => ∑ k ∈ S_H N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) :=
      Finset.measurable_sum _ fun k _ => (P_dyS k u).continuous.enorm.measurable
    have h2 : Measurable (fun x : R3 => ∑ k ∈ S_all N, ‖(P_dyS k u : R3 → ℂ) x‖ₑ) :=
      Finset.measurable_sum _ fun k _ => (P_dyS k u).continuous.enorm.measurable
    exact ((h1.pow_const (2 : ℝ)).mul h2).pow_const (3 / 2 : ℝ)
  have hN_bound : ∀ N : ℕ, (∫⁻ x : R3, gN N x) ^ (2 / 3 : ℝ) ≤ ENNReal.ofReal (C_para * (3 * E)) * S_sup := fun N => by
    set M_N : ℝ := (S_H N).sup' ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
    have hMN_nn : 0 ≤ M_N := le_trans
      (mul_nonneg (by positivity) (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))
      (Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : n + 1 ∈ S_H N))
    have hMN_le : ENNReal.ofReal M_N ≤ S_sup := le_iSup (fun K : ℕ => ENNReal.ofReal _) N
    -- Expand gN N x into a Finset sum over S_H N ×ˢ S_H N ×ˢ S_all N
    set T := (S_H N) ×ˢ ((S_H N) ×ˢ (S_all N))
    have hgN_eq : ∀ x : R3, gN N x =
        (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ) := fun x => by
      dsimp only [gN, T]; congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq, Finset.sum_product]
      simp_rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
    simp_rw [hgN_eq]
    have hmink : (∫⁻ x : R3, (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ∑ t ∈ T, (∫⁻ x : R3, (‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      have h := lintegral_Lp_finset_sum_le T
        (fun t x => ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ)
        (fun t _ => ((P_dyS t.1 u).continuous.enorm.aemeasurable.mul (P_dyS t.2.1 u).continuous.enorm.aemeasurable).mul
          (P_dyS t.2.2 u).continuous.enorm.aemeasurable)
        (p := 3 / 2) (by norm_num)
      rwa [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h
    let Fval : ℤ → ℤ → ℤ → ℝ≥0∞ := fun k₁ k₂ k₃ =>
      (∫⁻ x : R3, (‖(P_dyS k₁ u : R3 → ℂ) x‖ₑ * ‖(P_dyS k₂ u : R3 → ℂ) x‖ₑ * ‖(P_dyS k₃ u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
    have hF_sym12 : ∀ a b c, Fval a b c = Fval b a c := fun a b c => by
      dsimp only [Fval]; congr 2; ext x; ring_nf
    have hF_sym23 : ∀ a b c, Fval a b c = Fval a c b := fun a b c => by
      dsimp only [Fval]; congr 2; ext x; ring_nf
    -- Bound triple sum over T by 6 * sorted sum over m₁ ∈ S_all N, m₃ ∈ S_all N, m₂ ∈ S_H N with m₃ ≤ m₂ ≤ m₁
    set SortedSum : ℝ≥0∞ :=
      ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁), Fval m₁ m₂ m₃
    have h6perm : ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 ≤ 6 * SortedSum := by
      have hSH_sub : S_H N ⊆ S_all N := fun k hk => by
        simp only [S_H, S_all, Finset.mem_Icc] at hk ⊢; omega
      have hsum_T : ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 =
          ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, Fval k₁ k₂ k₃ := by
        dsimp only [T]; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_product _ _ _
      rw [hsum_T]
      have hpt6 : ∀ k₁ k₂ k₃ : ℤ, Fval k₁ k₂ k₃ ≤
          (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) +
          (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) +
          (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) +
          (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) +
          (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) +
          (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) := fun k₁ k₂ k₃ => by
        rcases le_total k₁ k₂ with h12 | h21
        · rcases le_total k₂ k₃ with h23 | h32
          · have : (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) = Fval k₁ k₂ k₃ := by
              rw [if_pos ⟨h12, h23⟩, hF_sym12 k₃ k₂ k₁, hF_sym23 k₂ k₃ k₁, hF_sym12 k₂ k₁ k₃]
            rw [this]; exact le_add_left le_rfl
          · rcases le_total k₁ k₃ with h13 | h31
            · have : (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h13, h32⟩, hF_sym23 k₂ k₃ k₁, hF_sym12 k₂ k₁ k₃]
              calc Fval k₁ k₂ k₃ = (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_left le_rfl))
            · have : (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h31, h12⟩, hF_sym12 k₂ k₁ k₃]
              calc Fval k₁ k₂ k₃ = (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_left le_rfl)))
        · rcases le_total k₁ k₃ with h13 | h31
          · have : (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) = Fval k₁ k₂ k₃ := by
              rw [if_pos ⟨h21, h13⟩, hF_sym12 k₃ k₁ k₂, hF_sym23 k₁ k₃ k₂]
            calc Fval k₁ k₂ k₃ = (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) := this.symm
              _ ≤ _ := le_add_right (le_add_left le_rfl)
          · rcases le_total k₂ k₃ with h23 | h32
            · have : (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) = Fval k₁ k₂ k₃ := by
                rw [if_pos ⟨h23, h31⟩, hF_sym23 k₁ k₃ k₂]
              calc Fval k₁ k₂ k₃ = (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
            · have : (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) = Fval k₁ k₂ k₃ := if_pos ⟨h32, h21⟩
              calc Fval k₁ k₂ k₃ = (if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) := this.symm
                _ ≤ _ := le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
      -- Bound each of the 6 sums by SortedSum
      have hS_eq : SortedSum = ∑ m₁ ∈ S_all N, ∑ m₂ ∈ S_H N, ∑ m₃ ∈ S_all N, if m₃ ≤ m₂ ∧ m₂ ≤ m₁ then Fval m₁ m₂ m₃ else 0 := by
        dsimp only [SortedSum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₃ _ => ?_
        rw [Finset.sum_filter]
      have hsub_le : ∀ {A B C : Finset ℤ}, A ⊆ S_all N → B ⊆ S_H N → C ⊆ S_all N →
          (∑ m₁ ∈ A, ∑ m₂ ∈ B, ∑ m₃ ∈ C, if m₃ ≤ m₂ ∧ m₂ ≤ m₁ then Fval m₁ m₂ m₃ else 0) ≤ SortedSum := fun hA hB hC => by
        rw [hS_eq]
        exact Finset.sum_le_sum_of_subset hA |>.trans (Finset.sum_le_sum fun m₁ _ =>
          (Finset.sum_le_sum_of_subset hB).trans (Finset.sum_le_sum fun m₂ _ => Finset.sum_le_sum_of_subset hC))
      have hb1 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) ≤ SortedSum :=
        hsub_le hSH_sub Subset.rfl Subset.rfl
      have hb2 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) ≤ SortedSum := by
        calc _ = ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_all N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ ≤ ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_H N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0 := by
              refine Finset.sum_le_sum fun k₁ hk₁ => ?_
              rw [← Finset.sum_subset hSH_sub]
              intro k₃ hk₃ hk₃_not
              refine Finset.sum_eq_zero fun k₂ hk₂ => if_neg fun h => hk₃_not ?_
              simp only [S_H, S_all, Finset.mem_Icc] at hk₁ hk₂ hk₃ ⊢; omega
          _ ≤ SortedSum := hsub_le hSH_sub Subset.rfl hSH_sub
      have hb3 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hsub_le hSH_sub Subset.rfl Subset.rfl
      have hb4 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hb2
      have hb5 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) ≤ SortedSum := by
        calc _ = ∑ k₁ ∈ S_H N, ∑ k₃ ∈ S_all N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k₃ ∈ S_all N, ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0 := Finset.sum_comm
          _ ≤ SortedSum := hsub_le Subset.rfl Subset.rfl hSH_sub
      have hb6 : (∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0) ≤ SortedSum := by
        rw [Finset.sum_comm]; exact hb5
      calc ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N, Fval k₁ k₂ k₃
          ≤ ∑ k₁ ∈ S_H N, ∑ k₂ ∈ S_H N, ∑ k₃ ∈ S_all N,
              ((if k₃ ≤ k₂ ∧ k₂ ≤ k₁ then Fval k₁ k₂ k₃ else 0) +
               (if k₂ ≤ k₃ ∧ k₃ ≤ k₁ then Fval k₁ k₃ k₂ else 0) +
               (if k₃ ≤ k₁ ∧ k₁ ≤ k₂ then Fval k₂ k₁ k₃ else 0) +
               (if k₁ ≤ k₃ ∧ k₃ ≤ k₂ then Fval k₂ k₃ k₁ else 0) +
               (if k₂ ≤ k₁ ∧ k₁ ≤ k₃ then Fval k₃ k₁ k₂ else 0) +
               (if k₁ ≤ k₂ ∧ k₂ ≤ k₃ then Fval k₃ k₂ k₁ else 0)) :=
            Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => Finset.sum_le_sum fun k₃ _ => hpt6 k₁ k₂ k₃
        _ ≤ SortedSum + SortedSum + SortedSum + SortedSum + SortedSum + SortedSum := by
            simp only [Finset.sum_add_distrib]
            exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5) hb6
        _ = 6 * SortedSum := by ring
    -- Bound SortedSum using triple_L32_holder + Bernstein + geom_sum_58_le + schur_test_finset!
    let ak : ℤ → ℝ := fun k => (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k u : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ)
    have hak_nn : ∀ k : ℤ, 0 ≤ ak k := fun k => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) _
    have hSorted_bd : SortedSum ≤ ENNReal.ofReal (4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N) := by
      have hterm : ∀ m₁ ∈ S_all N, ∀ m₃ ∈ S_all N, ∀ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
          Fval m₁ m₂ m₃ ≤ ENNReal.ofReal (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
            (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
            (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := fun m₁ _ m₃ _ m₂ hm₂ => by
        have hm₂_mem : m₂ ∈ S_H N := (Finset.mem_filter.mp hm₂).1
        have hm321 : m₃ ≤ m₂ ∧ m₂ ≤ m₁ := (Finset.mem_filter.mp hm₂).2
        have h1 := triple_L32_holder (P_dyS m₁ u) (P_dyS m₂ u) (P_dyS m₃ u)
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hb1 := bernstein_Pdy_L2_from_grad m₁ u
        have hb2 : (∫ y : R3, ‖(P_dyS m₂ u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ) ≤ ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * M_N := by
          have hsup := Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) hm₂_mem
          have hmul := mul_le_mul_of_nonneg_left hsup (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ))
          rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₂),
            show (5 / 8 : ℝ) + (-5 / 8 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul] at hmul
          exact hmul
        have hb3 := bernstein_Pdy_L24_from_grad m₃ u
        have hprod := mul_le_mul
          (mul_le_mul hb1 hb2 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by have := C_Kinv_nonneg; positivity))
          hb3 (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by have := C_Kinv_nonneg; positivity)
        refine hprod.trans_eq ?_
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hpow_eq : ((2 : ℝ) ^ m₁)⁻¹ * ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ) =
            (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) * (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) := by
          have hm13 : (m₃ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast (hm321.1.trans hm321.2)
          rw [abs_of_nonneg (sub_nonneg.mpr hm13), ← Real.rpow_intCast (2 : ℝ) m₁, ← Real.rpow_intCast (2 : ℝ) m₂,
            ← Real.rpow_intCast (2 : ℝ) m₃, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hre : C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ m₁)⁻¹ * ak m₁ * (((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * M_N) *
            (C_Kfat (24 / 13) * C_Kinv * Real.sqrt 3 * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ) * ak m₃) =
            C_Kfat (24 / 13) * C_Kinv ^ 2 * (Real.sqrt 3 * Real.sqrt 3) * M_N *
              (((2 : ℝ) ^ m₁)⁻¹ * ((2 : ℝ) ^ m₂) ^ (5 / 8 : ℝ) * ((2 : ℝ) ^ m₃) ^ (3 / 8 : ℝ)) * ak m₁ * ak m₃ := by ring
        rw [hre, hsq3, hpow_eq]; ring
      have hle1 : SortedSum ≤ ENNReal.ofReal (∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N,
          ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
            C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m₁ _ => Finset.sum_nonneg fun m₃ _ => Finset.sum_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        refine Finset.sum_le_sum fun m₁ hm₁ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun m₃ _ => Finset.sum_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        refine Finset.sum_le_sum fun m₃ hm₃ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun m₂ _ => by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity]
        exact Finset.sum_le_sum fun m₂ hm₂ => hterm m₁ hm₁ m₃ hm₃ m₂ hm₂
      refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_m2 : ∀ m₁ ∈ S_all N, ∀ m₃ ∈ S_all N,
          ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
            C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ ≤
          4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
            ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := fun m₁ _ m₃ _ => by
        have hfac : ∀ m₂ : ℤ, C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
              (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ =
            (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N * ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃)) *
              (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) := fun m₂ => by ring
        simp_rw [hfac, ← Finset.mul_sum]
        have h4 := geom_sum_58_le m₁ m₃ (S_H N)
        have hnn : 0 ≤ C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N * ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) := by
          have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; have := hak_nn m₁; have := hak_nn m₃; positivity
        have := mul_le_mul_of_nonneg_left h4 hnn
        linarith
      have hschur := schur_test_finset (S_all N) (α := 3 / 8) (by norm_num) ak ak (fun k _ => hak_nn k) (fun k _ => hak_nn k)
      have hak_sq : ∑ k ∈ S_all N, (ak k) ^ 2 ≤ 3 * E := by
        have heq_sq : ∀ k : ℤ, (ak k) ^ 2 = ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_dyS k u : R3 → ℂ) x (e3 j)‖ ^ 2 := fun k => by
          dsimp only [ak]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
          norm_num
        simp_rw [heq_sq]
        exact (P_dyS_sum_grad_L2_le (n - (N : ℤ)) (n + 1 + (N : ℤ)) (by omega) u).trans hgrad_u
      have hschur2 : ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ ≤
          (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * (3 * E) := by
        have h1m : 0 < 1 - (2 : ℝ) ^ (-3 / 8 : ℝ) := by
          have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num : (-3 / 8 : ℝ) < 0); linarith
        have hsq : (∑ k ∈ S_all N, (ak k) ^ 2) ^ (1 / 2 : ℝ) * (∑ m ∈ S_all N, (ak m) ^ 2) ^ (1 / 2 : ℝ) = ∑ k ∈ S_all N, (ak k) ^ 2 := by
          rw [← Real.rpow_add' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        rw [mul_assoc, hsq, show -(3 / 8 : ℝ) = -3 / 8 by norm_num] at hschur
        exact hschur.trans (mul_le_mul_of_nonneg_left hak_sq (by positivity : (0 : ℝ) ≤ 2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))))
      calc ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, ∑ m₂ ∈ (S_H N).filter (fun k => m₃ ≤ k ∧ k ≤ m₁),
              C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N *
                (2 : ℝ) ^ ((5 / 8 : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ))) *
                (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃
          ≤ ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N,
              4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
                ((2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃) :=
            Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₃ hm₃ => hsum_m2 m₁ hm₁ m₃ hm₃
        _ = 4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) *
              ∑ m₁ ∈ S_all N, ∑ m₃ ∈ S_all N, (2 : ℝ) ^ (-((3 / 8 : ℝ) * |(m₁ - m₃ : ℝ)|)) * ak m₁ * ak m₃ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * M_N) * ((2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * (3 * E)) :=
            mul_le_mul_of_nonneg_left hschur2 (by have := C_Kfat_nonneg (24 / 13); have := C_Kinv_nonneg; positivity)
        _ = 4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N := by ring
    calc (∫⁻ x : R3, (∑ t ∈ T, ‖(P_dyS t.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.1 u : R3 → ℂ) x‖ₑ * ‖(P_dyS t.2.2 u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
        ≤ ∑ t ∈ T, Fval t.1 t.2.1 t.2.2 := hmink
      _ ≤ 6 * SortedSum := h6perm
      _ ≤ 6 * ENNReal.ofReal (4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3 * (3 * E) * M_N) :=
          mul_le_mul' le_rfl hSorted_bd
      _ = ENNReal.ofReal (C_para * (3 * E)) * ENNReal.ofReal M_N := by
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (mul_nonneg C_para_nonneg (by positivity))]
          congr 1; unfold C_para; ring
      _ ≤ ENNReal.ofReal (C_para * (3 * E)) * S_sup := mul_le_mul' le_rfl hMN_le
  -- Conclude via Fatou's lemma
  have hfatou : ∫⁻ x : R3, (‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (3 / 2 : ℝ) ≤
      liminf (fun N : ℕ => ∫⁻ x : R3, gN N x) atTop :=
    (lintegral_mono hliminf).trans (lintegral_liminf_le hmeas_gN)
  have hlim_le : liminf (fun N : ℕ => ∫⁻ x : R3, gN N x) atTop ≤ (ENNReal.ofReal (C_para * (3 * E)) * S_sup) ^ (3 / 2 : ℝ) := by
    refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun N => ?_)
    have hp := ENNReal.rpow_le_rpow (hN_bound N) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hp
  have hp23 := ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rwa [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hp23


/-- High-frequency `L^2` bound from energy via Plancherel:
`∫ ‖P_gtS (2^n) u‖^2 ≤ 3 * E * (2^n)^(-2)`. -/
private lemma high_freq_L2_le_energy {E : ℝ} (hE : 0 < E) (n : ℤ) (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E) :
    ∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 → ℂ) x‖ ^ 2 ≤ 3 * E * ((2 : ℝ) ^ n) ^ (-2 : ℤ) := by
  set M : ℝ := (2 : ℝ) ^ n
  have hM : 0 < M := by positivity
  rw [plancherel_L2 (P_gtS M hM u)]
  have hkin := plancherel_kinetic_exact u
  have hfreq_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) volume :=
    freq_kin_integrable u
  have hpt : ∀ ξ : R3, ‖fourier (P_gtS M hM u : R3 → ℂ) ξ‖ ^ 2 ≤
      M ^ (-2 : ℤ) * (‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) := fun ξ => by
    rw [fourier_P_gtS M hM u ξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ φBump (M⁻¹ • ξ) := Real.smoothTransition.nonneg _
    have h1 : φBump (M⁻¹ • ξ) ≤ 1 := Real.smoothTransition.le_one _
    by_cases hξ : ‖ξ‖ ≤ M
    · have hnorm_le : ‖M⁻¹ • ξ‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM, mul_one]; exact hξ
      have hφ1 : φBump (M⁻¹ • ξ) = 1 := φBump_eq_one hnorm_le
      rw [hφ1, sub_self, abs_zero, zero_pow (by norm_num), zero_mul]; positivity
    · push_neg at hξ
      have habs : |1 - φBump (M⁻¹ • ξ)| ^ 2 ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]; nlinarith
      have hM2 : M ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hM.le hξ.le 2
      have hinv : 1 ≤ M ^ (-2 : ℤ) * ‖ξ‖ ^ 2 := by
        rw [zpow_neg, zpow_ofNat, inv_mul_eq_div, one_le_div (pow_pos hM 2)]; exact hM2
      calc |1 - φBump (M⁻¹ • ξ)| ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2
          ≤ 1 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
        _ ≤ (M ^ (-2 : ℤ) * ‖ξ‖ ^ 2) * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = M ^ (-2 : ℤ) * (‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) := by ring
  have hint_lhs : Integrable (fun ξ : R3 => ‖fourier (P_gtS M hM u : R3 → ℂ) ξ‖ ^ 2) volume :=
    schwartz_integrable_pow (SchwartzMap.fourierTransformCLM ℂ (P_gtS M hM u)) 2 (by norm_num)
  calc ∫ ξ : R3, ‖fourier (P_gtS M hM u : R3 → ℂ) ξ‖ ^ 2
      ≤ ∫ ξ : R3, M ^ (-2 : ℤ) * (‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) :=
        integral_mono hint_lhs (hfreq_int.const_mul _) hpt
    _ = M ^ (-2 : ℤ) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := integral_const_mul _ _
    _ ≤ M ^ (-2 : ℤ) * (4 * Real.pi ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) := by
        have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hnn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := integral_nonneg fun _ => by positivity
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = M ^ (-2 : ℤ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 := by
        have hint : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j =>
          (schwartz_integrable_pow (schwartzPdc j u) 2 (by norm_num)).congr (Eventually.of_forall fun _ => rfl)
        rw [← hkin, integral_finset_sum Finset.univ (fun j _ => hint j)]
    _ ≤ M ^ (-2 : ℤ) * (3 * E) := mul_le_mul_of_nonneg_left hgrad_u (by positivity)
    _ = 3 * E * M ^ (-2 : ℤ) := by ring

private lemma P_gtS_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_gtS M hM (f + g) = P_gtS M hM f + P_gtS M hM g := by
  unfold P_gtS P_leS multOp
  have h1 : fourier (f + g) = fourier f + fourier g :=
    map_add (FourierTransform.fourierCLE ℂ (SchwartzMap R3 ℂ)) f g
  have h2 : ∀ a b : SchwartzMap R3 ℂ, fourierInv (a + b) = fourierInv a + fourierInv b :=
    fun a b => map_add (FourierTransform.fourierCLE ℂ (SchwartzMap R3 ℂ)).symm a b
  rw [h1, map_add, h2]; abel

private lemma Kφ_props :
    Continuous (fourierInv (φSchwartz : R3 → ℂ)) ∧
    Integrable (fun z : R3 => ‖fourierInv (φSchwartz : R3 → ℂ) z‖) volume ∧
    Integrable (fun z : R3 => ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ 6) volume := by
  let hKφ_S : SchwartzMap R3 ℂ := SchwartzMap.fourierTransformCLM ℂ
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := R3)) φSchwartz)
  have hKφ_eq : fourierInv (φSchwartz : R3 → ℂ) = (hKφ_S : R3 → ℂ) := by
    ext z; dsimp only [hKφ_S]
    change fourierInv (φSchwartz : R3 → ℂ) z = fourier (fun ξ : R3 => (φSchwartz : R3 → ℂ) (-ξ)) z
    rw [Real.fourierInv_eq, Real.fourier_eq]
    have hneg := integral_neg_eq_self (fun ξ : R3 => Real.fourierChar (-(⟪ξ, z⟫_ℝ)) • (φSchwartz : R3 → ℂ) (-ξ)) volume
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => by simp [inner_neg_left])
  rw [hKφ_eq]
  exact ⟨hKφ_S.continuous, hKφ_S.integrable.norm, schwartz_integrable_pow hKφ_S 6 (by norm_num)⟩

set_option maxHeartbeats 800000 in
private lemma conv_cont_of_L65_bd {a b M : ℝ} (hM_pos : 0 < M)
    (Kφ : R3 → ℂ) (hKφ_cont : Continuous Kφ)
    (hKφ_L1 : Integrable (fun z : R3 => ‖Kφ z‖) volume)
    (hKφ_L6 : Integrable (fun z : R3 => ‖Kφ z‖ ^ 6) volume)
    (H : ℝ → SchwartzMap R3 ℂ)
    (hH_cont : ContinuousOn (fun p : ℝ × R3 => (H p.1 : R3 → ℂ) p.2) (Icc a b ×ˢ univ))
    (hCH_ex : ∃ C_H : ℝ, ∀ t ∈ Icc a b, ∫ x : R3, ‖(H t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) ≤ C_H) :
    ContinuousOn (fun p : ℝ × R3 => ∫ z : R3, Kφ z * (H p.1 : R3 → ℂ) (p.2 - M⁻¹ • z)) (Icc a b ×ˢ univ) := by
  set I : Set ℝ := Icc a b
  obtain ⟨C_H, hCH⟩ := hCH_ex
  intro ⟨t₀, x₀⟩ htx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hCH_nn : 0 ≤ max C_H 0 := le_max_right _ _
  set B_H : ℝ := (max C_H 0) ^ (5 / 6 : ℝ) + 1
  have hBH_pos : 0 < B_H := by positivity
  have htail_lim : Tendsto (fun R : ℕ => ∫ z in {z : R3 | (R : ℝ) ≤ ‖z‖}, ‖Kφ z‖ ^ 6) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _z : R3, (0 : ℝ) := by simp
    rw [h0]
    have heq_ind : ∀ R : ℕ, ∫ z in {z : R3 | (R : ℝ) ≤ ‖z‖}, ‖Kφ z‖ ^ 6 =
        ∫ z : R3, ({z : R3 | (R : ℝ) ≤ ‖z‖}).indicator (fun z => ‖Kφ z‖ ^ 6) z := fun R =>
      (integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)).symm
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖Kφ z‖ ^ 6)
      (fun R => (hKφ_L6.indicator (measurableSet_le measurable_const continuous_norm.measurable)).aestronglyMeasurable)
      hKφ_L6
      (fun R => Eventually.of_forall fun z => by
        by_cases hz : z ∈ {z : R3 | (R : ℝ) ≤ ‖z‖}
        · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hz, norm_zero]; positivity)
      (Eventually.of_forall fun z => by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR => ?_⟩)
        have hlt : ‖z‖ < (R : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hR)
        have hnm : z ∉ {z : R3 | (R : ℝ) ≤ ‖z‖} := not_le_of_gt hlt
        exact (Set.indicator_of_notMem hnm (fun z => ‖Kφ z‖ ^ 6)).symm)
  set η_tail : ℝ := (ε / (6 * M ^ (5 / 2 : ℝ) * B_H)) ^ 6
  have hη_pos : 0 < η_tail := by positivity
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htail_lim) η_tail hη_pos
  set R : ℝ := (R₀ : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  set boxZ : Set R3 := Metric.closedBall (0 : R3) R
  set boxY : Set R3 := Metric.closedBall (0 : R3) (‖x₀‖ + 1 + M⁻¹ * R)
  have hcomp_H : IsCompact (I ×ˢ boxY) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have huc_H := hcomp_H.uniformContinuousOn_of_continuous (hH_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
  set K1 : ℝ := (∫ z : R3, ‖Kφ z‖) + 1
  have hK1_pos : 0 < K1 := by have : 0 ≤ ∫ z : R3, ‖Kφ z‖ := integral_nonneg fun _ => norm_nonneg _; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc_H (ε / (3 * K1)) (by positivity)
  refine ⟨min 1 δ, lt_min one_pos hδ_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
  have htI : t ∈ I := htx.1
  have hdt : dist t t₀ < min 1 δ := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdx : ‖x - x₀‖ < min 1 δ := by simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right (dist t t₀) (dist x x₀)) hdist
  have hdx1 : ‖x - x₀‖ ≤ 1 := (hdx.trans_le (min_le_left _ _)).le
  have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_sub_le (x - x₀) (-x₀); simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this; linarith
  rw [dist_eq_norm]
  have hint_f : ∀ (s1 : ℝ) (w : R3), Integrable (fun z : R3 => Kφ z * (H s1 : R3 → ℂ) (w - M⁻¹ • z)) volume := fun s1 w => by
    obtain ⟨C, hC⟩ := (H s1).decay' 0 0
    have hC' : ∀ y : R3, ‖(H s1 : R3 → ℂ) y‖ ≤ C := fun y => by
      have h := hC y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
    refine (hKφ_L1.const_mul (max C 0)).mono'
      ((hKφ_cont.mul ((H s1).continuous.comp (continuous_const.sub (continuous_const_smul M⁻¹)))).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hC' (w - M⁻¹ • z)).trans (le_max_left _ _)) (norm_nonneg _))
  rw [← integral_sub (hint_f t x) (hint_f t₀ x₀)]
  have hsplit : ‖∫ z : R3, (Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z))‖ ≤
      (∫ z in boxZ, ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) +
      (∫ z in boxZᶜ, ‖Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z)‖) +
      (∫ z in boxZᶜ, ‖Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) := by
    have hdiff_int := ((hint_f t x).sub (hint_f t₀ x₀)).norm
    calc ‖∫ z : R3, (Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z))‖
        ≤ ∫ z : R3, ‖Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖ := norm_integral_le_integral_norm _
      _ = (∫ z in boxZ, ‖Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) +
          (∫ z in boxZᶜ, ‖Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) :=
          (integral_add_compl measurableSet_closedBall hdiff_int).symm
      _ ≤ _ := by
          rw [add_assoc]
          refine add_le_add ?_ ?_
          · refine le_of_eq (setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_)
            rw [← mul_sub, norm_mul]
          · rw [← integral_add (hint_f t x).norm.integrableOn (hint_f t₀ x₀).norm.integrableOn]
            exact integral_mono hdiff_int.integrableOn ((hint_f t x).norm.integrableOn.add (hint_f t₀ x₀).norm.integrableOn) fun z => norm_sub_le _ _
  have hbox_le : ∫ z in boxZ, ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖ ≤ ε / 3 := by
    have hpt : ∀ z ∈ boxZ, ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖ ≤ ‖Kφ z‖ * (ε / (3 * K1)) := fun z hz => by
      have hz_le : ‖z‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
      have h1 : x - M⁻¹ • z ∈ boxY := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x - M⁻¹ • z‖ ≤ ‖x‖ + ‖M⁻¹ • z‖ := norm_sub_le _ _
          _ = ‖x‖ + M⁻¹ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          _ ≤ ‖x₀‖ + 1 + M⁻¹ * R := by nlinarith [inv_pos.mpr hM_pos]
      have h2 : x₀ - M⁻¹ • z ∈ boxY := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x₀ - M⁻¹ • z‖ ≤ ‖x₀‖ + ‖M⁻¹ • z‖ := norm_sub_le _ _
          _ = ‖x₀‖ + M⁻¹ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          _ ≤ ‖x₀‖ + 1 + M⁻¹ * R := by nlinarith [inv_pos.mpr hM_pos]
      have hd_lt : dist (t, x - M⁻¹ • z) (t₀, x₀ - M⁻¹ • z) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdt.trans_le (min_le_right _ _), ?_⟩
        rw [dist_eq_norm, show (x - M⁻¹ • z) - (x₀ - M⁻¹ • z) = x - x₀ by abel]
        exact hdx.trans_le (min_le_right _ _)
      have hHlt : ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖ < ε / (3 * K1) := by
        simpa [dist_eq_norm] using hδ (t, x - M⁻¹ • z) ⟨htI, h1⟩ (t₀, x₀ - M⁻¹ • z) ⟨htx₀.1, h2⟩ hd_lt
      exact mul_le_mul_of_nonneg_left hHlt.le (norm_nonneg _)
    have hint_lhs : IntegrableOn (fun z : R3 => ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) boxZ volume :=
      (hKφ_cont.norm.mul (((H t).continuous.comp (continuous_const.sub (continuous_const_smul M⁻¹))).sub
        ((H t₀).continuous.comp (continuous_const.sub (continuous_const_smul M⁻¹)))).norm).continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) R)
    calc ∫ z in boxZ, ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖
        ≤ ∫ z in boxZ, ‖Kφ z‖ * (ε / (3 * K1)) := setIntegral_mono_on hint_lhs (hKφ_L1.mul_const _).integrableOn measurableSet_closedBall hpt
      _ = (∫ z in boxZ, ‖Kφ z‖) * (ε / (3 * K1)) := integral_mul_const _ _
      _ ≤ (∫ z : R3, ‖Kφ z‖) * (ε / (3 * K1)) :=
          mul_le_mul_of_nonneg_right (setIntegral_le_integral hKφ_L1 (ae_of_all _ fun _ => norm_nonneg _)) (by positivity)
      _ ≤ K1 * (ε / (3 * K1)) := mul_le_mul_of_nonneg_right (by dsimp only [K1]; linarith) (by positivity)
      _ = ε / 3 := by field_simp [hK1_pos.ne']
  have htail_bd : ∀ (s1 : ℝ) (w : R3), s1 ∈ I →
      ∫ z in boxZᶜ, ‖Kφ z * (H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ ≤ ε / 6 := fun s1 w hs1 => by
    have hconj : Real.HolderConjugate 6 (6 / 5 : ℝ) := by rw [Real.holderConjugate_iff]; constructor <;> norm_num
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict boxZᶜ) hconj
      hKφ_cont.enorm.aemeasurable
      ((H s1).continuous.comp ((continuous_const (y := w)).sub (continuous_const_smul M⁻¹))).enorm.aemeasurable
    have hK_tail : (∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ ENNReal.ofReal (η_tail ^ (1 / 6 : ℝ)) := by
      have hsub : boxZᶜ ⊆ {z : R3 | (R₀ : ℝ) ≤ ‖z‖} := fun z hz => by
        by_contra hlt; simp only [Set.mem_setOf_eq, not_le] at hlt
        exact hz (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; dsimp only [R]; linarith))
      have h1 : ∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ ^ (6 : ℝ) ≤ ENNReal.ofReal η_tail := by
        calc ∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ ^ (6 : ℝ)
            ≤ ∫⁻ z in {z : R3 | (R₀ : ℝ) ≤ ‖z‖}, ‖Kφ z‖ₑ ^ (6 : ℝ) := lintegral_mono_set hsub
          _ = ENNReal.ofReal (∫ z in {z : R3 | (R₀ : ℝ) ≤ ‖z‖}, ‖Kφ z‖ ^ 6) := by
              rw [ofReal_integral_eq_lintegral_ofReal hKφ_L6.integrableOn (ae_of_all _ fun _ => by positivity)]
              refine lintegral_congr fun z => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
          _ ≤ ENNReal.ofReal η_tail := ENNReal.ofReal_le_ofReal (by
              have h := hR₀ R₀ le_rfl
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_le measurable_const continuous_norm.measurable) fun _ _ => by positivity)] at h
              exact h.le)
      calc (∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
          ≤ (ENNReal.ofReal η_tail) ^ (1 / 6 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
        _ = ENNReal.ofReal (η_tail ^ (1 / 6 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hη_pos.le (by norm_num)
    have hH_65 : (∫⁻ z in boxZᶜ, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) ≤
        ENNReal.ofReal (M ^ (5 / 2 : ℝ) * B_H) := by
      have hint_H := schwartz_integrable_norm_rpow (H s1) (by norm_num : (1 : ℝ) ≤ 6 / 5)
      have hch : ∫ z : R3, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ ^ (6 / 5 : ℝ) = M ^ 3 * ∫ y : R3, ‖(H s1 : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) := by
        have h1 := Measure.integral_comp_smul volume (fun y : R3 => ‖(H s1 : R3 → ℂ) (w - y)‖ ^ (6 / 5 : ℝ)) M⁻¹
        have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
        rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hM_pos 3), smul_eq_mul] at h1
        rw [h1, integral_sub_left_eq_self (fun y : R3 => ‖(H s1 : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) volume w]
      have hint_Hw : Integrable (fun z : R3 => ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ ^ (6 / 5 : ℝ)) volume :=
        (hint_H.comp_sub_left w).comp_smul (inv_ne_zero hM_pos.ne')
      have h1 : ∫⁻ z in boxZᶜ, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ ^ (6 / 5 : ℝ) ≤ ENNReal.ofReal (M ^ 3 * max C_H 0) := by
        calc ∫⁻ z in boxZᶜ, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ ^ (6 / 5 : ℝ)
            ≤ ∫⁻ z : R3, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ ^ (6 / 5 : ℝ) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (∫ z : R3, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ ^ (6 / 5 : ℝ)) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_Hw (ae_of_all _ fun _ => by positivity)]
              refine lintegral_congr fun z => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          _ = ENNReal.ofReal (M ^ 3 * ∫ y : R3, ‖(H s1 : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := by rw [hch]
          _ ≤ ENNReal.ofReal (M ^ 3 * max C_H 0) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hCH s1 hs1).trans (le_max_left _ _)) (by positivity))
      calc (∫⁻ z in boxZᶜ, ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ))
          ≤ (ENNReal.ofReal (M ^ 3 * max C_H 0)) ^ (5 / 6 : ℝ) := by
            rw [show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num]; exact ENNReal.rpow_le_rpow h1 (by norm_num)
        _ = ENNReal.ofReal ((M ^ 3 * max C_H 0) ^ (5 / 6 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ ≤ ENNReal.ofReal (M ^ (5 / 2 : ℝ) * B_H) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.mul_rpow (by positivity) hCH_nn, ← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le,
              show (3 : ℕ) * (5 / 6 : ℝ) = 5 / 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (by dsimp only [B_H]; linarith) (by positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 6),
      ofReal_integral_eq_lintegral_ofReal (hint_f s1 w).norm.integrableOn (ae_of_all _ fun _ => norm_nonneg _)]
    have hrew_l : ∫⁻ z in boxZᶜ, ENNReal.ofReal ‖Kφ z * (H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ =
        ∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ * ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ := by
      refine lintegral_congr fun z => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    rw [hrew_l]
    calc ∫⁻ z in boxZᶜ, ‖Kφ z‖ₑ * ‖(H s1 : R3 → ℂ) (w - M⁻¹ • z)‖ₑ
        ≤ ENNReal.ofReal (η_tail ^ (1 / 6 : ℝ)) * ENNReal.ofReal (M ^ (5 / 2 : ℝ) * B_H) := hhold.trans (mul_le_mul' hK_tail hH_65)
      _ = ENNReal.ofReal (η_tail ^ (1 / 6 : ℝ) * (M ^ (5 / 2 : ℝ) * B_H)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (ε / 6) := by
          congr 1; dsimp only [η_tail]
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity), show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
          have hM52 : M ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
          field_simp [hM52, hBH_pos.ne']
  calc ‖∫ z : R3, (Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z) - Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z))‖
      ≤ (∫ z in boxZ, ‖Kφ z‖ * ‖(H t : R3 → ℂ) (x - M⁻¹ • z) - (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) +
        (∫ z in boxZᶜ, ‖Kφ z * (H t : R3 → ℂ) (x - M⁻¹ • z)‖) +
        (∫ z in boxZᶜ, ‖Kφ z * (H t₀ : R3 → ℂ) (x₀ - M⁻¹ • z)‖) := hsplit
    _ ≤ ε / 3 + ε / 6 + ε / 6 := add_le_add (add_le_add hbox_le (htail_bd t x htI)) (htail_bd t₀ x₀ htx₀.1)
    _ < ε := by linarith only [hε]

private lemma P_leS_cont_of_L65_bd {a b M : ℝ} (hM_pos : 0 < M)
    (H : ℝ → SchwartzMap R3 ℂ)
    (hH_cont : ContinuousOn (fun p : ℝ × R3 => (H p.1 : R3 → ℂ) p.2) (Icc a b ×ˢ univ))
    (hCH_ex : ∃ C_H : ℝ, ∀ t ∈ Icc a b, ∫ x : R3, ‖(H t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) ≤ C_H) :
    ContinuousOn (fun p : ℝ × R3 => (P_leS M hM_pos (H p.1) : R3 → ℂ) p.2) (Icc a b ×ˢ univ) := by
  obtain ⟨hKφ_cont, hKφ_L1, hKφ_L6⟩ := Kφ_props
  exact (conv_cont_of_L65_bd hM_pos _ hKφ_cont hKφ_L1 hKφ_L6 H hH_cont hCH_ex).congr fun p _ =>
    P_leS_eq_rescaled_conv hM_pos (H p.1) p.2

set_option maxHeartbeats 2400000 in
theorem main : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro E hE C_L hCL
  -- Explicit constant C_S depending only on E and C_L
  set K_G : ℝ := ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2 *
      (C_4infty * (3 * E) * C_L)
  set K_F : ℝ := ((1 + C_Kφ) * 40 * 8 * ((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2 * (2 * C_para * (3 * E))) ^ 2 * C_L
  set C_S : ℝ := max (6 * E) (max K_G K_F) + 1
  have hCS_pos : 0 < C_S := by
    have : 0 < 6 * E := by positivity
    linarith [le_max_left (6 * E) (max K_G K_F)]
  refine ⟨C_S, hCS_pos, ?_⟩
  intro l hl s a b hla hab hbl K hK hE0 hEcon n hA hM
  set I : Set ℝ := Icc a b
  set M : ℝ := (2 : ℝ) ^ n
  have hM_pos : 0 < M := by positivity
  classical
  let uS : ℝ → SchwartzMap R3 ℂ := fun t => if ht : t ∈ Icc (-l) l then (s.schwartz t ht).choose else 0
  have huS_eq : ∀ t ∈ Icc (-l) l, s.u t = (uS t : R3 → ℂ) := fun t ht => by
    dsimp only [uS]; rw [dif_pos ht]; exact (s.schwartz t ht).choose_spec
  have hI_sub : I ⊆ Icc (-l) l := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgrad_bd : ∀ t ∈ Icc (-l) l, ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E := fun t ht => by
    have he := hEcon t ht
    have he_le : energy (s.u t) ≤ (6 / 5) * E := he.le.trans hE0
    rw [huS_eq t ht] at he_le
    unfold energy at he_le
    have hkin_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
      (integrable_finset_sum Finset.univ fun j _ =>
        (schwartz_integrable_pow (schwartzPdc j (uS t)) 2 (by norm_num)).congr
          (Eventually.of_forall fun x => by dsimp only [schwartzPdc]; rfl)).const_mul _
    have hpot_int : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(uS t : R3 → ℂ) x‖ ^ 6) volume :=
      (schwartz_integrable_pow (uS t) 6 (by norm_num)).const_mul _
    rw [integral_add hkin_int hpot_int, integral_const_mul, integral_finset_sum Finset.univ (fun j _ =>
      (schwartz_integrable_pow (schwartzPdc j (uS t)) 2 (by norm_num)).congr
        (Eventually.of_forall fun x => by dsimp only [schwartzPdc]; rfl))] at he_le
    have hpot_nn : 0 ≤ ∫ x : R3, (1 / 6 : ℝ) * ‖(uS t : R3 → ℂ) x‖ ^ 6 := integral_nonneg fun _ => by positivity
    linarith
  have hL6_bd : ∀ t ∈ Icc (-l) l, ∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6 ≤ 8 * E := fun t ht => by
    have he_le : energy (s.u t) ≤ (6 / 5) * E := (hEcon t ht).le.trans hE0
    rw [huS_eq t ht] at he_le
    unfold energy at he_le
    have hkin_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
      (integrable_finset_sum Finset.univ fun j _ =>
        (schwartz_integrable_pow (schwartzPdc j (uS t)) 2 (by norm_num)).congr
          (Eventually.of_forall fun x => by dsimp only [schwartzPdc]; rfl)).const_mul _
    have hpot_int : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(uS t : R3 → ℂ) x‖ ^ 6) volume :=
      (schwartz_integrable_pow (uS t) 6 (by norm_num)).const_mul _
    rw [integral_add hkin_int hpot_int, integral_const_mul, integral_const_mul] at he_le
    have hkin_nn : 0 ≤ ∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 j)‖ ^ 2 :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  -- Define uL, uH, G0, G, F as SchwartzMaps
  let uLS : ℝ → SchwartzMap R3 ℂ := fun t => P_leS M hM_pos (uS t)
  let uHS : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS M hM_pos (uS t)
  let G0S : ℝ → SchwartzMap R3 ℂ := fun t => G0_schwartz (uLS t) (uHS t)
  let F0S : ℝ → SchwartzMap R3 ℂ := fun t => quinticS (uS t) - G0S t
  let GS : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS M hM_pos (G0S t)
  let FS : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS M hM_pos (F0S t)
  let F : ℝ → R3 → ℂ := fun t x => (FS t : R3 → ℂ) x
  have hFS_eq : ∀ t ∈ I, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs := fun t _ => ⟨FS t, rfl⟩
  have hG_eq : ∀ t ∈ I, ∀ x : R3,
      fourierInv (fun ξ => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
        fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x = (GS t : R3 → ℂ) x := fun t ht x => by
    have h1 : (fun y : R3 => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) = (quinticS (uS t) : R3 → ℂ) := by
      ext y; rw [huS_eq t (hI_sub ht), quinticS_apply]
    rw [h1, ← P_gtS_eq_fourierInv hM_pos (quinticS (uS t))]
    have hlin : (P_gtS M hM_pos (quinticS (uS t)) : R3 → ℂ) x - (FS t : R3 → ℂ) x = (GS t : R3 → ℂ) x := by
      have hadd : (FS t : R3 → ℂ) x + (GS t : R3 → ℂ) x = (P_gtS M hM_pos (quinticS (uS t)) : R3 → ℂ) x := by
        have hS : FS t + GS t = P_gtS M hM_pos (quinticS (uS t)) := by
          dsimp only [FS, GS, F0S]
          rw [← P_gtS_add, sub_add_cancel]
        rw [← hS]; rfl
      exact sub_eq_of_eq_add' hadd.symm
    exact hlin
  -- Joint continuity of uLS, uHS, G0S, F0S, GS, FS on I ×ˢ univ
  have hu_jcont : ContinuousOn (fun p : ℝ × R3 => (uS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := by
    refine (s.smooth.continuousOn.mono (Set.prod_mono_left hI_sub)).congr fun p hp => ?_
    exact (congrFun (huS_eq p.1 (hI_sub hp.1)) p.2).symm
  have huL_jcont : ContinuousOn (fun p : ℝ × R3 => (uLS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    P_leS_joint_continuousOn_L6 hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) (fun _ => M) (fun _ => hM_pos) continuousOn_const
  have huH_jcont : ContinuousOn (fun p : ℝ × R3 => (uHS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := by
    refine (hu_jcont.sub huL_jcont).congr fun p _ => ?_
    have := P_leS_add_P_gtS hM_pos (uS p.1) p.2
    dsimp only [Pi.sub_apply, uLS, uHS]
    exact (sub_eq_of_eq_add' this.symm).symm
  have hG0_jcont : ContinuousOn (fun p : ℝ × R3 => (G0S p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := by
    have heq : ∀ p ∈ I ×ˢ (univ : Set R3), (G0S p.1 : R3 → ℂ) p.2 =
        ((‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 4 : ℝ) : ℂ) * (uLS p.1 : R3 → ℂ) p.2 +
        3 * ((‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 4 : ℝ) : ℂ) * (uHS p.1 : R3 → ℂ) p.2 +
        2 * ((‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 2 : ℝ) : ℂ) * ((uLS p.1 : R3 → ℂ) p.2) ^ 2 * starRingEnd ℂ ((uHS p.1 : R3 → ℂ) p.2) :=
      fun p _ => G0_schwartz_apply (uLS p.1) (uHS p.1) p.2
    refine ContinuousOn.congr ?_ heq
    have hL4 : ContinuousOn (fun p : ℝ × R3 => ((‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 4 : ℝ) : ℂ)) (I ×ˢ univ) :=
      Complex.continuous_ofReal.comp_continuousOn (huL_jcont.norm.pow 4)
    have hL2 : ContinuousOn (fun p : ℝ × R3 => ((‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 2 : ℝ) : ℂ)) (I ×ˢ univ) :=
      Complex.continuous_ofReal.comp_continuousOn (huL_jcont.norm.pow 2)
    exact ((hL4.mul huL_jcont).add ((continuousOn_const.mul hL4).mul huH_jcont)).add
      (((continuousOn_const.mul hL2).mul (huL_jcont.pow 2)).mul (Complex.continuous_conj.comp_continuousOn huH_jcont))
  have hP_le_cont_of_L1_cont := P_leS_cont_of_L65_bd hM_pos (a := a) (b := b)
  -- Uniform L^{6/5} bounds for quinticS (uS t) and G0S t on I (to apply hP_le_cont_of_L1_cont!)
  have hquint_L65_bd : ∃ C_q : ℝ, ∀ t ∈ I, ∫ x : R3, ‖(quinticS (uS t) : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) ≤ C_q := by
    refine ⟨8 * E, fun t ht => ?_⟩
    have hpt : ∀ x : R3, ‖(quinticS (uS t) : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) = ‖(uS t : R3 → ℂ) x‖ ^ 6 := fun x => by
      rw [quinticS_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show ‖(uS t : R3 → ℂ) x‖ ^ 4 * ‖(uS t : R3 → ℂ) x‖ = ‖(uS t : R3 → ℂ) x‖ ^ 5 by ring,
        ← Real.rpow_natCast _ 5, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    simp_rw [hpt]; exact hL6_bd t (hI_sub ht)
  have hG0_L65_bd : ∃ C_g : ℝ, ∀ t ∈ I, ∫ x : R3, ‖(G0S t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) ≤ C_g := by
    refine ⟨(6 * (2 * C_Kφ + 1) ^ 5) ^ (6 / 5 : ℝ) * (8 * E), fun t ht => ?_⟩
    have hpt : ∀ x : R3, ‖(G0S t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) ≤
        6 ^ (6 / 5 : ℝ) * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 := fun x => by
      have h1 : ‖(G0S t : R3 → ℂ) x‖ ≤ 6 * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 5 := by
        rw [G0_schwartz_apply]
        set a := ‖(uLS t : R3 → ℂ) x‖; set b := ‖(uHS t : R3 → ℂ) x‖
        have hsum6_eq : (a + b) ^ 5 + 3 * (a + b) ^ 5 + 2 * (a + b) ^ 5 = 6 * (a + b) ^ 5 := by ring
        rw [← hsum6_eq]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ a ^ 4)]
          have : a ^ 4 * a ≤ (a + b) ^ 5 := by
            rw [← pow_succ]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ((uHS t : R3 → ℂ) x)]) 5
          exact this
        · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ a ^ 4)]
          have : a ^ 4 * b ≤ (a + b) ^ 5 := by
            have hle1 : a ^ 4 ≤ (a + b) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ((uHS t : R3 → ℂ) x)]) 4
            have hle2 : b ≤ a + b := by linarith [norm_nonneg ((uLS t : R3 → ℂ) x)]
            have := mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
            rwa [← pow_succ] at this
          linarith
        · simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a), RCLike.norm_conj]
          have : a ^ 2 * a ^ 2 * b ≤ (a + b) ^ 5 := by
            have hle1 : a ^ 4 ≤ (a + b) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ((uHS t : R3 → ℂ) x)]) 4
            have hle2 : b ≤ a + b := by linarith [norm_nonneg ((uLS t : R3 → ℂ) x)]
            calc a ^ 2 * a ^ 2 * b = a ^ 4 * b := by ring
              _ ≤ (a + b) ^ 4 * (a + b) := mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
              _ = (a + b) ^ 5 := by ring
          linarith
      calc ‖(G0S t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)
          ≤ (6 * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 5) ^ (6 / 5 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
        _ = 6 ^ (6 / 5 : ℝ) * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]; norm_num
    have hsum6 : ∫ x : R3, (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 ≤ (2 * C_Kφ + 1) ^ 6 * (8 * E) := by
      have hL6_lo : (∫ x : R3, ‖(uLS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ C_Kφ * (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
        have hb := bernstein_P_le_Lp hM_pos (by norm_num : (1 : ℝ) ≤ 6) (uS t)
        have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [Real.mul_rpow (Real.rpow_nonneg C_Kφ_nonneg _) (integral_nonneg fun _ => by positivity),
          ← Real.rpow_mul C_Kφ_nonneg, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        simpa [uLS] using h1
      have hL6_hi : (∫ x : R3, ‖(uHS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (1 + C_Kφ) * (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
        have htri : (∫⁻ x : R3, ‖(uHS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
            (∫⁻ x : R3, ‖(uS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          have h1 : ∀ x, ‖(uHS t : R3 → ℂ) x‖ₑ ≤ ‖(uS t : R3 → ℂ) x‖ₑ + ‖(uLS t : R3 → ℂ) x‖ₑ := fun x => by
            have heq : (uHS t : R3 → ℂ) x = (uS t : R3 → ℂ) x - (uLS t : R3 → ℂ) x := by
              have := P_leS_add_P_gtS hM_pos (uS t) x; linear_combination this
            rw [heq]; exact enorm_sub_le
          exact (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h1 x) (by norm_num)) (by norm_num)).trans
            (ENNReal.lintegral_Lp_add_le (uS t).continuous.enorm.aemeasurable (uLS t).continuous.enorm.aemeasurable (by norm_num))
        have hconv_lp : ∀ f : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
            ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) := fun f => by
          rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
            ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_pow f 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
          congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
        rw [hconv_lp, hconv_lp, hconv_lp, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at htri
        linarith
      have hmink : (∫⁻ x : R3, (‖(uLS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          (∫⁻ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, ‖(uHS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
        ENNReal.lintegral_Lp_add_le (uLS t).continuous.enorm.aemeasurable (uHS t).continuous.enorm.aemeasurable (by norm_num)
      have hint_sum : Integrable (fun x : R3 => (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) volume := by
        refine (((schwartz_integrable_pow (uLS t) 6 (by norm_num)).add (schwartz_integrable_pow (uHS t) 6 (by norm_num))).const_mul 64).mono'
          (((uLS t).continuous.norm.add (uHS t).continuous.norm).pow 6).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            dsimp only [Pi.add_apply]
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 ≤ (2 * max ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖) ^ 6 :=
              pow_le_pow_left₀ (by positivity) (by linarith [le_max_left ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖, le_max_right ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖]) 6
            rw [mul_pow] at h1
            rcases le_total ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖ with h | h
            · rw [max_eq_right h] at h1; linarith [pow_nonneg (norm_nonneg ((uLS t : R3 → ℂ) x)) 6]
            · rw [max_eq_left h] at h1; linarith [pow_nonneg (norm_nonneg ((uHS t : R3 → ℂ) x)) 6])
      have hlhs_eq : (∫⁻ x : R3, (‖(uLS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
          ENNReal.ofReal ((∫ x : R3, (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) ^ (1 / 6 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun _ => by positivity)]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]; norm_cast
      have hconv_lp : ∀ f : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
          ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) := fun f => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
          ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_pow f 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
      rw [hlhs_eq, hconv_lp, hconv_lp, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmink
      have hbd6 : (∫ x : R3, (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) ^ (1 / 6 : ℝ) ≤
          (2 * C_Kφ + 1) * (8 * E) ^ (1 / 6 : ℝ) := by
        have h1 : (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (8 * E) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hL6_bd t (hI_sub ht)) (by norm_num)
        nlinarith [C_Kφ_nonneg]
      have hpow6 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hbd6 6
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
        show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_one, mul_pow,
        ← Real.rpow_natCast ((8 * E) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul (by positivity),
        show (1 / 6 : ℝ) * (6 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow6
      exact hpow6
    have hint_sum : Integrable (fun x : R3 => (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) volume := by
      refine (((schwartz_integrable_pow (uLS t) 6 (by norm_num)).add (schwartz_integrable_pow (uHS t) 6 (by norm_num))).const_mul 64).mono'
        (((uLS t).continuous.norm.add (uHS t).continuous.norm).pow 6).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
          have h1 : (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 ≤ (2 * max ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖) ^ 6 :=
            pow_le_pow_left₀ (by positivity) (by linarith [le_max_left ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖, le_max_right ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖]) 6
          rw [mul_pow] at h1
          rcases le_total ‖(uLS t : R3 → ℂ) x‖ ‖(uHS t : R3 → ℂ) x‖ with h | h
          · rw [max_eq_right h] at h1; linarith [pow_nonneg (norm_nonneg ((uLS t : R3 → ℂ) x)) 6]
          · rw [max_eq_left h] at h1; linarith [pow_nonneg (norm_nonneg ((uHS t : R3 → ℂ) x)) 6])
    calc ∫ x : R3, ‖(G0S t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)
        ≤ ∫ x : R3, 6 ^ (6 / 5 : ℝ) * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 :=
          integral_mono (schwartz_integrable_norm_rpow (G0S t) (by norm_num)) (hint_sum.const_mul _) hpt
      _ = 6 ^ (6 / 5 : ℝ) * ∫ x : R3, (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6 := integral_const_mul _ _
      _ ≤ 6 ^ (6 / 5 : ℝ) * ((2 * C_Kφ + 1) ^ 6 * (8 * E)) := mul_le_mul_of_nonneg_left hsum6 (by positivity)
      _ = (6 * (2 * C_Kφ + 1) ^ 5) ^ (6 / 5 : ℝ) * (8 * E) := by
          have hCK : 0 ≤ 2 * C_Kφ + 1 := by linarith [C_Kφ_nonneg]
          rw [Real.mul_rpow (by norm_num) (pow_nonneg hCK 5), ← Real.rpow_natCast _ 5, ← Real.rpow_mul hCK]
          norm_num [Real.rpow_natCast]; ring
  have hquint_jcont : ContinuousOn (fun p : ℝ × R3 => (quinticS (uS p.1) : R3 → ℂ) p.2) (I ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p _ => quinticS_apply (uS p.1) p.2)
    exact (Complex.continuous_ofReal.comp_continuousOn (hu_jcont.norm.pow 4)).mul hu_jcont
  have hGS_jcont : ContinuousOn (fun p : ℝ × R3 => (GS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := by
    have hPle := hP_le_cont_of_L1_cont G0S hG0_jcont hG0_L65_bd
    refine (hG0_jcont.sub hPle).congr fun p _ => ?_
    have := P_leS_add_P_gtS hM_pos (G0S p.1) p.2
    dsimp only [Pi.sub_apply, GS]
    exact (sub_eq_of_eq_add' this.symm).symm
  have hF_jcont : ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (I ×ˢ univ) := by
    have hPle := hP_le_cont_of_L1_cont (fun t => quinticS (uS t)) hquint_jcont hquint_L65_bd
    have hPgt_q : ContinuousOn (fun p : ℝ × R3 => (P_gtS M hM_pos (quinticS (uS p.1)) : R3 → ℂ) p.2) (I ×ˢ univ) := by
      refine (hquint_jcont.sub hPle).congr fun p _ => ?_
      have := P_leS_add_P_gtS hM_pos (quinticS (uS p.1)) p.2
      dsimp only [Pi.sub_apply]
      exact (sub_eq_of_eq_add' this.symm).symm
    refine (hPgt_q.sub hGS_jcont).congr fun p hp => ?_
    have hS : FS p.1 = P_gtS M hM_pos (quinticS (uS p.1)) - GS p.1 := by
      ext y; have h := hG_eq p.1 hp.1 y
      have h1 : (fun z : R3 => ((‖s.u p.1 z‖ ^ 4 : ℝ) : ℂ) * s.u p.1 z) = (quinticS (uS p.1) : R3 → ℂ) := by
        ext z; rw [huS_eq p.1 (hI_sub hp.1), quinticS_apply]
      rw [h1, ← P_gtS_eq_fourierInv hM_pos (quinticS (uS p.1))] at h
      simp only [SchwartzMap.sub_apply]; dsimp only [F] at h; linear_combination -h
    dsimp only [F]; rw [hS]; rfl
  -- Bound 5: High-frequency L² at a and b
  have hL2_ab : (∫ x : R3, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u a) ξ) x‖ ^ 2) +
      (∫ x : R3, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u b) ξ) x‖ ^ 2) ≤
      C_S * M ^ (-2 : ℤ) := by
    have ha_l : a ∈ Icc (-l) l := ⟨hla, by linarith⟩
    have hb_l : b ∈ Icc (-l) l := ⟨by linarith, hbl⟩
    have h1 := high_freq_L2_le_energy hE n (uS a) (hgrad_bd a ha_l)
    have h2 := high_freq_L2_le_energy hE n (uS b) (hgrad_bd b hb_l)
    rw [huS_eq a ha_l, huS_eq b hb_l, ← P_gtS_eq_fourierInv hM_pos (uS a), ← P_gtS_eq_fourierInv hM_pos (uS b)]
    have h6E : 6 * E ≤ C_S := (le_max_left _ _).trans (by dsimp only [C_S]; linarith)
    calc (∫ x : R3, ‖(P_gtS M hM_pos (uS a) : R3 → ℂ) x‖ ^ 2) + (∫ x : R3, ‖(P_gtS M hM_pos (uS b) : R3 → ℂ) x‖ ^ 2)
        ≤ 3 * E * M ^ (-2 : ℤ) + 3 * E * M ^ (-2 : ℤ) := add_le_add h1 h2
      _ = 6 * E * M ^ (-2 : ℤ) := by ring
      _ ≤ C_S * M ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right h6E (by positivity)
  -- Bound 6: L²_t L^{6/5}_x bound on G via bernstein_P_gt_L65_from_grad + lemma_L4_Linfty_P_le!
  have hG_lint_le : ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
      ENNReal.ofReal (C_S * M * (M ^ (-3 : ℤ) + K)) := by
    -- Pointwise bound at each t ∈ I: (∫ ‖GS t‖^(6/5))^(5/3) ≤ ... * (⨆ x, ‖uLS t x‖)^4
    have hpt_G : ∀ t ∈ I, (∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
        M ^ (-2 : ℤ) * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2 *
          (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖) ^ 4 := by
      intro t ht
      have hbern := bernstein_P_gt_L65_from_grad n (G0S t)
      have hsup_bdd : BddAbove (Set.range fun x : R3 => ‖(uLS t : R3 → ℂ) x‖) := by
        obtain ⟨C, hC⟩ := (uLS t).decay' 0 0
        exact ⟨C, by rintro _ ⟨x, rfl⟩; have h := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h⟩
      set Uinf : ℝ := ⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖
      have hUinf_nn : 0 ≤ Uinf := le_trans (norm_nonneg _) (le_ciSup hsup_bdd (0 : R3))
      -- Bound each j-th derivative of G0S t in L^{6/5}
      have hj_bd : ∀ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
          30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E)) * Uinf ^ 2 := by
        intro j
        have hconj : Real.HolderConjugate (5 / 2 : ℝ) (5 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; constructor <;> norm_num
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
          (ENNReal.continuous_ofReal.comp ((((uLS t).continuous.norm.add (uHS t).continuous.norm).pow 2).rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)))).aemeasurable
          (ENNReal.continuous_ofReal.comp ((((schwartzPdc j (uLS t)).continuous.norm.add (schwartzPdc j (uHS t)).continuous.norm)).rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)))).aemeasurable
        -- Bound ‖fderiv (G0S t) x (e3 j)‖^(6/5) pointwise
        have hpt_j : ∀ x : R3, ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ) ≤
            (30 * Uinf ^ 2) ^ (6 / 5 : ℝ) *
              (((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2) ^ (6 / 5 : ℝ) *
               (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖) ^ (6 / 5 : ℝ)) := fun x => by
          have h1 := norm_fderiv_G0_schwartz_le (uLS t) (uHS t) x j
          have h2 : ‖(uLS t : R3 → ℂ) x‖ ≤ Uinf := le_ciSup hsup_bdd x
          have h3 : ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ≤
              (30 * Uinf ^ 2) * ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2 *
                (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖)) := by
            have hsq : ‖(uLS t : R3 → ℂ) x‖ ^ 2 ≤ Uinf ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
            refine h1.trans ?_
            have : 30 * ‖(uLS t : R3 → ℂ) x‖ ^ 2 ≤ 30 * Uinf ^ 2 := by linarith
            calc 30 * ‖(uLS t : R3 → ℂ) x‖ ^ 2 * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2 *
                  (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖)
                = (30 * ‖(uLS t : R3 → ℂ) x‖ ^ 2) * ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2 *
                  (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
          calc ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)
              ≤ ((30 * Uinf ^ 2) * ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2 *
                  (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖))) ^ (6 / 5 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) h3 (by norm_num)
            _ = (30 * Uinf ^ 2) ^ (6 / 5 : ℝ) *
                  (((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2) ^ (6 / 5 : ℝ) *
                   (‖fderiv ℝ (uLS t : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uHS t : R3 → ℂ) x (e3 j)‖) ^ (6 / 5 : ℝ)) := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
                congr 1
                exact Real.mul_rpow (by positivity) (by positivity)
        -- Bound the two factors in Hölder: L^6^2 and L^2
        have hfac1 : (∫⁻ x : R3, (ENNReal.ofReal (((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2) ^ (6 / 5 : ℝ))) ^ (5 / 2 : ℝ)) ^ (1 / (5 / 2 : ℝ)) ≤
            ENNReal.ofReal (((2 * C_Kφ + 1) ^ 6 * (8 * E)) ^ (2 / 5 : ℝ)) := by
          -- Wait: 2 * (6/5) * (5/2) = 6, and exponent outside is 2/5, then raised to 5/6 gives 1/3!
          have hpt1 : ∀ x : R3, (ENNReal.ofReal (((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2) ^ (6 / 5 : ℝ))) ^ (5 / 2 : ℝ) =
              ENNReal.ofReal ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) := fun x => by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← Real.rpow_mul (by positivity), show (6 / 5 : ℝ) * (5 / 2 : ℝ) = 3 by norm_num,
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
          simp_rw [hpt1]
          have hL6_lo : (∫ x : R3, ‖(uLS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ C_Kφ * (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
            have hb := bernstein_P_le_Lp hM_pos (by norm_num : (1 : ℝ) ≤ 6) (uS t)
            have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
            rw [Real.mul_rpow (Real.rpow_nonneg C_Kφ_nonneg _) (integral_nonneg fun _ => by positivity),
              ← Real.rpow_mul C_Kφ_nonneg, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
            simpa [uLS] using h1
          have hsum6_l : (∫⁻ x : R3, ENNReal.ofReal ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6)) ^ (1 / 6 : ℝ) ≤
              ENNReal.ofReal ((2 * C_Kφ + 1) * (8 * E) ^ (1 / 6 : ℝ)) := by
            have hpt_e : ∀ x, ENNReal.ofReal ((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 6) =
                (‖(uLS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (6 : ℝ) := fun x => by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]; norm_cast
            simp_rw [hpt_e]
            have hmink := ENNReal.lintegral_Lp_add_le (μ := volume) (uLS t).continuous.enorm.aemeasurable (uHS t).continuous.enorm.aemeasurable (by norm_num : (1 : ℝ) ≤ 6)
            have htri_hi : (∫⁻ x : R3, ‖(uHS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
                (∫⁻ x : R3, ‖(uS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
              have h1 : ∀ x, ‖(uHS t : R3 → ℂ) x‖ₑ ≤ ‖(uS t : R3 → ℂ) x‖ₑ + ‖(uLS t : R3 → ℂ) x‖ₑ := fun x => by
                have heq : (uHS t : R3 → ℂ) x = (uS t : R3 → ℂ) x - (uLS t : R3 → ℂ) x := by
                  have := P_leS_add_P_gtS hM_pos (uS t) x; linear_combination this
                rw [heq]; exact enorm_sub_le
              exact (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h1 x) (by norm_num)) (by norm_num)).trans
                (ENNReal.lintegral_Lp_add_le (uS t).continuous.enorm.aemeasurable (uLS t).continuous.enorm.aemeasurable (by norm_num))
            have hconv : ∀ f : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
                ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) := fun f => by
              rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
                ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_pow f 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
              congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
            refine (hmink.trans (add_le_add le_rfl htri_hi)).trans ?_
            rw [hconv, hconv, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hu6 : (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (8 * E) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hL6_bd t (hI_sub ht)) (by norm_num)
            nlinarith [C_Kφ_nonneg]
          have hCK : 0 ≤ 2 * C_Kφ + 1 := by linarith [C_Kφ_nonneg]
          have hpow := ENNReal.rpow_le_rpow hsum6_l (by norm_num : (0 : ℝ) ≤ 12 / 5)
          rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * (12 / 5 : ℝ) = 1 / (5 / 2 : ℝ) by norm_num,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hpow
          refine hpow.trans_eq ?_
          congr 1
          rw [Real.mul_rpow hCK (by positivity), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 * E),
            Real.mul_rpow (pow_nonneg hCK 6) (by positivity), ← Real.rpow_natCast (2 * C_Kφ + 1) 6,
            ← Real.rpow_mul hCK]
          norm_num
        have hfac2 : (∫⁻ x : R3, (ENNReal.ofReal ((‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ + ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖) ^ (6 / 5 : ℝ))) ^ (5 / 3 : ℝ)) ^ (1 / (5 / 3 : ℝ)) ≤
            ENNReal.ofReal ((2 * Real.sqrt (3 * E)) ^ (6 / 5 : ℝ)) := by
          have hpt2 : ∀ x : R3, (ENNReal.ofReal ((‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ + ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖) ^ (6 / 5 : ℝ))) ^ (5 / 3 : ℝ) =
              (‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ₑ + ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖ₑ) ^ (2 : ℝ) := fun x => by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← Real.rpow_mul (by positivity), show (6 / 5 : ℝ) * (5 / 3 : ℝ) = 2 by norm_num,
              ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          simp_rw [hpt2]
          have hmink := ENNReal.lintegral_Lp_add_le (μ := volume) (schwartzPdc j (uLS t)).continuous.enorm.aemeasurable
            (schwartzPdc j (uHS t)).continuous.enorm.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
          have hconv : ∀ f : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
              ENNReal.ofReal (Real.sqrt (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2)) := fun f => by
            rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
              ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_pow f 2 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
            congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
          have hL2_lo : ∫ x : R3, ‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ ^ 2 ≤ 3 * E :=
            (grad_L2_P_leS_le hM_pos j (uS t)).trans
              ((Finset.single_le_sum (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_bd t (hI_sub ht)))
          have hL2_hi : ∫ x : R3, ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖ ^ 2 ≤ 3 * E :=
            (grad_L2_P_gtS_le hM_pos j (uS t)).trans
              ((Finset.single_le_sum (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_bd t (hI_sub ht)))
          have hsum2 : (∫⁻ x : R3, (‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ₑ + ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (2 * Real.sqrt (3 * E)) := by
            refine hmink.trans ?_
            rw [hconv, hconv, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_le_sqrt hL2_lo, Real.sqrt_le_sqrt hL2_hi])
          have hpow := ENNReal.rpow_le_rpow hsum2 (by norm_num : (0 : ℝ) ≤ 6 / 5)
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (6 / 5 : ℝ) = 1 / (5 / 3 : ℝ) by norm_num,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hpow
          exact hpow
        have hint_dj : Integrable (fun x : R3 => ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) volume :=
          (schwartz_integrable_norm_rpow (schwartzPdc j (G0S t)) (by norm_num)).congr (Eventually.of_forall fun _ => rfl)
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hint_dj (ae_of_all _ fun _ => by positivity)]
        have hlint_le : ∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ≤
            ENNReal.ofReal ((30 * Uinf ^ 2) ^ (6 / 5 : ℝ)) *
              (ENNReal.ofReal (((2 * C_Kφ + 1) ^ 6 * (8 * E)) ^ (2 / 5 : ℝ)) * ENNReal.ofReal ((2 * Real.sqrt (3 * E)) ^ (6 / 5 : ℝ))) := by
          have h1 : ∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ≤
              ENNReal.ofReal ((30 * Uinf ^ 2) ^ (6 / 5 : ℝ)) *
                ∫⁻ x : R3, ENNReal.ofReal (((‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2) ^ (6 / 5 : ℝ)) *
                  ENNReal.ofReal ((‖(schwartzPdc j (uLS t) : R3 → ℂ) x‖ + ‖(schwartzPdc j (uHS t) : R3 → ℂ) x‖) ^ (6 / 5 : ℝ)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt_j x)
          exact h1.trans (mul_le_mul' le_rfl (hhold.trans (mul_le_mul' hfac1 hfac2)))
        calc (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ)
            ≤ (ENNReal.ofReal ((30 * Uinf ^ 2) ^ (6 / 5 : ℝ)) *
                (ENNReal.ofReal (((2 * C_Kφ + 1) ^ 6 * (8 * E)) ^ (2 / 5 : ℝ)) * ENNReal.ofReal ((2 * Real.sqrt (3 * E)) ^ (6 / 5 : ℝ)))) ^ (5 / 6 : ℝ) :=
              ENNReal.rpow_le_rpow hlint_le (by norm_num)
          _ = ENNReal.ofReal (30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E)) * Uinf ^ 2) := by
              have hCK : 0 ≤ 2 * C_Kφ + 1 := by linarith [C_Kφ_nonneg]
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
              congr 1
              have ha1 : ((30 * Uinf ^ 2) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) = 30 * Uinf ^ 2 := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
              have ha2 : (((2 * C_Kφ + 1) ^ 6 * (8 * E)) ^ (2 / 5 : ℝ)) ^ (5 / 6 : ℝ) = (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_mul (by positivity), show (2 / 5 : ℝ) * (5 / 6 : ℝ) = 1 / 3 by norm_num,
                  Real.mul_rpow (pow_nonneg hCK 6) (by positivity), ← Real.rpow_natCast (2 * C_Kφ + 1) 6,
                  ← Real.rpow_mul hCK]; norm_num
              have ha3 : ((2 * Real.sqrt (3 * E)) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) = 2 * Real.sqrt (3 * E) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
              rw [Real.mul_rpow (by positivity) (by positivity), ha1,
                Real.mul_rpow (by positivity) (by positivity), ha2, ha3]
              ring
      have hG_bd1 : (∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
          M⁻¹ * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) * Uinf ^ 2 := by
        have hsum3 : ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
            3 * (30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E)) * Uinf ^ 2) := by
          have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_bd j
          simpa using this
        calc (∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
            ≤ (C_Kinv * (2 * C_Kφ)) * M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (G0S t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := hbern
          _ ≤ (C_Kinv * (2 * C_Kφ)) * M⁻¹ * (3 * (30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E)) * Uinf ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum3 (mul_nonneg (mul_nonneg C_Kinv_nonneg (by linarith [C_Kφ_nonneg])) (by positivity))
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) hG_bd1 2
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
        show (5 / 6 : ℝ) * (2 : ℕ) = 5 / 3 by norm_num] at hsq
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, inv_pow, ← zpow_ofNat M 2, ← zpow_neg]; ring
    -- Integrate over t ∈ I using lemma_L4_Linfty_P_le!
    have hL4inf := lemma_L4_Linfty_P_le hab.le n uS (η := Real.sqrt (3 * E)) (A2 := C_L * (1 + M ^ 3 * K))
      (Real.sqrt_nonneg _) (by positivity)
      (fun t ht j => by
        rw [Real.sq_sqrt (by positivity)]
        exact (grad_L2_P_leS_le (by positivity) j (uS t)).trans
          ((Finset.single_le_sum (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_bd t (hI_sub ht))))
      (fun k _ j => P_dyS_grad_L6_continuousOn hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) k j)
      (fun m _ => by
        have hA' := hA (Finset.Ioc m n) (fun k hk => (Finset.mem_Ioc.mp hk).2)
        have heq_S : ∑ k ∈ Finset.Ioc m n, ∑ j : Fin 3, ∫ t in I, (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) =
            ∑ k ∈ Finset.Ioc m n, ∑ j : Fin 3, ∫ t in I, (∫ y : R3, ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ)) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          rw [huS_eq t (hI_sub ht), ← P_dyS_eq_fourierInv k (uS t)]
        rw [heq_S]; exact hA')
    rw [Real.sq_sqrt (by positivity)] at hL4inf
    have hsup_eq_e : ∀ t ∈ I, ENNReal.ofReal ((⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖) ^ 4) =
        (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (uS t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) := fun t _ => by
      obtain ⟨C, hC⟩ := (uLS t).decay' 0 0
      have hC' : ∀ y : R3, ‖(uLS t : R3 → ℂ) y‖ ≤ C := fun y => by
        have h := hC y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
      have hbdd : BddAbove (Set.range fun x : R3 => ‖(uLS t : R3 → ℂ) x‖) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC' x⟩
      have hnn : 0 ≤ ⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ := le_trans (norm_nonneg _) (le_ciSup hbdd (0 : R3))
      rw [← Real.rpow_natCast _ 4, ← ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
      congr 1
      refine le_antisymm ?_ (iSup_le fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd x))
      rw [ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun x => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC' x)))]
      refine ciSup_le fun x => ?_
      have hle : ‖(uLS t : R3 → ℂ) x‖ₑ ≤ ⨆ y : R3, ‖(uLS t : R3 → ℂ) y‖ₑ := le_iSup (fun y => ‖(uLS t : R3 → ℂ) y‖ₑ) x
      have hfin : (⨆ y : R3, ‖(uLS t : R3 → ℂ) y‖ₑ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun y => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC' y))
      have h1 := ENNReal.toReal_mono hfin hle
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    have hKG_le : K_G ≤ C_S := ((le_max_left K_G K_F).trans (le_max_right (6 * E) _)).trans (by dsimp only [C_S]; linarith)
    calc ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))
        ≤ ∫⁻ t in I, ENNReal.ofReal (M ^ (-2 : ℤ) * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2) *
            (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (uS t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← hsup_eq_e t ht, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_G t ht)
      _ = ENNReal.ofReal (M ^ (-2 : ℤ) * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2) *
            ∫⁻ t in I, (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (uS t) : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ (-2 : ℤ) * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2) *
            ENNReal.ofReal (C_4infty * (3 * E) * (C_L * (1 + M ^ 3 * K))) :=
          mul_le_mul' le_rfl hL4inf
      _ = ENNReal.ofReal (K_G * M * (M ^ (-3 : ℤ) + K)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [K_G]
          have hM_alg : M ^ (-2 : ℤ) * (1 + M ^ 3 * K) = M * (M ^ (-3 : ℤ) + K) := by
            have h1 : M ^ (-2 : ℤ) = M * M ^ (-3 : ℤ) := by rw [← zpow_one_add₀ hM_pos.ne']; congr 1
            have h2 : M ^ (-2 : ℤ) * M ^ 3 = M := by
              rw [← zpow_natCast M 3, ← zpow_add₀ hM_pos.ne']; norm_num
            calc M ^ (-2 : ℤ) * (1 + M ^ 3 * K)
                = M ^ (-2 : ℤ) + (M ^ (-2 : ℤ) * M ^ 3) * K := by ring
              _ = M * M ^ (-3 : ℤ) + M * K := by rw [h2, h1]
              _ = M * (M ^ (-3 : ℤ) + K) := by ring
          calc M ^ (-2 : ℤ) * ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2 *
                (C_4infty * (3 * E) * (C_L * (1 + M ^ 3 * K)))
              = ((C_Kinv * (2 * C_Kφ)) * 3 * 30 * (2 * C_Kφ + 1) ^ 2 * (8 * E) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (3 * E))) ^ 2 *
                (C_4infty * (3 * E) * C_L) * (M ^ (-2 : ℤ) * (1 + M ^ 3 * K)) := by ring
            _ = _ := by rw [hM_alg]; ring
      _ ≤ ENNReal.ofReal (C_S * M * (M ^ (-3 : ℤ) + K)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKG_le hM_pos.le) (by positivity))
  -- Bound 7: L²_t L¹_x bound on F via paratripleprod_L32 + paratripleprod_L32_cube + hM!
  have hF_lint_le : ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖F t x‖) ^ 2) ≤
      ENNReal.ofReal (C_S * (M ^ (-3 : ℤ) + K)) := by
    let Ssup : ℝ → ℝ≥0∞ := fun t => ⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
      ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))
    set CF0 : ℝ := (1 + C_Kφ) * 40 * 8 * ((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2 * (2 * C_para * (3 * E))
    have hCF0_nn : 0 ≤ CF0 := by
      have := C_Kφ_nonneg; have := C_para_nonneg; positivity
    have hpt_F : ∀ t ∈ I, ENNReal.ofReal ((∫ x : R3, ‖F t x‖) ^ 2) ≤ ENNReal.ofReal (CF0 ^ 2) * (Ssup t) ^ (2 : ℝ) := by
      intro t ht
      suffices h1 : ENNReal.ofReal (∫ x : R3, ‖F t x‖) ≤ ENNReal.ofReal CF0 * Ssup t by
        have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num), Real.rpow_two,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hCF0_nn (by norm_num), Real.rpow_two] at h2
        exact h2
      -- Step 1: ∫ ‖F t‖ ≤ (1 + C_Kφ) ∫ ‖F0S t‖
      have hPgt_L1 : ∫ x : R3, ‖F t x‖ ≤ (1 + C_Kφ) * ∫ x : R3, ‖(F0S t : R3 → ℂ) x‖ := by
        have hle1 : ∫ x : R3, ‖(P_leS M hM_pos (F0S t) : R3 → ℂ) x‖ ≤ C_Kφ * ∫ x : R3, ‖(F0S t : R3 → ℂ) x‖ := by
          have hb := bernstein_P_le_Lp hM_pos le_rfl (F0S t)
          simpa only [Real.rpow_one] using hb
        have htri : ∫ x : R3, ‖F t x‖ ≤ (∫ x : R3, ‖(F0S t : R3 → ℂ) x‖) + ∫ x : R3, ‖(P_leS M hM_pos (F0S t) : R3 → ℂ) x‖ := by
          rw [← integral_add (F0S t).integrable.norm (P_leS M hM_pos (F0S t)).integrable.norm]
          refine integral_mono (FS t).integrable.norm ((F0S t).integrable.norm.add (P_leS M hM_pos (F0S t)).integrable.norm) fun x => ?_
          have heq : F t x = (F0S t : R3 → ℂ) x - (P_leS M hM_pos (F0S t) : R3 → ℂ) x := by
            have := P_leS_add_P_gtS hM_pos (F0S t) x; dsimp only [F, FS]; linear_combination this
          rw [heq]; exact norm_sub_le _ _
        linarith
      -- Step 2: ‖F0S t x‖ ≤ 40 * 8 * ‖uHS t x‖^2 * (‖uS t x‖ + ‖uHS t x‖)^3
      have hF0_pt : ∀ x : R3, ‖(F0S t : R3 → ℂ) x‖ ≤
          40 * 8 * (‖(uHS t : R3 → ℂ) x‖ ^ 2 * (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖)) *
            (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 2 := fun x => by
        have hsum : (uS t : R3 → ℂ) x = (uLS t : R3 → ℂ) x + (uHS t : R3 → ℂ) x :=
          (P_leS_add_P_gtS hM_pos (uS t) x).symm
        have halg := norm_F0_alg_le ((uS t : R3 → ℂ) x) ((uLS t : R3 → ℂ) x) ((uHS t : R3 → ℂ) x) hsum
        have hF0_eq : (F0S t : R3 → ℂ) x = ((‖(uS t : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (uS t : R3 → ℂ) x -
            (((‖(uLS t : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (uLS t : R3 → ℂ) x +
              3 * ((‖(uLS t : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (uHS t : R3 → ℂ) x +
              2 * ((‖(uLS t : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) * ((uLS t : R3 → ℂ) x) ^ 2 * starRingEnd ℂ ((uHS t : R3 → ℂ) x)) := by
          dsimp only [F0S, G0S]; rw [SchwartzMap.sub_apply, quinticS_apply, G0_schwartz_apply]
        rw [hF0_eq]
        have huL_le : ‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖ ≤ 2 * (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) := by
          have h1 : ‖(uLS t : R3 → ℂ) x‖ ≤ ‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖ := by
            have heq : (uLS t : R3 → ℂ) x = (uS t : R3 → ℂ) x - (uHS t : R3 → ℂ) x := eq_sub_of_add_eq hsum.symm
            rw [heq]; exact norm_sub_le _ _
          linarith [norm_nonneg ((uS t : R3 → ℂ) x), norm_nonneg ((uHS t : R3 → ℂ) x)]
        have hpow3 : (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 3 ≤ 8 * (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) huL_le 3
          rw [mul_pow] at this; norm_num at this; exact this
        calc _ ≤ 40 * ‖(uHS t : R3 → ℂ) x‖ ^ 2 * (‖(uLS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 3 := halg
          _ ≤ 40 * ‖(uHS t : R3 → ℂ) x‖ ^ 2 * (8 * (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖) ^ 3) :=
              mul_le_mul_of_nonneg_left hpow3 (by positivity)
          _ = _ := by ring
      -- Step 3: Hölder (L^{3/2}, L^3)
      have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 := by rw [Real.holderConjugate_iff]; constructor <;> norm_num
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        (((uHS t).continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul ((uS t).continuous.enorm.aemeasurable.add (uHS t).continuous.enorm.aemeasurable))
        (((uS t).continuous.enorm.aemeasurable.add (uHS t).continuous.enorm.aemeasurable).pow_const (2 : ℝ))
      have hfac_para : (∫⁻ x : R3, (‖(uHS t : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (2 * C_para * (3 * E)) * Ssup t := by
        rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num]
        have hsplit_e : ∀ x : R3, ‖(uHS t : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) =
            ‖(uHS t : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ ^ (3 : ℝ) := fun x => by
          rw [mul_add]; congr 1
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
          ring
        simp_rw [hsplit_e]
        have hmink := ENNReal.lintegral_Lp_add_le (μ := volume)
          ((uHS t).continuous.enorm.aemeasurable.pow_const (2 : ℝ) |>.mul (uS t).continuous.enorm.aemeasurable)
          ((uHS t).continuous.enorm.aemeasurable.pow_const (3 : ℝ)) (by norm_num : (1 : ℝ) ≤ 3 / 2)
        rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hmink
        have hp1 := paratripleprod_L32 hE n (uS t) (hgrad_bd t (hI_sub ht))
        have hp2 := paratripleprod_L32_cube hE n (uS t) (hgrad_bd t (hI_sub ht))
        refine (hmink.trans (add_le_add hp1 hp2)).trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg C_para_nonneg (by positivity)) (mul_nonneg C_para_nonneg (by positivity))]; congr 2; ring
      have hfac_L6 : (∫⁻ x : R3, ((‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
          ENNReal.ofReal (((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2) := by
        have hpt6 : ∀ x : R3, ((‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (2 : ℝ)) ^ (3 : ℝ) =
            (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (6 : ℝ) := fun x => by
          rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [hpt6]
        have hmink := ENNReal.lintegral_Lp_add_le (μ := volume) (uS t).continuous.enorm.aemeasurable (uHS t).continuous.enorm.aemeasurable (by norm_num : (1 : ℝ) ≤ 6)
        have hL6_lo : (∫ x : R3, ‖(uLS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ C_Kφ * (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
          have hb := bernstein_P_le_Lp hM_pos (by norm_num : (1 : ℝ) ≤ 6) (uS t)
          have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
          rw [Real.mul_rpow (Real.rpow_nonneg C_Kφ_nonneg _) (integral_nonneg fun _ => by positivity),
            ← Real.rpow_mul C_Kφ_nonneg, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
          simpa [uLS] using h1
        have htri_hi : (∫⁻ x : R3, ‖(uHS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
            (∫⁻ x : R3, ‖(uS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
          have h1 : ∀ x, ‖(uHS t : R3 → ℂ) x‖ₑ ≤ ‖(uS t : R3 → ℂ) x‖ₑ + ‖(uLS t : R3 → ℂ) x‖ₑ := fun x => by
            have heq : (uHS t : R3 → ℂ) x = (uS t : R3 → ℂ) x - (uLS t : R3 → ℂ) x := by
              have := P_leS_add_P_gtS hM_pos (uS t) x; linear_combination this
            rw [heq]; exact enorm_sub_le
          exact (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h1 x) (by norm_num)) (by norm_num)).trans
            (ENNReal.lintegral_Lp_add_le (uS t).continuous.enorm.aemeasurable (uLS t).continuous.enorm.aemeasurable (by norm_num))
        have hconv : ∀ f : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(f : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
            ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) := fun f => by
          rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
            ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_pow f 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
          congr 1; refine lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; norm_cast
        have h6_le : (∫⁻ x : R3, (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
            ENNReal.ofReal ((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) := by
          refine (hmink.trans (add_le_add le_rfl htri_hi)).trans ?_
          rw [hconv, hconv, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hu6 : (∫ x : R3, ‖(uS t : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (8 * E) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hL6_bd t (hI_sub ht)) (by norm_num)
          nlinarith [C_Kφ_nonneg]
        have hsq := ENNReal.rpow_le_rpow h6_le (by norm_num : (0 : ℝ) ≤ 2)
        have hCKφ := C_Kφ_nonneg
        rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * (2 : ℝ) = 1 / 3 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
        exact hsq
      calc ENNReal.ofReal (∫ x : R3, ‖F t x‖)
          ≤ ENNReal.ofReal ((1 + C_Kφ) * ∫ x : R3, ‖(F0S t : R3 → ℂ) x‖) := ENNReal.ofReal_le_ofReal hPgt_L1
        _ = ENNReal.ofReal (1 + C_Kφ) * ∫⁻ x : R3, ENNReal.ofReal ‖(F0S t : R3 → ℂ) x‖ := by
            rw [ENNReal.ofReal_mul (by linarith [C_Kφ_nonneg]),
              ofReal_integral_eq_lintegral_ofReal (F0S t).integrable.norm (ae_of_all _ fun _ => norm_nonneg _)]
        _ ≤ ENNReal.ofReal (1 + C_Kφ) * (ENNReal.ofReal (40 * 8) *
              ∫⁻ x : R3, (‖(uHS t : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ)) *
                (‖(uS t : R3 → ℂ) x‖ₑ + ‖(uHS t : R3 → ℂ) x‖ₑ) ^ (2 : ℝ)) := by
            refine mul_le_mul' le_rfl ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun x => ?_
            refine (ENNReal.ofReal_le_ofReal (hF0_pt x)).trans_eq ?_
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 40 * 8 * (‖(uHS t : R3 → ℂ) x‖ ^ 2 * (‖(uS t : R3 → ℂ) x‖ + ‖(uHS t : R3 → ℂ) x‖))),
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 40 * 8),
              ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖(uHS t : R3 → ℂ) x‖ ^ 2),
              ENNReal.ofReal_pow (norm_nonneg _),
              ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
              ofReal_norm, ofReal_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast]
            simp only [Nat.cast_ofNat, mul_assoc]
        _ ≤ ENNReal.ofReal (1 + C_Kφ) * (ENNReal.ofReal (40 * 8) *
              ((ENNReal.ofReal (2 * C_para * (3 * E)) * Ssup t) *
                ENNReal.ofReal (((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (hhold.trans (mul_le_mul' hfac_para hfac_L6)))
        _ = ENNReal.ofReal CF0 * Ssup t := by
            dsimp only [CF0]
            have h1 : ENNReal.ofReal (1 + C_Kφ) * (ENNReal.ofReal (40 * 8) *
                ((ENNReal.ofReal (2 * C_para * (3 * E)) * Ssup t) *
                  ENNReal.ofReal (((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2))) =
                (ENNReal.ofReal (1 + C_Kφ) * ENNReal.ofReal (40 * 8) *
                  ENNReal.ofReal (((1 + (1 + C_Kφ)) * (8 * E) ^ (1 / 6 : ℝ)) ^ 2) *
                  ENNReal.ofReal (2 * C_para * (3 * E))) * Ssup t := by ring
            rw [h1, ← ENNReal.ofReal_mul (by linarith [C_Kφ_nonneg]),
              ← ENNReal.ofReal_mul (mul_nonneg (by linarith [C_Kφ_nonneg]) (by norm_num)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith [C_Kφ_nonneg]) (by norm_num)) (by positivity))]
            congr 2; ring
    -- Integrate (Ssup t)^2 over I via monotone convergence + hM!
    let gM : ℕ → ℝ → ℝ≥0∞ := fun N t =>
      ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
        ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)))
    have hgM_eq : ∀ t : ℝ, (Ssup t) ^ (2 : ℝ) = ⨆ N : ℕ, gM N t := fun t => by
      dsimp only [Ssup, gM]
      have hcont : Continuous (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) := ENNReal.continuous_rpow_const
      have hmono : Monotone (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) := fun x y hxy => ENNReal.rpow_le_rpow hxy (by norm_num)
      rw [hmono.map_iSup_of_continuousAt hcont.continuousAt (by simp)]
      refine iSup_congr fun N => ?_
      have hnn : 0 ≤ (Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
          ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) :=
        le_trans (by positivity) (Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : n + 1 ∈ Finset.Icc (n + 1) (n + 1 + (N : ℤ))))
      rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two]
      congr 1
      -- (sup' f)^2 = sup' (f^2) since f ≥ 0
      set SN := Finset.Icc (n + 1) (n + 1 + (N : ℤ))
      have hSN_ne : SN.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hSN_ne
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
        rw [hkeq]
        have hsq : (((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) ^ 2 =
            ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
          norm_num
        rw [hsq]
        exact Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) hk
      · refine Finset.sup'_le hSN_ne _ fun k hk => ?_
        have h1 := Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) hk
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        refine le_trans ?_ h2
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
        norm_num
    have hgM_aem : ∀ N : ℕ, AEMeasurable (gM N) (volume.restrict I) := fun N => by
      have hcont : ContinuousOn (fun t : ℝ => (Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
          ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) I := by
        set SN := Finset.Icc (n + 1) (n + 1 + (N : ℤ))
        have hSN_ne : SN.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hgen : ∀ (S : Finset ℤ) (hS : S.Nonempty),
            ContinuousOn (fun t : ℝ => S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) I := by
          intro S hS
          refine Finset.Nonempty.cons_induction (fun k => ?_) (fun k T hk hT ih => ?_) hS
          · simp only [Finset.sup'_singleton]
            exact continuousOn_const.mul (P_dyS_L8_continuousOn hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) k)
          · simp only [Finset.sup'_cons hT]
            exact (continuousOn_const.mul (P_dyS_L8_continuousOn hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) k)).sup ih
        exact hgen SN hSN_ne
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hcont.aestronglyMeasurable measurableSet_Icc).aemeasurable
    have hgM_mono : Monotone gM := fun N1 N2 hle t => by
      dsimp only [gM]
      refine ENNReal.ofReal_le_ofReal (Finset.sup'_mono _ (fun k hk => ?_) _)
      simp only [Finset.mem_Icc] at hk ⊢; omega
    have hSsup_int : ∫⁻ t in I, (Ssup t) ^ (2 : ℝ) ≤ ENNReal.ofReal (C_L * (M ^ (-3 : ℤ) + K)) := by
      simp_rw [hgM_eq]
      rw [lintegral_iSup' hgM_aem (Eventually.of_forall fun t N1 N2 h => hgM_mono h t)]
      refine iSup_le fun N => ?_
      set SN := Finset.Icc (n + 1) (n + 1 + (N : ℤ))
      have hSN_ne : SN.Nonempty := ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hM_N := hM SN hSN_ne (fun k hk => (Finset.mem_Icc.mp hk).1)
      have hcont_N : ContinuousOn (fun t : ℝ => SN.sup' hSN_ne (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
          (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) I := by
        have hgen : ∀ (S : Finset ℤ) (hS : S.Nonempty),
            ContinuousOn (fun t : ℝ => S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) I := by
          intro S hS
          refine Finset.Nonempty.cons_induction (fun k => ?_) (fun k T hk hT ih => ?_) hS
          · simp only [Finset.sup'_singleton]
            exact continuousOn_const.mul (P_dyS_L8_continuousOn hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) k)
          · simp only [Finset.sup'_cons hT]
            exact (continuousOn_const.mul (P_dyS_L8_continuousOn hla hbl s uS (fun t ht => huS_eq t (hI_sub ht)) k)).sup ih
        exact hgen SN hSN_ne
      rw [← ofReal_integral_eq_lintegral_ofReal hcont_N.integrableOn_Icc (ae_of_all _ fun t =>
        le_trans (by positivity) (Finset.le_sup' (f := fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : n + 1 ∈ SN)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_int : ∫ t in I, SN.sup' hSN_ne (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
          (∫ y : R3, ‖(P_dyS k (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) =
          ∫ t in I, SN.sup' hSN_ne (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
            (∫ y : R3, ‖fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        congr 1; ext k; rw [huS_eq t (hI_sub ht), ← P_dyS_eq_fourierInv k (uS t)]
      rw [heq_int]
      have h2n1_pos : (0 : ℝ) < ((2 : ℝ) ^ (n + 1)) ^ 3 := by positivity
      have hdiv := (le_div_iff₀' h2n1_pos).mpr hM_N
      refine hdiv.trans ?_
      have h1 : C_L * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K) / ((2 : ℝ) ^ (n + 1)) ^ 3 =
          C_L * ((((2 : ℝ) ^ (n + 1)) ^ 3)⁻¹ + K) := by
        field_simp [h2n1_pos.ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCL.le
      have h2le : M ^ 3 ≤ ((2 : ℝ) ^ (n + 1)) ^ 3 :=
        pow_le_pow_left₀ hM_pos.le (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) 3
      calc (((2 : ℝ) ^ (n + 1)) ^ 3)⁻¹ ≤ (M ^ 3)⁻¹ := inv_anti₀ (by positivity) h2le
        _ = M ^ (-3 : ℤ) := by rw [zpow_neg, zpow_ofNat]
    have hKF_le : K_F ≤ C_S := ((le_max_right K_G K_F).trans (le_max_right (6 * E) _)).trans (by dsimp only [C_S]; linarith)
    calc ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖F t x‖) ^ 2)
        ≤ ∫⁻ t in I, ENNReal.ofReal (CF0 ^ 2) * (Ssup t) ^ (2 : ℝ) := setLIntegral_mono' measurableSet_Icc hpt_F
      _ = ENNReal.ofReal (CF0 ^ 2) * ∫⁻ t in I, (Ssup t) ^ (2 : ℝ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (CF0 ^ 2) * ENNReal.ofReal (C_L * (M ^ (-3 : ℤ) + K)) := mul_le_mul' le_rfl hSsup_int
      _ = ENNReal.ofReal (K_F * (M ^ (-3 : ℤ) + K)) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg CF0)]; congr 1; dsimp only [K_F, CF0]; ring
      _ ≤ ENNReal.ofReal (C_S * (M ^ (-3 : ℤ) + K)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKF_le (by positivity))
  -- Convert lintegral bounds to IntegrableOn + Bochner integral bounds via integrableOn_and_le_of_joint_cont!
  have hF_res := integrableOn_and_le_of_joint_cont one_pos (by norm_num : (0 : ℝ) < 2) (by positivity : 0 ≤ C_S * (M ^ (-3 : ℤ) + K))
    F hF_jcont (by simpa only [Real.rpow_one, Real.rpow_two] using hF_lint_le)
  have hF_int : IntegrableOn (fun t : ℝ => (∫ x : R3, ‖F t x‖) ^ 2) I := by
    simpa only [Real.rpow_one, Real.rpow_two] using hF_res.1
  have hF_bd : ∫ t in I, (∫ x : R3, ‖F t x‖) ^ 2 ≤ C_S * (M ^ (-3 : ℤ) + K) := by
    simpa only [Real.rpow_one, Real.rpow_two] using hF_res.2
  have hG_res := integrableOn_and_le_of_joint_cont (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num : (0 : ℝ) < 5 / 3)
    (by positivity : 0 ≤ C_S * M * (M ^ (-3 : ℤ) + K))
    (fun t x => (GS t : R3 → ℂ) x) hGS_jcont hG_lint_le
  have hG_int : IntegrableOn (fun t : ℝ => (∫ x : R3, ‖fourierInv (fun ξ =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
        fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) I :=
    hG_res.1.congr_fun (fun t ht => by
      dsimp only
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hG_eq t ht x]) measurableSet_Icc
  have hG_bd : ∫ t in I, (∫ x : R3, ‖fourierInv (fun ξ =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
        fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
      C_S * M * (M ^ (-3 : ℤ) + K) := by
    have heq : ∫ t in I, (∫ x : R3, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) =
        ∫ t in I, (∫ x : R3, ‖(GS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [hG_eq t ht x]
    rw [heq]; exact hG_res.2
  exact ⟨F, hFS_eq, hF_jcont, hF_int, hG_int, hL2_ab, hG_bd, hF_bd⟩

end OMA.KVCor52Split

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 :=
  OMA.KVCor52Split.main

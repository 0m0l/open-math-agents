import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1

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



end OMA.Energy3D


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


namespace OMA.LTS_H4

open MeasureTheory Set FourierTransform NLSCritical OMA.LPToolkit Filter
open scoped ENNReal Topology

abbrev R4 := EuclideanSpace ℝ (Fin 4)

noncomputable def deltaFn (ε : ℝ) (x : R3) : ℝ := ε * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹

lemma deltaFn_pos {ε : ℝ} (hε : 0 < ε) (x : R3) : 0 < deltaFn ε x :=
  mul_pos hε (inv_pos.mpr (by positivity))

lemma continuous_deltaFn (ε : ℝ) : Continuous (deltaFn ε) := by
  unfold deltaFn
  refine continuous_const.mul (Continuous.inv₀ ?_ fun x => by positivity)
  exact (continuous_const.add (continuous_norm.pow 2)).pow 2

lemma integral_deltaFn_sq_le {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : R3 => (deltaFn ε x) ^ 2) volume ∧
      ∫ x : R3, (deltaFn ε x) ^ 2 ≤ ε ^ 2 * (3 * Real.pi) ^ 3 := by
  have h1d : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := by
    simpa [one_div] using integrable_inv_one_add_sq
  have h1d_int : ∫ t : ℝ, (1 + t ^ 2)⁻¹ = Real.pi := by
    simpa [one_div] using integral_inv_one_add_sq
  have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹))
      (volume.prod (volume.prod volume)) :=
    h1d.mul_prod (h1d.mul_prod h1d)
  have hprod_val : ∫ p : ℝ × (ℝ × ℝ), (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹) = Real.pi ^ 3 := by
    have h2d : ∫ q : ℝ × ℝ, (1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹ = Real.pi ^ 2 := by
      rw [Measure.volume_eq_prod, integral_prod_mul (f := fun t : ℝ => (1 + t ^ 2)⁻¹) (g := fun t : ℝ => (1 + t ^ 2)⁻¹), h1d_int]; ring
    rw [Measure.volume_eq_prod, integral_prod_mul (f := fun t : ℝ => (1 + t ^ 2)⁻¹)
      (g := fun q : ℝ × ℝ => (1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹), h1d_int, h2d]; ring
  have hr3 : ∀ x : R3, OMA.Energy3D.r3EquivProd x = (x 0, (x 1, x 2)) := fun x => rfl
  have h3d_int : Integrable (fun x : R3 => (1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹)) volume := by
    have hcomp := OMA.Energy3D.r3EquivProd_mp.integrable_comp_emb OMA.Energy3D.r3EquivProd.measurableEmbedding
      (g := fun p : ℝ × (ℝ × ℝ) => (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹))
    exact (hcomp.mpr hprod_int).congr (ae_of_all _ fun x => by simp [hr3])
  have h3d_val : ∫ x : R3, (1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹) = Real.pi ^ 3 := by
    have heq := OMA.Energy3D.r3EquivProd_mp.integral_comp'
      (g := fun p : ℝ × (ℝ × ℝ) => (1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹))
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod, hprod_val] at heq
    rw [← heq]; congr 1
  have hpt : ∀ x : R3, (deltaFn ε x) ^ 2 ≤
      (27 * ε ^ 2) * ((1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹)) := fun x => by
    unfold deltaFn
    rw [mul_pow, inv_pow, ← pow_mul]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
    have h1 : 1 + (x 0) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : 1 + (x 1) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h3 : 1 + (x 2) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hprod_le : (1 + (x 0) ^ 2) * ((1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)) ≤ (1 + ‖x‖ ^ 2) ^ 4 := by
      have h12 : (1 + (x 0) ^ 2) * (1 + (x 1) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
      have h123 : (1 + (x 0) ^ 2) * ((1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)) ≤ (1 + ‖x‖ ^ 2) ^ 3 := by
        have := mul_le_mul h12 h3 (by positivity) (by positivity); linarith
      have hge1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      nlinarith [pow_pos (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2) 3]
    have hinv : ((1 + ‖x‖ ^ 2) ^ (2 * 2))⁻¹ ≤ (1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹) := by
      rw [show 2 * 2 = 4 by norm_num, ← mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) hprod_le
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg ε)
    have hnn : 0 ≤ (1 + (x 0) ^ 2)⁻¹ * ((1 + (x 1) ^ 2)⁻¹ * (1 + (x 2) ^ 2)⁻¹) := by positivity
    nlinarith [sq_nonneg ε]
  have hint : Integrable (fun x : R3 => (deltaFn ε x) ^ 2) volume := by
    refine (h3d_int.const_mul (27 * ε ^ 2)).mono' ((continuous_deltaFn ε).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x
  refine ⟨hint, ?_⟩
  have hmono := integral_mono hint (h3d_int.const_mul (27 * ε ^ 2)) hpt
  rw [integral_const_mul, h3d_val] at hmono
  linarith

lemma integral_deltaFn_pow4_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x : R3 => (deltaFn ε x) ^ 4) volume ∧
      ∫ x : R3, (deltaFn ε x) ^ 4 ≤ ε ^ 4 * (3 * Real.pi) ^ 3 := by
  have hsq := integral_deltaFn_sq_le hε
  have hpt : ∀ x : R3, (deltaFn ε x) ^ 4 ≤ ε ^ 2 * (deltaFn ε x) ^ 2 := fun x => by
    have hle : deltaFn ε x ≤ ε := by
      unfold deltaFn
      have hge1 : 1 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have hinv : ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      nlinarith
    have h2 : (deltaFn ε x) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (deltaFn_pos hε x).le hle 2
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (deltaFn ε x))
    linarith
  have hint : Integrable (fun x : R3 => (deltaFn ε x) ^ 4) volume := by
    refine (hsq.1.const_mul (ε ^ 2)).mono' ((continuous_deltaFn ε).pow 4).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt x
  refine ⟨hint, ?_⟩
  have hmono := integral_mono hint (hsq.1.const_mul (ε ^ 2)) hpt
  rw [integral_const_mul] at hmono
  have := mul_le_mul_of_nonneg_left hsq.2 (sq_nonneg ε)
  linarith

lemma hasTemperateGrowth_norm_sq_schwartz (f : SchwartzMap R3 ℂ) :
    Function.HasTemperateGrowth (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2) :=
  (Function.hasTemperateGrowth_norm_sq ℂ).comp f.hasTemperateGrowth

lemma hasTemperateGrowth_inv_norm_sq_add {ε : ℝ} (hε : 0 < ε) (a b : SchwartzMap R3 ℂ) :
    Function.HasTemperateGrowth (fun x : R3 => (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + ε ^ 2)⁻¹) := by
  let L0 : ℂ →L[ℝ] R4 := Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  let L1 : ℂ →L[ℝ] R4 := Complex.reCLM.smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  let Φ : R3 → R4 := fun x => ε⁻¹ • (L0 ((a : R3 → ℂ) x) + L1 ((b : R3 → ℂ) x))
  have hΦ : Φ.HasTemperateGrowth := by
    refine (Function.HasTemperateGrowth.const (ε⁻¹ : ℝ)).smul ?_
    exact (L0.hasTemperateGrowth.comp a.hasTemperateGrowth).add (L1.hasTemperateGrowth.comp b.hasTemperateGrowth)
  have hbase : Function.HasTemperateGrowth (fun x : R3 => (1 + ‖Φ x‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow R4 (-1)).comp hΦ
  have hmul : Function.HasTemperateGrowth (fun x : R3 => (ε ^ 2)⁻¹ * (1 + ‖Φ x‖ ^ 2) ^ (-1 : ℝ)) :=
    (Function.HasTemperateGrowth.const ((ε ^ 2)⁻¹ : ℝ)).mul hbase
  have heq : (fun x : R3 => (ε ^ 2)⁻¹ * (1 + ‖Φ x‖ ^ 2) ^ (-1 : ℝ)) =
      (fun x : R3 => (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + ε ^ 2)⁻¹) := by
    ext x
    have hΦ_norm : ‖Φ x‖ ^ 2 = (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2) / ε ^ 2 := by
      have hcoord : ∀ j : Fin 4, (L0 ((a : R3 → ℂ) x) + L1 ((b : R3 → ℂ) x)) j =
          match j with
          | 0 => ((a : R3 → ℂ) x).re
          | 1 => ((a : R3 → ℂ) x).im
          | 2 => ((b : R3 → ℂ) x).re
          | 3 => ((b : R3 → ℂ) x).im := fun j => by
        fin_cases j <;> simp [L0, L1, EuclideanSpace.single_apply]
      have hsum : ‖L0 ((a : R3 → ℂ) x) + L1 ((b : R3 → ℂ) x)‖ ^ 2 =
          ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs, hcoord]
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        ring
      dsimp only [Φ]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, hsum, inv_pow, div_eq_inv_mul]
    rw [hΦ_norm, Real.rpow_neg_one]
    have hε2 : ε ^ 2 ≠ 0 := (pow_pos hε 2).ne'
    have hden : ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp [hε2, hden]; ring
  rwa [← heq]

lemma hasTemperateGrowth_inv_norm_sq_add_delta {ε : ℝ} (hε : 0 < ε) (a b : SchwartzMap R3 ℂ) :
    Function.HasTemperateGrowth (fun x : R3 => (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2)⁻¹) := by
  have hp2 : Function.HasTemperateGrowth (fun x : R3 => (1 + ‖x‖ ^ 2) ^ 2) :=
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add (Function.hasTemperateGrowth_norm_sq R3)).pow 2
  have hp2c : Function.HasTemperateGrowth (fun x : R3 => (((1 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hp2
  let a' : SchwartzMap R3 ℂ := SchwartzMap.smulLeftCLM ℂ (fun x : R3 => (((1 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ)) a
  let b' : SchwartzMap R3 ℂ := SchwartzMap.smulLeftCLM ℂ (fun x : R3 => (((1 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ)) b
  have hinv := hasTemperateGrowth_inv_norm_sq_add hε a' b'
  have hmul := (hp2.pow 2).mul hinv
  have heq : (fun x : R3 => ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 * (‖(a' : R3 → ℂ) x‖ ^ 2 + ‖(b' : R3 → ℂ) x‖ ^ 2 + ε ^ 2)⁻¹) =
      (fun x : R3 => (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2)⁻¹) := by
    ext x
    have ha' : (a' : R3 → ℂ) x = (((1 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) * (a : R3 → ℂ) x := by
      simpa [a', smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hp2c a x
    have hb' : (b' : R3 → ℂ) x = (((1 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) * (b : R3 → ℂ) x := by
      simpa [b', smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hp2c b x
    rw [ha', hb', norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    unfold deltaFn
    rw [mul_pow, inv_pow]
    have hpos : ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 ≠ 0 := by positivity
    have hden1 : ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 * ‖(a : R3 → ℂ) x‖ ^ 2 + ((1 + ‖x‖ ^ 2) ^ 2) ^ 2 * ‖(b : R3 → ℂ) x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hden2 : ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + ε ^ 2 * (((1 + ‖x‖ ^ 2) ^ 2) ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp [hpos, hden1, hden2]
  rwa [← heq]

noncomputable def weightFn (ε : ℝ) (a b : R3 → ℂ) (x : R3) : ℝ :=
  ‖a x‖ ^ 2 / (‖a x‖ ^ 2 + ‖b x‖ ^ 2 + (deltaFn ε x) ^ 2)

lemma weightFn_nonneg (ε : ℝ) (a b : R3 → ℂ) (x : R3) : 0 ≤ weightFn ε a b x :=
  div_nonneg (sq_nonneg _) (by positivity)

lemma weightFn_le_one {ε : ℝ} (hε : 0 < ε) (a b : R3 → ℂ) (x : R3) : weightFn ε a b x ≤ 1 := by
  unfold weightFn
  have hd : 0 < ‖a x‖ ^ 2 + ‖b x‖ ^ 2 + (deltaFn ε x) ^ 2 := by
    have := pow_pos (deltaFn_pos hε x) 2; linarith [sq_nonneg ‖a x‖, sq_nonneg ‖b x‖]
  rw [div_le_one hd]
  linarith [sq_nonneg ‖b x‖, pow_pos (deltaFn_pos hε x) 2]

noncomputable def quinticS (u : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : R3 => ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ)) u

lemma quinticS_apply (u : SchwartzMap R3 ℂ) (x : R3) :
    (quinticS u : R3 → ℂ) x = ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x := by
  have hg4 : Function.HasTemperateGrowth (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4) := by
    have heq : (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4) = (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 2) ^ 2 := by
      ext y; simp only [Pi.pow_apply]; ring
    rw [heq]; exact (hasTemperateGrowth_norm_sq_schwartz u).pow 2
  have hg : Function.HasTemperateGrowth (fun y : R3 => ((‖(u : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg4
  simpa [quinticS, smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hg u x

noncomputable def G_schwartz {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : R3 => ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) ^ 2 : ℝ) : ℂ))
    (quinticS u)

lemma G_schwartz_apply {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ) (x : R3) :
    (G_schwartz hε u a b uL uH : R3 → ℂ) x =
      ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) ^ 2 : ℝ) : ℂ) *
      (((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x) := by
  have hw1 : Function.HasTemperateGrowth (weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)) := by
    have heq : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) =
        fun x : R3 => ‖(a : R3 → ℂ) x‖ ^ 2 * (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [heq]; exact (hasTemperateGrowth_norm_sq_schwartz a).mul (hasTemperateGrowth_inv_norm_sq_add_delta hε a b)
  have hw2 : Function.HasTemperateGrowth (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ)) := by
    have heq : weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) =
        fun x : R3 => ‖(uL : R3 → ℂ) x‖ ^ 2 * (‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [heq]; exact (hasTemperateGrowth_norm_sq_schwartz uL).mul (hasTemperateGrowth_inv_norm_sq_add_delta hε uL uH)
  have hg : Function.HasTemperateGrowth
      (fun y : R3 => ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) y * (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) y) ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (hw1.mul (hw2.pow 2))
  rw [G_schwartz, SchwartzMap.smulLeftCLM_apply_apply hg (quinticS u) x, smul_eq_mul, quinticS_apply]

noncomputable def F_schwartz {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  quinticS u - G_schwartz hε u a b uL uH

lemma norm_F_schwartz_le {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x) (x : R3) :
    ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖ ≤
      2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 +
      8 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ +
      6 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
  set δ : ℝ := deltaFn ε x
  have hδ : 0 < δ := deltaFn_pos hε x
  set W1 : ℝ := weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x
  set W2 : ℝ := weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x
  set d1 : ℝ := ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  set d2 : ℝ := ‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hW1_0 : 0 ≤ W1 := weightFn_nonneg ε _ _ x
  have hW1_1 : W1 ≤ 1 := weightFn_le_one hε _ _ x
  have hW2_0 : 0 ≤ W2 := weightFn_nonneg ε _ _ x
  have hW2_1 : W2 ≤ 1 := weightFn_le_one hε _ _ x
  have h1m : 0 ≤ 1 - W1 * W2 ^ 2 := by nlinarith [sq_nonneg W2]
  have heq : (F_schwartz hε u a b uL uH : R3 → ℂ) x =
      ((1 - W1 * W2 ^ 2 : ℝ) : ℂ) * (((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x) := by
    change (quinticS u : R3 → ℂ) x - (G_schwartz hε u a b uL uH : R3 → ℂ) x = _
    rw [quinticS_apply, G_schwartz_apply]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1m, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hu5 : ‖(u : R3 → ℂ) x‖ ^ 4 * ‖(u : R3 → ℂ) x‖ = ‖(u : R3 → ℂ) x‖ ^ 5 := by ring
  rw [hu5]
  have hu2_d1 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d1 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(a : R3 → ℂ) x‖ + ‖(b : R3 → ℂ) x‖ := by rw [hab x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(a : R3 → ℂ) x‖ - ‖(b : R3 → ℂ) x‖), pow_pos hδ 2]
  have hu2_d2 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d2 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(uL : R3 → ℂ) x‖ + ‖(uH : R3 → ℂ) x‖ := by rw [hLH x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(uL : R3 → ℂ) x‖ - ‖(uH : R3 → ℂ) x‖), pow_pos hδ 2]
  have h1mW1 : 1 - W1 = (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) / d1 := by
    have hd1' : ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 ≠ 0 := hd1.ne'
    dsimp only [W1, weightFn, d1, δ]; field_simp [hd1']; ring
  have h1mW2 : 1 - W2 = (‖(uH : R3 → ℂ) x‖ ^ 2 + δ ^ 2) / d2 := by
    have hd2' : ‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 ≠ 0 := hd2.ne'
    dsimp only [W2, weightFn, d2, δ]; field_simp [hd2']; ring
  have hsplit : 1 - W1 * W2 ^ 2 = (1 - W1) + W1 * (1 + W2) * (1 - W2) := by ring
  rw [hsplit, add_mul]
  have hT1 : (1 - W1) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 + 2 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
    rw [h1mW1, div_mul_eq_mul_div, div_le_iff₀ hd1]
    have hpow : ‖(u : R3 → ℂ) x‖ ^ 5 = ‖(u : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by ring
    rw [hpow]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_d1 (by positivity : (0 : ℝ) ≤ ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2)) (by positivity : (0 : ℝ) ≤ ‖(u : R3 → ℂ) x‖ ^ 3)
    linarith
  have hT2 : W1 * (1 + W2) * (1 - W2) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
      8 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ + 4 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
    have h2a : W1 * (1 + W2) * (1 - W2) * ‖(u : R3 → ℂ) x‖ ^ 5 =
        W1 * (1 + W2) * (‖(uH : R3 → ℂ) x‖ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 +
        W1 * (1 + W2) * (δ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 := by rw [h1mW2]; ring
    rw [h2a]
    have hW1u2 : W1 * ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * ‖(a : R3 → ℂ) x‖ ^ 2 := by
      dsimp only [W1, weightFn]; rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
      have := mul_le_mul_of_nonneg_left hu2_d1 (sq_nonneg ‖(a : R3 → ℂ) x‖); linarith
    have hu2d2' : ‖(u : R3 → ℂ) x‖ ^ 2 / d2 ≤ 2 := (div_le_iff₀ hd2).mpr (by linarith)
    have hpart1 : W1 * (1 + W2) * (‖(uH : R3 → ℂ) x‖ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
        8 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ := by
      have hre : W1 * (1 + W2) * (‖(uH : R3 → ℂ) x‖ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 =
          (1 + W2) * (W1 * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(u : R3 → ℂ) x‖ ^ 2 / d2) * (‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖) := by ring
      rw [hre]
      have h1 : (1 + W2) * (W1 * ‖(u : R3 → ℂ) x‖ ^ 2) ≤ 2 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2) :=
        mul_le_mul (by linarith) hW1u2 (by positivity) (by norm_num)
      have h2 : (1 + W2) * (W1 * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(u : R3 → ℂ) x‖ ^ 2 / d2) ≤
          2 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2) * 2 :=
        mul_le_mul h1 hu2d2' (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ ‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖)
      linarith
    have hpart2 : W1 * (1 + W2) * (δ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 4 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
      have hre : W1 * (1 + W2) * (δ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 =
          (W1 * (1 + W2)) * (‖(u : R3 → ℂ) x‖ ^ 2 / d2) * (δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) := by ring
      rw [hre]
      have h1 : W1 * (1 + W2) ≤ 2 := by nlinarith
      have h2 : W1 * (1 + W2) * (‖(u : R3 → ℂ) x‖ ^ 2 / d2) ≤ 4 := by
        have := mul_le_mul h1 hu2d2' (by positivity) (by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)
      linarith
    linarith
  linarith

lemma hasDerivAt_norm_sq_schwartz (f : SchwartzMap R3 ℂ) (x : R3) :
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

lemma hasFDerivAt_deltaFn_sq {ε : ℝ} (hε : 0 < ε) (x : R3) :
    HasFDerivAt (fun y : R3 => (deltaFn ε y) ^ 2)
      ((-8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹) • innerSL ℝ x) x ∧
      |((-8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹) • innerSL ℝ x) (e3 j)| ≤ 4 * (deltaFn ε x) ^ 2 := by
  have hsq : HasFDerivAt (fun y : R3 => 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hfun : (fun y : R3 => ‖y‖ ^ 2) = fun y : R3 => @inner ℝ R3 _ y y := by ext y; rw [real_inner_self_eq_norm_sq]
    have h2 : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      rw [hfun]
      refine h1.congr_fderiv ?_
      ext v; simp [real_inner_comm, two_mul]
    have hadd := (hasFDerivAt_const (1 : ℝ) x).add h2
    rwa [zero_add] at hadd
  have hpow4 : HasFDerivAt (fun y : R3 => (1 + ‖y‖ ^ 2) ^ 4)
      ((4 * (1 + ‖x‖ ^ 2) ^ 3) • ((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [Nat.cast_ofNat] using hsq.pow 4
  have hinv := (hasDerivAt_inv (by positivity : (1 + ‖x‖ ^ 2) ^ 4 ≠ 0)).comp_hasFDerivAt x hpow4
  have hmul := hinv.const_mul (ε ^ 2)
  have hfun : (fun y : R3 => (deltaFn ε y) ^ 2) = fun y : R3 => ε ^ 2 * ((1 + ‖y‖ ^ 2) ^ 4)⁻¹ := by
    ext y; unfold deltaFn; rw [mul_pow, inv_pow, ← pow_mul]
  have hd : HasFDerivAt (fun y : R3 => (deltaFn ε y) ^ 2)
      ((-8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹) • innerSL ℝ x) x := by
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, innerSL_apply_apply, smul_eq_mul]
    have hpos : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
    field_simp [hpos]; ring
  refine ⟨hd, ?_⟩
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [show -8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹ * @inner ℝ R3 _ x (e3 j) =
      -(8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹ * @inner ℝ R3 _ x (e3 j)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹)]
  have hin : |@inner ℝ R3 _ x (e3 j)| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x (e3 j)
    have he3n : ‖e3 j‖ = 1 := by simp [e3]
    rwa [he3n, mul_one] at this
  have h2x : 2 * ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hstep : 8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹ * |@inner ℝ R3 _ x (e3 j)| ≤
      4 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹ * (1 + ‖x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ 8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left h2x (by positivity : (0 : ℝ) ≤ 4 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹)
    linarith
  refine hstep.trans_eq ?_
  unfold deltaFn
  have hpos : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp [hpos]

lemma differentiableAt_weightFn {ε : ℝ} (hε : 0 < ε) (a b : SchwartzMap R3 ℂ) (x : R3) :
    DifferentiableAt ℝ (weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)) x := by
  have hd : 0 < ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 := by
    have := pow_pos (deltaFn_pos hε x) 2; linarith [sq_nonneg ‖(a : R3 → ℂ) x‖, sq_nonneg ‖(b : R3 → ℂ) x‖]
  have ha := hasDerivAt_norm_sq_schwartz a x
  have hb := hasDerivAt_norm_sq_schwartz b x
  have hdel := (hasFDerivAt_deltaFn_sq hε x (j := 0)).1
  have hinv := (hasDerivAt_inv hd.ne').comp_hasFDerivAt x ((ha.add hb).add hdel)
  have heq : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) =
      (fun y : R3 => ‖(a : R3 → ℂ) y‖ ^ 2) *
      ((fun r : ℝ => r⁻¹) ∘ (((fun y : R3 => ‖(a : R3 → ℂ) y‖ ^ 2) + fun y => ‖(b : R3 → ℂ) y‖ ^ 2) + fun y => (deltaFn ε y) ^ 2)) := by
    ext y; exact div_eq_mul_inv _ _
  rw [heq]; exact (ha.mul hinv).differentiableAt

lemma fderiv_weightFn_eq {ε : ℝ} (hε : 0 < ε) (a b : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    fderiv ℝ (weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)) x (e3 j) =
      ((‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2) *
          (2 * @inner ℝ ℂ _ ((a : R3 → ℂ) x) (fderiv ℝ (a : R3 → ℂ) x (e3 j))) -
        ‖(a : R3 → ℂ) x‖ ^ 2 *
          (2 * @inner ℝ ℂ _ ((a : R3 → ℂ) x) (fderiv ℝ (a : R3 → ℂ) x (e3 j)) +
           2 * @inner ℝ ℂ _ ((b : R3 → ℂ) x) (fderiv ℝ (b : R3 → ℂ) x (e3 j)) +
           (-8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹) * @inner ℝ R3 _ x (e3 j))) /
      (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2) ^ 2 := by
  set d : ℝ := ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2
  have hd : 0 < d := by have := pow_pos (deltaFn_pos hε x) 2; linarith [sq_nonneg ‖(a : R3 → ℂ) x‖, sq_nonneg ‖(b : R3 → ℂ) x‖]
  have ha := hasDerivAt_norm_sq_schwartz a x
  have hb := hasDerivAt_norm_sq_schwartz b x
  have hdel := (hasFDerivAt_deltaFn_sq hε x (j := j)).1
  have hden := (ha.add hb).add hdel
  have hinv := (hasDerivAt_inv hd.ne').comp_hasFDerivAt x hden
  have hmul := ha.mul hinv
  have heq : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) =
      (fun y : R3 => ‖(a : R3 → ℂ) y‖ ^ 2) *
      ((fun r : ℝ => r⁻¹) ∘ (((fun y : R3 => ‖(a : R3 → ℂ) y‖ ^ 2) + fun y => ‖(b : R3 → ℂ) y‖ ^ 2) + fun y => (deltaFn ε y) ^ 2)) := by
    ext y; exact div_eq_mul_inv _ _
  rw [heq, hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, Pi.add_apply]
  have hd' : ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 ≠ 0 := hd.ne'
  field_simp [hd']; ring

lemma abs_fderiv_weightFn_le {ε : ℝ} (hε : 0 < ε) (a b : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    |fderiv ℝ (weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)) x (e3 j)| ≤
      2 * ‖(a : R3 → ℂ) x‖ *
        (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * deltaFn ε x) /
        (‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2) := by
  set δ : ℝ := deltaFn ε x
  have hδ : 0 < δ := deltaFn_pos hε x
  set d : ℝ := ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  have hd : 0 < d := by positivity
  rw [fderiv_weightFn_eq hε a b x j]
  set da : ℝ := @inner ℝ ℂ _ ((a : R3 → ℂ) x) (fderiv ℝ (a : R3 → ℂ) x (e3 j))
  set db : ℝ := @inner ℝ ℂ _ ((b : R3 → ℂ) x) (fderiv ℝ (b : R3 → ℂ) x (e3 j))
  set dδ : ℝ := (-8 * ε ^ 2 * ((1 + ‖x‖ ^ 2) ^ 5)⁻¹) * @inner ℝ R3 _ x (e3 j)
  have hda : |da| ≤ ‖(a : R3 → ℂ) x‖ * ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ := abs_real_inner_le_norm _ _
  have hdb : |db| ≤ ‖(b : R3 → ℂ) x‖ * ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ := abs_real_inner_le_norm _ _
  have hdδ : |dδ| ≤ 4 * δ ^ 2 := by
    have hdel_bd := (hasFDerivAt_deltaFn_sq hε x (j := j)).2
    simpa [dδ, δ, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul] using hdel_bd
  have hnum : d * (2 * da) - ‖(a : R3 → ℂ) x‖ ^ 2 * (2 * da + 2 * db + dδ) =
      2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * da - 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * db - ‖(a : R3 → ℂ) x‖ ^ 2 * dδ := by
    dsimp only [d]; ring
  change |(d * (2 * da) - ‖(a : R3 → ℂ) x‖ ^ 2 * (2 * da + 2 * db + dδ)) / d ^ 2| ≤ _
  rw [hnum, abs_div, abs_of_pos (pow_pos hd 2), div_le_div_iff₀ (pow_pos hd 2) hd]
  have habs : |2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * da - 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * db - ‖(a : R3 → ℂ) x‖ ^ 2 * dδ| ≤
      2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * |da| + 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * |db| + ‖(a : R3 → ℂ) x‖ ^ 2 * |dδ| := by
    calc _ ≤ |2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * da - 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * db| + |‖(a : R3 → ℂ) x‖ ^ 2 * dδ| := abs_sub _ _
      _ ≤ (|2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * da| + |2 * ‖(a : R3 → ℂ) x‖ ^ 2 * db|) + |‖(a : R3 → ℂ) x‖ ^ 2 * dδ| :=
        add_le_add (abs_sub _ _) le_rfl
      _ = 2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * |da| + 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * |db| + ‖(a : R3 → ℂ) x‖ ^ 2 * |dδ| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2),
          abs_of_nonneg (sq_nonneg ‖(a : R3 → ℂ) x‖)]
  have h1 : 2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * |da| ≤
      2 * d * ‖(a : R3 → ℂ) x‖ * ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ := by
    have hle1 : ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2 ≤ d := by dsimp only [d]; linarith [sq_nonneg ‖(a : R3 → ℂ) x‖]
    have := mul_le_mul hle1 hda (abs_nonneg _) hd.le; nlinarith
  have h2 : 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * |db| ≤
      2 * d * ‖(a : R3 → ℂ) x‖ * ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ := by
    have hle2 : ‖(a : R3 → ℂ) x‖ * ‖(b : R3 → ℂ) x‖ ≤ d := by
      dsimp only [d]; nlinarith [sq_nonneg (‖(a : R3 → ℂ) x‖ - ‖(b : R3 → ℂ) x‖), pow_pos hδ 2]
    have h3 : 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * |db| ≤
        2 * ‖(a : R3 → ℂ) x‖ * (‖(a : R3 → ℂ) x‖ * ‖(b : R3 → ℂ) x‖) * ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ := by
      have := mul_le_mul_of_nonneg_left hdb (by positivity : (0 : ℝ) ≤ 2 * ‖(a : R3 → ℂ) x‖ ^ 2); linarith
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 2 * ‖(a : R3 → ℂ) x‖)) (norm_nonneg (fderiv ℝ (b : R3 → ℂ) x (e3 j)))
    linarith
  have h3 : ‖(a : R3 → ℂ) x‖ ^ 2 * |dδ| ≤ 4 * d * ‖(a : R3 → ℂ) x‖ * δ := by
    have hle3 : ‖(a : R3 → ℂ) x‖ * δ ≤ d := by
      dsimp only [d]; nlinarith [sq_nonneg (‖(a : R3 → ℂ) x‖ - δ), sq_nonneg ‖(b : R3 → ℂ) x‖]
    have h3a : ‖(a : R3 → ℂ) x‖ ^ 2 * |dδ| ≤ 4 * ‖(a : R3 → ℂ) x‖ * (‖(a : R3 → ℂ) x‖ * δ) * δ := by
      have := mul_le_mul_of_nonneg_left hdδ (sq_nonneg ‖(a : R3 → ℂ) x‖); linarith
    have h3b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle3 (by positivity : (0 : ℝ) ≤ 4 * ‖(a : R3 → ℂ) x‖)) hδ.le
    linarith
  have hsum : |2 * (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) * da - 2 * ‖(a : R3 → ℂ) x‖ ^ 2 * db - ‖(a : R3 → ℂ) x‖ ^ 2 * dδ| ≤
      2 * ‖(a : R3 → ℂ) x‖ * (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * δ) * d := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum hd.le
  nlinarith

lemma fderiv_quinticS_eq (u : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    fderiv ℝ (quinticS u : R3 → ℂ) x (e3 j) =
      ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * fderiv ℝ (u : R3 → ℂ) x (e3 j) +
      ((2 * ‖(u : R3 → ℂ) x‖ ^ 2 * (2 * @inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j))) : ℝ) : ℂ) *
        (u : R3 → ℂ) x := by
  have hu : HasFDerivAt (u : R3 → ℂ) (fderiv ℝ (u : R3 → ℂ) x) x :=
    ((u.smooth 2).differentiable (by norm_num) x).hasFDerivAt
  have h2 := hasDerivAt_norm_sq_schwartz u x
  have h4 : HasFDerivAt (fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4)
      ((2 * ‖(u : R3 → ℂ) x‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ ((u : R3 → ℂ) x)).comp (fderiv ℝ (u : R3 → ℂ) x)))) x := by
    have hpow := h2.pow 2
    have heq : (fun y : R3 => (‖(u : R3 → ℂ) y‖ ^ 2) ^ 2) = fun y : R3 => ‖(u : R3 → ℂ) y‖ ^ 4 := by ext y; ring
    rw [heq] at hpow
    simpa [Nat.cast_ofNat, pow_one, mul_smul] using hpow
  have h4c : HasFDerivAt (fun y : R3 => ((‖(u : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 * ‖(u : R3 → ℂ) x‖ ^ 2) • ((2 : ℝ) • ((innerSL ℝ ((u : R3 → ℂ) x)).comp (fderiv ℝ (u : R3 → ℂ) x))))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h4
  have hprod := h4c.mul hu
  have heq_q : (quinticS u : R3 → ℂ) = (fun y : R3 => ((‖(u : R3 → ℂ) y‖ ^ 4 : ℝ) : ℂ)) * (u : R3 → ℂ) :=
    funext (quinticS_apply u)
  rw [heq_q, hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
  ring

lemma norm_fderiv_quinticS_le (u : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    ‖fderiv ℝ (quinticS u : R3 → ℂ) x (e3 j)‖ ≤ 5 * ‖(u : R3 → ℂ) x‖ ^ 4 * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ := by
  rw [fderiv_quinticS_eq u x j]
  have htri := norm_add_le
    (((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * fderiv ℝ (u : R3 → ℂ) x (e3 j))
    ((((2 * ‖(u : R3 → ℂ) x‖ ^ 2 * (2 * @inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j))) : ℝ) : ℂ) * (u : R3 → ℂ) x))
  refine htri.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hda : |@inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j))| ≤
      ‖(u : R3 → ℂ) x‖ * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ := abs_real_inner_le_norm _ _
  have h2abs : |2 * ‖(u : R3 → ℂ) x‖ ^ 2 * (2 * @inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j)))| ≤
      4 * ‖(u : R3 → ℂ) x‖ ^ 3 * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ := by
    rw [show 2 * ‖(u : R3 → ℂ) x‖ ^ 2 * (2 * @inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j))) =
        (4 * ‖(u : R3 → ℂ) x‖ ^ 2) * @inner ℝ ℂ _ ((u : R3 → ℂ) x) (fderiv ℝ (u : R3 → ℂ) x (e3 j)) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖(u : R3 → ℂ) x‖ ^ 2)]
    have := mul_le_mul_of_nonneg_left hda (by positivity : (0 : ℝ) ≤ 4 * ‖(u : R3 → ℂ) x‖ ^ 2)
    linarith
  have := mul_le_mul_of_nonneg_right h2abs (norm_nonneg ((u : R3 → ℂ) x))
  linarith

lemma fderiv_G_schwartz_eq {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ) (x : R3) (j : Fin 3) :
    fderiv ℝ (G_schwartz hε u a b uL uH : R3 → ℂ) x (e3 j) =
      ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (quinticS u : R3 → ℂ) x (e3 j) +
      (((weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) ^ 2 *
          fderiv ℝ (weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)) x (e3 j) +
        weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (2 * weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) *
          fderiv ℝ (weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ)) x (e3 j) : ℝ) : ℂ) *
        (quinticS u : R3 → ℂ) x := by
  set W1 : R3 → ℝ := weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)
  set W2 : R3 → ℝ := weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ)
  have hd1 : 0 < ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 := by
    have := pow_pos (deltaFn_pos hε x) 2; linarith [sq_nonneg ‖(a : R3 → ℂ) x‖, sq_nonneg ‖(b : R3 → ℂ) x‖]
  have hd2 : 0 < ‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2 := by
    have := pow_pos (deltaFn_pos hε x) 2; linarith [sq_nonneg ‖(uL : R3 → ℂ) x‖, sq_nonneg ‖(uH : R3 → ℂ) x‖]
  have hdW1 : DifferentiableAt ℝ W1 x := differentiableAt_weightFn hε a b x
  have hdW2 : DifferentiableAt ℝ W2 x := differentiableAt_weightFn hε uL uH x
  have hW2sq : HasFDerivAt (fun y : R3 => (W2 y) ^ 2) ((2 * W2 x) • fderiv ℝ W2 x) x := by
    simpa [Nat.cast_ofNat, pow_one] using hdW2.hasFDerivAt.pow 2
  have hprodW : HasFDerivAt (fun y : R3 => W1 y * (W2 y) ^ 2)
      ((W2 x ^ 2) • fderiv ℝ W1 x + (W1 x * (2 * W2 x)) • fderiv ℝ W2 x) x := by
    refine (hdW1.hasFDerivAt.mul hW2sq).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hprodWc : HasFDerivAt (fun y : R3 => ((W1 y * (W2 y) ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((W2 x ^ 2) • fderiv ℝ W1 x + (W1 x * (2 * W2 x)) • fderiv ℝ W2 x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hprodW
  have hq : HasFDerivAt (quinticS u : R3 → ℂ) (fderiv ℝ (quinticS u : R3 → ℂ) x) x :=
    (((quinticS u).smooth 2).differentiable (by norm_num) x).hasFDerivAt
  have hG : (G_schwartz hε u a b uL uH : R3 → ℂ) =
      (fun y : R3 => ((W1 y * (W2 y) ^ 2 : ℝ) : ℂ)) * (quinticS u : R3 → ℂ) :=
    funext fun y => by rw [G_schwartz_apply, ← quinticS_apply]; rfl
  rw [hG, (hprodWc.mul hq).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

lemma norm_fderiv_G_schwartz_le {ε : ℝ} (hε : 0 < ε) (u a b uL uH : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x) (x : R3) (j : Fin 3) :
    ‖fderiv ℝ (G_schwartz hε u a b uL uH : R3 → ℂ) x (e3 j)‖ ≤
      48 * (‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ +
            ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ +
            ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + deltaFn ε x) *
        (‖(a : R3 → ℂ) x‖ * (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖)) * ‖(uL : R3 → ℂ) x‖ ^ 2 := by
  set δ : ℝ := deltaFn ε x
  have hδ : 0 < δ := deltaFn_pos hε x
  set W1 : R3 → ℝ := weightFn ε (a : R3 → ℂ) (b : R3 → ℂ)
  set W2 : R3 → ℝ := weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ)
  set d1 : ℝ := ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  set d2 : ℝ := ‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hW1_0 : 0 ≤ W1 x := weightFn_nonneg ε _ _ x
  have hW1_1 : W1 x ≤ 1 := weightFn_le_one hε _ _ x
  have hW2_0 : 0 ≤ W2 x := weightFn_nonneg ε _ _ x
  have hW2_1 : W2 x ≤ 1 := weightFn_le_one hε _ _ x
  rw [fderiv_G_schwartz_eq hε u a b uL uH x j]
  have htri1 := norm_add_le
    (((W1 x * (W2 x) ^ 2 : ℝ) : ℂ) * fderiv ℝ (quinticS u : R3 → ℂ) x (e3 j))
    ((((W2 x ^ 2 * fderiv ℝ W1 x (e3 j) + W1 x * (2 * W2 x) * fderiv ℝ W2 x (e3 j) : ℝ) : ℂ) * (quinticS u : R3 → ℂ) x))
  refine htri1.trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    quinticS_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu5 : ‖(u : R3 → ℂ) x‖ ^ 4 * ‖(u : R3 → ℂ) x‖ = ‖(u : R3 → ℂ) x‖ ^ 5 := by ring
  rw [hu5]
  have hu2_d1 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d1 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(a : R3 → ℂ) x‖ + ‖(b : R3 → ℂ) x‖ := by rw [hab x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(a : R3 → ℂ) x‖ - ‖(b : R3 → ℂ) x‖), pow_pos hδ 2]
  have hu2_d2 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d2 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(uL : R3 → ℂ) x‖ + ‖(uH : R3 → ℂ) x‖ := by rw [hLH x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(uL : R3 → ℂ) x‖ - ‖(uH : R3 → ℂ) x‖), pow_pos hδ 2]
  have hW1u2 : W1 x * ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * ‖(a : R3 → ℂ) x‖ ^ 2 := by
    dsimp only [W1, weightFn]; rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
    have := mul_le_mul_of_nonneg_left hu2_d1 (sq_nonneg ‖(a : R3 → ℂ) x‖); linarith
  have hW2u2 : W2 x * ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * ‖(uL : R3 → ℂ) x‖ ^ 2 := by
    dsimp only [W2, weightFn]; rw [div_mul_eq_mul_div, div_le_iff₀ hd2]
    have := mul_le_mul_of_nonneg_left hu2_d2 (sq_nonneg ‖(uL : R3 → ℂ) x‖); linarith
  have hTermQ : W1 x * W2 x ^ 2 * ‖fderiv ℝ (quinticS u : R3 → ℂ) x (e3 j)‖ ≤
      20 * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uL : R3 → ℂ) x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (norm_fderiv_quinticS_le u x j) (by positivity : (0 : ℝ) ≤ W1 x * W2 x ^ 2)
    have h2 : W1 x * W2 x ^ 2 * (5 * ‖(u : R3 → ℂ) x‖ ^ 4 * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖) =
        5 * W2 x * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) * ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ := by ring
    have h3 : 5 * W2 x * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) ≤ 5 * 1 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2) :=
      mul_le_mul (by linarith) hW1u2 (by positivity) (by norm_num)
    have h4 : 5 * W2 x * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) ≤
        (5 * 1 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2)) * (2 * ‖(uL : R3 → ℂ) x‖ ^ 2) :=
      mul_le_mul h3 hW2u2 (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (fderiv ℝ (u : R3 → ℂ) x (e3 j)))
    linarith
  have habs_split : |W2 x ^ 2 * fderiv ℝ W1 x (e3 j) + W1 x * (2 * W2 x) * fderiv ℝ W2 x (e3 j)| ≤
      W2 x ^ 2 * |fderiv ℝ W1 x (e3 j)| + 2 * W1 x * W2 x * |fderiv ℝ W2 x (e3 j)| := by
    calc _ ≤ |W2 x ^ 2 * fderiv ℝ W1 x (e3 j)| + |W1 x * (2 * W2 x) * fderiv ℝ W2 x (e3 j)| := abs_add_le _ _
      _ = W2 x ^ 2 * |fderiv ℝ W1 x (e3 j)| + 2 * W1 x * W2 x * |fderiv ℝ W2 x (e3 j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (W2 x)),
          abs_of_nonneg (mul_nonneg hW1_0 (mul_nonneg (by norm_num) hW2_0))]; ring
  have hTermW1 : W2 x ^ 2 * |fderiv ℝ W1 x (e3 j)| * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
      8 * (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * δ) *
        ‖(a : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ * ‖(uL : R3 → ℂ) x‖ ^ 2 := by
    have hdw := abs_fderiv_weightFn_le hε a b x j
    have hu2d1' : ‖(u : R3 → ℂ) x‖ ^ 2 / d1 ≤ 2 := (div_le_iff₀ hd1).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdw (sq_nonneg (W2 x))) (by positivity : (0 : ℝ) ≤ ‖(u : R3 → ℂ) x‖ ^ 5)
    have hre : W2 x ^ 2 * (2 * ‖(a : R3 → ℂ) x‖ * (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * δ) / d1) * ‖(u : R3 → ℂ) x‖ ^ 5 =
        2 * W2 x * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(u : R3 → ℂ) x‖ ^ 2 / d1) *
          (‖(a : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ * (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * δ)) := by ring
    rw [hre] at h1
    have h2 : 2 * W2 x * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) ≤ 2 * 1 * (2 * ‖(uL : R3 → ℂ) x‖ ^ 2) :=
      mul_le_mul (by linarith) hW2u2 (by positivity) (by norm_num)
    have h3 : 2 * W2 x * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(u : R3 → ℂ) x‖ ^ 2 / d1) ≤
        2 * 1 * (2 * ‖(uL : R3 → ℂ) x‖ ^ 2) * 2 :=
      mul_le_mul h2 hu2d1' (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ‖(a : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ * (‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + 2 * δ))
    linarith
  have hTermW2 : 2 * W1 x * W2 x * |fderiv ℝ W2 x (e3 j)| * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
      24 * (‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + 2 * δ) *
        ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uL : R3 → ℂ) x‖ ^ 2 := by
    have hdw := abs_fderiv_weightFn_le hε uL uH x j
    have huL_u_d2 : ‖(uL : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ ≤ (3 / 2 : ℝ) * d2 := by
      have hsq1 : ‖(uL : R3 → ℂ) x‖ ^ 2 ≤ d2 := by dsimp only [d2]; linarith [sq_nonneg ‖(uH : R3 → ℂ) x‖, pow_pos hδ 2]
      nlinarith [sq_nonneg (‖(uL : R3 → ℂ) x‖ - ‖(u : R3 → ℂ) x‖)]
    have hratio : ‖(uL : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ / d2 ≤ 3 / 2 := (div_le_iff₀ hd2).mpr huL_u_d2
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdw (by positivity : (0 : ℝ) ≤ 2 * W1 x * W2 x)) (by positivity : (0 : ℝ) ≤ ‖(u : R3 → ℂ) x‖ ^ 5)
    have hre : 2 * W1 x * W2 x * (2 * ‖(uL : R3 → ℂ) x‖ * (‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + 2 * δ) / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 =
        4 * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(uL : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ / d2) *
          (‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + 2 * δ) := by ring
    rw [hre] at h1
    have h2 : 4 * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) ≤
        4 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2) * (2 * ‖(uL : R3 → ℂ) x‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW1u2 (by norm_num)) hW2u2 (by positivity) (by positivity)
    have h3 : 4 * (W1 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2 x * ‖(u : R3 → ℂ) x‖ ^ 2) * (‖(uL : R3 → ℂ) x‖ * ‖(u : R3 → ℂ) x‖ / d2) ≤
        4 * (2 * ‖(a : R3 → ℂ) x‖ ^ 2) * (2 * ‖(uL : R3 → ℂ) x‖ ^ 2) * (3 / 2) :=
      mul_le_mul h2 hratio (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + 2 * δ)
    linarith
  have hW_tot : |W2 x ^ 2 * fderiv ℝ W1 x (e3 j) + W1 x * (2 * W2 x) * fderiv ℝ W2 x (e3 j)| * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
      W2 x ^ 2 * |fderiv ℝ W1 x (e3 j)| * ‖(u : R3 → ℂ) x‖ ^ 5 +
      2 * W1 x * W2 x * |fderiv ℝ W2 x (e3 j)| * ‖(u : R3 → ℂ) x‖ ^ 5 := by
    have := mul_le_mul_of_nonneg_right habs_split (by positivity : (0 : ℝ) ≤ ‖(u : R3 → ℂ) x‖ ^ 5); linarith
  have hnn_u := norm_nonneg (fderiv ℝ (u : R3 → ℂ) x (e3 j))
  have hnn_a := norm_nonneg (fderiv ℝ (a : R3 → ℂ) x (e3 j))
  have hnn_b := norm_nonneg (fderiv ℝ (b : R3 → ℂ) x (e3 j))
  have hnn_L := norm_nonneg (fderiv ℝ (uL : R3 → ℂ) x (e3 j))
  have hnn_H := norm_nonneg (fderiv ℝ (uH : R3 → ℂ) x (e3 j))
  have ha_nn : 0 ≤ ‖(a : R3 → ℂ) x‖ := norm_nonneg _
  have hu_nn : 0 ≤ ‖(u : R3 → ℂ) x‖ := norm_nonneg _
  have huL2_nn : 0 ≤ ‖(uL : R3 → ℂ) x‖ ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hnn_u (mul_nonneg (mul_nonneg ha_nn hu_nn) huL2_nn),
    mul_nonneg (add_nonneg hnn_a hnn_b) (mul_nonneg (sq_nonneg ‖(a : R3 → ℂ) x‖) huL2_nn),
    mul_nonneg (add_nonneg hnn_L hnn_H) (mul_nonneg (mul_nonneg ha_nn hu_nn) huL2_nn),
    mul_nonneg hδ.le (mul_nonneg (sq_nonneg ‖(a : R3 → ℂ) x‖) huL2_nn),
    mul_nonneg hδ.le (mul_nonneg (mul_nonneg ha_nn hu_nn) huL2_nn)]

lemma s_u_pdc_joint_continuousOn {l a b : ℝ} (hl : 0 < l) (ha : -l ≤ a) (hb : b ≤ l)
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

lemma tendsto_P_leS_pos_infty (f : SchwartzMap R3 ℂ) (x : R3) :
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

lemma P_leS_add_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x + (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x := by
  have h : (P_leS M hM f + P_gtS M hM f : SchwartzMap R3 ℂ) = f := by
    dsimp only [P_gtS]; exact add_sub_cancel _ _
  exact congrArg (fun g : SchwartzMap R3 ℂ => (g : R3 → ℂ) x) h

lemma P_gtS_eq_fourierInv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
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

lemma P_dyS_eq_fourierInv (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (P_dyS k f : R3 → ℂ) =
      fourierInv (fun ξ : R3 =>
        ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
          Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (f : R3 → ℂ) ξ) := by
  ext x; rw [P_dyS, multOp_coe]
  refine congrArg (fun g : R3 → ℂ => fourierInv g x) ?_
  ext ξ; rw [ψScaledS_apply]; rfl

lemma schwartzPdc_P_leS {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
    schwartzPdc j (P_leS M hM f) = P_leS M hM (schwartzPdc j f) := by
  have hF : fourier (schwartzPdc j (P_leS M hM f)) = fourier (P_leS M hM (schwartzPdc j f)) := by
    refine SchwartzMap.ext fun ξ => ?_
    change fourier (schwartzPdc j (P_leS M hM f) : R3 → ℂ) ξ = fourier (P_leS M hM (schwartzPdc j f) : R3 → ℂ) ξ
    rw [fourier_schwartzPdc, fourier_P_leS, fourier_P_leS, fourier_schwartzPdc]; ring
  have h1 := congrArg (fourierInv : SchwartzMap R3 ℂ → SchwartzMap R3 ℂ) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using h1

lemma grad_L2_P_leS_le {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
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

lemma grad_L2_P_gtS_le {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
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

lemma grad_diff_L2_coord_le {l : ℝ} (s : LocalSchwartzSolution l)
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

lemma u_diff_L6_le {l : ℝ} (s : LocalSchwartzSolution l)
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

lemma P_leS_eq_rescaled_conv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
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

lemma P_leS_fixed_joint_continuousAt (f : SchwartzMap R3 ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (x₀ : R3) :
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

lemma P_leS_eval_L6_bound {M : ℝ} (hM : 0 < M) (d : SchwartzMap R3 ℂ) (x : R3) :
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

lemma P_leS_eval_L2_bound {M : ℝ} (hM : 0 < M) (d : SchwartzMap R3 ℂ) (x : R3) :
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

lemma P_leS_joint_continuousOn_L6 {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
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

lemma P_leS_pdc_joint_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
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

lemma P_leS_sup_aemeasurable {l a b M : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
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

lemma P_dyS_L8_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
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

lemma P_dyS_grad_L6_continuousOn {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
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

noncomputable def C_para : ℝ :=
  6 * 4 * (2 / (1 - (2 : ℝ) ^ (-3 / 8 : ℝ))) * C_Kfat (24 / 13) * C_Kinv ^ 2 * 3

lemma C_para_nonneg : 0 ≤ C_para := by
  unfold C_para
  have h1m : 0 < 1 - (2 : ℝ) ^ (-3 / 8 : ℝ) := by
    have hlt : (2 : ℝ) ^ (-3 / 8 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith
  have hK := C_Kfat_nonneg (24 / 13)
  have hKi := C_Kinv_nonneg
  positivity

lemma P_dyS_sum_grad_L2_le (m M : ℤ) (hmM : m ≤ M) (f : SchwartzMap R3 ℂ) :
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

lemma bernstein_Pdy_L2_from_grad (k : ℤ) (f : SchwartzMap R3 ℂ) :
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

lemma bernstein_Pdy_L24_from_grad (k : ℤ) (f : SchwartzMap R3 ℂ) :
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

lemma triple_L32_holder (f g h : SchwartzMap R3 ℂ) :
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

lemma geom_sum_58_le (m₁ m₃ : ℤ) (S_H : Finset ℤ) :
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

lemma lintegral_Lp_finset_sum_le {ι : Type*} [DecidableEq ι] (T : Finset ι)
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

lemma paratripleprod_L32 {E : ℝ} (hE : 0 < E) (n : ℤ) (u : SchwartzMap R3 ℂ)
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

lemma F_L1_sq_pointwise_bound {E η ε : ℝ} (hE : 0 < E) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (n : ℤ) (u a b uL uH : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x)
    (huH_eq : uH = P_gtS ((2 : ℝ) ^ n) (by positivity) u)
    (hgrad_u : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E)
    (hgrad_a_η : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η) :
    ENNReal.ofReal ((∫ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖) ^ 2) ≤
      ENNReal.ofReal (12 * (∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) ^ 2) +
      ENNReal.ofReal (192 * (C_para * (3 * E) * (16 * 4 * Real.pi ^ 2)) ^ 2 * η ^ 2) *
        (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
          ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) ^ (2 : ℝ) +
      ENNReal.ofReal (108 * ε ^ 4 * (3 * Real.pi) ^ 3 * (4096 * (3 * E) ^ 3)) := by
  set S_sup : ℝ≥0∞ := ⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (n + 1) (n + 1 + (N : ℤ))).sup'
    ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))
  have hF_int : Integrable (fun x : R3 => ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖) volume :=
    (F_schwartz hε u a b uL uH).integrable.norm
  have hF_of : ENNReal.ofReal (∫ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖) =
      ∫⁻ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun _ => norm_nonneg _)]
    exact lintegral_congr fun x => ofReal_norm _
  have hpt : ∀ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖ₑ ≤
      ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) +
      ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)) +
      ENNReal.ofReal 6 * (ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) := fun x => by
    have hle := norm_F_schwartz_le hε u a b uL uH hab hLH x
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [show 8 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ =
          8 * (‖(a : R3 → ℂ) x‖ ^ 2 * (‖(uH : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖)) by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ofReal_norm]
    · rw [show 6 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 = 6 * ((deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      simp only [ofReal_norm]
  have hT1 : ∫⁻ x : R3, ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) =
      ENNReal.ofReal (2 * ∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) := by
    have hbi : Integrable (fun x : R3 => ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) volume := by
      obtain ⟨C, hC⟩ := b.decay' 0 0
      have hCb : ∀ x, ‖(b : R3 → ℂ) x‖ ≤ max C 0 := fun x =>
        (by change ‖b.toFun x‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC x : ‖(b : R3 → ℂ) x‖ ≤ C).trans (le_max_left _ _)
      have hu3 : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 3) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow u (p := 3) (by norm_num)
      refine (hu3.const_mul ((max C 0) ^ 2)).mono' ((b.continuous.norm.pow 2).mul (u.continuous.norm.pow 3)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hCb x) 2) (by positivity))
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hbi.const_mul 2) (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by ring_nf
  have hT2 : ∫⁻ x : R3, ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)) ≤
      ENNReal.ofReal (8 * (16 * 4 * Real.pi ^ 2 * η) * (C_para * (3 * E))) * S_sup := by
    have haem2 : AEMeasurable (fun x : R3 => ‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)) volume :=
      (a.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul
        ((uH.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul u.continuous.enorm.aemeasurable)
    rw [lintegral_const_mul'' _ haem2]
    have h3c : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
    have haem_rhs : AEMeasurable (fun x : R3 => ‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) volume :=
      (uH.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul u.continuous.enorm.aemeasurable
    have hH0 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h3c
      (a.continuous.enorm.aemeasurable.pow_const (2 : ℝ)) haem_rhs
    have hH : ∫⁻ x : R3, ‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ≤
        (∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
        (∫⁻ x : R3, (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      simpa only [Pi.mul_apply, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] using hH0
    have ha6 : (∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        ENNReal.ofReal (16 * 4 * Real.pi ^ 2 * η) := by
      have ha6_i : Integrable (fun x : R3 => ‖(a : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow a (p := 6) (by norm_num)
      have heq : ∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal ha6_i (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * 3 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsob := OMA.Energy3D.sobolev_L6_le_H1 a
      have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_a_η 3
      have hle : ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6 ≤ (16 * 4 * Real.pi ^ 2 * η) ^ 3 := by
        calc ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6
            ≤ 4096 * (4 * Real.pi ^ 2 * η) ^ 3 := hsob.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
          _ = (16 * 4 * Real.pi ^ 2 * η) ^ 3 := by ring
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    have hpara := paratripleprod_L32 hE n u hgrad_u
    rw [← huH_eq] at hpara
    calc ENNReal.ofReal 8 * ∫⁻ x : R3, ‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)
        ≤ ENNReal.ofReal 8 * (ENNReal.ofReal (16 * 4 * Real.pi ^ 2 * η) * (ENNReal.ofReal (C_para * (3 * E)) * S_sup)) :=
          mul_le_mul' le_rfl (hH.trans (mul_le_mul' ha6 hpara))
      _ = ENNReal.ofReal (8 * (16 * 4 * Real.pi ^ 2 * η) * (C_para * (3 * E))) * S_sup := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have hT3 : ∫⁻ x : R3, ENNReal.ofReal 6 * (ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ≤
      ENNReal.ofReal (6 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
    have haem3 : AEMeasurable (fun x : R3 => ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) volume :=
      (ENNReal.continuous_ofReal.comp ((continuous_deltaFn ε).pow 2)).aemeasurable.mul
        (u.continuous.enorm.aemeasurable.pow_const (3 : ℝ))
    rw [lintegral_const_mul'' _ haem3]
    have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hH0 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c
      (ENNReal.continuous_ofReal.comp ((continuous_deltaFn ε).pow 2)).aemeasurable
      (u.continuous.enorm.aemeasurable.pow_const (3 : ℝ))
    have hH : ∫⁻ x : R3, ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ) ≤
        (∫⁻ x : R3, (ENNReal.ofReal ((deltaFn ε x) ^ 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x : R3, (‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hH0
    have hd4 : (∫⁻ x : R3, (ENNReal.ofReal ((deltaFn ε x) ^ 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ)) := by
      have ⟨hint4, hle4⟩ := integral_deltaFn_pow4_le hε hε1
      have heq : ∫⁻ x : R3, (ENNReal.ofReal ((deltaFn ε x) ^ 2)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, (deltaFn ε x) ^ 4) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle4 (by norm_num))
    have hu6 : (∫⁻ x : R3, (‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
      have hu6_i : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow u (p := 6) (by norm_num)
      have heq : ∫⁻ x : R3, (‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal hu6_i (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by
          rw [← ENNReal.rpow_mul, show (3 : ℝ) * 2 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by norm_num))
      exact (OMA.Energy3D.sobolev_L6_le_H1 u).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_u 3) (by norm_num))
    calc ENNReal.ofReal 6 * ∫⁻ x : R3, ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)
        ≤ ENNReal.ofReal 6 * (ENNReal.ofReal ((ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ)) * ENNReal.ofReal ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ))) :=
          mul_le_mul' le_rfl (hH.trans (mul_le_mul' hd4 hu6))
      _ = ENNReal.ofReal (6 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  -- Combine the 3 terms and square using (X + Y + Z)^2 ≤ 3 * (X^2 + Y^2 + Z^2) on ℝ≥0∞
  have hsum3 : ENNReal.ofReal (∫ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖) ≤
      ENNReal.ofReal (2 * ∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) +
      ENNReal.ofReal (8 * (16 * 4 * Real.pi ^ 2 * η) * (C_para * (3 * E))) * S_sup +
      ENNReal.ofReal (6 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
    rw [hF_of]
    have ha1 : AEMeasurable (fun x : R3 => ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)) volume :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.mul (b.continuous.norm.pow 2)).mul (u.continuous.norm.pow 3))).aemeasurable
    have ha2 : AEMeasurable (fun x : R3 => ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) volume :=
      aemeasurable_const.mul ((a.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul
        ((uH.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul u.continuous.enorm.aemeasurable))
    have ha3 : AEMeasurable (fun x : R3 => ENNReal.ofReal 6 * (ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ))) volume :=
      aemeasurable_const.mul ((ENNReal.continuous_ofReal.comp ((continuous_deltaFn ε).pow 2)).aemeasurable.mul
        (u.continuous.enorm.aemeasurable.pow_const (3 : ℝ)))
    have ha12 : AEMeasurable (fun x : R3 => ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) +
        ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) volume := ha1.add ha2
    calc ∫⁻ x : R3, ‖(F_schwartz hε u a b uL uH : R3 → ℂ) x‖ₑ
        ≤ ∫⁻ x : R3, (ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) +
            ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) +
            ENNReal.ofReal 6 * (ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ)) := lintegral_mono hpt
      _ = (∫⁻ x : R3, ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)) +
          (∫⁻ x : R3, ENNReal.ofReal 8 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(uH : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) +
          (∫⁻ x : R3, ENNReal.ofReal 6 * (ENNReal.ofReal ((deltaFn ε x) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 : ℝ))) := by
          rw [lintegral_add_left' ha12, lintegral_add_left' ha1]
      _ ≤ _ := add_le_add (add_le_add hT1.le hT2) hT3
  have hsq3 : ∀ X Y Z : ℝ≥0∞, (X + Y + Z) ^ (2 : ℝ) ≤ 3 * X ^ (2 : ℝ) + 3 * Y ^ (2 : ℝ) + 3 * Z ^ (2 : ℝ) := fun X Y Z => by
    have h2 : ∀ A B : ℝ≥0∞, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := fun A B => by
      cases A with
      | top => simp [ENNReal.top_pow]
      | coe a =>
        cases B with
        | top => simp [ENNReal.top_pow]
        | coe b =>
          norm_cast
          have h : (a + b : ℝ) ^ 2 ≤ 2 * (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
          exact_mod_cast h
    have h3 : ∀ A B C : ℝ≥0∞, (A + B + C) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := fun A B C => by
      cases A with
      | top => simp [ENNReal.top_pow]
      | coe a =>
        cases B with
        | top => simp [ENNReal.top_pow]
        | coe b =>
          cases C with
          | top => simp [ENNReal.top_pow]
          | coe c =>
            norm_cast
            have h : (a + b + c : ℝ) ^ 2 ≤ 3 * (a : ℝ) ^ 2 + 3 * (b : ℝ) ^ 2 + 3 * (c : ℝ) ^ 2 := by
              nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)), sq_nonneg ((b : ℝ) - (c : ℝ)), sq_nonneg ((c : ℝ) - (a : ℝ))]
            exact_mod_cast h
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using h3 X Y Z
  have hsq_step := (ENNReal.rpow_le_rpow hsum3 (by norm_num : (0 : ℝ) ≤ 2)).trans (hsq3 _ _ _)
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsq_step
  refine hsq_step.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by have := C_para_nonneg; positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 1; ring
  · refine congrArg₂ (· * ·) (congrArg ENNReal.ofReal ?_) rfl; ring
  · congr 1
    have h1 : ((ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ)) ^ 2 = ε ^ 4 * (3 * Real.pi) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) ^ 2 = 4096 * (3 * E) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    calc 3 * (6 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) ^ 2
        = 108 * ((ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ)) ^ 2 * ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = 108 * (ε ^ 4 * (3 * Real.pi) ^ 3) * (4096 * (3 * E) ^ 3) := by rw [h1, h2]
      _ = 108 * ε ^ 4 * (3 * Real.pi) ^ 3 * (4096 * (3 * E) ^ 3) := by ring

noncomputable def CN_val (E : ℝ) : ℝ :=
  max (200 * (1 + (C_para * (3 * E) * (16 * 4 * Real.pi ^ 2)) ^ 2))
    (3 * (48 ^ 2 * 36 * (3 * E + (3 * Real.pi) ^ 3) * (16 * 4 * Real.pi ^ 2) * (64 * (3 * E)) * C_4infty * (3 * E))) + 1

lemma CN_val_pos {E : ℝ} (hE : 0 < E) : 0 < CN_val E := by
  unfold CN_val
  have h1 : 0 ≤ 200 * (1 + (C_para * (3 * E) * (16 * 4 * Real.pi ^ 2)) ^ 2) := by positivity
  linarith [le_max_left (200 * (1 + (C_para * (3 * E) * (16 * 4 * Real.pi ^ 2)) ^ 2))
    (3 * (48 ^ 2 * 36 * (3 * E + (3 * Real.pi) ^ 3) * (16 * 4 * Real.pi ^ 2) * (64 * (3 * E)) * C_4infty * (3 * E)))]

lemma L65_deriv_bound_pointwise {E η ε : ℝ} (hE : 0 < E) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (G u a b uL uH : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E)
    (hgrad_a_coord : ∀ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2)
    (hgrad_b_coord : ∀ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (b : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2)
    (hgrad_L_coord : ∀ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uL : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2)
    (hgrad_H_coord : ∀ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uH : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2)
    (hgrad_a_η : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η)
    (j : Fin 3)
    (hG_bd : ∀ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ ≤
      48 * (‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ +
            ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ +
            ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + deltaFn ε x) *
        (‖(a : R3 → ℂ) x‖ * (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖)) * ‖(uL : R3 → ℂ) x‖ ^ 2) :
    ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
      ENNReal.ofReal (48 ^ 2 * 36 * (3 * E + (3 * Real.pi) ^ 3) * (16 * 4 * Real.pi ^ 2 * η) * (64 * (3 * E))) *
        (⨆ x : R3, ‖(uL : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) := by
  have hG_int : Integrable (fun x : R3 => ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) volume := by
    simpa [schwartzPdc_apply] using schwartz_integrable_norm_rpow (schwartzPdc j G) (p := 6 / 5) (by norm_num)
  have hG_of : ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) =
      (∫⁻ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [hG_of]
  let Dsum : R3 → ℝ := fun x =>
    ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ +
    ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ +
    ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ + deltaFn ε x
  let Qsum : R3 → ℝ := fun x => ‖(a : R3 → ℂ) x‖ * (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖)
  have hD_nn : ∀ x, 0 ≤ Dsum x := fun x => by
    dsimp only [Dsum]; linarith [norm_nonneg (fderiv ℝ (u : R3 → ℂ) x (e3 j)),
      norm_nonneg (fderiv ℝ (a : R3 → ℂ) x (e3 j)), norm_nonneg (fderiv ℝ (b : R3 → ℂ) x (e3 j)),
      norm_nonneg (fderiv ℝ (uL : R3 → ℂ) x (e3 j)), norm_nonneg (fderiv ℝ (uH : R3 → ℂ) x (e3 j)),
      (deltaFn_pos hε x).le]
  have hQ_nn : ∀ x, 0 ≤ Qsum x := fun x => by dsimp only [Qsum]; positivity
  set SupL : ℝ≥0∞ := ⨆ x : R3, ‖(uL : R3 → ℂ) x‖ₑ
  have hpt : ∀ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ₑ ^ (6 / 5 : ℝ) ≤
      (ENNReal.ofReal 48 ^ (6 / 5 : ℝ) * SupL ^ (12 / 5 : ℝ)) *
        (ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ) * ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) := fun x => by
    have h1 := hG_bd x
    have h2 : ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ₑ ≤
        ENNReal.ofReal 48 * ENNReal.ofReal (Dsum x) * ENNReal.ofReal (Qsum x) * SupL ^ (2 : ℝ) := by
      have hle_uL : ENNReal.ofReal (‖(uL : R3 → ℂ) x‖ ^ 2) ≤ SupL ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        exact pow_le_pow_left' (le_iSup (fun z : R3 => ‖(uL : R3 → ℂ) z‖ₑ) x) 2
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (hD_nn x)) (hQ_nn x)),
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hD_nn x)), ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul' le_rfl hle_uL
    have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (6 / 5 : ℝ) = 12 / 5 by norm_num] at h3
    refine h3.trans_eq ?_; ring
  have hD_c : Continuous Dsum := by
    have hp : ∀ g : SchwartzMap R3 ℂ, Continuous (fun x : R3 => ‖fderiv ℝ (g : R3 → ℂ) x (e3 j)‖) := fun g => by
      have : (fun x : R3 => ‖fderiv ℝ (g : R3 → ℂ) x (e3 j)‖) = fun x : R3 => ‖(schwartzPdc j g : R3 → ℂ) x‖ := by
        ext x; rw [schwartzPdc_apply]
      rw [this]; exact (schwartzPdc j g).continuous.norm
    exact (((((hp u).add (hp a)).add (hp b)).add (hp uL)).add (hp uH)).add (continuous_deltaFn ε)
  have hQ_c : Continuous Qsum := a.continuous.norm.mul (a.continuous.norm.add u.continuous.norm)
  have hD_aem : AEMeasurable (fun x : R3 => ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ)) volume :=
    (ENNReal.continuous_ofReal.comp hD_c).aemeasurable.pow_const _
  have hQ_aem : AEMeasurable (fun x : R3 => ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) volume :=
    (ENNReal.continuous_ofReal.comp hQ_c).aemeasurable.pow_const _
  have h53 : (5 / 3 : ℝ).HolderConjugate (5 / 2) := by rw [Real.holderConjugate_iff]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h53 hD_aem hQ_aem
  -- Bound ∫ Dsum^2 ≤ 36 * (3 * E + (3 * pi)^3)
  have hD2_bd : (∫⁻ x : R3, (ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ^ (1 / (5 / 3 : ℝ)) ≤
      ENNReal.ofReal ((36 * (3 * E + (3 * Real.pi) ^ 3)) ^ (3 / 5 : ℝ)) := by
    have heq : ∫⁻ x : R3, (ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) =
        ∫⁻ x : R3, ENNReal.ofReal ((Dsum x) ^ 2) :=
      lintegral_congr fun x => by
        rw [← ENNReal.rpow_mul, show (6 / 5 : ℝ) * (5 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (hD_nn x)]
    rw [heq, show (1 : ℝ) / (5 / 3 : ℝ) = 3 / 5 by norm_num]
    have hp2 : ∀ g : SchwartzMap R3 ℂ, Integrable (fun x : R3 => ‖fderiv ℝ (g : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun g => by
      simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j g) (p := 2) (by norm_num)
    have hdel2 := integral_deltaFn_sq_le hε
    have hptD : ∀ x : R3, (Dsum x) ^ 2 ≤ 6 * (‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
        ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2 +
        ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ ^ 2 + (deltaFn ε x) ^ 2) := fun x => by
      dsimp only [Dsum]
      set x1 := ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖; set x2 := ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖
      set x3 := ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖; set x4 := ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖
      set x5 := ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖; set x6 := deltaFn ε x
      nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x1 - x5), sq_nonneg (x1 - x6),
        sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x2 - x5), sq_nonneg (x2 - x6),
        sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x3 - x6),
        sq_nonneg (x4 - x5), sq_nonneg (x4 - x6), sq_nonneg (x5 - x6)]
    have hsum_int : Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
        ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2 +
        ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ ^ 2 + (deltaFn ε x) ^ 2) volume :=
      (((((hp2 u).add (hp2 a)).add (hp2 b)).add (hp2 uL)).add (hp2 uH)).add hdel2.1
    have hD2_int : Integrable (fun x : R3 => (Dsum x) ^ 2) volume := by
      refine (hsum_int.const_mul 6).mono' (hD_c.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hptD x
    have hgu_j : ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E :=
      (Finset.single_le_sum (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans hgrad_u
    have hD2_le : ∫ x : R3, (Dsum x) ^ 2 ≤ 36 * (3 * E + (3 * Real.pi) ^ 3) := by
      have hm := integral_mono hD2_int (hsum_int.const_mul 6) hptD
      rw [integral_const_mul] at hm
      have h12 : Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
        (hp2 u).add (hp2 a)
      have h123 : Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2) volume := h12.add (hp2 b)
      have h1234 : Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2) volume := h123.add (hp2 uL)
      have h12345 : Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ ^ 2) volume := h1234.add (hp2 uH)
      have hadd5 : ∫ x : R3, (‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2 + ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2 +
          ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ ^ 2 + (deltaFn ε x) ^ 2) =
          (∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 j)‖ ^ 2) + (∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 j)‖ ^ 2) +
          (∫ x : R3, ‖fderiv ℝ (b : R3 → ℂ) x (e3 j)‖ ^ 2) + (∫ x : R3, ‖fderiv ℝ (uL : R3 → ℂ) x (e3 j)‖ ^ 2) +
          (∫ x : R3, ‖fderiv ℝ (uH : R3 → ℂ) x (e3 j)‖ ^ 2) + ∫ x : R3, (deltaFn ε x) ^ 2 := by
        rw [integral_add h12345 hdel2.1, integral_add h1234 (hp2 uH), integral_add h123 (hp2 uL),
          integral_add h12 (hp2 b), integral_add (hp2 u) (hp2 a)]
      rw [hadd5] at hm
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hdel_le : ∫ x : R3, (deltaFn ε x) ^ 2 ≤ (3 * Real.pi) ^ 3 :=
        hdel2.2.trans (by nlinarith [pow_pos (by positivity : (0 : ℝ) < 3 * Real.pi) 3])
      have h3pi_nn : 0 ≤ (3 * Real.pi) ^ 3 := by positivity
      linarith [hgrad_a_coord j, hgrad_b_coord j, hgrad_L_coord j, hgrad_H_coord j, hgu_j, hE, h3pi_nn]
    rw [← ofReal_integral_eq_lintegral_ofReal hD2_int (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hD2_le (by norm_num))
  -- Bound ∫ Qsum^3 via Cauchy-Schwarz (2, 2) + Sobolev L^6
  have hQ3_bd : (∫⁻ x : R3, (ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) ^ (5 / 2 : ℝ)) ^ (1 / (5 / 2 : ℝ)) ≤
      ENNReal.ofReal (((16 * 4 * Real.pi ^ 2 * η) * (64 * (3 * E))) ^ (3 / 5 : ℝ)) := by
    have heq : ∫⁻ x : R3, (ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) ^ (5 / 2 : ℝ) =
        ∫⁻ x : R3, ENNReal.ofReal (‖(a : R3 → ℂ) x‖ ^ 3) * ENNReal.ofReal ((‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 3) :=
      lintegral_congr fun x => by
        rw [← ENNReal.rpow_mul, show (6 / 5 : ℝ) * (5 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (hQ_nn x)]
        dsimp only [Qsum]
        rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
    rw [heq, show (1 : ℝ) / (5 / 2 : ℝ) = 2 / 5 by norm_num]
    have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c
      (ENNReal.continuous_ofReal.comp (a.continuous.norm.pow 3)).aemeasurable
      (ENNReal.continuous_ofReal.comp ((a.continuous.norm.add u.continuous.norm).pow 3)).aemeasurable
    have ha6 : (∫⁻ x : R3, (ENNReal.ofReal (‖(a : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((16 * 4 * Real.pi ^ 2 * η) ^ (3 / 2 : ℝ)) := by
      have ha6_int : Integrable (fun x : R3 => ‖(a : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow a (p := 6) (by norm_num)
      have h1 : ∫⁻ x : R3, (ENNReal.ofReal (‖(a : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal ha6_int (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
      rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsob := OMA.Energy3D.sobolev_L6_le_H1 a
      have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_a_η 3
      have hle : ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6 ≤ (16 * 4 * Real.pi ^ 2 * η) ^ 3 := by
        calc ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6
            ≤ 4096 * (4 * Real.pi ^ 2 * η) ^ 3 := hsob.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
          _ = (16 * 4 * Real.pi ^ 2 * η) ^ 3 := by ring
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num] at hp
      exact hp
    have hau6 : (∫⁻ x : R3, (ENNReal.ofReal ((‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 3)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((64 * (3 * E)) ^ (3 / 2 : ℝ)) := by
      have ha6_i : Integrable (fun x : R3 => ‖(a : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow a (p := 6) (by norm_num)
      have hu6_i : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow u (p := 6) (by norm_num)
      have hpt6 : ∀ x : R3, (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 6 ≤ 32 * (‖(a : R3 → ℂ) x‖ ^ 6 + ‖(u : R3 → ℂ) x‖ ^ 6) := fun x => by
        set p := ‖(a : R3 → ℂ) x‖; set q := ‖(u : R3 → ℂ) x‖
        nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 3 - q ^ 3),
          mul_nonneg (norm_nonneg ((a : R3 → ℂ) x)) (norm_nonneg ((u : R3 → ℂ) x)),
          sq_nonneg (p * (p - q)), sq_nonneg (q * (p - q))]
      have hsum6 : Integrable (fun x : R3 => ‖(a : R3 → ℂ) x‖ ^ 6 + ‖(u : R3 → ℂ) x‖ ^ 6) volume := ha6_i.add hu6_i
      have hau_int : Integrable (fun x : R3 => (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 6) volume := by
        refine (hsum6.const_mul 32).mono' ((a.continuous.norm.add u.continuous.norm).pow 6).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hpt6 x)
      have h1 : ∫⁻ x : R3, (ENNReal.ofReal ((‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 3)) ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : R3, (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal hau_int (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
      rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hga_E : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E :=
        (Finset.sum_le_sum fun r _ => hgrad_a_coord r).trans hgrad_u
      have ha6_le : ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 :=
        (OMA.Energy3D.sobolev_L6_le_H1 a).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hga_E 3) (by norm_num))
      have hu6_le : ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 :=
        (OMA.Energy3D.sobolev_L6_le_H1 u).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_u 3) (by norm_num))
      have hm := integral_mono hau_int (hsum6.const_mul 32) hpt6
      rw [integral_const_mul, integral_add ha6_i hu6_i] at hm
      have hle : ∫ x : R3, (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 6 ≤ (64 * (3 * E)) ^ 3 := by
        calc ∫ x : R3, (‖(a : R3 → ℂ) x‖ + ‖(u : R3 → ℂ) x‖) ^ 6
            ≤ 32 * (4096 * (3 * E) ^ 3 + 4096 * (3 * E) ^ 3) := by linarith
          _ = (64 * (3 * E)) ^ 3 := by ring
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num] at hp
      exact hp
    have hprod := hcs.trans (mul_le_mul' ha6 hau6)
    have hp25 := ENNReal.rpow_le_rpow hprod (by norm_num : (0 : ℝ) ≤ 2 / 5)
    refine hp25.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  calc (∫⁻ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)
      ≤ ((ENNReal.ofReal 48 ^ (6 / 5 : ℝ) * SupL ^ (12 / 5 : ℝ)) *
          ∫⁻ x : R3, ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ) * ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ∫⁻ x : R3, ‖fderiv ℝ (G : R3 → ℂ) x (e3 j)‖ₑ ^ (6 / 5 : ℝ)
            ≤ ∫⁻ x : R3, (ENNReal.ofReal 48 ^ (6 / 5 : ℝ) * SupL ^ (12 / 5 : ℝ)) *
                (ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ) * ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ)) := lintegral_mono hpt
          _ = (ENNReal.ofReal 48 ^ (6 / 5 : ℝ) * SupL ^ (12 / 5 : ℝ)) *
                ∫⁻ x : R3, ENNReal.ofReal (Dsum x) ^ (6 / 5 : ℝ) * ENNReal.ofReal (Qsum x) ^ (6 / 5 : ℝ) :=
              lintegral_const_mul'' _ (hD_aem.mul hQ_aem)
    _ ≤ ((ENNReal.ofReal 48 ^ (6 / 5 : ℝ) * SupL ^ (12 / 5 : ℝ)) *
          (ENNReal.ofReal ((36 * (3 * E + (3 * Real.pi) ^ 3)) ^ (3 / 5 : ℝ)) *
           ENNReal.ofReal (((16 * 4 * Real.pi ^ 2 * η) * (64 * (3 * E))) ^ (3 / 5 : ℝ)))) ^ (5 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hH.trans (mul_le_mul' hD2_bd hQ3_bd))) (by norm_num)
    _ = ENNReal.ofReal (48 ^ 2 * 36 * (3 * E + (3 * Real.pi) ^ 3) * (16 * 4 * Real.pi ^ 2 * η) * (64 * (3 * E))) *
          SupL ^ (4 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (6 / 5 : ℝ) * (5 / 3 : ℝ) = 2 by norm_num,
          show (12 / 5 : ℝ) * (5 / 3 : ℝ) = 4 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show (3 / 5 : ℝ) * (5 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
          show (48 : ℝ) ^ (2 : ℝ) = 48 ^ 2 by norm_num]
        rw [mul_comm (ENNReal.ofReal (48 ^ 2)) (SupL ^ (4 : ℝ)), mul_assoc, mul_comm (SupL ^ (4 : ℝ)), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

lemma stronglyMeasurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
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

lemma integrableOn_and_le_of_joint_cont {a b p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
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


end OMA.LTS_H4

namespace OMA.CascadeH3H1_Decomp

open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.LTS_H4
open scoped ENNReal NNReal BigOperators ContDiff

private lemma mul_le_mul_left' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := mul_le_mul' le_rfl h
private lemma mul_le_mul_right' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := mul_le_mul' h le_rfl

noncomputable def mAnn (ε₀ r : ℝ) (ξ : R3) : ℝ :=
  φBump (r⁻¹ • ξ) - φBump ((ε₀ / 2)⁻¹ • ξ)

noncomputable def P_annS (ε₀ r : ℝ) (hε₀ : 0 < ε₀) (hr : 0 < r) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  P_leS r hr f - P_leS (ε₀ / 2) (by positivity) f

lemma fourier_P_annS {ε₀ r : ℝ} (hε₀ : 0 < ε₀) (hr : 0 < r) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_annS ε₀ r hε₀ hr f : R3 → ℂ) ξ = ((mAnn ε₀ r ξ : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ := by
  have hsub : fourier (P_annS ε₀ r hε₀ hr f : R3 → ℂ) ξ =
      fourier (P_leS r hr f : R3 → ℂ) ξ - fourier (P_leS (ε₀ / 2) (by positivity) f : R3 → ℂ) ξ := by
    rw [P_annS, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    change (SchwartzMap.fourierTransformCLM ℂ (P_leS r hr f - P_leS (ε₀ / 2) (by positivity) f)) ξ = _
    rw [map_sub]; rfl
  rw [hsub, P_leS, P_leS, fourier_multOp, fourier_multOp]
  change ((φBump (r⁻¹ • ξ) : ℝ) : ℂ) * _ - ((φBump ((ε₀ / 2)⁻¹ • ξ) : ℝ) : ℂ) * _ = _
  dsimp only [mAnn]; push_cast; ring

/-! ### Part 3: Smooth 3-piece quintic decomposition `F_A + F_B + G_schwartz` and pointwise bounds -/

private lemma hasTemperateGrowth_weightFn {ε : ℝ} (hε : 0 < ε) (f g : SchwartzMap R3 ℂ) :
    Function.HasTemperateGrowth (weightFn ε (f : R3 → ℂ) (g : R3 → ℂ)) := by
  have heq : weightFn ε (f : R3 → ℂ) (g : R3 → ℂ) =
      fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2 * (‖(f : R3 → ℂ) x‖ ^ 2 + ‖(g : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2)⁻¹ := by
    ext y; exact div_eq_mul_inv _ _
  rw [heq]; exact (hasTemperateGrowth_norm_sq_schwartz f).mul (hasTemperateGrowth_inv_norm_sq_add_delta hε f g)

noncomputable def F_B_schwartz {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : R3 => ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) *
      weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x * (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 : ℝ) : ℂ))
    (quinticS u)

lemma F_B_schwartz_apply {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ) (x : R3) :
    (F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x =
      ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) *
        weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x * (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 : ℝ) : ℂ) *
      (((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x) := by
  have hg : Function.HasTemperateGrowth (fun x : R3 => ((weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x *
      (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) * weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x *
      (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((((hasTemperateGrowth_weightFn hε a b).mul ((Function.HasTemperateGrowth.const 1).add (hasTemperateGrowth_weightFn hε uL uH))).mul
        (hasTemperateGrowth_weightFn hε uH uL)).mul ((hasTemperateGrowth_weightFn hε u_mid u_hi1).pow 3))
  rw [F_B_schwartz, SchwartzMap.smulLeftCLM_apply_apply hg (quinticS u) x, smul_eq_mul, quinticS_apply]

noncomputable def F_A_schwartz {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  F_schwartz hε u a b uL uH - F_B_schwartz hε u a b uL uH u_mid u_hi1

lemma F_A_add_F_B_add_G {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ) (x : R3) :
    (F_A_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x + (F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x +
      (G_schwartz hε u a b uL uH : R3 → ℂ) x = ((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x := by
  change ((F_schwartz hε u a b uL uH : R3 → ℂ) x - (F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x) +
    (F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x + (G_schwartz hε u a b uL uH : R3 → ℂ) x = _
  dsimp only [F_schwartz]
  change ((quinticS u : R3 → ℂ) x - (G_schwartz hε u a b uL uH : R3 → ℂ) x - _) + _ + _ = _
  rw [quinticS_apply]; ring

lemma norm_F_B_schwartz_le_two_u5 {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ) (x : R3) :
    ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ ≤ 2 * ‖(u : R3 → ℂ) x‖ ^ 5 := by
  have hw1 := weightFn_nonneg ε (a : R3 → ℂ) (b : R3 → ℂ) x; have hw1' := weightFn_le_one hε (a : R3 → ℂ) (b : R3 → ℂ) x
  have hw2 := weightFn_nonneg ε (uL : R3 → ℂ) (uH : R3 → ℂ) x; have hw2' := weightFn_le_one hε (uL : R3 → ℂ) (uH : R3 → ℂ) x
  have hwH := weightFn_nonneg ε (uH : R3 → ℂ) (uL : R3 → ℂ) x; have hwH' := weightFn_le_one hε (uH : R3 → ℂ) (uL : R3 → ℂ) x
  have hw3 := weightFn_nonneg ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x; have hw3' := weightFn_le_one hε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x
  have hc_nn : 0 ≤ weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) *
      weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x * (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 := by positivity
  rw [F_B_schwartz_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc_le : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) *
      weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x * (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 ≤ 2 := by
    have h3 : (weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x) ^ 3 ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ hw3 hw3' 3
        _ = 1 := one_pow 3
    have h12 : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) ≤ 2 := by nlinarith
    have h123 : weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x * (1 + weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x) * weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x ≤ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (by linarith)
  rw [show ‖(u : R3 → ℂ) x‖ ^ 4 * ‖(u : R3 → ℂ) x‖ = ‖(u : R3 → ℂ) x‖ ^ 5 by ring]
  exact mul_le_mul_of_nonneg_right hc_le (by positivity)

private lemma weightFn_mul_sum_le {ε : ℝ} (hε : 0 < ε) (p q : R3 → ℂ) (x : R3) :
    weightFn ε p q x * (‖p x‖ + ‖q x‖) ≤ 2 * ‖p x‖ := by
  dsimp only [weightFn]
  set d := ‖p x‖ ^ 2 + ‖q x‖ ^ 2 + (deltaFn ε x) ^ 2
  have hd : 0 < d := by have := deltaFn_pos hε x; positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have h1 : ‖p x‖ * ‖q x‖ ≤ ‖p x‖ ^ 2 + ‖q x‖ ^ 2 := by nlinarith [sq_nonneg (‖p x‖ - ‖q x‖)]
  have h2 : ‖p x‖ ^ 2 * (‖p x‖ + ‖q x‖) = ‖p x‖ * (‖p x‖ ^ 2 + ‖p x‖ * ‖q x‖) := by ring
  nlinarith [norm_nonneg (p x), pow_pos (deltaFn_pos hε x) 2]

lemma norm_F_B_schwartz_le {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_le1 u_mid u_hi1 : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x)
    (hHsplit : ∀ x, (uH : R3 → ℂ) x = (u_mid : R3 → ℂ) x + (u_hi1 : R3 → ℂ) x)
    (hle1 : ∀ x, (u_le1 : R3 → ℂ) x = (uL : R3 → ℂ) x + (u_mid : R3 → ℂ) x) (x : R3) :
    ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ ≤
      16 * ‖(a : R3 → ℂ) x‖ * ‖(u_mid : R3 → ℂ) x‖ * (2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖) ^ 2 * ‖(u : R3 → ℂ) x‖ := by
  set W1 := weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x
  set W2 := weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x
  set W2H := weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x
  set W3 := weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x
  have hW1_0 : 0 ≤ W1 := weightFn_nonneg ε _ _ x
  have hW2_0 : 0 ≤ W2 := weightFn_nonneg ε _ _ x; have hW2_1 : W2 ≤ 1 := weightFn_le_one hε _ _ x
  have hW2H_0 : 0 ≤ W2H := weightFn_nonneg ε _ _ x
  have hW3_0 : 0 ≤ W3 := weightFn_nonneg ε _ _ x; have hW3_1 : W3 ≤ 1 := weightFn_le_one hε _ _ x
  rw [F_B_schwartz_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : W1 * ‖(u : R3 → ℂ) x‖ ≤ 2 * ‖(a : R3 → ℂ) x‖ :=
    (mul_le_mul_of_nonneg_left (by rw [hab x]; exact norm_add_le _ _) hW1_0).trans (weightFn_mul_sum_le hε _ _ x)
  have h2 : W2H * ‖(u : R3 → ℂ) x‖ ≤ 2 * ‖(uH : R3 → ℂ) x‖ :=
    (mul_le_mul_of_nonneg_left (by rw [hLH x, add_comm]; exact norm_add_le _ _) hW2H_0).trans (weightFn_mul_sum_le hε _ _ x)
  have h3 : W3 * ‖(uH : R3 → ℂ) x‖ ≤ 2 * ‖(u_mid : R3 → ℂ) x‖ :=
    (mul_le_mul_of_nonneg_left (by rw [hHsplit x]; exact norm_add_le _ _) hW3_0).trans (weightFn_mul_sum_le hε _ _ x)
  have h4 : W3 * ‖(u : R3 → ℂ) x‖ ≤ 2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖ := by
    have hu_tri : ‖(u : R3 → ℂ) x‖ ≤ ‖(u_le1 : R3 → ℂ) x‖ + ‖(u_hi1 : R3 → ℂ) x‖ := by
      have : (u : R3 → ℂ) x = (u_le1 : R3 → ℂ) x + (u_hi1 : R3 → ℂ) x := by rw [hLH x, hHsplit x, hle1 x]; ring
      rw [this]; exact norm_add_le _ _
    have hm_tri : ‖(u_mid : R3 → ℂ) x‖ ≤ ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖ := by
      have : (u_mid : R3 → ℂ) x = (u_le1 : R3 → ℂ) x - (uL : R3 → ℂ) x := eq_sub_of_add_eq' (hle1 x).symm
      rw [this]; exact norm_sub_le _ _
    have hw3_hi : W3 * ‖(u_hi1 : R3 → ℂ) x‖ ≤ ‖(u_mid : R3 → ℂ) x‖ := by
      dsimp only [W3, weightFn]
      set d3 := ‖(u_mid : R3 → ℂ) x‖ ^ 2 + ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 + (deltaFn ε x) ^ 2
      have hd3 : 0 < d3 := by have := deltaFn_pos hε x; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hd3]
      have hcs : ‖(u_mid : R3 → ℂ) x‖ * ‖(u_hi1 : R3 → ℂ) x‖ ≤ d3 := by
        nlinarith [sq_nonneg (‖(u_mid : R3 → ℂ) x‖ - ‖(u_hi1 : R3 → ℂ) x‖), pow_pos (deltaFn_pos hε x) 2]
      have hre : ‖(u_mid : R3 → ℂ) x‖ ^ 2 * ‖(u_hi1 : R3 → ℂ) x‖ = ‖(u_mid : R3 → ℂ) x‖ * (‖(u_mid : R3 → ℂ) x‖ * ‖(u_hi1 : R3 → ℂ) x‖) := by ring
      rw [hre]; exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    have hw3_le1 : W3 * ‖(u_le1 : R3 → ℂ) x‖ ≤ ‖(u_le1 : R3 → ℂ) x‖ := mul_le_of_le_one_left (norm_nonneg _) hW3_1
    have hmul := mul_le_mul_of_nonneg_left hu_tri hW3_0
    linarith
  have h23 : W2H * ‖(u : R3 → ℂ) x‖ * W3 ≤ 4 * ‖(u_mid : R3 → ℂ) x‖ := by
    have h2' := mul_le_mul_of_nonneg_right h2 hW3_0
    nlinarith [h3]
  have h4sq : (W3 * ‖(u : R3 → ℂ) x‖) ^ 2 ≤ (2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  have hre : W1 * (1 + W2) * W2H * W3 ^ 3 * (‖(u : R3 → ℂ) x‖ ^ 4 * ‖(u : R3 → ℂ) x‖) =
      (W1 * ‖(u : R3 → ℂ) x‖) * (1 + W2) * (W2H * ‖(u : R3 → ℂ) x‖ * W3) * (W3 * ‖(u : R3 → ℂ) x‖) ^ 2 * ‖(u : R3 → ℂ) x‖ := by ring
  rw [hre]
  have hm1 := mul_le_mul h1 (show 1 + W2 ≤ 2 by linarith) (by positivity) (by positivity)
  have hm2 := mul_le_mul hm1 h23 (by positivity) (by positivity)
  have hm3 := mul_le_mul hm2 h4sq (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hm3 (norm_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
lemma norm_F_A_schwartz_le {ε : ℝ} (hε : 0 < ε) (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x)
    (hHsplit : ∀ x, (uH : R3 → ℂ) x = (u_mid : R3 → ℂ) x + (u_hi1 : R3 → ℂ) x) (x : R3) :
    ‖(F_A_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ ≤
      2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 +
      48 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ +
      30 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
  set δ := deltaFn ε x
  have hδ : 0 < δ := deltaFn_pos hε x
  set W1 := weightFn ε (a : R3 → ℂ) (b : R3 → ℂ) x
  set W2 := weightFn ε (uL : R3 → ℂ) (uH : R3 → ℂ) x
  set W2H := weightFn ε (uH : R3 → ℂ) (uL : R3 → ℂ) x
  set W3 := weightFn ε (u_mid : R3 → ℂ) (u_hi1 : R3 → ℂ) x
  set d1 := ‖(a : R3 → ℂ) x‖ ^ 2 + ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  set d2 := ‖(uL : R3 → ℂ) x‖ ^ 2 + ‖(uH : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  set d3 := ‖(u_mid : R3 → ℂ) x‖ ^ 2 + ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 + δ ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hd3 : 0 < d3 := by positivity
  have hW1_0 : 0 ≤ W1 := weightFn_nonneg ε _ _ x; have hW1_1 : W1 ≤ 1 := weightFn_le_one hε _ _ x
  have hW2_0 : 0 ≤ W2 := weightFn_nonneg ε _ _ x; have hW2_1 : W2 ≤ 1 := weightFn_le_one hε _ _ x
  have hW2H_0 : 0 ≤ W2H := weightFn_nonneg ε _ _ x; have hW2H_1 : W2H ≤ 1 := weightFn_le_one hε _ _ x
  have hW3_0 : 0 ≤ W3 := weightFn_nonneg ε _ _ x; have hW3_1 : W3 ≤ 1 := weightFn_le_one hε _ _ x
  have h1mW1 : 1 - W1 = (‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2) / d1 := by
    have hdef : W1 = ‖(a : R3 → ℂ) x‖ ^ 2 / d1 := rfl
    rw [hdef]; field_simp [hd1.ne']; dsimp only [d1]; ring
  have h1mW2 : 1 - W2 = W2H + δ ^ 2 / d2 := by
    have hd2' : ‖(uH : R3 → ℂ) x‖ ^ 2 + ‖(uL : R3 → ℂ) x‖ ^ 2 + δ ^ 2 = d2 := by dsimp only [d2]; ring
    have hdef2 : W2 = ‖(uL : R3 → ℂ) x‖ ^ 2 / d2 := rfl
    have hdef2H : W2H = ‖(uH : R3 → ℂ) x‖ ^ 2 / d2 := by dsimp only [W2H, weightFn]; rw [hd2']
    rw [hdef2, hdef2H]; field_simp [hd2.ne']; dsimp only [d2]; ring
  have h1mW3 : 1 - W3 = (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 + δ ^ 2) / d3 := by
    have hdef : W3 = ‖(u_mid : R3 → ℂ) x‖ ^ 2 / d3 := rfl
    rw [hdef]; field_simp [hd3.ne']; dsimp only [d3]; ring
  have hcoef_eq : (1 - W1 * W2 ^ 2) - W1 * (1 + W2) * W2H * W3 ^ 3 =
      (1 - W1) + W1 * (1 + W2) * (δ ^ 2 / d2) + W1 * (1 + W2) * W2H * (1 - W3 ^ 3) := by
    have : 1 - W1 * W2 ^ 2 = (1 - W1) + W1 * (1 + W2) * (1 - W2) := by ring
    rw [this, h1mW2]; ring
  have h1mW3_3 : 0 ≤ 1 - W3 ^ 3 := by
    have : W3 ^ 3 ≤ 1 := (pow_le_pow_left₀ hW3_0 hW3_1 3).trans_eq (one_pow 3); linarith
  have hcoef_nn : 0 ≤ (1 - W1 * W2 ^ 2) - W1 * (1 + W2) * W2H * W3 ^ 3 := by
    rw [hcoef_eq]; positivity
  have heq : (F_A_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x =
      (((1 - W1 * W2 ^ 2) - W1 * (1 + W2) * W2H * W3 ^ 3 : ℝ) : ℂ) * (((‖(u : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (u : R3 → ℂ) x) := by
    change ((quinticS u : R3 → ℂ) x - (G_schwartz hε u a b uL uH : R3 → ℂ) x) - (F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x = _
    rw [quinticS_apply, G_schwartz_apply, F_B_schwartz_apply]; push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ‖(u : R3 → ℂ) x‖ ^ 4 * ‖(u : R3 → ℂ) x‖ = ‖(u : R3 → ℂ) x‖ ^ 5 by ring, hcoef_eq, add_mul, add_mul]
  have hu2_d1 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d1 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(a : R3 → ℂ) x‖ + ‖(b : R3 → ℂ) x‖ := by rw [hab x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(a : R3 → ℂ) x‖ - ‖(b : R3 → ℂ) x‖), pow_pos hδ 2]
  have hu2_d2 : ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * d2 := by
    have htri : ‖(u : R3 → ℂ) x‖ ≤ ‖(uL : R3 → ℂ) x‖ + ‖(uH : R3 → ℂ) x‖ := by rw [hLH x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(uL : R3 → ℂ) x‖ - ‖(uH : R3 → ℂ) x‖), pow_pos hδ 2]
  have huH2_d3 : ‖(uH : R3 → ℂ) x‖ ^ 2 ≤ 2 * d3 := by
    have htri : ‖(uH : R3 → ℂ) x‖ ≤ ‖(u_mid : R3 → ℂ) x‖ + ‖(u_hi1 : R3 → ℂ) x‖ := by rw [hHsplit x]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(u_mid : R3 → ℂ) x‖ - ‖(u_hi1 : R3 → ℂ) x‖), pow_pos hδ 2]
  have hT1 : (1 - W1) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 + 2 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
    rw [h1mW1, div_mul_eq_mul_div, div_le_iff₀ hd1, show ‖(u : R3 → ℂ) x‖ ^ 5 = ‖(u : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 by ring]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_d1 (by positivity : 0 ≤ ‖(b : R3 → ℂ) x‖ ^ 2 + δ ^ 2)) (by positivity : 0 ≤ ‖(u : R3 → ℂ) x‖ ^ 3)
    linarith
  have hT2 : W1 * (1 + W2) * (δ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 4 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
    have h1 : W1 * (1 + W2) ≤ 2 := by nlinarith
    have h2 : (δ ^ 2 / d2) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 2 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd2, show ‖(u : R3 → ℂ) x‖ ^ 5 = ‖(u : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 by ring]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_d2 (sq_nonneg δ)) (by positivity : 0 ≤ ‖(u : R3 → ℂ) x‖ ^ 3); linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    rw [mul_assoc] at h3 ⊢; linarith
  have hT3 : W1 * (1 + W2) * W2H * (1 - W3 ^ 3) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
      48 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ + 24 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
    have h3_le : 1 - W3 ^ 3 ≤ 3 * (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3) + 3 * (δ ^ 2 / d3) := by
      have hf : 1 - W3 ^ 3 = (1 + W3 + W3 ^ 2) * (1 - W3) := by ring
      have h13 : 1 + W3 + W3 ^ 2 ≤ 3 := by nlinarith
      rw [hf, h1mW3, add_div]
      have := mul_le_mul_of_nonneg_right h13 (show 0 ≤ ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3 + δ ^ 2 / d3 by positivity)
      linarith
    have hW1u2 : W1 * ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * ‖(a : R3 → ℂ) x‖ ^ 2 := by
      dsimp only [W1, weightFn]; rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
      have := mul_le_mul_of_nonneg_left hu2_d1 (sq_nonneg ‖(a : R3 → ℂ) x‖); linarith
    have hW2Hu2 : W2H * ‖(u : R3 → ℂ) x‖ ^ 2 ≤ 2 * ‖(uH : R3 → ℂ) x‖ ^ 2 := by
      have hd2' : ‖(uH : R3 → ℂ) x‖ ^ 2 + ‖(uL : R3 → ℂ) x‖ ^ 2 + δ ^ 2 = d2 := by dsimp only [d2]; ring
      dsimp only [W2H, weightFn, δ]; rw [hd2', div_mul_eq_mul_div, div_le_iff₀ hd2]
      have := mul_le_mul_of_nonneg_left hu2_d2 (sq_nonneg ‖(uH : R3 → ℂ) x‖); linarith
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_le (by positivity : 0 ≤ W1 * (1 + W2) * W2H)) (by positivity : 0 ≤ ‖(u : R3 → ℂ) x‖ ^ 5)
    have hA : W1 * (1 + W2) * W2H * (3 * (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤
        48 * ‖(a : R3 → ℂ) x‖ ^ 2 * ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ := by
      have hre : W1 * (1 + W2) * W2H * (3 * (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 =
          3 * (1 + W2) * (W1 * ‖(u : R3 → ℂ) x‖ ^ 2) * (W2H * ‖(u : R3 → ℂ) x‖ ^ 2 / d3) * ‖(u_hi1 : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ := by ring
      rw [hre]
      have hq : W2H * ‖(u : R3 → ℂ) x‖ ^ 2 / d3 ≤ 4 := by
        rw [div_le_iff₀ hd3]; linarith only [hW2Hu2, huH2_d3]
      have h1 : 3 * (1 + W2) ≤ 6 := by linarith only [hW2_1]
      have h2 := mul_le_mul h1 hW1u2 (by positivity) (by norm_num)
      have h3 := mul_le_mul h2 hq (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    have hB : W1 * (1 + W2) * W2H * (3 * (δ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 ≤ 24 * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by
      have hre : W1 * (1 + W2) * W2H * (3 * (δ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 =
          3 * W1 * (1 + W2) * (W2H * ‖(u : R3 → ℂ) x‖ ^ 2 / d3) * δ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3 := by ring
      rw [hre]
      have hq : W2H * ‖(u : R3 → ℂ) x‖ ^ 2 / d3 ≤ 4 := by rw [div_le_iff₀ hd3]; linarith only [hW2Hu2, huH2_d3]
      have h1 : 3 * W1 * (1 + W2) ≤ 6 := by nlinarith only [hW1_0, hW1_1, hW2_0, hW2_1]
      have h2 := mul_le_mul h1 hq (by positivity) (by norm_num)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg δ)) (by positivity)).trans_eq (by ring)
    have hdist : W1 * (1 + W2) * W2H * (3 * (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3) + 3 * (δ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 =
        W1 * (1 + W2) * W2H * (3 * (‖(u_hi1 : R3 → ℂ) x‖ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 +
        W1 * (1 + W2) * W2H * (3 * (δ ^ 2 / d3)) * ‖(u : R3 → ℂ) x‖ ^ 5 := by ring
    linarith only [hstep, hA, hB, hdist]
  linarith only [hT1, hT2, hT3]

lemma F_A_L1_sq_pointwise_bound {E η ε M : ℝ} (hE : 0 < E) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M)
    (u a b uL uH u_mid u_hi1 : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x)
    (hHsplit : ∀ x, (uH : R3 → ℂ) x = (u_mid : R3 → ℂ) x + (u_hi1 : R3 → ℂ) x)
    (hb_eq : b = P_gtS M hM u) (hhi1_eq : u_hi1 = P_gtS 1 one_pos u)
    (hgrad_u : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E)
    (hgrad_a_η : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η) :
    ENNReal.ofReal ((∫ x : R3, ‖(F_A_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖) ^ 2) ≤
      ENNReal.ofReal (12 * (4096 * (3 * E) ^ 3) ^ (3 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * M⁻¹ +
        2700 * (3 * Real.pi) ^ 3 * (4096 * (3 * E) ^ 3) * ε ^ 4) +
      ENNReal.ofReal (3 * (48 * (16 * 4 * Real.pi ^ 2 * η) * (C_para * (3 * E))) ^ 2) *
        (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (1 : ℤ) (1 + (N : ℤ))).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) ^ (2 : ℝ) := by
  have hu6 : ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 :=
    (OMA.Energy3D.sobolev_L6_le_H1 u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_u 3) (by norm_num))
  have hb6 : ∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 := by
    have hgb : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (b : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E :=
      (Finset.sum_le_sum fun r _ => by rw [hb_eq]; exact grad_L2_P_gtS_le hM r u).trans hgrad_u
    exact (OMA.Energy3D.sobolev_L6_le_H1 b).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgb 3) (by norm_num))
  -- `∫ ‖b‖^2 ≤ M⁻² * (3 E)` from Plancherel and `1 - φ(M⁻¹ • ξ) = 0` on `‖ξ‖ ≤ M`
  have hb2 : ∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 2 ≤ M⁻¹ ^ 2 * (3 * E) := by
    rw [plancherel_L2 b]
    have hFb : ∀ ξ : R3, fourier (b : R3 → ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (u : R3 → ℂ) ξ := fun ξ => by
      rw [hb_eq, P_gtS, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
      change (SchwartzMap.fourierTransformCLM ℂ (u - P_leS M hM u)) ξ = _
      rw [map_sub]; change fourier (u : R3 → ℂ) ξ - fourier (P_leS M hM u : R3 → ℂ) ξ = _
      rw [P_leS, fourier_multOp]; change _ - ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * _ = _; rw [SchwartzMap.fourier_coe]; push_cast; ring
    have hkin := freq_kin_integrable u
    have hpl := plancherel_kinetic_exact u
    have h9u : ∀ r : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2) volume := fun r => by
      simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc r u) (p := 2) (by norm_num)
    rw [integral_finset_sum Finset.univ fun r _ => h9u r] at hpl
    have hkin_le : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 ≤ 3 * E := by
      have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [integral_nonneg (μ := volume) (f := fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) fun _ => by positivity]
    refine (integral_mono (by simpa [SchwartzMap.fourier_coe] using OMA.Energy3D.schwartz_integrable_pow (fourier b) 2 (by norm_num))
      (hkin.const_mul (M⁻¹ ^ 2)) fun ξ => ?_).trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hkin_le (sq_nonneg _))
    rw [hFb ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [φBump_le_one (M⁻¹ • ξ)]), mul_pow]
    by_cases hξ : ‖ξ‖ ≤ M
    · have hφ1 : φBump (M⁻¹ • ξ) = 1 := φBump_eq_one (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_one hM]; exact hξ)
      rw [hφ1, sub_self, zero_pow (by norm_num), zero_mul]; positivity
    · push Not at hξ
      have h1m : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
        have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
      have hMle : 1 ≤ M⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
        rw [← mul_pow]; exact one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hM]; exact hξ.le)
      calc (1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2
          ≤ 1 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h1m (sq_nonneg _)
        _ ≤ (M⁻¹ ^ 2 * ‖ξ‖ ^ 2) * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hMle (sq_nonneg _)
        _ = M⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) := by ring
  -- Term 1: `∫⁻ 2 ‖b‖^2 ‖u‖^3 ≤ eR (2 * (4096*(3E)^3)^(3/4) * (3E)^(1/4) * M^(-1/2))`
  have hT1 : ∫⁻ x : R3, ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) ≤
      ENNReal.ofReal (2 * (4096 * (3 * E) ^ 3) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 4 : ℝ) * M⁻¹ ^ (1 / 2 : ℝ)) := by
    have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hmb2 : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 2)) volume := (ENNReal.continuous_ofReal.comp (b.continuous.norm.pow 2)).aemeasurable
    have hmu3 : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3)) volume := (ENNReal.continuous_ofReal.comp (u.continuous.norm.pow 3)).aemeasurable
    have hmul : ∫⁻ x : R3, ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) =
        ENNReal.ofReal 2 * ∫⁻ x : R3, ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 2) * ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    rw [hmul]
    have hcs1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c hmb2 hmu3
    have hu6_e : (∫⁻ x : R3, (ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
      have heq : ∫⁻ x : R3, (ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow u 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hu6 (by norm_num))
    have hb4_e : (∫⁻ x : R3, (ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((M⁻¹ ^ 2 * (3 * E)) ^ (1 / 4 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 4 : ℝ)) := by
      have hmb1 : AEMeasurable (fun x : R3 => ENNReal.ofReal ‖(b : R3 → ℂ) x‖) volume := (ENNReal.continuous_ofReal.comp b.continuous.norm).aemeasurable
      have hmb3 : AEMeasurable (fun x : R3 => ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 3)) volume := (ENNReal.continuous_ofReal.comp (b.continuous.norm.pow 3)).aemeasurable
      have heq : ∫⁻ x : R3, (ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 2)) ^ (2 : ℝ) =
          ∫⁻ x : R3, ENNReal.ofReal ‖(b : R3 → ℂ) x‖ * ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 3) :=
        lintegral_congr fun x => by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
      rw [heq]
      have hcs2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c hmb1 hmb3
      have hb2_e : (∫⁻ x : R3, (ENNReal.ofReal ‖(b : R3 → ℂ) x‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((M⁻¹ ^ 2 * (3 * E)) ^ (1 / 2 : ℝ)) := by
        have heq2 : ∫⁻ x : R3, (ENNReal.ofReal ‖(b : R3 → ℂ) x‖) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow b 2 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
          exact lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        rw [heq2, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb2 (by norm_num))
      have hb6_e : (∫⁻ x : R3, (ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
        have heq6 : ∫⁻ x : R3, (ENNReal.ofReal (‖(b : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(b : R3 → ℂ) x‖ ^ 6) := by
          rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow b 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
          exact lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        rw [heq6, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hb6 (by norm_num))
      refine (ENNReal.rpow_le_rpow (hcs2.trans (mul_le_mul' hb2_e hb6_e)) (by norm_num)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    refine (mul_le_mul_left' (hcs1.trans (mul_le_mul' hb4_e hu6_e)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]; congr 1
    rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast M⁻¹ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    have hadd : (4096 * (3 * E) ^ 3) ^ (1 / 4 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ) = (4096 * (3 * E) ^ 3) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [← hadd]; ring
  -- Term 2: `48 ‖a‖^2 ‖u_hi1‖^2 ‖u‖` via `paratripleprod_L32` at `n = 0`!
  have hT2 : ∫⁻ x : R3, ENNReal.ofReal 48 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(u_hi1 : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ)) ≤
      ENNReal.ofReal (48 * (16 * 4 * Real.pi ^ 2 * η) * (C_para * (3 * E))) *
        (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (1 : ℤ) (1 + (N : ℤ))).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h3c : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h3c (a.continuous.enorm.aemeasurable.pow_const (2 : ℝ))
      ((u_hi1.continuous.enorm.aemeasurable.pow_const (2 : ℝ)).mul u.continuous.enorm.aemeasurable)
    have ha6 : (∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ ENNReal.ofReal (16 * 4 * Real.pi ^ 2 * η) := by
      have heq : ∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow a 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by rw [← ENNReal.rpow_mul, show (2 : ℝ) * 3 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      have hle : ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6 ≤ (16 * 4 * Real.pi ^ 2 * η) ^ 3 :=
        ((OMA.Energy3D.sobolev_L6_le_H1 a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_a_η 3) (by norm_num))).trans_eq (by ring)
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle (by norm_num)).trans_eq (by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num))
    have hpara := paratripleprod_L32 hE 0 u hgrad_u
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hH
    have hu_hi1_eq : u_hi1 = P_gtS ((2 : ℝ) ^ (0 : ℤ)) (by positivity) u := by rw [hhi1_eq]; simp
    rw [hu_hi1_eq] at hH ⊢
    have hpara' : (∫⁻ x : R3, (‖(P_gtS ((2 : ℝ) ^ (0 : ℤ)) (by positivity) u : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ENNReal.ofReal (C_para * (3 * E)) * (⨆ N : ℕ, ENNReal.ofReal ((Finset.Icc (1 : ℤ) (1 + (N : ℤ))).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun k => ((2 : ℝ) ^ k) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS k u : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))) := by
      simpa only [zero_add] using hpara
    refine (mul_le_mul_left' (hH.trans (mul_le_mul' ha6 hpara')) _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  -- Term 3: `30 δ^2 ‖u‖^3` via `integral_deltaFn_pow4_le`
  have hT3 : ∫⁻ x : R3, ENNReal.ofReal (30 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) ≤
      ENNReal.ofReal (30 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
    have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hmul : ∫⁻ x : R3, ENNReal.ofReal (30 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) =
        ENNReal.ofReal 30 * ∫⁻ x : R3, ENNReal.ofReal ((deltaFn ε x) ^ 2) * ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    rw [hmul]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c
      (ENNReal.continuous_ofReal.comp ((continuous_deltaFn ε).pow 2)).aemeasurable
      (ENNReal.continuous_ofReal.comp (u.continuous.norm.pow 3)).aemeasurable
    have hd4 : (∫⁻ x : R3, (ENNReal.ofReal ((deltaFn ε x) ^ 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ)) := by
      have hdel := integral_deltaFn_pow4_le hε hε1
      have heq : ∫⁻ x : R3, (ENNReal.ofReal ((deltaFn ε x) ^ 2)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, (deltaFn ε x) ^ 4) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdel.1 (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hdel.2 (by norm_num))
    have hu6_e : (∫⁻ x : R3, (ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) := by
      have heq : ∫⁻ x : R3, (ENNReal.ofReal (‖(u : R3 → ℂ) x‖ ^ 3)) ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow u 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
        exact lintegral_congr fun x => by rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hu6 (by norm_num))
    refine (mul_le_mul_left' (hH.trans (mul_le_mul' hd4 hu6_e)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  -- Combine T1 + T2 + T3 and square!
  have hsum3 : ENNReal.ofReal (∫ x : R3, ‖(F_A_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖) ≤
      (∫⁻ x : R3, ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)) +
      (∫⁻ x : R3, ENNReal.ofReal 48 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(u_hi1 : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) +
      (∫⁻ x : R3, ENNReal.ofReal (30 * (deltaFn ε x) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (F_A_schwartz hε u a b uL uH u_mid u_hi1).integrable.norm (ae_of_all _ fun _ => norm_nonneg _)]
    have hm1 : AEMeasurable (fun x : R3 => ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3)) volume :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.mul (b.continuous.norm.pow 2)).mul (u.continuous.norm.pow 3))).aemeasurable
    have hm2 : AEMeasurable (fun x : R3 => ENNReal.ofReal 48 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(u_hi1 : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) volume :=
      aemeasurable_const.mul ((a.continuous.enorm.aemeasurable.pow_const _).mul ((u_hi1.continuous.enorm.aemeasurable.pow_const _).mul u.continuous.enorm.aemeasurable))
    have hm12 : AEMeasurable (fun x : R3 => ENNReal.ofReal (2 * ‖(b : R3 → ℂ) x‖ ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 3) +
        ENNReal.ofReal 48 * (‖(a : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * (‖(u_hi1 : R3 → ℂ) x‖ₑ ^ (2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ))) volume := hm1.add hm2
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (norm_F_A_schwartz_le hε u a b uL uH u_mid u_hi1 hab hLH hHsplit x)).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]; ring
  have hsq3 : ∀ X Y Z : ℝ≥0∞, (X + Y + Z) ^ (2 : ℝ) ≤ 3 * X ^ (2 : ℝ) + 3 * Y ^ (2 : ℝ) + 3 * Z ^ (2 : ℝ) := fun X Y Z => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    cases X with
    | top => simp
    | coe x =>
      cases Y with
      | top => simp
      | coe y =>
        cases Z with
        | top => simp
        | coe z =>
          norm_cast; rw [← NNReal.coe_le_coe]; push_cast
          nlinarith [sq_nonneg ((x : ℝ) - y), sq_nonneg ((x : ℝ) - z), sq_nonneg ((y : ℝ) - z)]
  have hcomb := (ENNReal.rpow_le_rpow (hsum3.trans (add_le_add (add_le_add hT1 hT2) hT3)) (by norm_num : (0 : ℝ) ≤ 2)).trans (hsq3 _ _ _)
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num), Real.rpow_two] at hcomb
  refine hcomb.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by have := C_para_nonneg; positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc (ENNReal.ofReal 3), ← ENNReal.ofReal_mul (by norm_num),
    add_right_comm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by rw [Real.rpow_two])) _)
  have h1sq : (2 * (4096 * (3 * E) ^ 3) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 4 : ℝ) * M⁻¹ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      4 * (4096 * (3 * E) ^ 3) ^ (3 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * M⁻¹ := by
    rw [Real.rpow_two, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (_ ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3sq : (30 * (ε ^ 4 * (3 * Real.pi) ^ 3) ^ (1 / 2 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      900 * (3 * Real.pi) ^ 3 * (4096 * (3 * E) ^ 3) * ε ^ 4 := by
    rw [Real.rpow_two, mul_pow, mul_pow,
      ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num; ring
  rw [h1sq, h3sq]; linarith

lemma F_B_L65_sq_pointwise_bound {E η ε : ℝ} (hE : 0 < E) (hη : 0 < η) (hε : 0 < ε)
    (u a b uL uH u_le1 u_mid u_hi1 : SchwartzMap R3 ℂ)
    (hab : ∀ x, (u : R3 → ℂ) x = (a : R3 → ℂ) x + (b : R3 → ℂ) x)
    (hLH : ∀ x, (u : R3 → ℂ) x = (uL : R3 → ℂ) x + (uH : R3 → ℂ) x)
    (hHsplit : ∀ x, (uH : R3 → ℂ) x = (u_mid : R3 → ℂ) x + (u_hi1 : R3 → ℂ) x)
    (hle1 : ∀ x, (u_le1 : R3 → ℂ) x = (uL : R3 → ℂ) x + (u_mid : R3 → ℂ) x)
    (hgrad_u : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E)
    (hgrad_a_η : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (a : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η) :
    ENNReal.ofReal ((∫ x : R3, ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
      ENNReal.ofReal (256 * (16 * 4 * Real.pi ^ 2 * η) * (16 * (3 * E)) * ∫ x : R3, ‖(u_mid : R3 → ℂ) x‖ ^ 2) *
        (128 * (⨆ x : R3, ‖(u_le1 : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) + 8 * (⨆ x : R3, ‖(uL : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) := by
  have hFB_i := schwartz_integrable_norm_rpow (F_B_schwartz hε u a b uL uH u_mid u_hi1) (p := 6 / 5) (by norm_num)
  have hof : ENNReal.ofReal ((∫ x : R3, ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) =
      (∫⁻ x : R3, ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hFB_i (ae_of_all _ fun _ => by positivity)]
    congr 2; ext x; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [hof]
  set S1 : ℝ≥0∞ := ⨆ x : R3, ‖(u_le1 : R3 → ℂ) x‖ₑ
  set S2 : ℝ≥0∞ := ⨆ x : R3, ‖(uL : R3 → ℂ) x‖ₑ
  set S : ℝ≥0∞ := 2 * S1 + S2
  have hpt : ∀ x : R3, ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) ≤
      (ENNReal.ofReal 16 ^ (6 / 5 : ℝ) * S ^ (12 / 5 : ℝ)) *
        (‖(a : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) * (‖(u_mid : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ))) := fun x => by
    have h1 : ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ₑ ≤
        ENNReal.ofReal 16 * S ^ (2 : ℝ) * (‖(a : R3 → ℂ) x‖ₑ * (‖(u_mid : R3 → ℂ) x‖ₑ * ‖(u : R3 → ℂ) x‖ₑ)) := by
      have hS_le : ENNReal.ofReal ((2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖) ^ 2) ≤ S ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (norm_nonneg _),
          ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp, ofReal_norm, ofReal_norm,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        exact pow_le_pow_left' (add_le_add (mul_le_mul_left' (le_iSup (fun z : R3 => ‖(u_le1 : R3 → ℂ) z‖ₑ) x) _)
          (le_iSup (fun z : R3 => ‖(uL : R3 → ℂ) z‖ₑ) x)) 2
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_F_B_schwartz_le hε u a b uL uH u_le1 u_mid u_hi1 hab hLH hHsplit hle1 x)).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ofReal_norm, ofReal_norm, ofReal_norm]
      have hre : ENNReal.ofReal 16 * ‖(a : R3 → ℂ) x‖ₑ * ‖(u_mid : R3 → ℂ) x‖ₑ *
          ENNReal.ofReal ((2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖) ^ 2) * ‖(u : R3 → ℂ) x‖ₑ =
          ENNReal.ofReal 16 * ENNReal.ofReal ((2 * ‖(u_le1 : R3 → ℂ) x‖ + ‖(uL : R3 → ℂ) x‖) ^ 2) *
            (‖(a : R3 → ℂ) x‖ₑ * (‖(u_mid : R3 → ℂ) x‖ₑ * ‖(u : R3 → ℂ) x‖ₑ)) := by ring
      rw [hre]; exact mul_le_mul_right' (mul_le_mul_left' hS_le _) _
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (6 / 5) = 12 / 5 by norm_num] at h2
    exact h2
  have h5c : (5 : ℝ).HolderConjugate (5 / 4) := by rw [Real.holderConjugate_iff]; norm_num
  have h53c : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h5c (a.continuous.enorm.aemeasurable.pow_const (6 / 5 : ℝ))
    ((u_mid.continuous.enorm.aemeasurable.pow_const (6 / 5 : ℝ)).mul (u.continuous.enorm.aemeasurable.pow_const (6 / 5 : ℝ)))
  have hH2 : (∫⁻ x : R3, (‖(u_mid : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) ≤
      (∫⁻ x : R3, ‖(u_mid : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 / 5 : ℝ) * (∫⁻ x : R3, ‖(u : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 5 : ℝ) := by
    have heq : ∫⁻ x : R3, (‖(u_mid : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 / 4 : ℝ) =
        ∫⁻ x : R3, ‖(u_mid : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) * ‖(u : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ) :=
      lintegral_congr fun x => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (6 / 5 : ℝ) * (5 / 4) = 3 / 2 by norm_num]
    rw [heq]
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h53c
      (u_mid.continuous.enorm.aemeasurable.pow_const (3 / 2 : ℝ)) (u.continuous.enorm.aemeasurable.pow_const (3 / 2 : ℝ))
    have hm1 : ∫⁻ x : R3, (‖(u_mid : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ∫⁻ x : R3, ‖(u_mid : R3 → ℂ) x‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun x => by rw [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (4 / 3) = 2 by norm_num]
    have hm2 : ∫⁻ x : R3, (‖(u : R3 → ℂ) x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ) = ∫⁻ x : R3, ‖(u : R3 → ℂ) x‖ₑ ^ (6 : ℝ) :=
      lintegral_congr fun x => by rw [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * 4 = 6 by norm_num]
    rw [hm1, hm2] at hh
    refine (ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 4 / 5)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have ha6_e : (∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 : ℝ)) = ENNReal.ofReal (∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) := by
    rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow a 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by rw [← ENNReal.rpow_mul, show (6 / 5 : ℝ) * 5 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hu6_e : (∫⁻ x : R3, ‖(u : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) = ENNReal.ofReal (∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) := by
    rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow u 6 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hmid2_e : (∫⁻ x : R3, ‖(u_mid : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ x : R3, ‖(u_mid : R3 → ℂ) x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (OMA.Energy3D.schwartz_integrable_pow u_mid 2 (by norm_num)) (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun x => by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have ha6_le : ∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6 ≤ (16 * 4 * Real.pi ^ 2 * η) ^ 3 :=
    ((OMA.Energy3D.sobolev_L6_le_H1 a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_a_η 3) (by norm_num))).trans_eq (by ring)
  have hu6_le : ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6 ≤ (16 * (3 * E)) ^ 3 :=
    ((OMA.Energy3D.sobolev_L6_le_H1 u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgrad_u 3) (by norm_num))).trans_eq (by ring)
  have hS4 : S ^ (4 : ℝ) ≤ 128 * S1 ^ (4 : ℝ) + 8 * S2 ^ (4 : ℝ) := by
    have hgen : ∀ x1 x2 : ℝ≥0∞, (2 * x1 + x2) ^ (4 : ℝ) ≤ 128 * x1 ^ (4 : ℝ) + 8 * x2 ^ (4 : ℝ) := fun x1 x2 => by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
      cases x1 with
      | top => simp
      | coe s1 =>
        cases x2 with
        | top => simp
        | coe s2 =>
          norm_cast; rw [← NNReal.coe_le_coe]; push_cast
          have h1 : (2 * (s1 : ℝ) + s2) ^ 2 ≤ 2 * (2 * s1) ^ 2 + 2 * (s2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * (s1 : ℝ) - s2)]
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          nlinarith [sq_nonneg (2 * (2 * (s1 : ℝ)) ^ 2 - 2 * (s2 : ℝ) ^ 2)]
    exact hgen S1 S2
  have hS1_ne : S1 ≠ ⊤ := by
    obtain ⟨C, hC⟩ := u_le1.decay' 0 0
    exact lt_top_iff_ne_top.mp (lt_of_le_of_lt (iSup_le fun x => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by have := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this)) ENNReal.ofReal_lt_top)
  have hS2_ne : S2 ≠ ⊤ := by
    obtain ⟨C, hC⟩ := uL.decay' 0 0
    exact lt_top_iff_ne_top.mp (lt_of_le_of_lt (iSup_le fun x => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by have := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this)) ENNReal.ofReal_lt_top)
  have hconst_ne : ENNReal.ofReal 16 ^ (6 / 5 : ℝ) * S ^ (12 / 5 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hS1_ne, hS2_ne⟩))
  have hmain : ∫⁻ x : R3, ‖(F_B_schwartz hε u a b uL uH u_mid u_hi1 : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ) ≤
      (ENNReal.ofReal 16 ^ (6 / 5 : ℝ) * S ^ (12 / 5 : ℝ)) *
        ((∫⁻ x : R3, (‖(a : R3 → ℂ) x‖ₑ ^ (6 / 5 : ℝ)) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) *
          ((∫⁻ x : R3, ‖(u_mid : R3 → ℂ) x‖ₑ ^ (2 : ℝ)) ^ (3 / 5 : ℝ) *
            (∫⁻ x : R3, ‖(u : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 5 : ℝ))) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ hconst_ne]
    rw [show (1 : ℝ) / (5 / 4) = 4 / 5 by norm_num] at hH1
    exact mul_le_mul_left' (hH1.trans (mul_le_mul_left' hH2 _)) _
  refine (ENNReal.rpow_le_rpow hmain (by norm_num : (0 : ℝ) ≤ 5 / 3)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (6 / 5 : ℝ) * (5 / 3) = ((2 : ℕ) : ℝ) by norm_num, show (12 / 5 : ℝ) * (5 / 3) = 4 by norm_num,
    show (1 : ℝ) / 5 * (5 / 3) = 1 / 3 by norm_num, show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, ENNReal.rpow_one,
    ha6_e, hu6_e, hmid2_e, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.rpow_natCast,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
  have ha_bd : (∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ 16 * 4 * Real.pi ^ 2 * η :=
    (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ha6_le (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hu_bd : (∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ 16 * (3 * E) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hu6_le (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
  have hre : ENNReal.ofReal (16 ^ 2) * S ^ (4 : ℝ) *
      (ENNReal.ofReal ((∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ)) *
        (ENNReal.ofReal (∫ x : R3, ‖(u_mid : R3 → ℂ) x‖ ^ 2) * ENNReal.ofReal ((∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ)))) =
      (ENNReal.ofReal (16 ^ 2) * ENNReal.ofReal ((∫ x : R3, ‖(a : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ)) *
        ENNReal.ofReal ((∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ)) * ENNReal.ofReal (∫ x : R3, ‖(u_mid : R3 → ℂ) x‖ ^ 2)) * S ^ (4 : ℝ) := by ring
  rw [hre]
  refine mul_le_mul' ?_ hS4
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul ha_bd hu_bd (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 16 ^ 2)
  have h2 := mul_le_mul_of_nonneg_right h1 (integral_nonneg (μ := volume) (f := fun x : R3 => ‖(u_mid : R3 → ℂ) x‖ ^ 2) fun _ => sq_nonneg _)
  norm_num at h2 ⊢; linarith


private lemma grad_L2_sum_le_of_energy {l E : ℝ} (s : LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) (uS : SchwartzMap R3 ℂ) (huS : s.u t = (uS : R3 → ℂ))
    (hE : NLSCritical.energy (s.u t) ≤ (6 / 5) * E) :
    ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ (12 / 5) * E := by
  have h9 : ∀ r : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2) volume := fun r => by
    simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc r uS) (p := 2) (by norm_num)
  have h6 : Integrable (fun x : R3 => ‖(uS : R3 → ℂ) x‖ ^ 6) volume :=
    OMA.Energy3D.schwartz_integrable_pow uS 6 (by norm_num)
  have hle : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 2 * NLSCritical.energy (s.u t) := by
    rw [← integral_finset_sum Finset.univ fun r _ => h9 r, NLSCritical.energy, ← integral_const_mul]
    have heq : (fun x : R3 => 2 * ((1 / 2 : ℝ) * (∑ r : Fin 3, ‖fderiv ℝ (s.u t) x (e3 r)‖ ^ 2) + (1 / 6 : ℝ) * ‖s.u t x‖ ^ 6)) =
        fun x : R3 => 2 * ((1 / 2 : ℝ) * (∑ r : Fin 3, ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2) + (1 / 6 : ℝ) * ‖(uS : R3 → ℂ) x‖ ^ 6) := by
      ext x; rw [huS]
    rw [heq]
    refine integral_mono (integrable_finset_sum Finset.univ fun r _ => h9 r)
      ((((integrable_finset_sum Finset.univ fun r _ => h9 r).const_mul (1 / 2)).add (h6.const_mul (1 / 6))).const_mul 2) fun x => ?_
    have hnn : 0 ≤ ‖(uS : R3 → ℂ) x‖ ^ 6 := by positivity
    dsimp only; linarith only [hnn]
  linarith

private lemma freq_kin_le_of_grad_sum {B : ℝ} (uS : SchwartzMap R3 ℂ)
    (hgrad : ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ B) :
    ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2 ≤ B := by
  have hpl := plancherel_kinetic_exact uS
  have h9 : ∀ r : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (uS : R3 → ℂ) x (e3 r)‖ ^ 2) volume := fun r => by
    simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc r uS) (p := 2) (by norm_num)
  rw [integral_finset_sum Finset.univ fun r _ => h9 r] at hpl
  have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hnn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2 := integral_nonneg fun _ => by positivity
  nlinarith

private lemma grad_L2_P_leS_le_of_tight {M η : ℝ} (hM : 0 < M) (uS : SchwartzMap R3 ℂ)
    (htight : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * M}, ‖ξ‖ ^ 2 * ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2 ≤ η) :
    ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM uS : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η := by
  have hpl := plancherel_kinetic_exact (P_leS M hM uS)
  have h9 : ∀ r : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (P_leS M hM uS : R3 → ℂ) x (e3 r)‖ ^ 2) volume := fun r => by
    simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc r (P_leS M hM uS)) (p := 2) (by norm_num)
  rw [integral_finset_sum Finset.univ fun r _ => h9 r] at hpl
  rw [hpl]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hSm : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ 2 * M} := measurableSet_le continuous_norm.measurable measurable_const
  refine (integral_mono (freq_kin_integrable (P_leS M hM uS)) ((freq_kin_integrable uS).indicator hSm) fun ξ => ?_).trans
    (by rw [integral_indicator hSm]; exact htight)
  rw [fourier_P_leS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), mul_pow]
  by_cases hξ : ‖ξ‖ ≤ 2 * M
  · rw [Set.indicator_of_mem (show ξ ∈ {ξ : R3 | ‖ξ‖ ≤ 2 * M} from hξ)]
    have hφ1 : φBump (M⁻¹ • ξ) ^ 2 ≤ 1 := by
      have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
    have hnn : 0 ≤ ‖ξ‖ ^ 2 * ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2 := by positivity
    nlinarith
  · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : R3 | ‖ξ‖ ≤ 2 * M} from hξ)]
    push Not at hξ
    have hφ0 : φBump (M⁻¹ • ξ) = 0 := φBump_eq_zero (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div, le_div_iff₀ hM]; linarith)
    rw [hφ0]; simp


set_option maxHeartbeats 2400000 in
open Classical in
theorem h1_decomp_main :
    OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro E K₁ C_L hE hK₁ hC_L
  set A_1 : ℝ := 12 * (4096 * (3 * E) ^ 3) ^ (3 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ)
  set A_2 : ℝ := 3 * (48 * (16 * 4 * Real.pi ^ 2) * (C_para * (3 * E))) ^ 2
  set A_3 : ℝ := 2700 * (3 * Real.pi) ^ 3 * (4096 * (3 * E) ^ 3)
  set B_0 : ℝ := 256 * (16 * 4 * Real.pi ^ 2) * (16 * (3 * E))
  set B_1 : ℝ := B_0 * (136 * (C_4infty * (3 * E) * (C_L * (1 + K₁))))
  set G_0 : ℝ := 48 ^ 2 * 36 * (3 * E + (3 * Real.pi) ^ 3) * (16 * 4 * Real.pi ^ 2) * (64 * (3 * E))
  set G_1 : ℝ := 3 * G_0 * (C_4infty * (3 * E))
  have hA1 : 0 ≤ A_1 := by positivity
  have hA2 : 0 ≤ A_2 := by have := C_para_nonneg; positivity
  have hA3 : 0 ≤ A_3 := by positivity
  have hB1 : 0 ≤ B_1 := by have := C_4infty_nonneg; positivity
  have hG1 : 0 ≤ G_1 := by have := C_4infty_nonneg; positivity
  set C_N : ℝ := max (max (2 * A_1 * K₁) (A_2 * (C_L * (1 + K₁)))) (max B_1 (max G_1 1))
  have hCN : 0 < C_N := lt_of_lt_of_le one_pos ((le_max_right G_1 1).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C_N, hCN, fun {l a b η Rη X₁ X₂} hl ha hab hb hη hRη hX₁ hX₂ s N n hn hEn hNcont hNge1 hNint htight hLTS_lo hLTS_hi hX1_bd hX2_bd => ?_⟩
  set I : Set ℝ := Icc a b
  have hIsub : I ⊆ Icc (-l) l := Icc_subset_Icc ha hb
  set N_n : ℝ := (2 : ℝ) ^ n
  have hNn : 0 < N_n := by positivity
  have hNnh : 0 < N_n / 2 := by positivity
  have hNnh_eq : N_n / 2 = (2 : ℝ) ^ (n - 1) := by
    dsimp only [N_n]; rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  let uS : ℝ → SchwartzMap R3 ℂ := fun t => if ht : t ∈ Icc (-l) l then (s.schwartz t ht).choose else 0
  have huS : ∀ t ∈ I, s.u t = (uS t : R3 → ℂ) := fun t ht => by
    dsimp only [uS]; rw [dif_pos (hIsub ht)]; exact (s.schwartz t (hIsub ht)).choose_spec
  have hgrad_u : ∀ t ∈ I, ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 3 * E := fun t ht => by
    have h1 := grad_L2_sum_le_of_energy s (hIsub ht) (uS t) (huS t ht) (hEn t ht); linarith
  -- Choose ONE explicit `ε ∈ (0, 1]` with `(b - a) * A_3 * ε ^ 4 ≤ 1`!
  set ε : ℝ := min 1 (((b - a) * A_3 + 1)⁻¹)
  have hε : 0 < ε := lt_min one_pos (inv_pos.mpr (by have : 0 < b - a := sub_pos.mpr hab; positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_err : (b - a) * A_3 * ε ^ 4 ≤ 1 := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hε4 : ε ^ 4 ≤ ε := by
      have h3 : ε ^ 3 ≤ 1 := (pow_le_pow_left₀ hε.le hε1 3).trans_eq (one_pow 3)
      nlinarith [show ε ^ 4 = ε * ε ^ 3 by ring]
    have h1 := mul_le_mul_of_nonneg_left (hε4.trans (min_le_right _ _)) (mul_nonneg hba_pos.le hA3)
    exact h1.trans (by rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (b - a) * A_3 + 1)]; linarith)
  -- Frequency cutoff `Rpos t = N (t - a) / (2 * Rη)` on `I`
  let Rpos : ℝ → ℝ := fun t => if t ∈ I then N (t - a) / (2 * Rη) else 1 / (2 * Rη)
  have hRpos : ∀ t : ℝ, 0 < Rpos t := fun t => by
    dsimp only [Rpos]; split_ifs with ht
    · have := hNge1 (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩; positivity
    · positivity
  have hR_cont : ContinuousOn Rpos I := by
    have hsub : ContinuousOn (fun t : ℝ => t - a) I := (continuous_id.sub continuous_const).continuousOn
    exact ((hNcont.comp hsub fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).div_const _).congr fun t ht => if_pos ht
  have hRpos_inv_int : IntegrableOn (fun t : ℝ => (Rpos t)⁻¹) I volume ∧ ∫ t in I, (Rpos t)⁻¹ ≤ 2 * Rη * K₁ := by
    refine ⟨(hR_cont.inv₀ fun t _ => (hRpos t).ne').integrableOn_Icc, ?_⟩
    have heq : ∫ t in I, (Rpos t)⁻¹ = (2 * Rη) * ∫ t in I, (N (t - a))⁻¹ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => by dsimp only [Rpos]; rw [if_pos ht, inv_div, div_eq_mul_inv, mul_comm]
    rw [heq]
    have htr : ∫ t in I, (N (t - a))⁻¹ = ∫ r in Icc 0 (b - a), (N r)⁻¹ := by
      have hsh := (measurePreserving_add_left (volume : Measure ℝ) a).setIntegral_preimage_emb
        (measurableEmbedding_addLeft a) (fun t => (N (t - a))⁻¹) I
      have hpre : (fun r => a + r) ⁻¹' I = Icc 0 (b - a) := by
        ext r; simp only [mem_preimage, I, mem_Icc]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
      rw [hpre] at hsh; simpa only [add_sub_cancel_left] using hsh.symm
    rw [htr]; exact mul_le_mul_of_nonneg_left hNint (by positivity)
  have hgrad_a_η : ∀ t ∈ I, ∑ r : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS (Rpos t) (hRpos t) (uS t) : R3 → ℂ) x (e3 r)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η := fun t ht => by
    refine grad_L2_P_leS_le_of_tight (hRpos t) (uS t) ?_
    have hta : t - a ∈ Icc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2R : 2 * Rpos t = N (t - a) / Rη := by dsimp only [Rpos]; rw [if_pos ht]; field_simp [show (0 : ℝ) < Rη by positivity]
    rw [h2R, ← huS t ht]; have ht_mk := htight (t - a) hta; rwa [show a + (t - a) = t by ring] at ht_mk
  -- Define `aS`, `bS`, `uLS`, `uHS`, `u_le1`, `u_mid`, `u_hi1`, `FAS`, `FBS`, `GS`
  let aS : ℝ → SchwartzMap R3 ℂ := fun t => P_leS (Rpos t) (hRpos t) (uS t)
  let bS : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS (Rpos t) (hRpos t) (uS t)
  let uLS : ℝ → SchwartzMap R3 ℂ := fun t => P_leS (N_n / 2) hNnh (uS t)
  let uHS : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS (N_n / 2) hNnh (uS t)
  let u_le1 : ℝ → SchwartzMap R3 ℂ := fun t => P_leS 1 one_pos (uS t)
  let u_mid : ℝ → SchwartzMap R3 ℂ := fun t => P_annS N_n 1 hNn one_pos (uS t)
  let u_hi1 : ℝ → SchwartzMap R3 ℂ := fun t => P_gtS 1 one_pos (uS t)
  let FAS : ℝ → SchwartzMap R3 ℂ := fun t => F_A_schwartz hε (uS t) (aS t) (bS t) (uLS t) (uHS t) (u_mid t) (u_hi1 t)
  let FBS : ℝ → SchwartzMap R3 ℂ := fun t => F_B_schwartz hε (uS t) (aS t) (bS t) (uLS t) (uHS t) (u_mid t) (u_hi1 t)
  let GS : ℝ → SchwartzMap R3 ℂ := fun t => G_schwartz hε (uS t) (aS t) (bS t) (uLS t) (uHS t)
  have hHsplit : ∀ t x, (uHS t : R3 → ℂ) x = (u_mid t : R3 → ℂ) x + (u_hi1 t : R3 → ℂ) x := fun t x => by
    change (uS t : R3 → ℂ) x - (uLS t : R3 → ℂ) x = ((u_le1 t : R3 → ℂ) x - (uLS t : R3 → ℂ) x) + ((uS t : R3 → ℂ) x - (u_le1 t : R3 → ℂ) x); ring
  have hle1_sp : ∀ t x, (u_le1 t : R3 → ℂ) x = (uLS t : R3 → ℂ) x + (u_mid t : R3 → ℂ) x := fun t x => by
    change (u_le1 t : R3 → ℂ) x = (uLS t : R3 → ℂ) x + ((u_le1 t : R3 → ℂ) x - (uLS t : R3 → ℂ) x); ring
  have hsum_q : ∀ t, quinticS (uS t) = FAS t + FBS t + GS t := fun t => by
    dsimp only [FAS, FBS, GS, F_A_schwartz, F_schwartz]; abel
  -- Joint continuity
  have hu_jc : ContinuousOn (fun p : ℝ × R3 => (uS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    (s.smooth.continuousOn.mono (Set.prod_mono hIsub Subset.rfl)).congr fun p hp => congr_fun (huS p.1 hp.1).symm p.2
  have ha_jc := P_leS_joint_continuousOn_L6 ha hb s uS huS Rpos hRpos hR_cont
  have hb_jc : ContinuousOn (fun p : ℝ × R3 => (bS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := hu_jc.sub ha_jc
  have huL_jc := P_leS_joint_continuousOn_L6 ha hb s uS huS (fun _ => N_n / 2) (fun _ => hNnh) continuousOn_const
  have huH_jc : ContinuousOn (fun p : ℝ × R3 => (uHS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := hu_jc.sub huL_jc
  have hule1_jc := P_leS_joint_continuousOn_L6 ha hb s uS huS (fun _ => 1) (fun _ => one_pos) continuousOn_const
  have humid_jc : ContinuousOn (fun p : ℝ × R3 => (u_mid p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := hule1_jc.sub huL_jc
  have huhi1_jc : ContinuousOn (fun p : ℝ × R3 => (u_hi1 p.1 : R3 → ℂ) p.2) (I ×ˢ univ) := hu_jc.sub hule1_jc
  have hδ_jc : ContinuousOn (fun p : ℝ × R3 => deltaFn ε p.2) (I ×ˢ univ) := (continuous_deltaFn ε).comp_continuousOn continuousOn_snd
  have hd1_pos : ∀ p : ℝ × R3, 0 < ‖(aS p.1 : R3 → ℂ) p.2‖ ^ 2 + ‖(bS p.1 : R3 → ℂ) p.2‖ ^ 2 + (deltaFn ε p.2) ^ 2 := fun p => by
    have := pow_pos (deltaFn_pos hε p.2) 2; linarith [sq_nonneg ‖(aS p.1 : R3 → ℂ) p.2‖, sq_nonneg ‖(bS p.1 : R3 → ℂ) p.2‖]
  have hd2_pos : ∀ p : ℝ × R3, 0 < ‖(uLS p.1 : R3 → ℂ) p.2‖ ^ 2 + ‖(uHS p.1 : R3 → ℂ) p.2‖ ^ 2 + (deltaFn ε p.2) ^ 2 := fun p => by
    have := pow_pos (deltaFn_pos hε p.2) 2; linarith [sq_nonneg ‖(uLS p.1 : R3 → ℂ) p.2‖, sq_nonneg ‖(uHS p.1 : R3 → ℂ) p.2‖]
  have hd3_pos : ∀ p : ℝ × R3, 0 < ‖(u_mid p.1 : R3 → ℂ) p.2‖ ^ 2 + ‖(u_hi1 p.1 : R3 → ℂ) p.2‖ ^ 2 + (deltaFn ε p.2) ^ 2 := fun p => by
    have := pow_pos (deltaFn_pos hε p.2) 2; linarith [sq_nonneg ‖(u_mid p.1 : R3 → ℂ) p.2‖, sq_nonneg ‖(u_hi1 p.1 : R3 → ℂ) p.2‖]
  have hW1_jc : ContinuousOn (fun p : ℝ × R3 => weightFn ε (aS p.1 : R3 → ℂ) (bS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    (ha_jc.norm.pow 2).div (((ha_jc.norm.pow 2).add (hb_jc.norm.pow 2)).add (hδ_jc.pow 2)) fun p _ => (hd1_pos p).ne'
  have hW2_jc : ContinuousOn (fun p : ℝ × R3 => weightFn ε (uLS p.1 : R3 → ℂ) (uHS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    (huL_jc.norm.pow 2).div (((huL_jc.norm.pow 2).add (huH_jc.norm.pow 2)).add (hδ_jc.pow 2)) fun p _ => (hd2_pos p).ne'
  have hW2H_jc : ContinuousOn (fun p : ℝ × R3 => weightFn ε (uHS p.1 : R3 → ℂ) (uLS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    (huH_jc.norm.pow 2).div (((huH_jc.norm.pow 2).add (huL_jc.norm.pow 2)).add (hδ_jc.pow 2)) fun p _ => by have := hd2_pos p; linarith
  have hW3_jc : ContinuousOn (fun p : ℝ × R3 => weightFn ε (u_mid p.1 : R3 → ℂ) (u_hi1 p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    (humid_jc.norm.pow 2).div (((humid_jc.norm.pow 2).add (huhi1_jc.norm.pow 2)).add (hδ_jc.pow 2)) fun p _ => (hd3_pos p).ne'
  have hq_jc : ContinuousOn (fun p : ℝ × R3 => (quinticS (uS p.1) : R3 → ℂ) p.2) (I ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hu_jc.norm.pow 4)).mul hu_jc).congr fun p _ => quinticS_apply (uS p.1) p.2
  have hG_jc : ContinuousOn (fun p : ℝ × R3 => (GS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hW1_jc.mul (hW2_jc.pow 2))).mul hq_jc).congr fun p _ => by
      dsimp only [GS, Function.comp_apply, Pi.mul_apply, Pi.pow_apply]; rw [G_schwartz_apply, quinticS_apply]
  have hFB_jc : ContinuousOn (fun p : ℝ × R3 => (FBS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (((hW1_jc.mul (continuousOn_const.add hW2_jc)).mul hW2H_jc).mul (hW3_jc.pow 3))).mul hq_jc).congr fun p _ => by
      dsimp only [FBS, Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; rw [F_B_schwartz_apply, quinticS_apply]
  have hFA_jc : ContinuousOn (fun p : ℝ × R3 => (FAS p.1 : R3 → ℂ) p.2) (I ×ˢ univ) :=
    ((hq_jc.sub hG_jc).sub hFB_jc).congr fun p _ => by
      dsimp only [FAS, F_A_schwartz, F_schwartz, GS, FBS, Pi.sub_apply]; rfl
  -- Step 1: `FA` bound
  let S_sup0 : ℝ → ℝ≥0∞ := fun t => ⨆ K : ℕ, ENNReal.ofReal ((Finset.Icc (1 : ℤ) (1 + (K : ℤ))).sup'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)))
  have hSsup0_L2 : ∫⁻ t in I, (S_sup0 t) ^ (2 : ℝ) ≤ ENNReal.ofReal (C_L * (1 + K₁)) := by
    let gK : ℕ → ℝ → ℝ := fun K t => (Finset.Icc (1 : ℤ) (1 + (K : ℤ))).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))
    have hgK_sq : ∀ (K : ℕ) (t : ℝ), ((Finset.Icc (1 : ℤ) (1 + (K : ℤ))).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))) ^ 2 = gK K t := fun K t => by
      set S := Finset.Icc (1 : ℤ) (1 + (K : ℤ))
      have hSne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have hsq_j : ∀ j : ℤ, (((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) ^ 2 =
          ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ) := fun j => by
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
      refine le_antisymm ?_ ?_
      · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hSne (fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
        rw [hjeq, hsq_j j]; exact Finset.le_sup' (f := fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) hj
      · refine Finset.sup'_le hSne _ fun j hj => by
          rw [← hsq_j j]; exact pow_le_pow_left₀ (by positivity)
            (Finset.le_sup' (f := fun m => ((2 : ℝ) ^ m) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) hj) 2
    have hS2_eq : ∀ t, (S_sup0 t) ^ (2 : ℝ) = ⨆ K : ℕ, ENNReal.ofReal (gK K t) := fun t => by
      dsimp only [S_sup0]
      let fK : ℕ → ℝ := fun K => (Finset.Icc (1 : ℤ) (1 + (K : ℤ))).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
      have hr : (⨆ K : ℕ, ENNReal.ofReal (fK K)) ^ (2 : ℝ) = ⨆ K : ℕ, (ENNReal.ofReal (fK K)) ^ (2 : ℝ) := by
        refine le_antisymm ?_ (iSup_le fun K => ENNReal.rpow_le_rpow (le_iSup (fun K' => ENNReal.ofReal (fK K')) K) (by norm_num))
        have ha : ⨆ K : ℕ, ENNReal.ofReal (fK K) ≤ (⨆ K : ℕ, (ENNReal.ofReal (fK K)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := iSup_le fun K => by
          have h2 := ENNReal.rpow_le_rpow (le_iSup (fun K' => (ENNReal.ofReal (fK K')) ^ (2 : ℝ)) K) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2; exact h2
        have h3 := ENNReal.rpow_le_rpow ha (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h3; exact h3
      rw [hr]; refine iSup_congr fun K => ?_
      have hnn : 0 ≤ fK K := le_trans (by positivity) (Finset.le_sup' (f := fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : (1 : ℤ) ∈ Finset.Icc 1 (1 + (K : ℤ))))
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hnn, hgK_sq K t]
    have hgK_cont : ∀ K : ℕ, ContinuousOn (gK K) I := fun K => by
      have hgen : ∀ (S : Finset ℤ) (hSne : S.Nonempty),
          ContinuousOn (fun t => S.sup' hSne (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) I := fun S hSne => by
        induction hSne using Finset.Nonempty.cons_induction with
        | singleton j =>
          exact ((continuousOn_const (c := ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ))).mul (P_dyS_L8_continuousOn ha hb s uS huS j)).congr fun t _ => by simp only [Finset.sup'_singleton]; rfl
        | cons j T hjT hTne ih =>
          have heq : (fun t => (Finset.cons j T hjT).sup' (Finset.cons_nonempty hjT)
              (fun m => ((2 : ℝ) ^ m) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))) =
              fun t => (((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ⊔
                T.sup' hTne (fun m => ((2 : ℝ) ^ m) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ)) := by
            ext t; exact Finset.sup'_cons hTne _
          rw [heq]; exact (continuousOn_const.mul (P_dyS_L8_continuousOn ha hb s uS huS j)).sup ih
      exact hgen _ _
    have hli_eq : ∫⁻ t in I, (S_sup0 t) ^ (2 : ℝ) = ⨆ K : ℕ, ∫⁻ t in I, ENNReal.ofReal (gK K t) := by
      simp_rw [hS2_eq]
      exact lintegral_iSup' (fun K => (ENNReal.continuous_ofReal.comp_continuousOn (hgK_cont K)).aemeasurable measurableSet_Icc)
        (ae_of_all _ fun t K₁ K₂ hK => ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun j hj =>
          Finset.le_sup' (f := fun m => ((2 : ℝ) ^ m) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))
            (by simp only [Finset.mem_Icc] at hj ⊢; omega)))
    rw [hli_eq]; refine iSup_le fun K => ?_
    have hgK_nn : ∀ t, 0 ≤ gK K t := fun t => le_trans (by positivity)
      (Finset.le_sup' (f := fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 4 : ℝ))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : (1 : ℤ) ∈ Finset.Icc 1 (1 + (K : ℤ))))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgK_cont K).integrableOn_Icc (ae_of_all _ hgK_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbm := hLTS_hi (Finset.Icc 1 (1 + (K : ℤ))) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
    refine (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun t ht => ?_)).trans hbm
    dsimp only [gK]; refine Finset.sup'_congr _ rfl fun j _ => ?_
    congr 2; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [P_dyS_eq_fourierInv j (uS t), huS t ht]
  have hFA_bound : IntegrableOn (fun t => (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖) ^ 2) I volume ∧
      ∫ t in I, (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖) ^ 2 ≤ C_N * (Rη + η ^ 2 + 1) := by
    have hSsup0_aem : AEMeasurable (fun t => (S_sup0 t) ^ (2 : ℝ)) (volume.restrict I) := by
      have h1 : AEMeasurable S_sup0 (volume.restrict I) := AEMeasurable.iSup fun K => by
        refine (ENNReal.continuous_ofReal.comp_continuousOn ?_).aemeasurable measurableSet_Icc
        have hgen : ∀ (S : Finset ℤ) (hSne : S.Nonempty),
            ContinuousOn (fun t => S.sup' hSne (fun j => ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))) I := fun S hSne => by
          induction hSne using Finset.Nonempty.cons_induction with
          | singleton j =>
            have hcj : ContinuousOn (fun t => (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) I :=
              ((P_dyS_L8_continuousOn ha hb s uS huS j).rpow_const fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun t _ => by
                dsimp only; rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
            exact ((continuousOn_const (c := ((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ))).mul hcj).congr fun t _ => by simp only [Finset.sup'_singleton]; rfl
          | cons j T hjT hTne ih =>
            have hcj : ContinuousOn (fun t => (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) I :=
              ((P_dyS_L8_continuousOn ha hb s uS huS j).rpow_const fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).congr fun t _ => by
                dsimp only; rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
            have heq : (fun t => (Finset.cons j T hjT).sup' (Finset.cons_nonempty hjT)
                (fun m => ((2 : ℝ) ^ m) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ))) =
                fun t => (((2 : ℝ) ^ j) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS j (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) ⊔
                  T.sup' hTne (fun m => ((2 : ℝ) ^ m) ^ (-5 / 8 : ℝ) * (∫ y : R3, ‖(P_dyS m (uS t) : R3 → ℂ) y‖ ^ 8) ^ (1 / 8 : ℝ)) := by
              ext t; exact Finset.sup'_cons hTne _
            rw [heq]; exact (continuousOn_const.mul hcj).sup ih
        exact hgen _ _
      exact h1.pow_const (2 : ℝ)
    have hli : ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖(FAS t : R3 → ℂ) x‖ ^ (1 : ℝ)) ^ (2 : ℝ)) ≤ ENNReal.ofReal (C_N * (Rη + η ^ 2 + 1)) := by
      have hpt : ∀ t ∈ I, ENNReal.ofReal ((∫ x : R3, ‖(FAS t : R3 → ℂ) x‖ ^ (1 : ℝ)) ^ (2 : ℝ)) ≤
          ENNReal.ofReal (A_1 * (Rpos t)⁻¹) + ENNReal.ofReal (A_3 * ε ^ 4) + ENNReal.ofReal (A_2 * η ^ 2) * (S_sup0 t) ^ (2 : ℝ) := fun t ht => by
        have hrew : (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖ ^ (1 : ℝ)) ^ (2 : ℝ) = (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖) ^ 2 := by
          rw [Real.rpow_two]; congr 1; congr 1; ext x; exact Real.rpow_one _
        rw [hrew]
        have hfb := F_A_L1_sq_pointwise_bound hE hη hε hε1 (hRpos t) (uS t) (aS t) (bS t) (uLS t) (uHS t) (u_mid t) (u_hi1 t)
          (fun x => (P_leS_add_P_gtS (hRpos t) (uS t) x).symm) (fun x => (P_leS_add_P_gtS hNnh (uS t) x).symm)
          (hHsplit t) rfl rfl (hgrad_u t ht) (hgrad_a_η t ht)
        refine hfb.trans_eq ?_
        have hRp : 0 < Rpos t := hRpos t
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp only [A_2]; congr 1; ring
      have hR_aem : AEMeasurable (fun t => ENNReal.ofReal (A_1 * (Rpos t)⁻¹)) (volume.restrict I) :=
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hRpos_inv_int.1.aestronglyMeasurable.aemeasurable.const_mul A_1)
      have hR_c_aem : AEMeasurable (fun t : ℝ => ENNReal.ofReal (A_1 * (Rpos t)⁻¹) + ENNReal.ofReal (A_3 * ε ^ 4)) (volume.restrict I) :=
        hR_aem.add aemeasurable_const
      have hm1 := lintegral_mono_ae (ae_restrict_of_forall_mem (μ := volume) measurableSet_Icc hpt)
      rw [lintegral_add_left' hR_c_aem, lintegral_add_left' hR_aem,
        setLIntegral_const, Real.volume_Icc, lintegral_const_mul'' _ hSsup0_aem] at hm1
      have hR_of : ∫⁻ t in I, ENNReal.ofReal (A_1 * (Rpos t)⁻¹) = ENNReal.ofReal (A_1 * ∫ t in I, (Rpos t)⁻¹) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hRpos_inv_int.1.const_mul A_1) (ae_of_all _ fun t => by have := hRpos t; positivity)]
      rw [hR_of, ← ENNReal.ofReal_mul (show 0 ≤ A_3 * ε ^ 4 by positivity)] at hm1
      have hε_err' : A_3 * ε ^ 4 * (b - a) ≤ 1 := by
        rw [mul_comm (A_3 * ε ^ 4), ← mul_assoc]; exact hε_err
      have hstep : ENNReal.ofReal (A_1 * ∫ t in I, (Rpos t)⁻¹) + ENNReal.ofReal (A_3 * ε ^ 4 * (b - a)) +
          ENNReal.ofReal (A_2 * η ^ 2) * ∫⁻ t in I, (S_sup0 t) ^ (2 : ℝ) ≤
          ENNReal.ofReal (A_1 * (2 * Rη * K₁)) + ENNReal.ofReal 1 +
          ENNReal.ofReal (A_2 * η ^ 2) * ENNReal.ofReal (C_L * (1 + K₁)) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRpos_inv_int.2 hA1))
          (ENNReal.ofReal_le_ofReal hε_err')) (mul_le_mul' le_rfl hSsup0_L2)
      refine (hm1.trans hstep).trans ?_
      rw [← ENNReal.ofReal_mul (show 0 ≤ A_2 * η ^ 2 by positivity),
        ← ENNReal.ofReal_add (show 0 ≤ A_1 * (2 * Rη * K₁) by positivity) (by norm_num : (0 : ℝ) ≤ 1),
        ← ENNReal.ofReal_add (show 0 ≤ A_1 * (2 * Rη * K₁) + 1 by positivity) (show 0 ≤ A_2 * η ^ 2 * (C_L * (1 + K₁)) by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc1 : 2 * A_1 * K₁ ≤ C_N := (le_max_left _ _).trans (le_max_left _ _)
      have hc2 : A_2 * (C_L * (1 + K₁)) ≤ C_N := (le_max_right _ _).trans (le_max_left _ _)
      have hc3 : 1 ≤ C_N := (le_max_right G_1 1).trans ((le_max_right _ _).trans (le_max_right _ _))
      nlinarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ Rη by positivity),
        mul_le_mul_of_nonneg_right hc2 (sq_nonneg η)]
    have hres := integrableOn_and_le_of_joint_cont (p := 1) (q := 2) one_pos (by norm_num) (by positivity) (fun t x => (FAS t : R3 → ℂ) x) hFA_jc hli
    have hrew : ∀ t, (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖ ^ (1 : ℝ)) ^ (2 : ℝ) = (∫ x : R3, ‖(FAS t : R3 → ℂ) x‖) ^ 2 := fun t => by
      rw [Real.rpow_two]; congr 1; congr 1; ext x; exact Real.rpow_one _
    exact ⟨hres.1.congr_fun (fun t _ => hrew t) measurableSet_Icc, by simpa only [hrew] using hres.2⟩
  -- Step 2: `L^4_t L^∞_x` bounds
  have hPdy_eq_u : ∀ (j : ℤ) (t : ℝ), t ∈ I → (P_dyS j (uS t) : R3 → ℂ) = fun x => fourierInv (fun ξ =>
      ((φBump (((2 : ℝ) ^ j)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier (s.u t) ξ) x := fun j t ht => by
    ext x; rw [P_dyS_eq_fourierInv j (uS t), huS t ht]; rfl
  have hL4_le1 : ∫⁻ t in I, (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) ≤
      ENNReal.ofReal (C_4infty * (3 * E) * (C_L * (1 + K₁))) := by
    have h := lemma_L4_Linfty_P_le hab.le 0 uS (η := Real.sqrt (3 * E)) (A2 := C_L * (1 + K₁))
      (Real.sqrt_nonneg _) (by positivity)
      (fun t ht j => by
        rw [Real.sq_sqrt (by positivity)]
        exact (grad_L2_P_leS_le (by positivity) j (uS t)).trans ((Finset.single_le_sum
          (f := fun r : Fin 3 => ∫ x : R3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 r)‖ ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_u t ht)))
      (fun j _ c => P_dyS_grad_L6_continuousOn ha hb s uS huS j c)
      (fun m _ => (le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
        setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hPdy_eq_u j t ht]; rfl)).trans
        (hLTS_lo (Finset.Ioc m 0) (fun j hj => (Finset.mem_Ioc.mp hj).2)))
    rw [Real.sq_sqrt (by positivity)] at h
    exact (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t _ => by
      dsimp only [u_le1]; congr 1)).trans h
  have hL4_uL_CL : ∫⁻ t in I, (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) ≤
      ENNReal.ofReal (C_4infty * (3 * E) * (C_L * (1 + K₁))) := by
    have h := lemma_L4_Linfty_P_le hab.le (n - 1) uS (η := Real.sqrt (3 * E)) (A2 := C_L * (1 + K₁))
      (Real.sqrt_nonneg _) (by positivity)
      (fun t ht j => by
        rw [Real.sq_sqrt (by positivity)]
        exact (grad_L2_P_leS_le (by positivity) j (uS t)).trans ((Finset.single_le_sum
          (f := fun r : Fin 3 => ∫ x : R3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 r)‖ ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_u t ht)))
      (fun j _ c => P_dyS_grad_L6_continuousOn ha hb s uS huS j c)
      (fun m _ => (le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
        setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hPdy_eq_u j t ht]; rfl)).trans
        (hLTS_lo (Finset.Ioc m (n - 1)) (fun j hj => by have := (Finset.mem_Ioc.mp hj).2; omega)))
    rw [Real.sq_sqrt (by positivity)] at h
    exact (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t _ => by
      dsimp only [uLS]; congr 1; exact iSup_congr fun x => by congr 2; simp only [hNnh_eq])).trans h
  have hL4_uL_X2 : ∫⁻ t in I, (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) ≤
      ENNReal.ofReal (C_4infty * (3 * E) * X₂) := by
    have h := lemma_L4_Linfty_P_le hab.le (n - 1) uS (η := Real.sqrt (3 * E)) (A2 := X₂)
      (Real.sqrt_nonneg _) hX₂
      (fun t ht j => by
        rw [Real.sq_sqrt (by positivity)]
        exact (grad_L2_P_leS_le (by positivity) j (uS t)).trans ((Finset.single_le_sum
          (f := fun r : Fin 3 => ∫ x : R3, ‖fderiv ℝ (uS t : R3 → ℂ) x (e3 r)‖ ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans (hgrad_u t ht)))
      (fun j _ c => P_dyS_grad_L6_continuousOn ha hb s uS huS j c)
      (fun m _ => (le_of_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
        setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hPdy_eq_u j t ht]; rfl)).trans
        (hX2_bd (Finset.Ioc m (n - 1)) (fun j hj => by have := (Finset.mem_Ioc.mp hj).2; omega)))
    rw [Real.sq_sqrt (by positivity)] at h
    exact (le_of_eq (setLIntegral_congr_fun measurableSet_Icc fun t _ => by
      dsimp only [uLS]; congr 1; exact iSup_congr fun x => by congr 2; simp only [hNnh_eq])).trans h
  -- Step 3: `FB` bound
  have hFB_bound : IntegrableOn (fun t => (∫ x : R3, ‖(FBS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) I volume ∧
      ∫ t in I, (∫ x : R3, ‖(FBS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ C_N * η * X₁ ^ 2 := by
    have hSup1_aem := P_leS_sup_aemeasurable ha hb one_pos s uS huS
    have hSupL_aem := P_leS_sup_aemeasurable ha hb hNnh s uS huS
    have hli : ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖(FBS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
        ENNReal.ofReal (C_N * η * X₁ ^ 2) := by
      have hpt : ∀ t ∈ I, ENNReal.ofReal ((∫ x : R3, ‖(FBS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
          ENNReal.ofReal (B_0 * η * X₁ ^ 2) *
            (128 * (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) + 8 * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) := fun t ht => by
        have hfb := F_B_L65_sq_pointwise_bound hE hη hε (uS t) (aS t) (bS t) (uLS t) (uHS t) (u_le1 t) (u_mid t) (u_hi1 t)
          (fun x => (P_leS_add_P_gtS (hRpos t) (uS t) x).symm) (fun x => (P_leS_add_P_gtS hNnh (uS t) x).symm)
          (hHsplit t) (hle1_sp t) (hgrad_u t ht) (hgrad_a_η t ht)
        refine hfb.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
        have hmid_le : ∫ x : R3, ‖(u_mid t : R3 → ℂ) x‖ ^ 2 ≤ X₁ ^ 2 := by
          rw [plancherel_L2 (u_mid t)]
          have heq : (fun ξ : R3 => ‖fourier (u_mid t : R3 → ℂ) ξ‖ ^ 2) =
              fun ξ => (φBump ξ - φBump ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 := by
            ext ξ; dsimp only [u_mid]; rw [fourier_P_annS, mAnn, inv_one, one_smul, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow, sq_abs, huS t ht]
          rw [heq]; exact hX1_bd t ht
        have h1 := mul_le_mul_of_nonneg_left hmid_le (show 0 ≤ B_0 * η by positivity)
        have hre : 256 * (16 * 4 * Real.pi ^ 2 * η) * (16 * (3 * E)) * ∫ x : R3, ‖(u_mid t : R3 → ℂ) x‖ ^ 2 =
            (B_0 * η) * ∫ x : R3, ‖(u_mid t : R3 → ℂ) x‖ ^ 2 := by dsimp only [B_0]; ring
        linarith
      calc ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖(FBS t : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))
          ≤ ∫⁻ t in I, ENNReal.ofReal (B_0 * η * X₁ ^ 2) *
              (128 * (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) + 8 * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpt)
        _ = ENNReal.ofReal (B_0 * η * X₁ ^ 2) *
              (128 * (∫⁻ t in I, (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) +
               8 * (∫⁻ t in I, (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ))) := by
            have hm1 : AEMeasurable (fun t : ℝ => (128 : ℝ≥0∞) * (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) (volume.restrict I) :=
              (hSup1_aem.pow_const (4 : ℝ)).const_mul 128
            have hm2 : AEMeasurable (fun t : ℝ => (8 : ℝ≥0∞) * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) (volume.restrict I) :=
              (hSupL_aem.pow_const (4 : ℝ)).const_mul 8
            have hm12 : AEMeasurable (fun t : ℝ => (128 : ℝ≥0∞) * (⨆ x : R3, ‖(u_le1 t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) +
                (8 : ℝ≥0∞) * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ)) (volume.restrict I) := hm1.add hm2
            rw [lintegral_const_mul'' _ hm12, lintegral_add_left' hm1,
              lintegral_const_mul'' _ (hSup1_aem.pow_const (4 : ℝ)), lintegral_const_mul'' _ (hSupL_aem.pow_const (4 : ℝ))]
        _ ≤ ENNReal.ofReal (B_0 * η * X₁ ^ 2) *
              (128 * ENNReal.ofReal (C_4infty * (3 * E) * (C_L * (1 + K₁))) +
               8 * ENNReal.ofReal (C_4infty * (3 * E) * (C_L * (1 + K₁)))) :=
            mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hL4_le1) (mul_le_mul' le_rfl hL4_uL_CL))
        _ ≤ ENNReal.ofReal (C_N * η * X₁ ^ 2) := by
            rw [show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by have := C_4infty_nonneg; positivity) (by have := C_4infty_nonneg; positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hB_le : B_1 ≤ C_N := (le_max_left _ _).trans (le_max_right _ _)
            have h1 := mul_le_mul_of_nonneg_right hB_le (show 0 ≤ η * X₁ ^ 2 by positivity)
            dsimp only [B_1] at h1; linarith
    exact integrableOn_and_le_of_joint_cont (by norm_num) (by norm_num) (by positivity) (fun t x => (FBS t : R3 → ℂ) x) hFB_jc hli
  -- Step 4: `∇ G` bound
  have hG_bound : ∀ j : Fin 3,
      IntegrableOn (fun t => (∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) I volume ∧
      ∫ t in I, (∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
        G_0 * η * (C_4infty * (3 * E) * X₂) := fun j => by
    have hdu_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (uS p.1 : R3 → ℂ) p.2 (e3 j)) (I ×ˢ univ) :=
      (s_u_pdc_joint_continuousOn hl ha hb s j).congr fun p hp => by dsimp only; rw [← huS p.1 hp.1]
    have hda_c := P_leS_pdc_joint_continuousOn ha hb s uS huS Rpos hRpos hR_cont j
    have hdb_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (bS p.1 : R3 → ℂ) p.2 (e3 j)) (I ×ˢ univ) :=
      (hdu_c.sub hda_c).congr fun p _ => by
        dsimp only [bS, P_gtS]
        have h0 : ((uS p.1 - P_leS (Rpos p.1) (hRpos p.1) (uS p.1) : SchwartzMap R3 ℂ) : R3 → ℂ) =
            (uS p.1 : R3 → ℂ) - (P_leS (Rpos p.1) (hRpos p.1) (uS p.1) : R3 → ℂ) := rfl
        rw [h0, fderiv_sub (((uS p.1).smooth 2).differentiable (by norm_num) p.2)
          (((P_leS (Rpos p.1) (hRpos p.1) (uS p.1)).smooth 2).differentiable (by norm_num) p.2)]; rfl
    have hduL_c := P_leS_pdc_joint_continuousOn ha hb s uS huS (fun _ => N_n / 2) (fun _ => hNnh) continuousOn_const j
    have hduH_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (uHS p.1 : R3 → ℂ) p.2 (e3 j)) (I ×ˢ univ) :=
      (hdu_c.sub hduL_c).congr fun p _ => by
        dsimp only [uHS, P_gtS]
        have h0 : ((uS p.1 - P_leS (N_n / 2) hNnh (uS p.1) : SchwartzMap R3 ℂ) : R3 → ℂ) =
            (uS p.1 : R3 → ℂ) - (P_leS (N_n / 2) hNnh (uS p.1) : R3 → ℂ) := rfl
        rw [h0, fderiv_sub (((uS p.1).smooth 2).differentiable (by norm_num) p.2)
          (((P_leS (N_n / 2) hNnh (uS p.1)).smooth 2).differentiable (by norm_num) p.2)]; rfl
    have hdδ_c : ContinuousOn (fun p : ℝ × R3 => (-8 * ε ^ 2 * ((1 + ‖p.2‖ ^ 2) ^ 5)⁻¹) * @inner ℝ R3 _ p.2 (e3 j)) (I ×ˢ univ) :=
      ((continuousOn_const.mul (((continuousOn_const.add (continuousOn_snd.norm.pow 2)).pow 5).inv₀ fun p _ =>
        pow_ne_zero 5 (by linarith [sq_nonneg ‖p.2‖] : (0 : ℝ) < 1 + ‖p.2‖ ^ 2).ne')).mul (continuousOn_snd.inner continuousOn_const))
    have hdW1_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (weightFn ε (aS p.1 : R3 → ℂ) (bS p.1 : R3 → ℂ)) p.2 (e3 j)) (I ×ˢ univ) := by
      have hden := ((ha_jc.norm.pow 2).add (hb_jc.norm.pow 2)).add (hδ_jc.pow 2)
      have hnum := (hden.mul ((continuousOn_const (c := (2 : ℝ))).mul (ha_jc.inner hda_c))).sub
        ((ha_jc.norm.pow 2).mul ((((continuousOn_const (c := (2 : ℝ))).mul (ha_jc.inner hda_c)).add
          ((continuousOn_const (c := (2 : ℝ))).mul (hb_jc.inner hdb_c))).add hdδ_c))
      exact (hnum.div (hden.pow 2) fun p _ => pow_ne_zero 2 (hd1_pos p).ne').congr fun p _ => by
        dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        exact fderiv_weightFn_eq hε (aS p.1) (bS p.1) p.2 j
    have hdW2_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (weightFn ε (uLS p.1 : R3 → ℂ) (uHS p.1 : R3 → ℂ)) p.2 (e3 j)) (I ×ˢ univ) := by
      have hden := ((huL_jc.norm.pow 2).add (huH_jc.norm.pow 2)).add (hδ_jc.pow 2)
      have hnum := (hden.mul ((continuousOn_const (c := (2 : ℝ))).mul (huL_jc.inner hduL_c))).sub
        ((huL_jc.norm.pow 2).mul ((((continuousOn_const (c := (2 : ℝ))).mul (huL_jc.inner hduL_c)).add
          ((continuousOn_const (c := (2 : ℝ))).mul (huH_jc.inner hduH_c))).add hdδ_c))
      exact (hnum.div (hden.pow 2) fun p _ => pow_ne_zero 2 (hd2_pos p).ne').congr fun p _ => by
        dsimp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
        exact fderiv_weightFn_eq hε (uLS p.1) (uHS p.1) p.2 j
    have hdq_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (quinticS (uS p.1) : R3 → ℂ) p.2 (e3 j)) (I ×ˢ univ) :=
      (((Complex.continuous_ofReal.comp_continuousOn (hu_jc.norm.pow 4)).mul hdu_c).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (((continuousOn_const (c := (2 : ℝ))).mul (hu_jc.norm.pow 2)).mul
            ((continuousOn_const (c := (2 : ℝ))).mul (hu_jc.inner hdu_c)))).mul hu_jc)).congr fun p _ => by
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
        exact fderiv_quinticS_eq (uS p.1) p.2 j
    have hdG_c : ContinuousOn (fun p : ℝ × R3 => fderiv ℝ (GS p.1 : R3 → ℂ) p.2 (e3 j)) (I ×ˢ univ) :=
      (((Complex.continuous_ofReal.comp_continuousOn (hW1_jc.mul (hW2_jc.pow 2))).mul hdq_c).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (((hW2_jc.pow 2).mul hdW1_c).add ((hW1_jc.mul ((continuousOn_const (c := (2 : ℝ))).mul hW2_jc)).mul hdW2_c))).mul hq_jc)).congr fun p _ => by
        dsimp only [GS, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
        exact fderiv_G_schwartz_eq hε (uS p.1) (aS p.1) (bS p.1) (uLS p.1) (uHS p.1) p.2 j
    have hSupL_aem := P_leS_sup_aemeasurable ha hb hNnh s uS huS
    have hli : ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
        ENNReal.ofReal (G_0 * η * (C_4infty * (3 * E) * X₂)) := by
      have hpt : ∀ t ∈ I, ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
          ENNReal.ofReal (G_0 * η) * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) := fun t ht => by
        have hgd := L65_deriv_bound_pointwise hE hη hε hε1 (GS t) (uS t) (aS t) (bS t) (uLS t) (uHS t)
          (hgrad_u t ht) (fun r => grad_L2_P_leS_le (hRpos t) r (uS t)) (fun r => grad_L2_P_gtS_le (hRpos t) r (uS t))
          (fun r => grad_L2_P_leS_le hNnh r (uS t)) (fun r => grad_L2_P_gtS_le hNnh r (uS t))
          (hgrad_a_η t ht) j fun x => norm_fderiv_G_schwartz_le hε (uS t) (aS t) (bS t) (uLS t) (uHS t)
            (fun y => (P_leS_add_P_gtS (hRpos t) (uS t) y).symm) (fun y => (P_leS_add_P_gtS hNnh (uS t) y).symm) x j
        refine hgd.trans_eq ?_; congr 2; dsimp only [G_0]; ring
      calc ∫⁻ t in I, ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))
          ≤ ∫⁻ t in I, ENNReal.ofReal (G_0 * η) * (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpt)
        _ = ENNReal.ofReal (G_0 * η) * ∫⁻ t in I, (⨆ x : R3, ‖(uLS t : R3 → ℂ) x‖ₑ) ^ (4 : ℝ) :=
            lintegral_const_mul'' _ (hSupL_aem.pow_const _)
        _ ≤ ENNReal.ofReal (G_0 * η) * ENNReal.ofReal (C_4infty * (3 * E) * X₂) := mul_le_mul' le_rfl hL4_uL_X2
        _ = ENNReal.ofReal (G_0 * η * (C_4infty * (3 * E) * X₂)) := by rw [← ENNReal.ofReal_mul (by positivity)]
    exact integrableOn_and_le_of_joint_cont (by norm_num) (by norm_num) (by have := C_4infty_nonneg; positivity)
      (fun t x => fderiv ℝ (GS t : R3 → ℂ) x (e3 j)) hdG_c hli
  -- Package `(FA, FB)`!
  have hG_eq : ∀ t ∈ I, (fun x : R3 => ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x - (FAS t : R3 → ℂ) x - (FBS t : R3 → ℂ) x) = (GS t : R3 → ℂ) := fun t ht => by
    ext x; rw [huS t ht, ← quinticS_apply, hsum_q t]
    change ((FAS t : R3 → ℂ) x + (FBS t : R3 → ℂ) x + (GS t : R3 → ℂ) x) - (FAS t : R3 → ℂ) x - (FBS t : R3 → ℂ) x = _; ring
  refine ⟨fun t x => (FAS t : R3 → ℂ) x, fun t x => (FBS t : R3 → ℂ) x,
    fun t _ => ⟨FAS t, rfl⟩, fun t _ => ⟨FBS t, rfl⟩, hFA_jc, hFB_jc, hFA_bound.1, hFB_bound.1,
    fun t ht x => by rw [huS t ht]; exact norm_F_B_schwartz_le_two_u5 hε (uS t) (aS t) (bS t) (uLS t) (uHS t) (u_mid t) (u_hi1 t) x,
    fun j => (hG_bound j).1.congr_fun (fun t ht => by dsimp only; rw [hG_eq t ht]) measurableSet_Icc,
    hFA_bound.2, hFB_bound.2, ?_⟩
  have hG_sum : ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (GS t : R3 → ℂ) x (e3 j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
      C_N * η * X₂ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hG_bound j).2
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
    have hG_le : G_1 ≤ C_N := (le_max_left G_1 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1 := mul_le_mul_of_nonneg_right hG_le (show 0 ≤ η * X₂ by positivity)
    dsimp only [G_1] at h1; linarith
  exact (le_of_eq (Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_Icc fun t ht => by dsimp only; rw [hG_eq t ht])).trans hG_sum

end OMA.CascadeH3H1_Decomp

theorem OMA.solution :
    OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 :=
  OMA.CascadeH3H1_Decomp.h1_decomp_main

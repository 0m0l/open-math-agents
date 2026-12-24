import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3.R1.H4`:
Smallness eq. (5.6) from simultaneous spatial/frequency tightness and Gaussian `Phi` vs
Littlewood-Paley `Pgt` `L^4` comparison (Killip-Visan 2012, Section 5).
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

/- Section 8: Gaussian kernel `PhiOp` representation and 2nd-order FTC `L^6` bound -/

noncomputable def PhiOp (M : ℝ) (g : R3 → ℂ) : R3 → ℂ :=
  fourierInv (fun ξ : R3 => ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * fourier g ξ)

noncomputable def gaussKernel (M : ℝ) (y : R3) : ℝ :=
  (Real.sqrt Real.pi * M) ^ 3 * Real.exp (-(Real.pi ^ 2 * M ^ 2 * ‖y‖ ^ 2))

lemma gaussKernel_nonneg {M : ℝ} (hM : 0 < M) (y : R3) : 0 ≤ gaussKernel M y := by
  unfold gaussKernel; positivity

lemma gaussKernel_even (M : ℝ) (y : R3) : gaussKernel M (-y) = gaussKernel M y := by
  unfold gaussKernel; rw [norm_neg]

lemma integrable_rexp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : R3 => Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  refine h1.congr (ae_of_all _ fun y => ?_)
  simp [Complex.norm_exp, Complex.mul_re]; left; norm_cast

lemma integrable_gaussKernel {M : ℝ} (hM : 0 < M) : Integrable (gaussKernel M) volume := by
  have hb : (0 : ℝ) < Real.pi ^ 2 * M ^ 2 := by positivity
  refine ((integrable_rexp_neg_mul_sq_norm hb).const_mul ((Real.sqrt Real.pi * M) ^ 3)).congr
    (ae_of_all _ fun y => ?_)
  unfold gaussKernel; congr 2; ring

lemma integral_gaussKernel {M : ℝ} (hM : 0 < M) : ∫ y : R3, gaussKernel M y = 1 := by
  unfold gaussKernel
  rw [integral_const_mul]
  have hb : (0 : ℝ) < Real.pi ^ 2 * M ^ 2 := by positivity
  have hEq : (fun y : R3 => Real.exp (-(Real.pi ^ 2 * M ^ 2 * ‖y‖ ^ 2))) =
      fun y : R3 => Real.exp (-(Real.pi ^ 2 * M ^ 2) * ‖y‖ ^ 2) := by
    ext y; congr 1; ring
  rw [hEq, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  have hpi : Real.pi / (Real.pi ^ 2 * M ^ 2) = ((Real.sqrt Real.pi * M) ^ 2)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_pos.ne', hM.ne']
  rw [hpi, Real.inv_rpow (by positivity), ← Real.rpow_natCast (Real.sqrt Real.pi * M) 2,
    ← Real.rpow_mul (by positivity)]
  have hpow : (Real.sqrt Real.pi * M) ^ ((2 : ℕ) * ((3 : ℕ) / 2 : ℝ)) = (Real.sqrt Real.pi * M) ^ 3 := by
    have h32 : ((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h32, Real.rpow_natCast]
  have hpow' : (Real.sqrt Real.pi * M) ^ (((2 : ℕ) : ℝ) * (3 / 2 : ℝ)) = (Real.sqrt Real.pi * M) ^ 3 := by
    have h32 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h32, Real.rpow_natCast]
  simp only [hpow, hpow']
  exact mul_inv_cancel₀ (by positivity)

lemma fourierInv_gauss_eq_gaussKernel {M : ℝ} (hM : 0 < M) (z : R3) :
    fourierInv (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) z = (gaussKernel M z : ℂ) := by
  have hb : 0 < (((M ^ 2)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h1 := fourier_gaussian_innerProductSpace (V := R3) hb (-z)
  have hinv : fourierInv (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) z =
      fourier (fun ξ : R3 => Complex.exp (-(((M ^ 2)⁻¹ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2)) (-z) := by
    simp only [Real.fourierInv_eq, Real.fourier_eq, inner_neg_right, neg_neg]
    congr 1; ext ξ; congr 1
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hinv, h1, finrank_euclideanSpace_fin, norm_neg]
  unfold gaussKernel
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 1
  · have hpi : (Real.pi : ℂ) / (((M ^ 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt Real.pi * M) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; push_cast; field_simp [hM.ne']
    rw [hpi, show (((3 : ℕ) : ℂ) / 2) = ((((3 : ℕ) : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity)]
    have hpow : (((Real.sqrt Real.pi * M) ^ 2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2)) = (Real.sqrt Real.pi * M) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      have h32 : ((2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h32, Real.rpow_natCast]
    rw [hpow]; push_cast; rfl
  · congr 1; push_cast; field_simp [hM.ne']

lemma phiOp_eq_sub_gaussConv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    PhiOp M (f : R3 → ℂ) x = (f : R3 → ℂ) x - ∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y := by
  unfold PhiOp
  have h1 : fourierInv (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier (f : R3 → ℂ) ξ) x =
      ∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y := by
    simp only [Real.fourierInv_eq, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    have hinner : ∀ ξ : R3,
        (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) *
          ∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y) =
        ∫ y : R3, ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * f y := fun ξ => by
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; ext y
      have hchar : (Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ) =
          (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) := by
        have hadd : inner ℝ ξ x + -inner ℝ y ξ = inner ℝ ξ (x - y) := by
          rw [inner_sub_right, real_inner_comm y ξ]; ring
        rw [← hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
      calc (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) *
            ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y))
          = ((Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ)) *
            (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * f y := by ring
        _ = (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * f y := by rw [hchar]
    simp_rw [hinner]
    have hg_int : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) volume := by
      have hEq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = fun ξ : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
        ext ξ; congr 1; ring
      rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
    have hint_prod : Integrable (Function.uncurry fun ξ y : R3 =>
        ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * f y) (volume.prod volume) := by
      refine (hg_int.mul_prod f.integrable.norm).mono' ?_ (ae_of_all _ fun ⟨ξ, y⟩ => ?_)
      · have hcont : Continuous (fun p : R3 × R3 =>
            ((Real.fourierChar (inner ℝ p.1 (x - p.2)) : ℂ) * (Real.exp (-(‖p.1‖ ^ 2 / M ^ 2)) : ℂ)) * f p.2) := by
          fun_prop
        exact hcont.aestronglyMeasurable
      · change ‖((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * f y‖ ≤
          Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖f y‖
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [integral_integral_swap hint_prod]
    congr 1; ext y
    rw [integral_mul_const]
    congr 1
    have := fourierInv_gauss_eq_gaussKernel hM (x - y)
    simpa only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul] using this
  have hf_inv : (f : R3 → ℂ) x = fourierInv (fourier (f : R3 → ℂ)) x := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe f]; exact (fourier f).integrable
    exact (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
  rw [← h1, hf_inv]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hint1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 → ℂ) ξ) volume := by
    refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul (fourier f).continuous).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
  have hint2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) *
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier (f : R3 → ℂ) ξ)) volume := by
    refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]
      have hc : Continuous (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) := by fun_prop
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul (hc.mul (fourier f).continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← congrFun (SchwartzMap.fourier_coe f) ξ]
      have hle1 : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
  rw [← integral_sub hint1 hint2]
  congr 1; ext ξ; push_cast; ring

/- Section 9: 2nd-order FTC `L^6` bound for `PhiOp (P_dy k f)`, Riesz-Thorin `L^4` bound for `PhiOp`, and `L:4infty` -/

noncomputable def C_gauss2 : ℝ := ∫ w : R3, gaussKernel 1 w * ‖w‖ ^ 2

lemma integrable_gaussKernel_mul_norm_sq {M : ℝ} (hM : 0 < M) :
    Integrable (fun y : R3 => gaussKernel M y * ‖y‖ ^ 2) volume := by
  have hb : (0 : ℝ) < Real.pi ^ 2 * M ^ 2 / 2 := by positivity
  refine ((integrable_rexp_neg_mul_sq_norm hb).const_mul
    ((Real.sqrt Real.pi * M) ^ 3 * (2 / (Real.pi ^ 2 * M ^ 2)))).mono' ?_ (ae_of_all _ fun y => ?_)
  · unfold gaussKernel; fun_prop
  · rw [Real.norm_of_nonneg (mul_nonneg (gaussKernel_nonneg hM y) (sq_nonneg _))]
    unfold gaussKernel
    set a : ℝ := Real.pi ^ 2 * M ^ 2 / 2
    have ha : 0 < a := hb
    have hsplit : Real.exp (-(Real.pi ^ 2 * M ^ 2 * ‖y‖ ^ 2)) =
        Real.exp (-a * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    have hexp_le : a * ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2) ≤ 1 := by
      have h1 : 1 + a * ‖y‖ ^ 2 ≤ Real.exp (a * ‖y‖ ^ 2) := by linarith [Real.add_one_le_exp (a * ‖y‖ ^ 2)]
      have h2 : a * ‖y‖ ^ 2 ≤ Real.exp (a * ‖y‖ ^ 2) := by linarith
      rw [show -a * ‖y‖ ^ 2 = -(a * ‖y‖ ^ 2) by ring, Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h2
    have hny : ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2) ≤ (2 / (Real.pi ^ 2 * M ^ 2)) := by
      have ha1 : a⁻¹ = 2 / (Real.pi ^ 2 * M ^ 2) := by dsimp only [a]; field_simp [Real.pi_pos.ne', hM.ne']
      rw [← ha1]
      have := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr ha.le)
      have hrew : a⁻¹ * (a * ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2)) = ‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2) := by
        field_simp [ha.ne']
      linarith [this, hrew]
    rw [hsplit]
    calc (Real.sqrt Real.pi * M) ^ 3 * (Real.exp (-a * ‖y‖ ^ 2) * Real.exp (-a * ‖y‖ ^ 2)) * ‖y‖ ^ 2
        = (Real.sqrt Real.pi * M) ^ 3 * (‖y‖ ^ 2 * Real.exp (-a * ‖y‖ ^ 2)) * Real.exp (-a * ‖y‖ ^ 2) := by ring
      _ ≤ (Real.sqrt Real.pi * M) ^ 3 * (2 / (Real.pi ^ 2 * M ^ 2)) * Real.exp (-a * ‖y‖ ^ 2) := by
          gcongr

lemma integral_gaussKernel_mul_norm_sq {M : ℝ} (hM : 0 < M) :
    ∫ y : R3, gaussKernel M y * ‖y‖ ^ 2 = C_gauss2 * M ^ (-2 : ℤ) := by
  have hfun : (fun y : R3 => gaussKernel M y * ‖y‖ ^ 2) =
      fun y : R3 => M * (gaussKernel 1 (M • y) * ‖M • y‖ ^ 2) := by
    ext y
    unfold gaussKernel
    rw [norm_smul, Real.norm_of_nonneg hM.le, mul_pow]
    have harg : Real.pi ^ 2 * M ^ 2 * ‖y‖ ^ 2 = Real.pi ^ 2 * 1 ^ 2 * (M ^ 2 * ‖y‖ ^ 2) := by ring
    rw [harg]; ring
  rw [hfun, integral_const_mul]
  have hch : ∫ y : R3, gaussKernel 1 (M • y) * ‖M • y‖ ^ 2 = (M ^ 3)⁻¹ * ∫ w : R3, gaussKernel 1 w * ‖w‖ ^ 2 := by
    have h := Measure.integral_comp_smul volume (fun w : R3 => gaussKernel 1 w * ‖w‖ ^ 2) M
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
    have habs : |(M ^ 3)⁻¹| = (M ^ 3)⁻¹ := abs_of_pos (by positivity)
    simpa only [habs] using h
  rw [hch, ← mul_assoc]
  unfold C_gauss2
  rw [mul_comm]
  congr 1
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
  field_simp [hM.ne']

lemma C_gauss2_nonneg : 0 ≤ C_gauss2 :=
  integral_nonneg fun w => mul_nonneg (gaussKernel_nonneg one_pos w) (sq_nonneg _)

/-- 2nd-order Taylor/FTC pointwise bound for symmetric difference of a Schwartz function. -/
lemma schwartz_symm_diff_norm_le (h : SchwartzMap R3 ℂ) (x y : R3) :
    ‖2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y)‖ ≤
      ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
  -- Define `φ s = h (x + s • y) + h (x - s • y)` so `φ 0 - φ 1 = 2 h x - h (x + y) - h (x - y)`.
  let φ : ℝ → ℂ := fun s => (h : R3 → ℂ) (x + s • y) + (h : R3 → ℂ) (x - s • y)
  let φ' : ℝ → ℂ := fun s => fderiv ℝ (h : R3 → ℂ) (x + s • y) y - fderiv ℝ (h : R3 → ℂ) (x - s • y) y
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
    have hd1 : HasDerivAt (fun t : ℝ => x + t • y) y s := by
      simpa using (hasDerivAt_id s).smul_const y |>.const_add x
    have hd2 : HasDerivAt (fun t : ℝ => x - t • y) (-y) s := by
      have hsub : (fun t : ℝ => x - t • y) = fun t : ℝ => x + t • (-y) := by
        ext t; simp [sub_eq_add_neg]
      rw [hsub]; simpa using (hasDerivAt_id s).smul_const (-y) |>.const_add x
    have h1 := ((h.smooth 2).differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hd1
    have h2 := ((h.smooth 2).differentiable (by norm_num) (x - s • y)).hasFDerivAt.comp_hasDerivAt s hd2
    rw [map_neg] at h2
    have h12 := h1.add h2
    exact h12.congr_deriv (by dsimp only [φ']; ring)
  have hφ'_cont : Continuous φ' := by
    have hfd : Continuous (fderiv ℝ (h : R3 → ℂ)) := (h.smooth 2).continuous_fderiv (by norm_num)
    exact ((hfd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const).sub
      ((hfd.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have hftc1 : φ 1 - φ 0 = ∫ s in (0 : ℝ)..1, φ' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s) (hφ'_cont.intervalIntegrable 0 1)).symm
  have hLHS : 2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y) = -(φ 1 - φ 0) := by
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero]; ring
  -- Now bound `‖φ' s‖` for `s ∈ [0, 1]` by applying 1st-order FTC to `r ↦ fderiv h (x + r • y) y` on `[-s, s]`.
  have hφ'_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ' s‖ ≤
      ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := fun s hs => by
    let ψ : ℝ → ℂ := fun r => fderiv ℝ (h : R3 → ℂ) (x + r • y) y
    have hψ_expand : ∀ r : ℝ, ψ r = ∑ j : Fin 3, (y j : ℝ) • (schwartzPdc j h : R3 → ℂ) (x + r • y) := fun r => by
      dsimp only [ψ]
      have hy_decomp : y = ∑ j : Fin 3, (y j : ℝ) • e3 j := by
        ext k; simp [e3, PiLp.single_apply, Fin.sum_univ_three]; fin_cases k <;> simp
      calc fderiv ℝ (h : R3 → ℂ) (x + r • y) y
          = fderiv ℝ (h : R3 → ℂ) (x + r • y) (∑ j : Fin 3, (y j : ℝ) • e3 j) := by rw [← hy_decomp]
        _ = ∑ j : Fin 3, (y j : ℝ) • fderiv ℝ (h : R3 → ℂ) (x + r • y) (e3 j) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
        _ = ∑ j : Fin 3, (y j : ℝ) • (schwartzPdc j h : R3 → ℂ) (x + r • y) := rfl
    let ψ' : ℝ → ℂ := fun r => ∑ i : Fin 3, ∑ j : Fin 3,
      ((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)
    have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (ψ' r) r := fun r => by
      have hfun : ψ = fun r : ℝ => ∑ j : Fin 3, (y j : ℝ) • (schwartzPdc j h : R3 → ℂ) (x + r • y) :=
        funext hψ_expand
      rw [hfun]
      have hterm : ∀ j : Fin 3, HasDerivAt (fun r : ℝ => (y j : ℝ) • (schwartzPdc j h : R3 → ℂ) (x + r • y))
          (∑ i : Fin 3, ((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)) r := fun j => by
        have hd : HasDerivAt (fun t : ℝ => x + t • y) y r := by
          simpa using (hasDerivAt_id r).smul_const y |>.const_add x
        have h1 := (((schwartzPdc j h).smooth 2).differentiable (by norm_num) (x + r • y)).hasFDerivAt.comp_hasDerivAt r hd
        have h2 := h1.const_smul (y j : ℝ)
        have hval : (y j : ℝ) • fderiv ℝ (schwartzPdc j h : R3 → ℂ) (x + r • y) y =
            ∑ i : Fin 3, ((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y) := by
          have hy_decomp : y = ∑ i : Fin 3, (y i : ℝ) • e3 i := by
            ext k; simp [e3, PiLp.single_apply, Fin.sum_univ_three]; fin_cases k <;> simp
          calc (y j : ℝ) • fderiv ℝ (schwartzPdc j h : R3 → ℂ) (x + r • y) y
              = (y j : ℝ) • fderiv ℝ (schwartzPdc j h : R3 → ℂ) (x + r • y) (∑ i : Fin 3, (y i : ℝ) • e3 i) := by
                rw [← hy_decomp]
            _ = ∑ i : Fin 3, (y j : ℝ) • ((y i : ℝ) • fderiv ℝ (schwartzPdc j h : R3 → ℂ) (x + r • y) (e3 i)) := by
                rw [map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
            _ = ∑ i : Fin 3, ((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Complex.real_smul, Complex.real_smul]
                change ((y j : ℝ) : ℂ) * (((y i : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)) = _
                push_cast; ring
        rwa [hval] at h2
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
      exact hsum.congr_deriv (by dsimp only [ψ']; exact Finset.sum_comm)
    have hψ'_cont : Continuous ψ' := by
      dsimp only [ψ']
      refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
      exact continuous_const.mul ((schwartzPdc i (schwartzPdc j h)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hftc2 : ψ s - ψ (-s) = ∫ r in (-s)..s, ψ' r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hψ_deriv r) (hψ'_cont.intervalIntegrable (-s) s)).symm
    have hφ'_eq : φ' s = ψ s - ψ (-s) := by
      simp only [φ', ψ, neg_smul, sub_eq_add_neg]
    rw [hφ'_eq, hftc2]
    have hns_le : -s ≤ s := by linarith [hs.1]
    rw [intervalIntegral.integral_of_le hns_le]
    have hpt2 : ∀ r : ℝ, ‖ψ' r‖ ≤ ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
        ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := fun r => by
      dsimp only [ψ']
      calc ‖∑ i : Fin 3, ∑ j : Fin 3, ((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖((y i * y j : ℝ) : ℂ) * (schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖y‖ ^ 2 * ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
            have hj : |y j| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
            have hij : |y i| * |y j| ≤ ‖y‖ ^ 2 := by nlinarith [abs_nonneg (y i), abs_nonneg (y j), norm_nonneg y]
            exact mul_le_mul_of_nonneg_right hij (norm_nonneg _)
        _ = ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
            simp_rw [← Finset.mul_sum]
    have hint_ij : ∀ i j : Fin 3, IntegrableOn (fun r : ℝ => ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖) (Icc (-1 : ℝ) 1) volume := fun i j =>
      ((schwartzPdc i (schwartzPdc j h)).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.continuousOn.integrableOn_Icc
    have hsub_set : Ioc (-s) s ⊆ Icc (-1 : ℝ) 1 := fun r hr => ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.2]⟩
    calc ‖∫ r in Ioc (-s) s, ψ' r‖
        ≤ ∫ r in Ioc (-s) s, ‖ψ' r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioc (-s) s, ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
            ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
          refine setIntegral_mono_on (hψ'_cont.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
            measurableSet_Ioc fun r _ => hpt2 r
          exact IntegrableOn.mono_set ((integrable_finset_sum Finset.univ fun i _ =>
            integrable_finset_sum Finset.univ fun j _ => hint_ij i j).const_mul _) hsub_set
      _ ≤ ∫ r in Icc (-1 : ℝ) 1, ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
            ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
          refine setIntegral_mono_set ?_ (ae_of_all _ fun r => by positivity) hsub_set.eventuallyLE
          exact (integrable_finset_sum Finset.univ fun i _ =>
            integrable_finset_sum Finset.univ fun j _ => hint_ij i j).const_mul _
      _ = ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ =>
            integrable_finset_sum Finset.univ fun j _ => hint_ij i j]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_finsetSum Finset.univ fun j _ => hint_ij i j
  rw [hLHS, norm_neg, hftc1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc ‖∫ s in Ioc (0 : ℝ) 1, φ' s‖
      ≤ ∫ s in Ioc (0 : ℝ) 1, ‖φ' s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _s in Ioc (0 : ℝ) 1, ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ :=
        setIntegral_mono_on (hφ'_cont.norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs => hφ'_bound s (Ioc_subset_Icc_self hs)
    _ = ‖y‖ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]
        norm_num

/-- `L^6` estimate for `PhiOp M_g (P_dyS k f)` via 2nd-order FTC and `bernstein_grad_Pdy_Lp`. -/
lemma phiOp_Pdy_L6_le {M_g : ℝ} (hMg : 0 < M_g) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ‖PhiOp M_g (P_dyS k f : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal ((3 * C_gauss2 * C_Kgrad) * ((2 : ℝ) ^ k / M_g ^ 2) *
        ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := by
  set h : SchwartzMap R3 ℂ := P_dyS k f
  -- First rewrite `PhiOp M_g h x = (1/2) * ∫ y, gaussKernel M_g y * (2 h x - h (x + y) - h (x - y))`
  have hsymm : ∀ x : R3, PhiOp M_g (h : R3 → ℂ) x =
      (1 / 2 : ℂ) * ∫ y : R3, (gaussKernel M_g y : ℂ) *
        (2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y)) := fun x => by
    rw [phiOp_eq_sub_gaussConv hMg h x]
    have hshift1 : ∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (h : R3 → ℂ) y =
        ∫ y : R3, (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x - y) := by
      have := integral_sub_left_eq_self (fun z : R3 => (gaussKernel M_g z : ℂ) * (h : R3 → ℂ) (x - z)) volume x
      simpa only [sub_sub_cancel] using this
    have hshift2 : ∫ y : R3, (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x - y) =
        ∫ y : R3, (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x + y) := by
      have h1 := Measure.integral_comp_smul volume (fun y : R3 => (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x + y)) (-1 : ℝ)
      simp only [finrank_euclideanSpace_fin, neg_one_smul, gaussKernel_even, ← sub_eq_add_neg] at h1
      norm_num at h1; exact h1
    have hint_g : Integrable (fun y : R3 => (gaussKernel M_g y : ℂ)) volume :=
      (integrable_gaussKernel hMg).ofReal
    obtain ⟨Ch, hCh⟩ := h.decay' 0 0
    have hbound : ∀ z : R3, ‖(h : R3 → ℂ) z‖ ≤ max Ch 0 := fun z =>
      (by change ‖h.toFun z‖ ≤ Ch; simpa [norm_iteratedFDeriv_zero] using hCh z : ‖(h : R3 → ℂ) z‖ ≤ Ch).trans (le_max_left _ _)
    have hint_p : Integrable (fun y : R3 => (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x + y)) volume := by
      refine ((integrable_gaussKernel hMg).const_mul (max Ch 0)).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (hint_g.aestronglyMeasurable.mul (h.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hMg y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbound _) (gaussKernel_nonneg hMg y)
    have hint_m : Integrable (fun y : R3 => (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x - y)) volume := by
      refine ((integrable_gaussKernel hMg).const_mul (max Ch 0)).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (hint_g.aestronglyMeasurable.mul (h.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hMg y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hbound _) (gaussKernel_nonneg hMg y)
    have hint_c : Integrable (fun y : R3 => (gaussKernel M_g y : ℂ) * (2 * (h : R3 → ℂ) x)) volume :=
      hint_g.mul_const _
    have hcomb : ∫ y : R3, (gaussKernel M_g y : ℂ) * (2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y)) =
        2 * (h : R3 → ℂ) x - 2 * ∫ y : R3, (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x - y) := by
      have hrew : (fun y : R3 => (gaussKernel M_g y : ℂ) * (2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y))) =
          fun y : R3 => ((gaussKernel M_g y : ℂ) * (2 * (h : R3 → ℂ) x) - (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x + y)) -
            (gaussKernel M_g y : ℂ) * (h : R3 → ℂ) (x - y) := by
        ext y; ring
      have hs1 := integral_sub (hint_c.sub hint_p) hint_m
      have hs2 := integral_sub hint_c hint_p
      simp only [Pi.sub_apply] at hs1 hs2
      rw [hrew, hs1, hs2, ← hshift2]
      have hc2 : ∫ y : R3, (gaussKernel M_g y : ℂ) * (2 * (h : R3 → ℂ) x) = 2 * (h : R3 → ℂ) x := by
        rw [integral_mul_const]; have hg1 : ∫ a : R3, (gaussKernel M_g a : ℂ) = 1 := by simpa only [Complex.ofRealCLM_apply, integral_gaussKernel hMg, Complex.ofReal_one] using (Complex.ofRealCLM.integral_comp_comm (integrable_gaussKernel hMg))
        rw [hg1, one_mul]
      rw [hc2]; ring
    rw [hcomb, hshift1]; ring
  -- Pointwise norm bound via `schwartz_symm_diff_norm_le`
  have hpt : ∀ x : R3, ‖PhiOp M_g (h : R3 → ℂ) x‖ₑ ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫⁻ y : R3, ENNReal.ofReal ((1 / 2) * gaussKernel M_g y * ‖y‖ ^ 2) *
          ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ := fun x => by
    rw [hsymm x, enorm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
      rw [← ofReal_norm]; norm_num
    rw [hhalf]
    have hle1 : ENNReal.ofReal (1 / 2) * ‖∫ y : R3, (gaussKernel M_g y : ℂ) *
        (2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y))‖ₑ ≤
        ∫⁻ y : R3, ENNReal.ofReal ((1 / 2) * gaussKernel M_g y * ‖y‖ ^ 2) *
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ := by
      refine (mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun y => ?_
      rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hMg y),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hsd := schwartz_symm_diff_norm_le h x y
      rw [← ofReal_norm]
      have hsd_e : ENNReal.ofReal ‖2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y)‖ ≤
          ENNReal.ofReal (‖y‖ ^ 2) * ∑ i : Fin 3, ∑ j : Fin 3,
            ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ := by
        refine (ENNReal.ofReal_le_ofReal hsd).trans_eq ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => norm_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hint : IntegrableOn (fun r : ℝ => ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖) (Icc (-1 : ℝ) 1) volume :=
          ((schwartzPdc i (schwartzPdc j h)).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.continuousOn.integrableOn_Icc
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => norm_nonneg _)]
        refine lintegral_congr fun r => ofReal_norm _
      calc ENNReal.ofReal (1 / 2 * gaussKernel M_g y) * ENNReal.ofReal ‖2 * (h : R3 → ℂ) x - (h : R3 → ℂ) (x + y) - (h : R3 → ℂ) (x - y)‖
          ≤ ENNReal.ofReal (1 / 2 * gaussKernel M_g y) * (ENNReal.ofReal (‖y‖ ^ 2) * ∑ i : Fin 3, ∑ j : Fin 3,
              ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) :=
            mul_le_mul_right hsd_e _
        _ = ENNReal.ofReal (1 / 2 * gaussKernel M_g y * ‖y‖ ^ 2) * ∑ i : Fin 3, ∑ j : Fin 3,
              ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (gaussKernel_nonneg hMg y))]
    refine hle1.trans_eq ?_
    simp_rw [Finset.mul_sum]
    have hm_ij : ∀ i j : Fin 3, Measurable (fun y : R3 =>
        ENNReal.ofReal (1 / 2 * gaussKernel M_g y * ‖y‖ ^ 2) *
          ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) := fun i j => by
      have h1 : Measurable (fun y : R3 => ENNReal.ofReal (1 / 2 * gaussKernel M_g y * ‖y‖ ^ 2)) := by
        unfold gaussKernel; fun_prop
      have h2 : Measurable (fun p : R3 × ℝ => ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + p.2 • p.1)‖ₑ) :=
        ((schwartzPdc i (schwartzPdc j h)).continuous.comp
          (continuous_const.add (continuous_snd.smul continuous_fst))).enorm.measurable
      exact h1.mul h2.lintegral_prod_right'
    rw [lintegral_finset_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ => hm_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact lintegral_finset_sum Finset.univ fun j _ => hm_ij i j
  -- Minkowski inequality in L^6_x for each (i, j) term
  set W : R3 → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 / 2) * gaussKernel M_g y * ‖y‖ ^ 2)
  have hWm : Measurable W := by dsimp only [W]; unfold gaussKernel; fun_prop
  have hW_int : ∫⁻ y : R3, W y = ENNReal.ofReal ((1 / 2) * C_gauss2 * M_g ^ (-2 : ℤ)) := by
    have hint : Integrable (fun y : R3 => (1 / 2) * gaussKernel M_g y * ‖y‖ ^ 2) volume := by
      have h1 := (integrable_gaussKernel_mul_norm_sq hMg).const_mul (1 / 2)
      refine h1.congr (ae_of_all _ fun y => by ring)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by have := gaussKernel_nonneg hMg y; positivity)]
    congr 1
    have hrew : (fun y : R3 => (1 / 2) * gaussKernel M_g y * ‖y‖ ^ 2) =
        fun y : R3 => (1 / 2) * (gaussKernel M_g y * ‖y‖ ^ 2) := by ext y; ring
    rw [hrew, integral_const_mul, integral_gaussKernel_mul_norm_sq hMg]; ring
  have hterm_L6 : ∀ i j : Fin 3,
      (∫⁻ x : R3, (∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ENNReal.ofReal (C_gauss2 * M_g ^ (-2 : ℤ)) *
          (∫⁻ x : R3, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := fun i j => by
    set g : R3 → ℝ≥0∞ := fun z => ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) z‖ₑ
    have hgm : Measurable g := (schwartzPdc i (schwartzPdc j h)).continuous.enorm.measurable
    set μI : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
    have hμI_univ : μI univ = ENNReal.ofReal 2 := by
      simp only [μI, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
    have h6_conj : (6 : ℝ).HolderConjugate (6 / 5 : ℝ) := by
      rw [Real.holderConjugate_iff]; norm_num
    -- First Hölder on `r ∈ [-1, 1]`, then Hölder on `y ∈ R^3` with weight `W y`
    have hpt_x : ∀ x : R3, (∫⁻ y : R3, W y * ∫⁻ r, g (x + r • y) ∂μI) ^ (6 : ℝ) ≤
        (∫⁻ y : R3, W y) ^ (5 : ℝ) * (ENNReal.ofReal 2) ^ (5 : ℝ) *
          ∫⁻ y : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI := fun x => by
      have h1 : ∀ y : R3, (∫⁻ r, g (x + r • y) ∂μI) ≤
          (ENNReal.ofReal 2) ^ (5 / 6 : ℝ) * (∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ) := fun y => by
        have hm : Measurable (fun r : ℝ => g (x + r • y)) :=
          hgm.comp (measurable_const.add (measurable_id.smul_const y))
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μI h6_conj.symm (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) μI) hm.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, hμI_univ] at hH
        simpa only [show (1 : ℝ) / (6 / 5) = 5 / 6 by norm_num] using hH
      have h2 : ∫⁻ y : R3, W y * ∫⁻ r, g (x + r • y) ∂μI ≤
          (ENNReal.ofReal 2) ^ (5 / 6 : ℝ) *
            ∫⁻ y : R3, (W y ^ (5 / 6 : ℝ)) * (W y ^ (1 / 6 : ℝ) * (∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)) := by
        rw [← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_mono fun y => ?_
        calc W y * ∫⁻ r, g (x + r • y) ∂μI
            ≤ W y * ((ENNReal.ofReal 2) ^ (5 / 6 : ℝ) * (∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)) :=
              mul_le_mul_right (h1 y) _
          _ = (ENNReal.ofReal 2) ^ (5 / 6 : ℝ) * (W y ^ (5 / 6 : ℝ) * (W y ^ (1 / 6 : ℝ) *
                (∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ))) := by
              have hW : W y = W y ^ (5 / 6 : ℝ) * W y ^ (1 / 6 : ℝ) := by
                rw [← ENNReal.rpow_add_of_nonneg (x := W y) (5 / 6) (1 / 6) (by norm_num) (by norm_num)]
                norm_num
              conv_lhs => rw [hW]
              ring
      have hm_inner : Measurable (fun y : R3 => ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) :=
        ((hgm.comp (measurable_const.add (measurable_snd.smul measurable_fst))).pow_const 6).lintegral_prod_right'
      have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h6_conj.symm
        (hWm.pow_const (5 / 6 : ℝ)).aemeasurable ((hWm.pow_const (1 / 6 : ℝ)).mul (hm_inner.pow_const (1 / 6 : ℝ))).aemeasurable
      have hH2' : ∫⁻ y : R3, W y ^ (5 / 6 : ℝ) * (W y ^ (1 / 6 : ℝ) * (∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)) ≤
          (∫⁻ y : R3, W y) ^ (5 / 6 : ℝ) * (∫⁻ y : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ) := by
        simp only [Pi.mul_apply] at hH2
        refine hH2.trans_eq ?_
        rw [show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num]
        congr 1
        · congr 1; exact lintegral_congr fun y => by rw [← ENNReal.rpow_mul]; norm_num
        · congr 1; exact lintegral_congr fun y => by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
      have hH2 := hH2'
      have h3 := h2.trans (mul_le_mul_right hH2 _)
      have hpow := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 6)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (5 / 6 : ℝ) * 6 = 5 by norm_num, show (1 / 6 : ℝ) * 6 = 1 by norm_num, ENNReal.rpow_one] at hpow
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hpow
    have hswap : ∫⁻ x : R3, ∫⁻ y : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI =
        (∫⁻ y : R3, W y) * ENNReal.ofReal 2 * ∫⁻ x : R3, (g x) ^ (6 : ℝ) := by
      have hmp1 : Measurable (fun p : R3 × R3 => W p.2 * ∫⁻ r, (g (p.1 + r • p.2)) ^ (6 : ℝ) ∂μI) :=
        (hWm.comp measurable_snd).mul
          (((hgm.comp ((measurable_fst.comp measurable_fst).add (measurable_snd.smul (measurable_snd.comp measurable_fst)))).pow_const 6).lintegral_prod_right')
      rw [lintegral_lintegral_swap hmp1.aemeasurable]
      have hinner : ∀ y : R3, ∫⁻ x : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI =
          W y * (ENNReal.ofReal 2 * ∫⁻ x : R3, (g x) ^ (6 : ℝ)) := fun y => by
        have hmp2 : Measurable (fun p : R3 × ℝ => (g (p.1 + p.2 • y)) ^ (6 : ℝ)) :=
          (hgm.comp (measurable_fst.add (measurable_snd.smul_const y))).pow_const 6
        rw [lintegral_const_mul _ hmp2.lintegral_prod_right', lintegral_lintegral_swap hmp2.aemeasurable]
        congr 1
        have hshift : ∀ r : ℝ, ∫⁻ x : R3, (g (x + r • y)) ^ (6 : ℝ) = ∫⁻ x : R3, (g x) ^ (6 : ℝ) := fun r =>
          lintegral_add_right_eq_self (fun z => (g z) ^ (6 : ℝ)) (r • y)
        simp_rw [hshift, lintegral_const, hμI_univ, mul_comm]
      simp_rw [hinner]
      rw [lintegral_mul_const _ hWm, mul_assoc]
    have h6 : ∫⁻ x : R3, (∫⁻ y : R3, W y * ∫⁻ r, g (x + r • y) ∂μI) ^ (6 : ℝ) ≤
        ((∫⁻ y : R3, W y) * ENNReal.ofReal 2) ^ (6 : ℝ) * ∫⁻ x : R3, (g x) ^ (6 : ℝ) := by
      calc ∫⁻ x : R3, (∫⁻ y : R3, W y * ∫⁻ r, g (x + r • y) ∂μI) ^ (6 : ℝ)
          ≤ ∫⁻ x : R3, (∫⁻ y : R3, W y) ^ (5 : ℝ) * (ENNReal.ofReal 2) ^ (5 : ℝ) *
              ∫⁻ y : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI := lintegral_mono hpt_x
        _ = (∫⁻ y : R3, W y) ^ (5 : ℝ) * (ENNReal.ofReal 2) ^ (5 : ℝ) *
              ∫⁻ x : R3, ∫⁻ y : R3, W y * ∫⁻ r, (g (x + r • y)) ^ (6 : ℝ) ∂μI :=
            lintegral_const_mul'' _ (by
              have hmp1 : Measurable (fun p : R3 × R3 => W p.2 * ∫⁻ r, (g (p.1 + r • p.2)) ^ (6 : ℝ) ∂μI) :=
                (hWm.comp measurable_snd).mul
                  (((hgm.comp ((measurable_fst.comp measurable_fst).add (measurable_snd.smul (measurable_snd.comp measurable_fst)))).pow_const 6).lintegral_prod_right')
              exact hmp1.lintegral_prod_right'.aemeasurable)
        _ = ((∫⁻ y : R3, W y) ^ (5 : ℝ) * (∫⁻ y : R3, W y)) *
              ((ENNReal.ofReal 2) ^ (5 : ℝ) * ENNReal.ofReal 2) * ∫⁻ x : R3, (g x) ^ (6 : ℝ) := by
            rw [hswap]; ring
        _ = ((∫⁻ y : R3, W y) * ENNReal.ofReal 2) ^ (6 : ℝ) * ∫⁻ x : R3, (g x) ^ (6 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
            have h51 : ∀ a : ℝ≥0∞, a ^ (5 : ℝ) * a = a ^ (6 : ℝ) := fun a => by
              conv_lhs => rhs; rw [← ENNReal.rpow_one a]
              rw [← ENNReal.rpow_add_of_nonneg (x := a) 5 1 (by norm_num) (by norm_num)]; norm_num
            rw [h51, h51]
    have hfin := ENNReal.rpow_le_rpow h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hfin
    have hW2 : (∫⁻ y : R3, W y) * ENNReal.ofReal 2 = ENNReal.ofReal (C_gauss2 * M_g ^ (-2 : ℤ)) := by
      rw [hW_int, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) C_gauss2_nonneg) (by positivity))]
      congr 1; ring
    rwa [hW2] at hfin
  -- Combine the 9 terms using Minkowski's inequality on `Fin 3 × Fin 3` (`eLpNorm_sum_le`) and `bernstein_grad_Pdy_Lp`!
  have hmink : (∫⁻ x : R3, (∑ i : Fin 3, ∑ j : Fin 3,
      ∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∫⁻ x : R3, (∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
    have hadd : ∀ (F G : R3 → ℝ≥0∞), Measurable F → Measurable G →
        (∫⁻ x : R3, (F x + G x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          (∫⁻ x : R3, (F x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, (G x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
      fun F G hF hG => ENNReal.lintegral_Lp_add_le hF.aemeasurable hG.aemeasurable (by norm_num)
    have hF : ∀ i j : Fin 3, Measurable (fun x : R3 =>
        ∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) := fun i j => by
      have hgm := (schwartzPdc i (schwartzPdc j h)).continuous.enorm.measurable
      have hmp1 : Measurable (fun p : R3 × R3 => W p.2 * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (p.1 + r • p.2)‖ₑ) :=
        (hWm.comp measurable_snd).mul
          ((hgm.comp ((measurable_fst.comp measurable_fst).add (measurable_snd.smul (measurable_snd.comp measurable_fst)))).lintegral_prod_right')
      exact hmp1.lintegral_prod_right'
    -- Sum over 3 indices twice via `Fin.sum_univ_three`
    have h3 : ∀ (A B C : R3 → ℝ≥0∞), Measurable A → Measurable B → Measurable C →
        (∫⁻ x : R3, (A x + B x + C x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          (∫⁻ x : R3, (A x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) + (∫⁻ x : R3, (B x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) +
          (∫⁻ x : R3, (C x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := fun A B C hA hB hC =>
      (hadd _ C (hA.add hB) hC).trans (add_le_add (hadd A B hA hB) le_rfl)
    simp only [Fin.sum_univ_three]
    refine (h3 _ _ _ ((hF 0 0).add (hF 0 1) |>.add (hF 0 2))
      ((hF 1 0).add (hF 1 1) |>.add (hF 1 2))
      ((hF 2 0).add (hF 2 1) |>.add (hF 2 2))).trans ?_
    exact add_le_add (add_le_add (h3 _ _ _ (hF 0 0) (hF 0 1) (hF 0 2))
      (h3 _ _ _ (hF 1 0) (hF 1 1) (hF 1 2))) (h3 _ _ _ (hF 2 0) (hF 2 1) (hF 2 2))
  -- Apply `bernstein_grad_Pdy_Lp` to `schwartzPdc j h = P_dyS k (schwartzPdc j f)`
  have hbern : ∀ i j : Fin 3,
      (∫⁻ x : R3, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ENNReal.ofReal (C_Kgrad * (2 : ℝ) ^ k *
          (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := fun i j => by
    have hcomm : schwartzPdc j h = P_dyS k (schwartzPdc j f) := schwartzPdc_multOp j (ψScaledS k) f
    have hb := bernstein_grad_Pdy_Lp (p := 6) (by norm_num) i k (schwartzPdc j f)
    have h6eq : ∀ g : SchwartzMap R3 ℂ, (∫⁻ x : R3, ‖(g : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
        ENNReal.ofReal ((∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) := fun g => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal (schwartz_integrable_norm_rpow g (by norm_num)) (ae_of_all _ fun _ => by positivity)]
      refine lintegral_congr fun x => by rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [h6eq (schwartzPdc i (schwartzPdc j h))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hL : (∫ x : R3, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) x‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) =
        (∫ x : R3, ‖fderiv ℝ (P_dyS k (schwartzPdc j f) : R3 → ℂ) x (e3 i)‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
      rw [hcomm]; rfl
    have hR : (∫ x : R3, ‖(P_dyS k (schwartzPdc j f) : R3 → ℂ) x‖ ^ (6 : ℝ)) =
        ∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6 := by
      rw [← hcomm]; congr 1; ext x; exact Real.rpow_natCast _ 6
    rw [hL, ← hR]; exact hb
  calc (∫⁻ x : R3, ‖PhiOp M_g (h : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
      ≤ (∫⁻ x : R3, (∑ i : Fin 3, ∑ j : Fin 3,
          ∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) (by norm_num)) (by positivity)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          (∫⁻ x : R3, (∫⁻ y : R3, W y * ∫⁻ r in Icc (-1 : ℝ) 1, ‖(schwartzPdc i (schwartzPdc j h) : R3 → ℂ) (x + r • y)‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := hmink
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ENNReal.ofReal (C_gauss2 * M_g ^ (-2 : ℤ)) *
            ENNReal.ofReal (C_Kgrad * (2 : ℝ) ^ k * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm_L6 i j).trans (mul_le_mul_right (hbern i j) _)
    _ = ENNReal.ofReal ((3 * C_gauss2 * C_Kgrad) * ((2 : ℝ) ^ k / M_g ^ 2) *
          ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := by
        have hM2 : M_g ^ (-2 : ℤ) = (M_g ^ 2)⁻¹ := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
        have hterm_eq : ∀ i j : Fin 3,
            ENNReal.ofReal (C_gauss2 * M_g ^ (-2 : ℤ)) *
              ENNReal.ofReal (C_Kgrad * (2 : ℝ) ^ k * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) =
            ENNReal.ofReal (C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) *
              (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := fun _ j => by
          rw [← ENNReal.ofReal_mul (mul_nonneg C_gauss2_nonneg (by positivity))]
          congr 1; rw [hM2]; ring
        have hsum_eq : (∑ i : Fin 3, ∑ j : Fin 3,
            ENNReal.ofReal (C_gauss2 * M_g ^ (-2 : ℤ)) *
              ENNReal.ofReal (C_Kgrad * (2 : ℝ) ^ k * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ))) =
            ∑ i : Fin 3, ∑ j : Fin 3, ENNReal.ofReal (C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) *
              (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm_eq i j
        rw [hsum_eq]
        have hsum_in : ∀ i : Fin 3, (∑ j : Fin 3, ENNReal.ofReal (C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) *
              (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ))) =
            ENNReal.ofReal (∑ j : Fin 3, C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) *
              (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := fun _ =>
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg C_gauss2_nonneg C_Kgrad_nonneg) (by positivity))
            (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)).symm
        have hsum_in' : (∑ _i : Fin 3, ∑ j : Fin 3, ENNReal.ofReal (C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ))) = ∑ _i : Fin 3, ENNReal.ofReal (∑ j : Fin 3, C_gauss2 * C_Kgrad * ((2 : ℝ) ^ k / M_g ^ 2) * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) := Finset.sum_congr rfl fun i _ => hsum_in i
        rw [hsum_in']
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg C_gauss2_nonneg C_Kgrad_nonneg) (by positivity))
            (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))]
        congr 1
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring

/- Section 10: Riesz-Thorin `L^4` bound for `PhiOp` (`≤ 4`) and Killip-Visan `L:4infty` -/

noncomputable def Gconv (M : ℝ) (h : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y : R3, (gaussKernel M (x - y) : ℂ) * h y

noncomputable def T_G (M : ℝ) (h : R3 → ℂ) (x : R3) : ℂ :=
  h x - Gconv M h x

lemma Gconv_eq_fourierInv {M : ℝ} (hM : 0 < M) {h : R3 → ℂ} (hh : Integrable h volume) (x : R3) :
    Gconv M h x = fourierInv (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier h ξ) x := by
  unfold Gconv
  simp only [Real.fourierInv_eq, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  have hinner : ∀ ξ : R3,
      (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) *
        ∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * h y) =
      ∫ y : R3, ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * h y := fun ξ => by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext y
    have hchar : (Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ) =
        (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) := by
      have hadd : inner ℝ ξ x + -inner ℝ y ξ = inner ℝ ξ (x - y) := by
        rw [inner_sub_right, real_inner_comm y ξ]; ring
      rw [← hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
    calc (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) *
          ((Real.fourierChar (-inner ℝ y ξ) : ℂ) * h y))
        = ((Real.fourierChar (inner ℝ ξ x) : ℂ) * (Real.fourierChar (-inner ℝ y ξ) : ℂ)) *
          (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * h y := by ring
      _ = (Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * h y := by rw [hchar]
  simp_rw [hinner]
  have hg_int : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) volume := by
    have hEq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = fun ξ : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
      ext ξ; congr 1; ring
    rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
  have hint_prod : Integrable (Function.uncurry fun ξ y : R3 =>
      ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * h y) (volume.prod volume) := by
    refine (hg_int.mul_prod hh.norm).mono' ?_ (ae_of_all _ fun ⟨ξ, y⟩ => ?_)
    · have hc : Continuous (fun p : R3 × R3 =>
          (Real.fourierChar (inner ℝ p.1 (x - p.2)) : ℂ) * (Real.exp (-(‖p.1‖ ^ 2 / M ^ 2)) : ℂ)) := by fun_prop
      exact hc.aestronglyMeasurable.mul (hh.aestronglyMeasurable.comp_snd)
    · change ‖((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ)) * h y‖ ≤
        Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖h y‖
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [integral_integral_swap hint_prod]
  congr 1; ext y
  rw [integral_mul_const]
  congr 1
  have := fourierInv_gauss_eq_gaussKernel hM (x - y)
  simpa only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul] using this.symm

lemma Gconv_integrable {M : ℝ} (hM : 0 < M) {h : R3 → ℂ} (hh : Integrable h volume) (hhm : Measurable h) :
    Integrable (Gconv M h) volume := by
  have hKm : Measurable (fun z : R3 => (gaussKernel M z : ℂ)) := by
    unfold gaussKernel; fun_prop
  have hKi : Integrable (fun z : R3 => (gaussKernel M z : ℂ)) volume := (integrable_gaussKernel hM).ofReal
  have hcont : Continuous (Gconv M h) := by
    have hfun : Gconv M h = fun x => fourierInv (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier h ξ) x :=
      funext (Gconv_eq_fourierInv hM hh)
    rw [hfun]
    have hg_int : Integrable (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier h ξ) volume := by
      have h1 : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) volume := by
        have hEq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = fun ξ : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
          ext ξ; congr 1; ring
        rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
      refine (h1.const_mul (∫ y : R3, ‖h y‖)).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · exact ((by fun_prop : Continuous (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ))).mul
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hh)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)).neg hg_int
  have hy := (young_L1_Lp (p := 1) le_rfl hKi hKm (by simpa using hh.norm) hhm hcont.aestronglyMeasurable).1
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Gconv] using hy.hasFiniteIntegral

lemma Gconv_pairing {M : ℝ} (hM : 0 < M) {u v : R3 → ℂ} (hu : Integrable u volume) (hv : Integrable v volume) :
    ∫ x : R3, star (u x) * Gconv M v x =
      ∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier u ξ) * fourier v ξ := by
  have hg_int : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) volume := by
    have hEq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = fun ξ : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
      ext ξ; congr 1; ring
    rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
  have hrew : ∀ x : R3, star (u x) * Gconv M v x =
      ∫ ξ : R3, star (u x) * ((Real.fourierChar (inner ℝ ξ x) : ℂ) *
        ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier v ξ)) := fun x => by
    rw [Gconv_eq_fourierInv hM hv x, Real.fourierInv_eq, ← integral_const_mul]
    simp only [Circle.smul_def, smul_eq_mul]
  simp_rw [hrew]
  have hint_prod : Integrable (Function.uncurry fun x ξ : R3 =>
      star (u x) * ((Real.fourierChar (inner ℝ ξ x) : ℂ) *
        ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier v ξ))) (volume.prod volume) := by
    have hmaj : Integrable (Function.uncurry fun x ξ : R3 =>
        ‖u x‖ * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ∫ y : R3, ‖v y‖)) (volume.prod volume) :=
      hu.norm.mul_prod (hg_int.mul_const _)
    refine hmaj.mono' ?_ (ae_of_all _ fun ⟨x, ξ⟩ => ?_)
    · have hc1 : Continuous (fun p : R3 × R3 => (Real.fourierChar (inner ℝ p.2 p.1) : ℂ) *
          ((Real.exp (-(‖p.2‖ ^ 2 / M ^ 2)) : ℂ) * fourier v p.2)) :=
        (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_snd.inner continuous_fst)).mul
          ((by fun_prop : Continuous (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ))).comp continuous_snd |>.mul
            ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hv).comp continuous_snd)))
      exact (hu.aestronglyMeasurable.star.comp_fst).mul hc1.aestronglyMeasurable
    · change ‖star (u x) * ((Real.fourierChar (inner ℝ ξ x) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier v ξ))‖ ≤
        ‖u x‖ * (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ∫ y : R3, ‖v y‖)
      rw [norm_mul, norm_star, norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)) (norm_nonneg _)
  rw [integral_integral_swap hint_prod]
  congr 1; ext ξ
  have h1 : (fun x : R3 => star (u x) * ((Real.fourierChar (inner ℝ ξ x) : ℂ) *
      ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier v ξ))) =
      fun x : R3 => (star (u x) * (Real.fourierChar (inner ℝ ξ x) : ℂ)) *
        ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier v ξ) := by ext x; ring
  rw [h1, integral_mul_const]
  have hstar_F : ∫ x : R3, star (u x) * (Real.fourierChar (inner ℝ ξ x) : ℂ) = star (fourier u ξ) := by
    rw [Real.fourier_eq, Complex.star_def, ← integral_conj]
    congr 1; ext x
    simp only [Circle.smul_def, smul_eq_mul, Complex.star_def, map_mul]
    have hconj : starRingEnd ℂ (Real.fourierChar (-inner ℝ x ξ) : ℂ) = (Real.fourierChar (inner ℝ ξ x) : ℂ) := by
      have h1' : (Real.fourierChar (-inner ℝ x ξ) : ℂ)⁻¹ = (Real.fourierChar (inner ℝ ξ x) : ℂ) := by
        rw [← Circle.coe_inv, ← AddChar.map_neg_eq_inv, neg_neg, real_inner_comm]
      rw [← h1', Complex.inv_def, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
    rw [hconj, mul_comm]
  rw [hstar_F]; ring

/-- `L^2` contraction of `T_G M h = h - G_M * h` for every `h ∈ L^1 ∩ L^2`. -/
lemma T_G_L2_le {M : ℝ} (hM : 0 < M) {h : R3 → ℂ}
    (hh1 : Integrable h volume) (hh2 : Integrable (fun x : R3 => ‖h x‖ ^ 2) volume) (hhm : Measurable h) :
    ∫ x : R3, ‖T_G M h x‖ ^ 2 ≤ ∫ x : R3, ‖h x‖ ^ 2 := by
  have hG1 : Integrable (Gconv M h) volume := Gconv_integrable hM hh1 hhm
  have hKm : Measurable (fun z : R3 => (gaussKernel M z : ℂ)) := by unfold gaussKernel; fun_prop
  have hKi : Integrable (fun z : R3 => (gaussKernel M z : ℂ)) volume := (integrable_gaussKernel hM).ofReal
  have hG2 : Integrable (fun x : R3 => ‖Gconv M h x‖ ^ 2) volume := by
    have h := (young_L1_Lp (p := 2) (by norm_num) hKi hKm (by simpa [Real.rpow_two] using hh2) hhm hG1.aestronglyMeasurable).1
    simpa [Real.rpow_two, Gconv] using h
  have hcross : Integrable (fun x : R3 => star (h x) * Gconv M h x) volume := by
    refine ((hh2.add hG2).const_mul (1 / 2)).mono' (hh1.aestronglyMeasurable.star.mul hG1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖h x‖ - ‖Gconv M h x‖)]
  have hfourier_G : ∀ ξ : R3, fourier (Gconv M h) ξ = (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier h ξ := fun ξ => by
    set g : R3 → ℂ := fun η => (Real.exp (-(‖η‖ ^ 2 / M ^ 2)) : ℂ) * fourier h η
    have hg_cont : Continuous g :=
      (by fun_prop : Continuous (fun η : R3 => (Real.exp (-(‖η‖ ^ 2 / M ^ 2)) : ℂ))).mul
        (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hh1)
    have hg_int : Integrable g volume := by
      have h1 : Integrable (fun η : R3 => Real.exp (-(‖η‖ ^ 2 / M ^ 2))) volume := by
        have hEq : (fun η : R3 => Real.exp (-(‖η‖ ^ 2 / M ^ 2))) = fun η : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖η‖ ^ 2) := by
          ext η; congr 1; ring
        rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
      refine (h1.const_mul (∫ y : R3, ‖h y‖)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun η => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)
    have hinv_eq : Gconv M h = fourierInv g := funext (Gconv_eq_fourierInv hM hh1)
    have hgi : Integrable (fourierInv g) volume := by rwa [← hinv_eq]
    have hfg_eq : fourier g = fun x => fourierInv g (-x) := by
      ext x; simp [Real.fourier_eq, Real.fourierInv_eq]
    have hg_fint : Integrable (fourier g) volume := by
      rw [hfg_eq]
      exact (Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg R3).measurableEmbedding |>.mpr hgi
    rw [hinv_eq]
    exact congrFun (hg_cont.fourier_fourierInv_eq hg_int hg_fint) ξ
  have hp1 := Gconv_pairing hM hh1 hh1
  have hp2 := Gconv_pairing hM hG1 hh1
  have hnorm2 : ∀ x : R3, ‖T_G M h x‖ ^ 2 = ‖h x‖ ^ 2 - 2 * (star (h x) * Gconv M h x).re + ‖Gconv M h x‖ ^ 2 := fun x => by
    unfold T_G
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hnorm2]
  have hre_int : Integrable (fun x : R3 => (star (h x) * Gconv M h x).re) volume := Complex.reCLM.integrable_comp hcross
  have hsub_int := integral_sub hh2 (hre_int.const_mul 2)
  have hadd_int := integral_add (hh2.sub (hre_int.const_mul 2)) hG2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
  have hre_comm : ∫ a : R3, (star (h a) * Gconv M h a).re = (∫ a : R3, star (h a) * Gconv M h a).re :=
    Complex.reCLM.integral_comp_comm hcross
  rw [hadd_int, hsub_int, integral_const_mul, hre_comm]
  have hG2_eq : ∫ x : R3, ‖Gconv M h x‖ ^ 2 = (∫ x : R3, star (Gconv M h x) * Gconv M h x).re := by
    have hint_G2 : Integrable (fun x : R3 => star (Gconv M h x) * Gconv M h x) volume := by
      refine hG2.mono' (hG1.aestronglyMeasurable.star.mul hG1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_star, sq]
    have hre := Complex.reCLM.integral_comp_comm hint_G2
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]
    congr 1; ext x
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hG2_eq, hp1, hp2]
  have hint_F1 : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2) volume := by
    have h1 : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) volume := by
      have hEq : (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) = fun ξ : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
        ext ξ; congr 1; ring
      rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
    refine (h1.const_mul ((∫ y : R3, ‖h y‖) ^ 2)).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((by fun_prop : Continuous (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)))).mul
        ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hh1).norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) 2) (Real.exp_nonneg _)
  have hint_F2 : Integrable (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2) volume := by
    refine hint_F1.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact (((by fun_prop : Continuous (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)))).pow 2).mul
        ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hh1).norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), sq]
      have he1 : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le he1) (sq_nonneg _)
  have hre1 : (∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier h ξ) * fourier h ξ).re =
      ∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 := by
    have heq : (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier h ξ) * fourier h ξ) =
        fun ξ : R3 => ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ; rw [mul_assoc, Complex.star_def, Complex.conj_mul']; push_cast; ring
    have hofR : ∫ ξ : R3, ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_F1
    rw [heq, hofR, Complex.ofReal_re]
  have hre2 : (∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (Gconv M h) ξ) * fourier h ξ).re =
      ∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 := by
    have heq : (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (Gconv M h) ξ) * fourier h ξ) =
        fun ξ : R3 => (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      rw [hfourier_G ξ, star_mul']
      simp only [Complex.star_def, Complex.conj_ofReal]
      calc (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * (starRingEnd ℂ) (fourier h ξ)) * fourier h ξ
          = (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) ^ 2 * ((starRingEnd ℂ) (fourier h ξ) * fourier h ξ) := by ring
        _ = (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) ^ 2 * ((‖fourier h ξ‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
        _ = (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hofR : ∫ ξ : R3, (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_F2
    rw [heq, hofR, Complex.ofReal_re]
  rw [hre1, hre2]
  have hle_F : ∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier h ξ‖ ^ 2 ≤
      2 * ∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hint_F2 (hint_F1.const_mul 2) fun ξ => ?_
    have he1 : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hsq : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ^ 2 ≤ Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) := by
      rw [sq]; exact mul_le_of_le_one_left (Real.exp_pos _).le he1
    have h1 : Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) ^ 2 * ‖fourier h ξ‖ ^ 2 ≤
        Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h2 : 0 ≤ Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier h ξ‖ ^ 2 := by positivity
    linarith
  linarith

/-- Riesz-Thorin `L^4` bound for `PhiOp M` on simple functions via `PhragmenLindelof.vertical_strip`. -/
lemma T_G_L4_simple {M : ℝ} (hM : 0 < M) (φ ψ : SimpleFunc R3 ℂ)
    (hφ : MemLp φ 4 volume) (hψ : MemLp ψ (ENNReal.ofReal (4 / 3)) volume) :
    ‖∫ x : R3, T_G M φ x * ψ x‖ ≤
      Real.sqrt 2 * (∫ x : R3, ‖φ x‖ ^ 4) ^ (1 / 4 : ℝ) * (∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hφ4_int : Integrable (fun x : R3 => ‖φ x‖ ^ 4) volume := by
    simpa [Real.rpow_ofNat] using hφ.integrable_norm_rpow (by norm_num) (by norm_num)
  have hψ43_int : Integrable (fun x : R3 => ‖ψ x‖ ^ (4 / 3 : ℝ)) volume := by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] using
      hψ.integrable_norm_rpow (by positivity) (by simp)
  set A : ℝ := (∫ x : R3, ‖φ x‖ ^ 4) ^ (1 / 4 : ℝ)
  set B : ℝ := (∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  by_cases hAz : A = 0
  · have hφae : (φ : R3 → ℂ) =ᵐ[volume] 0 := by
      have h0 : ∫ x : R3, ‖φ x‖ ^ 4 = 0 := by
        have h1 : A ^ 4 = ∫ x : R3, ‖φ x‖ ^ 4 := by
          dsimp only [A]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
        rw [← h1, hAz]; norm_num
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hφ4_int).mp h0
      filter_upwards [hae] with x hx; exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
    have hTG0 : T_G M φ =ᵐ[volume] 0 := by
      have hG0 : ∀ x : R3, Gconv M φ x = 0 := fun x => by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hφae] with y hy; simp [hy]
      filter_upwards [hφae] with x hx
      simp [T_G, hx, hG0 x]
    have hint0 : ∫ x : R3, T_G M φ x * ψ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hTG0] with x hx; simp [hx]
    rw [hint0, norm_zero, hAz]; simp
  · by_cases hBz : B = 0
    · have hψae : (ψ : R3 → ℂ) =ᵐ[volume] 0 := by
        have h0 : ∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ) = 0 := by
          have h1 : B ^ (4 / 3 : ℝ) = ∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ) := by
            dsimp only [B]; rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
          rw [← h1, hBz, Real.zero_rpow (by norm_num)]
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hψ43_int).mp h0
        filter_upwards [hae] with x hx
        exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).mp hx)
      have hint0 : ∫ x : R3, T_G M φ x * ψ x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hψae] with x hx; simp [hx]
      rw [hint0, norm_zero, hBz]; simp
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
      -- Decompose `φ` and `ψ` on their nonzero values `S = φ.range.erase 0`, `T = ψ.range.erase 0`
      set S : Finset ℂ := φ.range.erase 0
      set T : Finset ℂ := ψ.range.erase 0
      let E : ℂ → Set R3 := fun c => φ ⁻¹' {c}
      let F : ℂ → Set R3 := fun d => ψ ⁻¹' {d}
      have hEm : ∀ c, MeasurableSet (E c) := fun c => φ.measurableSet_fiber c
      have hFm : ∀ d, MeasurableSet (F d) := fun d => ψ.measurableSet_fiber d
      have hEfin : ∀ c ∈ S, volume (E c) < ⊤ := fun c hc => by
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        have hcn : (0 : ℝ) < ‖c‖ ^ 4 := pow_pos (norm_pos_iff.mpr hc0) 4
        have hle : ENNReal.ofReal (‖c‖ ^ 4) * volume (E c) ≤ ∫⁻ x : R3, ‖φ x‖ₑ ^ (4 : ℝ) := by
          rw [← setLIntegral_const (E c)]
          refine (setLIntegral_mono' (hEm c) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
          have hxc : φ x = c := hx
          rw [hxc, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        have hlt : ∫⁻ x : R3, ‖φ x‖ₑ ^ (4 : ℝ) < ⊤ := by
          have := hφ.2
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
          simpa using this
        have hpos : ENNReal.ofReal (‖c‖ ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr hcn).ne'
        exact lt_top_iff_ne_top.mpr fun htop => by
          rw [htop, ENNReal.mul_top hpos] at hle
          exact not_lt_of_ge hle hlt
      have hFfin : ∀ d ∈ T, volume (F d) < ⊤ := fun d hd => by
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        have hdn : (0 : ℝ) < ‖d‖ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hd0) _
        have hle : ENNReal.ofReal (‖d‖ ^ (4 / 3 : ℝ)) * volume (F d) ≤ ∫⁻ x : R3, ‖ψ x‖ₑ ^ (4 / 3 : ℝ) := by
          rw [← setLIntegral_const (F d)]
          refine (setLIntegral_mono' (hFm d) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
          have hxd : ψ x = d := hx
          rw [hxd, ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        have hlt : ∫⁻ x : R3, ‖ψ x‖ₑ ^ (4 / 3 : ℝ) < ⊤ := by
          have := hψ.2
          rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) (by simp)] at this
          simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] using this
        have hpos : ENNReal.ofReal (‖d‖ ^ (4 / 3 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hdn).ne'
        exact lt_top_iff_ne_top.mpr fun htop => by
          rw [htop, ENNReal.mul_top hpos] at hle
          exact not_lt_of_ge hle hlt
      -- Holomorphic family `φz z`, `ψz z`, and pairing `Φ z`
      let aCoeff : ℂ → ℂ → ℂ := fun c z =>
        Complex.exp ((2 : ℂ) * (1 - z) * (Real.log (‖c‖ / A) : ℂ)) * (c / (‖c‖ : ℂ))
      let bCoeff : ℂ → ℂ → ℂ := fun d z =>
        Complex.exp (((2 / 3 : ℂ) + (2 / 3 : ℂ) * z) * (Real.log (‖d‖ / B) : ℂ)) * (d / (‖d‖ : ℂ))
      let φz : ℂ → R3 → ℂ := fun z x => ∑ c ∈ S, aCoeff c z * (E c).indicator (fun _ => (1 : ℂ)) x
      let ψz : ℂ → R3 → ℂ := fun z x => ∑ d ∈ T, bCoeff d z * (F d).indicator (fun _ => (1 : ℂ)) x
      let Φ : ℂ → ℂ := fun z => ∑ c ∈ S, ∑ d ∈ T, aCoeff c z * bCoeff d z *
        ∫ x : R3, T_G M ((E c).indicator (fun _ => (1 : ℂ))) x * (F d).indicator (fun _ => (1 : ℂ)) x
      have hφ_decomp : ∀ x : R3, φ x = ∑ c ∈ S, c * (E c).indicator (fun _ => (1 : ℂ)) x := fun x => by
        by_cases hx0 : φ x = 0
        · rw [hx0, eq_comm]
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne : x ∉ E c := fun h => (Finset.mem_erase.mp hc).1 (hx0 ▸ h.symm)
          simp [Set.indicator_of_notMem hne]
        · have hmem : φ x ∈ S := Finset.mem_erase.mpr ⟨hx0, φ.mem_range_self x⟩
          rw [Finset.sum_eq_single (φ x)]
          · simp [E]
          · intro c _ hne; have hnot : x ∉ E c := fun h => hne h.symm; simp [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hmem hnot
      have hψ_decomp : ∀ x : R3, ψ x = ∑ d ∈ T, d * (F d).indicator (fun _ => (1 : ℂ)) x := fun x => by
        by_cases hx0 : ψ x = 0
        · rw [hx0, eq_comm]
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : x ∉ F d := fun h => (Finset.mem_erase.mp hd).1 (hx0 ▸ h.symm)
          simp [Set.indicator_of_notMem hne]
        · have hmem : ψ x ∈ T := Finset.mem_erase.mpr ⟨hx0, ψ.mem_range_self x⟩
          rw [Finset.sum_eq_single (ψ x)]
          · simp [F]
          · intro d _ hne; have hnot : x ∉ F d := fun h => hne h.symm; simp [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hmem hnot
      -- Pointwise norm of `φz z x` and `ψz z x`
      have hφz_norm : ∀ z : ℂ, ∀ x : R3, ‖φz z x‖ = if φ x = 0 then 0 else (‖φ x‖ / A) ^ (2 * (1 - z.re)) := fun z x => by
        dsimp only [φz]
        by_cases hx0 : φ x = 0
        · rw [if_pos hx0]
          have h0 : ∑ c ∈ S, aCoeff c z * (E c).indicator (fun _ => (1 : ℂ)) x = 0 :=
            Finset.sum_eq_zero fun c hc => by
              have hnot : x ∉ E c := fun h => (Finset.mem_erase.mp hc).1 (hx0 ▸ h.symm)
              simp [Set.indicator_of_notMem hnot]
          rw [h0, norm_zero]
        · rw [if_neg hx0]
          have hmem : φ x ∈ S := Finset.mem_erase.mpr ⟨hx0, φ.mem_range_self x⟩
          rw [Finset.sum_eq_single (φ x)]
          · simp only [E, Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem, mul_one, aCoeff]
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_pos_iff.mpr hx0).ne', mul_one, Complex.norm_exp]
            have hre : ((2 : ℂ) * (1 - z) * (Real.log (‖φ x‖ / A) : ℂ)).re = 2 * (1 - z.re) * Real.log (‖φ x‖ / A) := by
              simp [Complex.mul_re]
            rw [hre, mul_comm (2 * (1 - z.re)), ← Real.rpow_def_of_pos (div_pos (norm_pos_iff.mpr hx0) hApos)]
          · intro c _ hne; have hnot : x ∉ E c := fun h => hne h.symm; simp [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hmem hnot
      have hψz_norm : ∀ z : ℂ, ∀ x : R3, ‖ψz z x‖ = if ψ x = 0 then 0 else (‖ψ x‖ / B) ^ ((2 / 3 : ℝ) + (2 / 3 : ℝ) * z.re) := fun z x => by
        dsimp only [ψz]
        by_cases hx0 : ψ x = 0
        · rw [if_pos hx0]
          have h0 : ∑ d ∈ T, bCoeff d z * (F d).indicator (fun _ => (1 : ℂ)) x = 0 :=
            Finset.sum_eq_zero fun d hd => by
              have hnot : x ∉ F d := fun h => (Finset.mem_erase.mp hd).1 (hx0 ▸ h.symm)
              simp [Set.indicator_of_notMem hnot]
          rw [h0, norm_zero]
        · rw [if_neg hx0]
          have hmem : ψ x ∈ T := Finset.mem_erase.mpr ⟨hx0, ψ.mem_range_self x⟩
          rw [Finset.sum_eq_single (ψ x)]
          · simp only [F, Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem, mul_one, bCoeff]
            rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_pos_iff.mpr hx0).ne', mul_one, Complex.norm_exp]
            have hre : (((2 / 3 : ℂ) + (2 / 3 : ℂ) * z) * (Real.log (‖ψ x‖ / B) : ℂ)).re =
                ((2 / 3 : ℝ) + (2 / 3 : ℝ) * z.re) * Real.log (‖ψ x‖ / B) := by
              simp [Complex.mul_re]
            rw [hre, mul_comm ((2 / 3 : ℝ) + (2 / 3 : ℝ) * z.re),
              ← Real.rpow_def_of_pos (div_pos (norm_pos_iff.mpr hx0) hBpos)]
          · intro d _ hne; have hnot : x ∉ F d := fun h => hne h.symm; simp [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hmem hnot
      -- Linearity: `Φ z = ∫ x, T_G M (φz z) x * ψz z x`
      have hTG_ind_int : ∀ c ∈ S, Integrable (T_G M ((E c).indicator (fun _ => (1 : ℂ)))) volume := fun c hc => by
        have h1 : Integrable ((E c).indicator (fun _ => (1 : ℂ))) volume :=
          (integrableOn_const (hs := (hEfin c hc).ne)).integrable_indicator (hEm c)
        exact h1.sub (Gconv_integrable hM h1 (measurable_const.indicator (hEm c)))
      have hTG_ind_bdd : ∀ c, ∀ x : R3, ‖T_G M ((E c).indicator (fun _ => (1 : ℂ))) x‖ ≤ 2 := fun c x => by
        unfold T_G Gconv
        have h1 : ‖(E c).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
          by_cases hx : x ∈ E c <;> simp [Set.indicator, hx]
        have h2 : ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * (E c).indicator (fun _ => (1 : ℂ)) y‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans ?_
          have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
            (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
          have hint_n : Integrable (fun y : R3 => ‖(gaussKernel M (x - y) : ℂ) * (E c).indicator (fun _ => (1 : ℂ)) y‖) volume := by
            refine hmaj.mono' ?_ (ae_of_all _ fun y => ?_)
            · have hm1 : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ)) := by unfold gaussKernel; fun_prop
              exact (hm1.mul (measurable_const.indicator (hEm c))).norm.aestronglyMeasurable
            · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
              by_cases hy : y ∈ E c <;> simp [Set.indicator, hy, gaussKernel_nonneg hM]
          refine (integral_mono hint_n hmaj fun y => ?_).trans_eq ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
            by_cases hy : y ∈ E c <;> simp [Set.indicator, hy, gaussKernel_nonneg hM]
          · rw [integral_sub_left_eq_self (gaussKernel M) volume x, integral_gaussKernel hM]
        exact (norm_sub_le _ _).trans (by linarith)
      have hΦ_eq : ∀ z : ℂ, Φ z = ∫ x : R3, T_G M (φz z) x * ψz z x := fun z => by
        have hTG_lin : ∀ x : R3, T_G M (φz z) x =
            ∑ c ∈ S, aCoeff c z * T_G M ((E c).indicator (fun _ => (1 : ℂ))) x := fun x => by
          unfold T_G Gconv
          have hG_lin : ∫ y : R3, (gaussKernel M (x - y) : ℂ) * φz z y =
              ∑ c ∈ S, aCoeff c z * ∫ y : R3, (gaussKernel M (x - y) : ℂ) * (E c).indicator (fun _ => (1 : ℂ)) y := by
            have hsum_y : ∀ y : R3, (gaussKernel M (x - y) : ℂ) * φz z y =
                ∑ c ∈ S, aCoeff c z * ((gaussKernel M (x - y) : ℂ) * (E c).indicator (fun _ => (1 : ℂ)) y) := fun y => by
              dsimp only [φz]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            simp_rw [hsum_y]
            have hint_c : ∀ c ∈ S, Integrable (fun y : R3 => aCoeff c z *
                ((gaussKernel M (x - y) : ℂ) * (E c).indicator (fun _ => (1 : ℂ)) y)) volume := fun c _ => by
              have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
                (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
                  (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
              refine (hmaj.const_mul ‖aCoeff c z‖).mono' ?_ (ae_of_all _ fun y => ?_)
              · have hm1 : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ)) := by unfold gaussKernel; fun_prop
                exact (measurable_const.mul (hm1.mul (measurable_const.indicator (hEm c)))).aestronglyMeasurable
              · rw [norm_mul (aCoeff c z), norm_mul ((gaussKernel M (x - y) : ℂ)), Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
                by_cases hy : y ∈ E c
                · simp [Set.indicator_of_mem hy]
                · simp only [Set.indicator_of_notMem hy, norm_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) (gaussKernel_nonneg hM _)
            rw [integral_finsetSum S hint_c]
            refine Finset.sum_congr rfl fun c _ => integral_const_mul _ _
          rw [hG_lin]; dsimp only [φz]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hTG_lin]
        have hprod : ∀ x : R3, (∑ c ∈ S, aCoeff c z * T_G M ((E c).indicator (fun _ => (1 : ℂ))) x) * ψz z x =
            ∑ c ∈ S, ∑ d ∈ T, aCoeff c z * bCoeff d z *
              (T_G M ((E c).indicator (fun _ => (1 : ℂ))) x * (F d).indicator (fun _ => (1 : ℂ)) x) := fun x => by
          dsimp only [ψz]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hprod]
        have hint_cd : ∀ c ∈ S, ∀ d ∈ T, Integrable (fun x : R3 => aCoeff c z * bCoeff d z *
            (T_G M ((E c).indicator (fun _ => (1 : ℂ))) x * (F d).indicator (fun _ => (1 : ℂ)) x)) volume := fun c hc d hd => by
          have hFd : Integrable ((F d).indicator (fun _ => (2 : ℝ))) volume :=
            (integrableOn_const (hs := (hFfin d hd).ne)).integrable_indicator (hFm d)
          refine (hFd.const_mul ‖aCoeff c z * bCoeff d z‖).mono' ?_ (ae_of_all _ fun x => ?_)
          · exact (aestronglyMeasurable_const.mul ((hTG_ind_int c hc).aestronglyMeasurable.mul
              (measurable_const.indicator (hFm d)).aestronglyMeasurable))
          · rw [norm_mul, norm_mul]
            by_cases hx : x ∈ F d
            · simp only [Set.indicator_of_mem hx, norm_one, mul_one]
              exact mul_le_mul_of_nonneg_left (hTG_ind_bdd c x) (by positivity)
            · simp [Set.indicator_of_notMem hx]
        rw [integral_finsetSum S fun c hc => integrable_finset_sum T fun d hd => hint_cd c hc d hd]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [integral_finsetSum T fun d hd => hint_cd c hc d hd]
        refine Finset.sum_congr rfl fun d _ => (integral_const_mul _ _).symm
      -- Value at `z = 1/2`
      have hΦ_half : Φ (1 / 2 : ℂ) = (((A * B)⁻¹ : ℝ) : ℂ) * ∫ x : R3, T_G M φ x * ψ x := by
        rw [hΦ_eq (1 / 2 : ℂ)]
        have hφ_half : φz (1 / 2 : ℂ) = fun x => ((A⁻¹ : ℝ) : ℂ) * φ x := by
          ext x; rw [hφ_decomp x]; dsimp only [φz]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
          dsimp only [aCoeff]
          have h1 : (2 : ℂ) * (1 - (1 / 2 : ℂ)) = 1 := by ring
          rw [h1, one_mul, ← Complex.ofReal_exp, Real.exp_log (div_pos (norm_pos_iff.mpr hc0) hApos)]
          push_cast; field_simp [show (‖c‖ : ℂ) ≠ 0 by exact_mod_cast (norm_pos_iff.mpr hc0).ne']
        have hψ_half : ψz (1 / 2 : ℂ) = fun x => ((B⁻¹ : ℝ) : ℂ) * ψ x := by
          ext x; rw [hψ_decomp x]; dsimp only [ψz]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
          dsimp only [bCoeff]
          have h1 : (2 / 3 : ℂ) + (2 / 3 : ℂ) * (1 / 2 : ℂ) = 1 := by ring
          rw [h1, one_mul, ← Complex.ofReal_exp, Real.exp_log (div_pos (norm_pos_iff.mpr hd0) hBpos)]
          push_cast; field_simp [show (‖d‖ : ℂ) ≠ 0 by exact_mod_cast (norm_pos_iff.mpr hd0).ne']
        rw [hφ_half, hψ_half]
        have hTG_smul : ∀ x : R3, T_G M (fun y => ((A⁻¹ : ℝ) : ℂ) * φ y) x = ((A⁻¹ : ℝ) : ℂ) * T_G M φ x := fun x => by
          unfold T_G Gconv
          have h1 : (fun y : R3 => (gaussKernel M (x - y) : ℂ) * (((A⁻¹ : ℝ) : ℂ) * φ y)) =
              fun y : R3 => ((A⁻¹ : ℝ) : ℂ) * ((gaussKernel M (x - y) : ℂ) * φ y) := by ext y; ring
          rw [h1, integral_const_mul]; ring
        simp_rw [hTG_smul]
        have hmul : (fun x : R3 => ((A⁻¹ : ℝ) : ℂ) * T_G M φ x * (((B⁻¹ : ℝ) : ℂ) * ψ x)) =
            fun x : R3 => (((A * B)⁻¹ : ℝ) : ℂ) * (T_G M φ x * ψ x) := by
          ext x; push_cast; ring
        rw [hmul, integral_const_mul]
      -- Bound on `Re z = 0`: `‖Φ z‖ ≤ 1`
      have hre0 : ∀ z : ℂ, z.re = 0 → ‖Φ z‖ ≤ 1 := fun z hz => by
        rw [hΦ_eq z]
        have hφz_int1 : Integrable (φz z) volume :=
          integrable_finset_sum S fun c hc =>
            ((integrableOn_const (hs := (hEfin c hc).ne)).integrable_indicator (hEm c)).const_mul _
        have hφz_meas : Measurable (φz z) :=
          Finset.measurable_sum S fun c _ => measurable_const.mul (measurable_const.indicator (hEm c))
        have hφz_sq : ∫ x : R3, ‖φz z x‖ ^ 2 = 1 := by
          have hpt : ∀ x : R3, ‖φz z x‖ ^ 2 = ‖φ x‖ ^ 4 / A ^ 4 := fun x => by
            rw [hφz_norm z x, hz]
            by_cases hx0 : φ x = 0
            · simp [hx0]
            · rw [if_neg hx0]
              have h2 : 2 * (1 - (0 : ℝ)) = 2 := by norm_num
              rw [h2, Real.rpow_two]; ring
          simp_rw [hpt, integral_div]
          have hA4 : A ^ 4 = ∫ x : R3, ‖φ x‖ ^ 4 := by
            dsimp only [A]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
          rw [← hA4, div_self (pow_pos hApos 4).ne']
        have hψz_sq : ∫ x : R3, ‖ψz z x‖ ^ 2 = 1 := by
          have hpt : ∀ x : R3, ‖ψz z x‖ ^ 2 = ‖ψ x‖ ^ (4 / 3 : ℝ) / B ^ (4 / 3 : ℝ) := fun x => by
            rw [hψz_norm z x, hz]
            by_cases hx0 : ψ x = 0
            · simp [hx0, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
            · rw [if_neg hx0, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
              have h43 : ((2 / 3 : ℝ) + 2 / 3 * 0) * ((2 : ℕ) : ℝ) = 4 / 3 := by norm_num
              rw [h43, Real.div_rpow (norm_nonneg _) hBpos.le]
          simp_rw [hpt, integral_div]
          have hB43 : B ^ (4 / 3 : ℝ) = ∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ) := by
            dsimp only [B]; rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
          rw [← hB43, div_self (Real.rpow_pos_of_pos hBpos _).ne']
        have hφz_int2 : Integrable (fun x : R3 => ‖φz z x‖ ^ 2) volume := by
          refine (hφ4_int.div_const (A ^ 4)).congr (ae_of_all _ fun x => ?_)
          dsimp only; symm; rw [hφz_norm z x, hz]
          by_cases hx0 : φ x = 0
          · simp [hx0]
          · rw [if_neg hx0, show 2 * (1 - (0 : ℝ)) = 2 by norm_num, Real.rpow_two]; ring
        have hψz_int2 : Integrable (fun x : R3 => ‖ψz z x‖ ^ 2) volume := by
          refine (hψ43_int.div_const (B ^ (4 / 3 : ℝ))).congr (ae_of_all _ fun x => ?_)
          dsimp only; symm; rw [hψz_norm z x, hz]
          by_cases hx0 : ψ x = 0
          · simp [hx0, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
          · rw [if_neg hx0, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            have h43 : ((2 / 3 : ℝ) + 2 / 3 * 0) * ((2 : ℕ) : ℝ) = 4 / 3 := by norm_num
            rw [h43, Real.div_rpow (norm_nonneg _) hBpos.le]
        have hL2 := T_G_L2_le hM hφz_int1 hφz_int2 hφz_meas
        rw [hφz_sq] at hL2
        -- Cauchy-Schwarz on `∫ T_G M (φz z) x * ψz z x`
        have hTG_int2 : Integrable (fun x : R3 => ‖T_G M (φz z) x‖ ^ 2) volume := by
          have hKm : Measurable (fun w : R3 => (gaussKernel M w : ℂ)) := by unfold gaussKernel; fun_prop
          have hKi : Integrable (fun w : R3 => (gaussKernel M w : ℂ)) volume := (integrable_gaussKernel hM).ofReal
          have hG1 := Gconv_integrable hM hφz_int1 hφz_meas
          have hG2 : Integrable (fun x : R3 => ‖Gconv M (φz z) x‖ ^ 2) volume := by
            simpa [Real.rpow_two, Gconv] using
              (young_L1_Lp (p := 2) (by norm_num) hKi hKm (by simpa [Real.rpow_two] using hφz_int2) hφz_meas hG1.aestronglyMeasurable).1
          refine ((hφz_int2.add hG2).const_mul 2).mono' ((hφz_int1.sub hG1).aestronglyMeasurable.norm.pow 2)
            (ae_of_all _ fun x => ?_)
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsub : ‖T_G M (φz z) x‖ ≤ ‖φz z x‖ + ‖Gconv M (φz z) x‖ := norm_sub_le _ _
          nlinarith [sq_nonneg (‖φz z x‖ - ‖Gconv M (φz z) x‖), norm_nonneg (T_G M (φz z) x)]
        have hcs : ‖∫ x : R3, T_G M (φz z) x * ψz z x‖ ≤
            (1 / 2) * (∫ x : R3, ‖T_G M (φz z) x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖ψz z x‖ ^ 2) := by
          have hint_prod : Integrable (fun x : R3 => ‖T_G M (φz z) x * ψz z x‖) volume := by
            refine ((hTG_int2.add hψz_int2).const_mul (1 / 2)).mono' ?_ (ae_of_all _ fun x => ?_)
            · exact ((hφz_int1.sub (Gconv_integrable hM hφz_int1 hφz_meas)).aestronglyMeasurable.mul
                (Finset.measurable_sum T fun d _ => measurable_const.mul (measurable_const.indicator (hFm d))).aestronglyMeasurable).norm
            · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
              nlinarith [sq_nonneg (‖T_G M (φz z) x‖ - ‖ψz z x‖)]
          calc ‖∫ x : R3, T_G M (φz z) x * ψz z x‖
              ≤ ∫ x : R3, ‖T_G M (φz z) x * ψz z x‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x : R3, (1 / 2) * ‖T_G M (φz z) x‖ ^ 2 + (1 / 2) * ‖ψz z x‖ ^ 2 :=
                integral_mono hint_prod ((hTG_int2.const_mul _).add (hψz_int2.const_mul _)) fun x => by
                  rw [norm_mul]; nlinarith [sq_nonneg (‖T_G M (φz z) x‖ - ‖ψz z x‖)]
            _ = (1 / 2) * (∫ x : R3, ‖T_G M (φz z) x‖ ^ 2) + (1 / 2) * (∫ x : R3, ‖ψz z x‖ ^ 2) := by
                rw [integral_add (hTG_int2.const_mul _) (hψz_int2.const_mul _), integral_const_mul, integral_const_mul]
        linarith [hcs, hL2, hψz_sq]
      -- Bound on `Re z = 1`: `‖Φ z‖ ≤ 2`
      have hre1 : ∀ z : ℂ, z.re = 1 → ‖Φ z‖ ≤ 2 := fun z hz => by
        rw [hΦ_eq z]
        have hφz_le1 : ∀ x : R3, ‖φz z x‖ ≤ 1 := fun x => by
          rw [hφz_norm z x, hz]; split_ifs <;> simp
        have hTG_le2 : ∀ x : R3, ‖T_G M (φz z) x‖ ≤ 2 := fun x => by
          unfold T_G Gconv
          have h2 : ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * φz z y‖ ≤ 1 := by
            refine (norm_integral_le_integral_norm _).trans ?_
            have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
              (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
                (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
            have hint_n : Integrable (fun y : R3 => ‖(gaussKernel M (x - y) : ℂ) * φz z y‖) volume := by
              refine hmaj.mono' ?_ (ae_of_all _ fun y => ?_)
              · have hm1 : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ)) := by unfold gaussKernel; fun_prop
                have hm2 : Measurable (φz z) := Finset.measurable_sum S fun c _ => measurable_const.mul (measurable_const.indicator (hEm c))
                exact (hm1.mul hm2).norm.aestronglyMeasurable
              · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
                exact mul_le_of_le_one_right (gaussKernel_nonneg hM _) (hφz_le1 y)
            refine (integral_mono hint_n hmaj fun y => ?_).trans_eq ?_
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
              exact mul_le_of_le_one_right (gaussKernel_nonneg hM _) (hφz_le1 y)
            · rw [integral_sub_left_eq_self (gaussKernel M) volume x, integral_gaussKernel hM]
          exact (norm_sub_le _ _).trans (by linarith [hφz_le1 x])
        have hψz_L1 : ∫ x : R3, ‖ψz z x‖ = 1 := by
          have hpt : ∀ x : R3, ‖ψz z x‖ = ‖ψ x‖ ^ (4 / 3 : ℝ) / B ^ (4 / 3 : ℝ) := fun x => by
            rw [hψz_norm z x, hz]
            by_cases hx0 : ψ x = 0
            · simp [hx0, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
            · rw [if_neg hx0]
              have h43 : (2 / 3 : ℝ) + 2 / 3 * 1 = 4 / 3 := by norm_num
              rw [h43, Real.div_rpow (norm_nonneg _) hBpos.le]
          simp_rw [hpt, integral_div]
          have hB43 : B ^ (4 / 3 : ℝ) = ∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ) := by
            dsimp only [B]; rw [← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
          rw [← hB43, div_self (Real.rpow_pos_of_pos hBpos _).ne']
        have hψz_int1 : Integrable (fun x : R3 => ‖ψz z x‖) volume := by
          refine (hψ43_int.div_const (B ^ (4 / 3 : ℝ))).congr (ae_of_all _ fun x => ?_)
          dsimp only; symm; rw [hψz_norm z x, hz]
          by_cases hx0 : ψ x = 0
          · simp [hx0, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
          · rw [if_neg hx0, show (2 / 3 : ℝ) + 2 / 3 * 1 = 4 / 3 by norm_num, Real.div_rpow (norm_nonneg _) hBpos.le]
        have hint_p : Integrable (fun x : R3 => ‖T_G M (φz z) x * ψz z x‖) volume := by
          refine (hψz_int1.const_mul 2).mono' ?_ (ae_of_all _ fun x => ?_)
          · have hφz_int1 : Integrable (φz z) volume :=
              integrable_finset_sum S fun c hc =>
                ((integrableOn_const (hs := (hEfin c hc).ne)).integrable_indicator (hEm c)).const_mul _
            have hφz_m : Measurable (φz z) :=
              Finset.measurable_sum S fun c _ => measurable_const.mul (measurable_const.indicator (hEm c))
            exact ((hφz_int1.sub (Gconv_integrable hM hφz_int1 hφz_m)).aestronglyMeasurable.mul
              (Finset.measurable_sum T fun d _ => measurable_const.mul (measurable_const.indicator (hFm d))).aestronglyMeasurable).norm
          · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
            exact mul_le_mul_of_nonneg_right (hTG_le2 x) (norm_nonneg _)
        calc ‖∫ x : R3, T_G M (φz z) x * ψz z x‖
            ≤ ∫ x : R3, ‖T_G M (φz z) x * ψz z x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : R3, 2 * ‖ψz z x‖ := integral_mono hint_p (hψz_int1.const_mul 2) fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hTG_le2 x) (norm_nonneg _)
          _ = 2 * ∫ x : R3, ‖ψz z x‖ := integral_const_mul _ _
          _ = 2 := by rw [hψz_L1, mul_one]
      -- Apply `PhragmenLindelof.vertical_strip` to `Ψ z = exp(-z * log 2) * Φ z` on `[0, 1]`
      let Ψ : ℂ → ℂ := fun z => Complex.exp (-(z * (Real.log 2 : ℂ))) * Φ z
      have hΨ_diff : Differentiable ℂ Ψ := by
        dsimp only [Ψ, Φ, aCoeff, bCoeff]
        have hΦ_diff : Differentiable ℂ (fun z => ∑ c ∈ S, ∑ d ∈ T,
            (Complex.exp ((2 : ℂ) * (1 - z) * (Real.log (‖c‖ / A) : ℂ)) * (c / (‖c‖ : ℂ))) *
            (Complex.exp (((2 / 3 : ℂ) + (2 / 3 : ℂ) * z) * (Real.log (‖d‖ / B) : ℂ)) * (d / (‖d‖ : ℂ))) *
            ∫ x : R3, T_G M ((E c).indicator (fun _ => (1 : ℂ))) x * (F d).indicator (fun _ => (1 : ℂ)) x) := by
          refine Differentiable.fun_sum fun c _ => Differentiable.fun_sum fun d _ => ?_
          fun_prop
        exact (by fun_prop : Differentiable ℂ (fun z : ℂ => Complex.exp (-(z * (Real.log 2 : ℂ))))).mul hΦ_diff
      have hΨ_bdd : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖Ψ z‖ ≤ K := by
        refine ⟨∑ c ∈ S, ∑ d ∈ T,
          (max 1 ((‖c‖ / A) ^ 2)) * (max ((‖d‖ / B) ^ (2 / 3 : ℝ)) ((‖d‖ / B) ^ (4 / 3 : ℝ))) *
            ‖∫ x : R3, T_G M ((E c).indicator (fun _ => (1 : ℂ))) x * (F d).indicator (fun _ => (1 : ℂ)) x‖,
          fun z hz0 hz1 => ?_⟩
        dsimp only [Ψ, Φ]
        rw [norm_mul, Complex.norm_exp]
        have h2le1 : Real.exp (-(z * (Real.log 2 : ℂ))).re ≤ 1 := by
          have hre : (-(z * (Real.log 2 : ℂ))).re = -(z.re * Real.log 2) := by rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hre]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz0 (Real.log_nonneg (by norm_num))))
        refine (mul_le_of_le_one_left (norm_nonneg _) h2le1).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_))
        have hc0 : 0 < ‖c‖ / A := div_pos (norm_pos_iff.mpr (Finset.mem_erase.mp hc).1) hApos
        have hd0 : 0 < ‖d‖ / B := div_pos (norm_pos_iff.mpr (Finset.mem_erase.mp hd).1) hBpos
        rw [norm_mul, norm_mul]
        have ha_le : ‖aCoeff c z‖ ≤ max 1 ((‖c‖ / A) ^ 2) := by
          dsimp only [aCoeff]
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr (Finset.mem_erase.mp hc).1).ne', mul_one, Complex.norm_exp]
          have hre : ((2 : ℂ) * (1 - z) * (Real.log (‖c‖ / A) : ℂ)).re = (2 * (1 - z.re)) * Real.log (‖c‖ / A) := by
            simp [Complex.mul_re]
          rw [hre, mul_comm (2 * (1 - z.re)), ← Real.rpow_def_of_pos hc0]
          by_cases h1 : 1 ≤ ‖c‖ / A
          · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 2 * (1 - z.re) ≤ 2)).trans (by rw [Real.rpow_two]; exact le_max_right _ _)
          · push_neg at h1
            exact (Real.rpow_le_one hc0.le h1.le (by linarith)).trans (le_max_left _ _)
        have hb_le : ‖bCoeff d z‖ ≤ max ((‖d‖ / B) ^ (2 / 3 : ℝ)) ((‖d‖ / B) ^ (4 / 3 : ℝ)) := by
          dsimp only [bCoeff]
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_pos_iff.mpr (Finset.mem_erase.mp hd).1).ne', mul_one, Complex.norm_exp]
          have hre : (((2 / 3 : ℂ) + (2 / 3 : ℂ) * z) * (Real.log (‖d‖ / B) : ℂ)).re =
              ((2 / 3 : ℝ) + (2 / 3 : ℝ) * z.re) * Real.log (‖d‖ / B) := by
            simp [Complex.mul_re]
          rw [hre, mul_comm ((2 / 3 : ℝ) + (2 / 3 : ℝ) * z.re), ← Real.rpow_def_of_pos hd0]
          by_cases h1 : 1 ≤ ‖d‖ / B
          · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (2 / 3 : ℝ) + 2 / 3 * z.re ≤ 4 / 3)).trans (le_max_right _ _)
          · push_neg at h1
            exact (Real.rpow_le_rpow_of_exponent_ge hd0 h1.le (by linarith : (2 / 3 : ℝ) ≤ 2 / 3 + 2 / 3 * z.re)).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (norm_nonneg _) (by positivity)) (norm_nonneg _)
      obtain ⟨K_strip, hK_strip⟩ := hΨ_bdd
      have hstrip := PhragmenLindelof.vertical_strip (f := Ψ) (a := 0) (b := 1) (C := 1)
        (z := (1 / 2 : ℂ)) hΨ_diff.diffContOnCl
        ⟨0, by positivity, 0, Asymptotics.IsBigO.of_bound (max K_strip 0) (by
          rw [Filter.eventually_inf_principal]
          exact Filter.Eventually.of_forall fun z hz => by
            simp only [zero_mul, Real.exp_zero, Real.norm_of_nonneg zero_le_one, mul_one]
            exact (hK_strip z hz.1.le hz.2.le).trans (le_max_left _ _))⟩
        (fun z hz => by
          dsimp only [Ψ]
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(z * (Real.log 2 : ℂ))).re = 0 := by rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
          rw [hre, Real.exp_zero, one_mul]; exact hre0 z hz)
        (fun z hz => by
          dsimp only [Ψ]
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(z * (Real.log 2 : ℂ))).re = -Real.log 2 := by rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
          rw [hre, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          have := hre1 z hz; linarith)
        (by norm_num) (by norm_num)
      dsimp only [Ψ] at hstrip
      rw [hΦ_half, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hApos hBpos).le)] at hstrip
      have hre_half : (-((1 / 2 : ℂ) * (Real.log 2 : ℂ))).re = -(1 / 2 : ℝ) * Real.log 2 := by
        rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; norm_num
      rw [hre_half] at hstrip
      have hexp_half : Real.exp (-(1 / 2 : ℝ) * Real.log 2) = (Real.sqrt 2)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [hexp_half] at hstrip
      have hmul := mul_le_mul_of_nonneg_left hstrip (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) (mul_pos hApos hBpos)).le
      have hLHS : Real.sqrt 2 * (A * B) * ((Real.sqrt 2)⁻¹ * ((A * B)⁻¹ * ‖∫ x : R3, T_G M φ x * ψ x‖)) =
          ‖∫ x : R3, T_G M φ x * ψ x‖ := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', hApos.ne', hBpos.ne']
      linarith [hmul, hLHS]

/-- Riesz-Thorin `L^4` bound for `PhiOp M` on any Schwartz function: `∫ ‖PhiOp M f‖^4 ≤ 4 * ∫ ‖f‖^4`. -/
lemma phiOp_L4_le {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖PhiOp M (f : R3 → ℂ) x‖ ^ 4 ≤ 4 * ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 4 := by
  have hfeq : ∀ x : R3, PhiOp M (f : R3 → ℂ) x = T_G M (f : R3 → ℂ) x := phiOp_eq_sub_gaussConv hM f
  simp_rw [hfeq]
  -- Continuity of `T_G M` on `L^4`: `‖T_G M h‖_{L^4} ≤ 2 * ‖h‖_{L^4}`
  have hTG_L4_op : ∀ (h : R3 → ℂ), Measurable h → MemLp h 4 volume →
      MemLp (T_G M h) 4 volume ∧
      (∫ x : R3, ‖T_G M h x‖ ^ 4) ^ (1 / 4 : ℝ) ≤ 2 * (∫ x : R3, ‖h x‖ ^ 4) ^ (1 / 4 : ℝ) := fun h hm hh4 => by
    have hh4_int : Integrable (fun x : R3 => ‖h x‖ ^ (4 : ℝ)) volume := by
      simpa using hh4.integrable_norm_rpow (by norm_num) (by norm_num)
    have hKm : Measurable (fun z : R3 => (gaussKernel M z : ℂ)) := by unfold gaussKernel; fun_prop
    have hKi : Integrable (fun z : R3 => (gaussKernel M z : ℂ)) volume := (integrable_gaussKernel hM).ofReal
    have hGm : AEStronglyMeasurable (Gconv M h) volume := by
      -- `Gconv M h x = ∫ y, gaussKernel M (x - y) * h y` is measurable via product measurability
      have hm_prod : Measurable (fun p : R3 × R3 => (gaussKernel M (p.1 - p.2) : ℂ) * h p.2) :=
        (hKm.comp (measurable_fst.sub measurable_snd)).mul (hm.comp measurable_snd)
      exact hm_prod.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have hy := young_L1_Lp (p := 4) (by norm_num) hKi hKm hh4_int hm hGm
    have hK1 : ∫ z : R3, ‖(gaussKernel M z : ℂ)‖ = 1 := by
      have h1 : (fun z : R3 => ‖(gaussKernel M z : ℂ)‖) = gaussKernel M := by
        ext z; rw [Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM z)]
      rw [h1, integral_gaussKernel hM]
    rw [hK1, Real.one_rpow, one_mul] at hy
    have hG_mem : MemLp (Gconv M h) 4 volume := by
      refine ⟨hGm, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
      have hfi := hy.1.hasFiniteIntegral
      rw [HasFiniteIntegral] at hfi
      have heq : (fun x : R3 => ‖Gconv M h x‖ₑ ^ (4 : ℝ)) =
          fun x : R3 => ‖‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * h y‖ ^ (4 : ℝ)‖ₑ := by
        ext x
        rw [Real.enorm_eq_ofReal (by positivity), ← ofReal_norm,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; rfl
      simpa [Gconv, heq] using hfi
    have hTG_mem : MemLp (T_G M h) 4 volume := hh4.sub hG_mem
    refine ⟨hTG_mem, ?_⟩
    have hnorm_eq : ∀ u : R3 → ℂ, MemLp u 4 volume →
        (eLpNorm u 4 volume).toReal = (∫ x : R3, ‖u x‖ ^ 4) ^ (1 / 4 : ℝ) := fun u hu => by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
      congr 2
      have hint : Integrable (fun x : R3 => ‖u x‖ ^ 4) volume := by
        simpa [Real.rpow_ofNat] using hu.integrable_norm_rpow (by norm_num) (by norm_num)
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
      refine lintegral_congr fun x => by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [← hnorm_eq _ hTG_mem, ← hnorm_eq _ hh4]
    have hadd : eLpNorm (T_G M h) 4 volume ≤ eLpNorm h 4 volume + eLpNorm (Gconv M h) 4 volume := by
      have := eLpNorm_sub_le hh4.aestronglyMeasurable hG_mem.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      exact this
    have hG_le : (eLpNorm (Gconv M h) 4 volume).toReal ≤ (eLpNorm h 4 volume).toReal := by
      rw [hnorm_eq _ hG_mem, hnorm_eq _ hh4]
      have hy2 : ∫ x : R3, ‖Gconv M h x‖ ^ 4 ≤ ∫ x : R3, ‖h x‖ ^ 4 := by
        simpa [Real.rpow_ofNat, Gconv] using hy.2
      exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hy2 (by positivity)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hh4.eLpNorm_ne_top, hG_mem.eLpNorm_ne_top⟩) hadd
    rw [ENNReal.toReal_add hh4.eLpNorm_ne_top hG_mem.eLpNorm_ne_top] at hto
    linarith
  have hTf_mem : MemLp (T_G M (f : R3 → ℂ)) 4 volume := (hTG_L4_op f f.continuous.measurable (f.memLp 4 volume)).1
  set J4 : ℝ := ∫ x : R3, ‖T_G M (f : R3 → ℂ) x‖ ^ 4
  set I4 : ℝ := ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 4
  have hJ4_nn : 0 ≤ J4 := integral_nonneg fun _ => by positivity
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ => by positivity
  by_cases hJ4_z : J4 = 0
  · rw [hJ4_z]; positivity
  · have hJ4_pos : 0 < J4 := lt_of_le_of_ne hJ4_nn (Ne.symm hJ4_z)
    -- Dual witness `g x = ‖T_G M f x‖^2 * star (T_G M f x)` in `L^(4/3)`
    let g : R3 → ℂ := fun x => ((‖T_G M (f : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) * star (T_G M (f : R3 → ℂ) x)
    have hg_norm : ∀ x : R3, ‖g x‖ = ‖T_G M (f : R3 → ℂ) x‖ ^ 3 := fun x => by
      dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]; ring
    have hg_mem : MemLp g (ENNReal.ofReal (4 / 3)) volume := by
      refine ⟨(hTf_mem.aestronglyMeasurable.norm.pow 2 |> fun h1 =>
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable h1).mul hTf_mem.aestronglyMeasurable.star), ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) (by simp)]
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      have hEq : (fun x : R3 => ‖g x‖ₑ ^ (4 / 3 : ℝ)) = fun x : R3 => ‖T_G M (f : R3 → ℂ) x‖ₑ ^ (4 : ℝ) := by
        ext x
        rw [← ofReal_norm, ← ofReal_norm, hg_norm x, ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.rpow_natCast _ 3, ← ENNReal.rpow_mul]; norm_num
      rw [hEq]
      have := hTf_mem.2
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
      simpa using this
    -- Show `J4 ≤ √2 * I4^(1/4) * J4^(3/4) + ε` for every `ε > 0` by simple-function approximation!
    have hmain : J4 ≤ Real.sqrt 2 * I4 ^ (1 / 4 : ℝ) * J4 ^ (3 / 4 : ℝ) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ : ℝ := min 1 (ε / (10 * (1 + I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + J4 ^ (1 / 4 : ℝ))))
      have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      obtain ⟨φ, hφ_err, hφ_mem⟩ := (f.memLp 4 volume).exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
        (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      obtain ⟨ψ, hψ_err, hψ_mem⟩ := hg_mem.exists_simpleFunc_eLpNorm_sub_lt (by simp)
        (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      -- Convert `eLpNorm` errors to real `L^4` and `L^(4/3)` bounds
      have h4_conj : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
      have hnorm4 : ∀ u : R3 → ℂ, MemLp u 4 volume →
          (∫ x : R3, ‖u x‖ ^ 4) ^ (1 / 4 : ℝ) = (eLpNorm u 4 volume).toReal := fun u hu => by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
        congr 2
        have hint : Integrable (fun x : R3 => ‖u x‖ ^ 4) volume := by
          simpa [Real.rpow_ofNat] using hu.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      have hnorm43 : ∀ v : R3 → ℂ, MemLp v (ENNReal.ofReal (4 / 3)) volume →
          (∫ x : R3, ‖v x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = (eLpNorm v (ENNReal.ofReal (4 / 3)) volume).toReal := fun v hv => by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp)]
        simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3), show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num]
        rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
        congr 2
        have hint : Integrable (fun x : R3 => ‖v x‖ ^ (4 / 3 : ℝ)) volume := by
          simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] using
            hv.integrable_norm_rpow (by positivity) (by simp)
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun x => by
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      have hhold : ∀ (u v : R3 → ℂ), MemLp u 4 volume → MemLp v (ENNReal.ofReal (4 / 3)) volume →
          Integrable (fun x : R3 => u x * v x) volume ∧
          ‖∫ x : R3, u x * v x‖ ≤ (∫ x : R3, ‖u x‖ ^ 4) ^ (1 / 4 : ℝ) * (∫ x : R3, ‖v x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := fun u v hu hv => by
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h4_conj hu.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm
        have h1 : (∫⁻ x : R3, ‖u x‖ₑ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = ENNReal.ofReal ((∫ x : R3, ‖u x‖ ^ 4) ^ (1 / 4 : ℝ)) := by
          rw [hnorm4 u hu, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          exact (ENNReal.ofReal_toReal (by
            have := hu.2
            rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
            exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) this.ne).ne)).symm
        have h2 : (∫⁻ x : R3, ‖v x‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) = ENNReal.ofReal ((∫ x : R3, ‖v x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) := by
          rw [hnorm43 v hv, eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp)]
          simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)]
          exact (ENNReal.ofReal_toReal (by
            have := hv.2
            rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) (by simp)] at this
            simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] at this
            exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) this.ne).ne)).symm
        rw [h1, h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)] at hH
        have hint : Integrable (fun x : R3 => u x * v x) volume := by
          refine ⟨hu.aestronglyMeasurable.mul hv.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hEq : (fun x : R3 => ‖u x * v x‖ₑ) = fun x : R3 => ‖u x‖ₑ * ‖v x‖ₑ := funext fun x => enorm_mul _ _
          rw [hEq]
          exact lt_of_le_of_lt hH ENNReal.ofReal_lt_top
        refine ⟨hint, ?_⟩
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
          (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)), ofReal_norm]
        exact ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun x => enorm_mul _ _)).trans hH
      have hφ_sub_le : (∫ x : R3, ‖(f : R3 → ℂ) x - φ x‖ ^ 4) ^ (1 / 4 : ℝ) ≤ δ := by
        change (∫ x : R3, ‖((f : R3 → ℂ) - (φ : R3 → ℂ)) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤ δ
        rw [hnorm4 _ ((f.memLp 4 volume).sub hφ_mem)]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_err.le
        rwa [ENNReal.toReal_ofReal hδ_pos.le] at this
      have hψ_sub_le : (∫ x : R3, ‖g x - ψ x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ δ := by
        change (∫ x : R3, ‖(g - (ψ : R3 → ℂ)) x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ δ
        rw [hnorm43 _ (hg_mem.sub hψ_mem)]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_err.le
        rwa [ENNReal.toReal_ofReal hδ_pos.le] at this
      have hφ_norm_le : (∫ x : R3, ‖φ x‖ ^ 4) ^ (1 / 4 : ℝ) ≤ I4 ^ (1 / 4 : ℝ) + δ := by
        rw [hnorm4 _ hφ_mem]
        have htri : eLpNorm (φ : R3 → ℂ) 4 volume ≤ eLpNorm (f : R3 → ℂ) 4 volume + eLpNorm ((f : R3 → ℂ) - (φ : R3 → ℂ)) 4 volume := by
          have heq : (φ : R3 → ℂ) = (f : R3 → ℂ) - ((f : R3 → ℂ) - (φ : R3 → ℂ)) := by ext x; simp
          conv_lhs => rw [heq]
          exact eLpNorm_sub_le (f.memLp 4 volume).aestronglyMeasurable ((f.memLp 4 volume).sub hφ_mem).aestronglyMeasurable (by norm_num)
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(f.memLp 4 volume).eLpNorm_ne_top, ((f.memLp 4 volume).sub hφ_mem).eLpNorm_ne_top⟩) htri
        rw [ENNReal.toReal_add (f.memLp 4 volume).eLpNorm_ne_top ((f.memLp 4 volume).sub hφ_mem).eLpNorm_ne_top,
          ← hnorm4 _ (f.memLp 4 volume), ← hnorm4 _ ((f.memLp 4 volume).sub hφ_mem)] at hto
        simp only [Pi.sub_apply] at hto; linarith
      have hψ_norm_le : (∫ x : R3, ‖ψ x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ J4 ^ (3 / 4 : ℝ) + δ := by
        rw [hnorm43 _ hψ_mem]
        have htri : eLpNorm (ψ : R3 → ℂ) (ENNReal.ofReal (4 / 3)) volume ≤
            eLpNorm g (ENNReal.ofReal (4 / 3)) volume + eLpNorm (g - (ψ : R3 → ℂ)) (ENNReal.ofReal (4 / 3)) volume := by
          have heq : (ψ : R3 → ℂ) = g - (g - (ψ : R3 → ℂ)) := by ext x; simp
          conv_lhs => rw [heq]
          exact eLpNorm_sub_le hg_mem.aestronglyMeasurable (hg_mem.sub hψ_mem).aestronglyMeasurable
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_mem.eLpNorm_ne_top, (hg_mem.sub hψ_mem).eLpNorm_ne_top⟩) htri
        rw [ENNReal.toReal_add hg_mem.eLpNorm_ne_top (hg_mem.sub hψ_mem).eLpNorm_ne_top,
          ← hnorm43 _ hg_mem, ← hnorm43 _ (hg_mem.sub hψ_mem)] at hto
        simp only [Pi.sub_apply] at hto
        have hg_val : ∫ x : R3, ‖g x‖ ^ (4 / 3 : ℝ) = J4 := by
          dsimp only [J4]; congr 1; ext x
          rw [hg_norm x, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (norm_nonneg _)]
          have : ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_natCast]
        rw [hg_val] at hto
        linarith
      -- Split `J4 = ‖∫ T_G f * g‖ ≤ ‖∫ T_G φ * ψ‖ + ‖∫ T_G (f - φ) * ψ‖ + ‖∫ T_G f * (g - ψ)‖`
      have hJ4_eq : J4 = ‖∫ x : R3, T_G M (f : R3 → ℂ) x * g x‖ := by
        have hpt : (fun x : R3 => T_G M (f : R3 → ℂ) x * g x) = fun x : R3 => ((‖T_G M (f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) := by
          ext x; dsimp only [g]
          have hcm : T_G M (f : R3 → ℂ) x * star (T_G M (f : R3 → ℂ) x) = ((‖T_G M (f : R3 → ℂ) x‖ : ℂ) ^ 2) := by
            rw [mul_comm, Complex.star_def, Complex.conj_mul']
          push_cast; linear_combination ((‖T_G M (f : R3 → ℂ) x‖ : ℂ) ^ 2) * hcm
        have hJ4_int : Integrable (fun x : R3 => ‖T_G M (f : R3 → ℂ) x‖ ^ 4) volume := by
          simpa [Real.rpow_ofNat] using hTf_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        have hofR : ∫ x : R3, ((‖T_G M (f : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) = (J4 : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hJ4_int
        rw [hpt, hofR, Complex.norm_real, Real.norm_of_nonneg hJ4_nn]
      have hTφ_mem := (hTG_L4_op φ φ.measurable hφ_mem).1
      have hTdiff := hTG_L4_op (fun x => (f : R3 → ℂ) x - φ x) (f.continuous.measurable.sub φ.measurable) ((f.memLp 4 volume).sub hφ_mem)
      have hTG_sub : ∀ x : R3, T_G M (f : R3 → ℂ) x - T_G M φ x = T_G M (fun y => (f : R3 → ℂ) y - φ y) x := fun x => by
        unfold T_G Gconv
        have hint_a : Integrable (fun y : R3 => (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y) volume := by
          have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
            (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
          obtain ⟨Cf, hCf⟩ := f.decay' 0 0
          refine (hmaj.const_mul (max Cf 0)).mono' ?_ (ae_of_all _ fun y => ?_)
          · exact ((by unfold gaussKernel; fun_prop : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ))).mul
              f.continuous.measurable).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _), mul_comm]
            have hf0 : ‖(f : R3 → ℂ) y‖ ≤ max Cf 0 :=
              (by change ‖f.toFun y‖ ≤ Cf; simpa [norm_iteratedFDeriv_zero] using hCf y : ‖(f : R3 → ℂ) y‖ ≤ Cf).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hf0 (gaussKernel_nonneg hM _)
        have hint_b : Integrable (fun y : R3 => (gaussKernel M (x - y) : ℂ) * φ y) volume := by
          have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
            (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
          set Cφ : ℝ := φ.range.sup' (by
            refine ⟨φ 0, φ.mem_range_self 0⟩) (fun c => ‖c‖)
          refine (hmaj.const_mul Cφ).mono' ?_ (ae_of_all _ fun y => ?_)
          · exact ((by unfold gaussKernel; fun_prop : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ))).mul
              φ.measurable).aestronglyMeasurable
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _), mul_comm]
            have hle : ‖φ y‖ ≤ Cφ := Finset.le_sup' (fun c => ‖c‖) (φ.mem_range_self y)
            exact mul_le_mul_of_nonneg_right hle (gaussKernel_nonneg hM _)
        have hrew : (fun y : R3 => (gaussKernel M (x - y) : ℂ) * ((f : R3 → ℂ) y - φ y)) =
            fun y : R3 => (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y - (gaussKernel M (x - y) : ℂ) * φ y := by
          ext y; ring
        rw [hrew, integral_sub hint_a hint_b]; ring
      have h1_int := (hhold _ _ hTφ_mem hψ_mem).1
      have h2_int := (hhold _ _ hTdiff.1 hψ_mem).1
      have h3_int := (hhold _ _ hTf_mem (hg_mem.sub hψ_mem)).1
      have hdecomp_int : ∫ x : R3, T_G M (f : R3 → ℂ) x * g x =
          (∫ x : R3, T_G M φ x * ψ x) +
          (∫ x : R3, T_G M (fun y => (f : R3 → ℂ) y - φ y) x * ψ x) +
          (∫ x : R3, T_G M (f : R3 → ℂ) x * (g x - ψ x)) := by
        have h12 := integral_add h1_int h2_int
        have h123 := integral_add (h1_int.add h2_int) h3_int
        simp only [Pi.add_apply, Pi.sub_apply] at h12 h123
        rw [← h12, ← h123]
        congr 1; ext x; rw [← hTG_sub x]; ring
      have hbd1 := T_G_L4_simple hM φ ψ hφ_mem hψ_mem
      have hbd2 : ‖∫ x : R3, T_G M (fun y => (f : R3 → ℂ) y - φ y) x * ψ x‖ ≤
          (2 * δ) * (J4 ^ (3 / 4 : ℝ) + δ) := by
        refine (hhold _ _ hTdiff.1 hψ_mem).2.trans ?_
        exact mul_le_mul (hTdiff.2.trans (by linarith)) hψ_norm_le
          (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
      have hbd3 : ‖∫ x : R3, T_G M (f : R3 → ℂ) x * (g x - ψ x)‖ ≤ J4 ^ (1 / 4 : ℝ) * δ := by
        refine (hhold _ _ hTf_mem (hg_mem.sub hψ_mem)).2.trans ?_
        exact mul_le_mul_of_nonneg_left hψ_sub_le (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
      have hbd1' : ‖∫ x : R3, T_G M φ x * ψ x‖ ≤ Real.sqrt 2 * (I4 ^ (1 / 4 : ℝ) + δ) * (J4 ^ (3 / 4 : ℝ) + δ) := by
        refine hbd1.trans ?_
        have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        refine mul_le_mul (mul_le_mul_of_nonneg_left hφ_norm_le hsqrt0) hψ_norm_le
          (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
      have htri : J4 ≤ Real.sqrt 2 * (I4 ^ (1 / 4 : ℝ) + δ) * (J4 ^ (3 / 4 : ℝ) + δ) +
          (2 * δ) * (J4 ^ (3 / 4 : ℝ) + δ) + J4 ^ (1 / 4 : ℝ) * δ := by
        conv_lhs => rw [hJ4_eq, hdecomp_int]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hbd1' hbd2) hbd3)
      have hsqrt_le2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hδ_ε : 10 * (1 + I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + J4 ^ (1 / 4 : ℝ)) * δ ≤ ε := by
        have h1' : δ ≤ ε / (10 * (1 + I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + J4 ^ (1 / 4 : ℝ))) := min_le_right _ _
        have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (1 + I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + J4 ^ (1 / 4 : ℝ)))).mp h1'
        linarith only [hm]
      have hI4r : 0 ≤ I4 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hI4_nn _
      have hJ4r3 : 0 ≤ J4 ^ (3 / 4 : ℝ) := Real.rpow_nonneg hJ4_nn _
      have hJ4r1 : 0 ≤ J4 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hJ4_nn _
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le1]
      have hprod : Real.sqrt 2 * (I4 ^ (1 / 4 : ℝ) + δ) * (J4 ^ (3 / 4 : ℝ) + δ) ≤
          Real.sqrt 2 * I4 ^ (1 / 4 : ℝ) * J4 ^ (3 / 4 : ℝ) + 2 * δ * (I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + δ) := by
        have h1 : Real.sqrt 2 * (I4 ^ (1 / 4 : ℝ) + δ) * (J4 ^ (3 / 4 : ℝ) + δ) -
            Real.sqrt 2 * I4 ^ (1 / 4 : ℝ) * J4 ^ (3 / 4 : ℝ) =
            Real.sqrt 2 * (δ * (I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + δ)) := by ring
        have h2 : Real.sqrt 2 * (δ * (I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + δ)) ≤
            2 * (δ * (I4 ^ (1 / 4 : ℝ) + J4 ^ (3 / 4 : ℝ) + δ)) :=
          mul_le_mul_of_nonneg_right hsqrt_le2 (mul_nonneg hδ_pos.le (by linarith))
        linarith
      nlinarith only [htri, hprod, hδ_ε, hδ_pos, hδ2, hI4r, hJ4r3, hJ4r1]
    -- Divide `J4 ≤ √2 * I4^(1/4) * J4^(3/4)` by `J4^(3/4)` and raise to 4th power
    have hdiv : J4 ^ (1 / 4 : ℝ) ≤ Real.sqrt 2 * I4 ^ (1 / 4 : ℝ) := by
      have hJ34_pos : 0 < J4 ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hJ4_pos _
      have h1 : J4 = J4 ^ (1 / 4 : ℝ) * J4 ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hJ4_pos]; norm_num
      conv_lhs at hmain => rw [h1]
      exact le_of_mul_le_mul_right hmain hJ34_pos
    have h4pow := pow_le_pow_left₀ (Real.rpow_nonneg hJ4_nn _) hdiv 4
    have hL4 : (J4 ^ (1 / 4 : ℝ)) ^ 4 = J4 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hJ4_nn]; norm_num
    have hR4 : (Real.sqrt 2 * I4 ^ (1 / 4 : ℝ)) ^ 4 = 4 * I4 := by
      rw [mul_pow, ← Real.rpow_natCast (I4 ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hI4_nn]
      have hs4 : (Real.sqrt 2) ^ 4 = 4 := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 4 := by rw [h2]; norm_num
      rw [hs4]; norm_num
    rw [hL4, hR4] at h4pow
    exact h4pow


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

/-- Uniform `L^\infty` bound for `PhiOp M f`: `⨆ x, ‖PhiOp M f x‖ₑ ≤ 2 * ⨆ x, ‖f x‖ₑ`. -/
lemma sup_phiOp_le_two_mul_sup {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    (⨆ x : R3, ‖PhiOp M (f : R3 → ℂ) x‖ₑ) ≤ 2 * ⨆ x : R3, ‖(f : R3 → ℂ) x‖ₑ := by
  refine iSup_le fun x => ?_
  rw [phiOp_eq_sub_gaussConv hM f x]
  have h1 : ‖(f : R3 → ℂ) x - ∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ ≤
      ‖(f : R3 → ℂ) x‖ₑ + ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ := enorm_sub_le
  have h2 : ‖(f : R3 → ℂ) x‖ₑ ≤ ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ := le_iSup (fun z : R3 => ‖(f : R3 → ℂ) z‖ₑ) x
  have h3 : ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ ≤ ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ y : R3, ‖(gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ
        ≤ ∫⁻ y : R3, ENNReal.ofReal (gaussKernel M (x - y)) * ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ := by
          refine lintegral_mono fun y => ?_
          rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _)]
          exact mul_le_mul_right (le_iSup (fun z : R3 => ‖(f : R3 → ℂ) z‖ₑ) y) _
      _ = (∫⁻ y : R3, ENNReal.ofReal (gaussKernel M (x - y))) * ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ :=
          lintegral_mul_const _ (by unfold gaussKernel; fun_prop)
      _ = ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ := by
          have hg1 : ∫⁻ y : R3, ENNReal.ofReal (gaussKernel M (x - y)) = 1 := by
            have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
              (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
                (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
            rw [← ofReal_integral_eq_lintegral_ofReal hmaj (ae_of_all _ fun y => gaussKernel_nonneg hM _),
              integral_sub_left_eq_self (gaussKernel M) volume x, integral_gaussKernel hM, ENNReal.ofReal_one]
          rw [hg1, one_mul]
  calc ‖(f : R3 → ℂ) x - ∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ
      ≤ ‖(f : R3 → ℂ) x‖ₑ + ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y‖ₑ := h1
    _ ≤ (⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ) + (⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ) := add_le_add h2 h3
    _ = 2 * ⨆ z : R3, ‖(f : R3 → ℂ) z‖ₑ := by rw [two_mul]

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


namespace OMA.FLIM_H4

open MeasureTheory Set FourierTransform NLSCritical OMA.LPToolkit
open scoped ENNReal

private lemma continuous_φBump : Continuous φBump :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_norm.pow 2)).div_const 3)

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

private lemma grad_diff_L2_sum_le {l : ℝ} (s : LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
    {f₁ f₂ : SchwartzMap R3 ℂ} (hf₁ : s.u t₁ = (f₁ : R3 → ℂ)) (hf₂ : s.u t₂ = (f₂ : R3 → ℂ)) :
    ∑ i : Fin 3, ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 i)‖ ^ 2 ≤ 3 * dist (v t₁) (v t₂) ^ 2 := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => grad_diff_L2_coord_le s hv ht₁ ht₂ hf₁ hf₂ i
  simpa using h

private lemma u_diff_L6_le {l : ℝ} (s : LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
    {f₁ f₂ : SchwartzMap R3 ℂ} (hf₁ : s.u t₁ = (f₁ : R3 → ℂ)) (hf₂ : s.u t₂ = (f₂ : R3 → ℂ)) :
    ∫ x : R3, ‖((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x‖ ^ 6 ≤ 110592 * dist (v t₁) (v t₂) ^ 6 := by
  have hsob := OMA.Energy3D.sobolev_L6_le_H1 (f₁ - f₂)
  have hsum := grad_diff_L2_sum_le s hv ht₁ ht₂ hf₁ hf₂
  have h3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum 3
  calc ∫ x : R3, ‖((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x‖ ^ 6
      ≤ 4096 * (∑ i : Fin 3, ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 i)‖ ^ 2) ^ 3 := hsob
    _ ≤ 4096 * (3 * dist (v t₁) (v t₂) ^ 2) ^ 3 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 110592 * dist (v t₁) (v t₂) ^ 6 := by ring


/-- Elementary inequality `(a + b) ^ 4 ≤ 2 * a ^ 4 + 2401 * b ^ 4` for `a, b ≥ 0`. -/
private lemma add_pow_four_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 2 * a ^ 4 + 2401 * b ^ 4 := by
  by_cases h : 6 * b ≤ a
  · have h1 : a + b ≤ (7 / 6 : ℝ) * a := by linarith
    have h2 : (a + b) ^ 4 ≤ ((7 / 6 : ℝ) * a) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    have h3 : ((7 / 6 : ℝ) * a) ^ 4 = (2401 / 1296 : ℝ) * a ^ 4 := by ring
    have h4 : (2401 / 1296 : ℝ) * a ^ 4 ≤ 2 * a ^ 4 := by nlinarith [pow_nonneg ha 4]
    have h5 : 0 ≤ 2401 * b ^ 4 := by positivity
    linarith
  · push_neg at h
    have h1 : a + b ≤ 7 * b := by linarith
    have h2 : (a + b) ^ 4 ≤ (7 * b) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    have h3 : (7 * b) ^ 4 = 2401 * b ^ 4 := by ring
    have h4 : 0 ≤ 2 * a ^ 4 := by positivity
    linarith

/-- `P_leS M f + P_gtS M f = f` for any Schwartz function `f`. -/
private lemma P_leS_add_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x + (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x := by
  unfold P_gtS
  change (P_leS M hM f : R3 → ℂ) x + ((f : R3 → ℂ) x - (P_leS M hM f : R3 → ℂ) x) = (f : R3 → ℂ) x
  ring

/-- `P_gtS M f` equals the Fourier multiplier with `(1 - φBump (M⁻¹ • ξ))`. -/
private lemma P_gtS_eq_fourierInv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_gtS M hM f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) x := by
  unfold P_gtS
  change (f : R3 → ℂ) x - (P_leS M hM f : R3 → ℂ) x = _
  have hf_inv : (f : R3 → ℂ) x = fourierInv (fourier (f : R3 → ℂ)) x := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    exact (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
  rw [hf_inv, P_leS, multOp_coe]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hint1 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 → ℂ) ξ) volume := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fourier (f : R3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul hc).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul]
  have hint2 : Integrable (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((φScaledS M hM : R3 → ℂ) ξ * fourier (f : R3 → ℂ) ξ)) volume := by
    have hfi : Integrable (fourier (f : R3 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fourier (f : R3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
        ((φScaledS M hM).continuous.mul hc)).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, φScaledS_apply, Complex.norm_real,
        Real.norm_of_nonneg (φBump_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext ξ
  rw [φScaledS_apply]; unfold φBump; push_cast; ring

/-- `P_dyS k f` equals the Fourier multiplier in `H4`. -/
private lemma P_dyS_eq_fourierInv (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_dyS k f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 =>
        ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
          Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (f : R3 → ℂ) ξ) x := by
  rw [P_dyS, multOp_coe]
  refine congr_arg (fun g : R3 → ℂ => fourierInv g x) ?_
  ext ξ; rw [ψScaledS_apply]; unfold φBump; rfl

/-- Linearity of `PhiOp`: `PhiOp M (f + g) x = PhiOp M f x + PhiOp M g x`. -/
private lemma phiOp_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) (x : R3) :
    PhiOp M ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) x =
      PhiOp M (f : R3 → ℂ) x + PhiOp M (g : R3 → ℂ) x := by
  rw [phiOp_eq_sub_gaussConv hM (f + g) x, phiOp_eq_sub_gaussConv hM f x, phiOp_eq_sub_gaussConv hM g x]
  have hint : ∀ h : SchwartzMap R3 ℂ, Integrable (fun y : R3 => (gaussKernel M (x - y) : ℂ) * (h : R3 → ℂ) y) volume := fun h => by
    obtain ⟨C, hC⟩ := h.decay' 0 0
    have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
      (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
    refine (hmaj.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((by unfold gaussKernel; fun_prop : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ))).mul h.continuous.measurable).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _), mul_comm]
      have hb : ‖(h : R3 → ℂ) y‖ ≤ max C 0 :=
        (by change ‖h.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖(h : R3 → ℂ) y‖ ≤ C).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hb (gaussKernel_nonneg hM _)
  have hrew : (fun y : R3 => (gaussKernel M (x - y) : ℂ) * ((f + g : SchwartzMap R3 ℂ) : R3 → ℂ) y) =
      fun y : R3 => (gaussKernel M (x - y) : ℂ) * (f : R3 → ℂ) y + (gaussKernel M (x - y) : ℂ) * (g : R3 → ℂ) y := by
    ext y; change _ * ((f : R3 → ℂ) y + (g : R3 → ℂ) y) = _; ring
  rw [hrew, integral_add (hint f) (hint g)]
  change ((f : R3 → ℂ) x + (g : R3 → ℂ) x) - _ = _; ring

/-- Linearity of `PhiOp` for subtraction. -/
private lemma phiOp_sub {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) (x : R3) :
    PhiOp M ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) x =
      PhiOp M (f : R3 → ℂ) x - PhiOp M (g : R3 → ℂ) x := by
  have h1 := phiOp_add hM (f - g) g x
  have heq : f - g + g = f := sub_add_cancel f g
  rw [heq] at h1
  linear_combination -h1

/-- `PhiOp M (P_leS (2^m) f) x → 0` as `m → -∞`. -/
private lemma tendsto_phiOp_P_leS_neg_infty {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    Filter.Tendsto (fun m : ℕ => PhiOp M (P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 → ℂ) x)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ m : ℕ, ‖PhiOp M (P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 → ℂ) x‖ ≤
      2 * ∫ ξ : R3, φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) * ‖fourier (f : R3 → ℂ) ξ‖ := fun m => by
    set h : SchwartzMap R3 ℂ := P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f
    have hsup : ∀ z : R3, ‖(h : R3 → ℂ) z‖ ≤ ∫ ξ : R3, φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) * ‖fourier (f : R3 → ℂ) ξ‖ := fun z => by
      dsimp only [h]; rw [P_leS, multOp_coe, Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext ξ
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, φScaledS_apply,
        Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _)]
    rw [phiOp_eq_sub_gaussConv hM h x]
    have hG : ‖∫ y : R3, (gaussKernel M (x - y) : ℂ) * (h : R3 → ℂ) y‖ ≤
        ∫ ξ : R3, φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) * ‖fourier (f : R3 → ℂ) ξ‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmaj : Integrable (fun y : R3 => gaussKernel M (x - y)) volume :=
        (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (integrable_gaussKernel hM)
      set B : ℝ := ∫ ξ : R3, φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) * ‖fourier (f : R3 → ℂ) ξ‖
      have hint_n : Integrable (fun y : R3 => ‖(gaussKernel M (x - y) : ℂ) * (h : R3 → ℂ) y‖) volume := by
        refine (hmaj.const_mul B).mono' ?_ (ae_of_all _ fun y => ?_)
        · exact ((by unfold gaussKernel; fun_prop : Measurable (fun y : R3 => (gaussKernel M (x - y) : ℂ))).mul h.continuous.measurable).norm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (gaussKernel_nonneg hM _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hsup y) (gaussKernel_nonneg hM _)
      calc ∫ y : R3, ‖(gaussKernel M (x - y) : ℂ) * (h : R3 → ℂ) y‖
          ≤ ∫ y : R3, B * gaussKernel M (x - y) := integral_mono hint_n (hmaj.const_mul B) fun y => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hM _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hsup y) (gaussKernel_nonneg hM _)
        _ = B := by rw [integral_const_mul, integral_sub_left_eq_self (gaussKernel M) volume x, integral_gaussKernel hM, mul_one]
    exact (norm_sub_le _ _).trans (by linarith [hsup x, hG])
  have hfi : Integrable (fun ξ : R3 => ‖fourier (f : R3 → ℂ) ξ‖) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable.norm
  have htend_int : Filter.Tendsto (fun m : ℕ => ∫ ξ : R3, φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) * ‖fourier (f : R3 → ℂ) ξ‖)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖fourier (f : R3 → ℂ) ξ‖) ?_ hfi ?_ ?_
    · intro m
      have hc : Continuous (fourier (f : R3 → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact ((continuous_φBump.comp (continuous_id.const_smul (((2 : ℝ) ^ (-(m : ℤ)))⁻¹))).mul hc.norm).aestronglyMeasurable
    · intro m; refine ae_of_all _ fun ξ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (φBump_nonneg _) (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
    · have hne0 : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]; exact measure_singleton 0
      filter_upwards [hne0] with ξ hξ
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ‖ξ‖)
      filter_upwards [Filter.eventually_ge_atTop N₀] with m hm
      have h2m : 2 ≤ ‖((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ‖ := by
        rw [zpow_neg, zpow_natCast, inv_inv, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (2 : ℝ) / ‖ξ‖ < (m : ℝ) := hN₀.trans_le (by exact_mod_cast hm)
        have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
        have h3 := mul_le_mul_of_nonneg_right (h1.le.trans h2) hξpos.le
        have h4 : (2 / ‖ξ‖) * ‖ξ‖ = 2 := by field_simp [hξpos.ne']
        linarith
      rw [φBump_eq_zero h2m, zero_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  simpa using htend_int.const_mul 2

set_option maxHeartbeats 2400000 in
/-- `L^2` bound for `PhiOp M f` in terms of `∇ f`: `∫ ‖PhiOp M f‖^2 ≤ M^{-2} * ∫ ‖ξ‖^2 ‖𝓕 f‖^2`. -/
private lemma phiOp_L2_le_grad {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖PhiOp M (f : R3 → ℂ) x‖ ^ 2 ≤
      M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
  have h1m : ∀ r : ℝ, 0 ≤ r → 1 - Real.exp (-r ^ 2) ≤ r := fun r hr => by
    by_cases h1 : 1 ≤ r
    · linarith [Real.exp_pos (-r ^ 2)]
    · push_neg at h1
      have hexp : 1 - r ^ 2 ≤ Real.exp (-r ^ 2) := by linarith [Real.add_one_le_exp (-r ^ 2)]
      nlinarith
  have hfeq : ∀ x : R3, PhiOp M (f : R3 → ℂ) x = T_G M (f : R3 → ℂ) x := phiOp_eq_sub_gaussConv hM f
  simp_rw [hfeq]
  have hf1 : Integrable (f : R3 → ℂ) volume := f.integrable
  have hf2 : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using schwartz_integrable_norm_rpow f (p := 2) (by norm_num)
  have hG1 : Integrable (Gconv M (f : R3 → ℂ)) volume := Gconv_integrable hM hf1 f.continuous.measurable
  have hKm : Measurable (fun z : R3 => (gaussKernel M z : ℂ)) := by unfold gaussKernel; fun_prop
  have hKi : Integrable (fun z : R3 => (gaussKernel M z : ℂ)) volume := (integrable_gaussKernel hM).ofReal
  have hG2 : Integrable (fun x : R3 => ‖Gconv M (f : R3 → ℂ) x‖ ^ 2) volume := by
    simpa [Real.rpow_two, Gconv] using
      (young_L1_Lp (p := 2) (by norm_num) hKi hKm (by simpa [Real.rpow_two] using hf2) f.continuous.measurable hG1.aestronglyMeasurable).1
  have hcross : Integrable (fun x : R3 => star ((f : R3 → ℂ) x) * Gconv M (f : R3 → ℂ) x) volume := by
    refine ((hf2.add hG2).const_mul (1 / 2)).mono' (hf1.aestronglyMeasurable.star.mul hG1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖(f : R3 → ℂ) x‖ - ‖Gconv M (f : R3 → ℂ) x‖)]
  have hfourier_G : ∀ ξ : R3, fourier (Gconv M (f : R3 → ℂ)) ξ =
      (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * fourier (f : R3 → ℂ) ξ := fun ξ => by
    set g : R3 → ℂ := fun η => (Real.exp (-(‖η‖ ^ 2 / M ^ 2)) : ℂ) * fourier (f : R3 → ℂ) η
    have hg_cont : Continuous g :=
      (by fun_prop : Continuous (fun η : R3 => (Real.exp (-(‖η‖ ^ 2 / M ^ 2)) : ℂ))).mul
        (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1)
    have hg_int : Integrable g volume := by
      have h1 : Integrable (fun η : R3 => Real.exp (-(‖η‖ ^ 2 / M ^ 2))) volume := by
        have hEq : (fun η : R3 => Real.exp (-(‖η‖ ^ 2 / M ^ 2))) = fun η : R3 => Real.exp (-(M ^ 2)⁻¹ * ‖η‖ ^ 2) := by
          ext η; congr 1; ring
        rw [hEq]; exact integrable_rexp_neg_mul_sq_norm (by positivity)
      refine (h1.const_mul (∫ y : R3, ‖(f : R3 → ℂ) y‖)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun η => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (Real.exp_nonneg _)
    have hinv_eq : Gconv M (f : R3 → ℂ) = fourierInv g := funext (Gconv_eq_fourierInv hM hf1)
    have hgi : Integrable (fourierInv g) volume := by rwa [← hinv_eq]
    have hfg_eq : fourier g = fun x => fourierInv g (-x) := by ext x; simp [Real.fourier_eq, Real.fourierInv_eq]
    have hg_fint : Integrable (fourier g) volume := by
      rw [hfg_eq]
      exact (Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg R3).measurableEmbedding |>.mpr hgi
    rw [hinv_eq]
    exact congrFun (hg_cont.fourier_fourierInv_eq hg_int hg_fint) ξ
  have hp1 := Gconv_pairing hM hf1 hf1
  have hp2 := Gconv_pairing hM hG1 hf1
  have hnorm2 : ∀ x : R3, ‖T_G M (f : R3 → ℂ) x‖ ^ 2 =
      ‖(f : R3 → ℂ) x‖ ^ 2 - 2 * (star ((f : R3 → ℂ) x) * Gconv M (f : R3 → ℂ) x).re + ‖Gconv M (f : R3 → ℂ) x‖ ^ 2 := fun x => by
    unfold T_G
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hnorm2]
  have hre_int : Integrable (fun x : R3 => (star ((f : R3 → ℂ) x) * Gconv M (f : R3 → ℂ) x).re) volume :=
    Complex.reCLM.integrable_comp hcross
  have hsub_int := integral_sub hf2 (hre_int.const_mul 2)
  have hadd_int := integral_add (hf2.sub (hre_int.const_mul 2)) hG2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
  have hre_comm : ∫ a : R3, (star ((f : R3 → ℂ) a) * Gconv M (f : R3 → ℂ) a).re =
      (∫ a : R3, star ((f : R3 → ℂ) a) * Gconv M (f : R3 → ℂ) a).re :=
    Complex.reCLM.integral_comp_comm hcross
  rw [hadd_int, hsub_int, integral_const_mul, hre_comm]
  have hG2_eq : ∫ x : R3, ‖Gconv M (f : R3 → ℂ) x‖ ^ 2 =
      (∫ x : R3, star (Gconv M (f : R3 → ℂ) x) * Gconv M (f : R3 → ℂ) x).re := by
    have hint_G2 : Integrable (fun x : R3 => star (Gconv M (f : R3 → ℂ) x) * Gconv M (f : R3 → ℂ) x) volume := by
      refine hG2.mono' (hG1.aestronglyMeasurable.star.mul hG1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_star, sq]
    have hre := Complex.reCLM.integral_comp_comm hint_G2
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]; congr 1; ext x
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hF2 : Integrable (fun ξ : R3 => ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have := ((fourier f).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
  have hint_F1 : Integrable (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    refine hF2.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fourier (f : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact ((by fun_prop : Continuous (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)))).mul (hc.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hint_F2 : Integrable (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    refine hint_F1.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hc : Continuous (fourier (f : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact (((by fun_prop : Continuous (fun ξ : R3 => Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)))).pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sq_nonneg _)
  have hre1 : (∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (f : R3 → ℂ) ξ) * fourier (f : R3 → ℂ) ξ).re =
      ∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
    have heq : (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (f : R3 → ℂ) ξ) * fourier (f : R3 → ℂ) ξ) =
        fun ξ : R3 => ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ; rw [mul_assoc, Complex.star_def, Complex.conj_mul']; push_cast; ring
    have hofR : ∫ ξ : R3, ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_F1
    rw [heq, hofR, Complex.ofReal_re]
  have hre2 : (∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (Gconv M (f : R3 → ℂ)) ξ) * fourier (f : R3 → ℂ) ξ).re =
      ∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
    have heq : (fun ξ : R3 => (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * star (fourier (Gconv M (f : R3 → ℂ)) ξ) * fourier (f : R3 → ℂ) ξ) =
        fun ξ : R3 => (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      rw [hfourier_G ξ, star_mul']
      simp only [Complex.star_def, Complex.conj_ofReal]
      calc (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) * (starRingEnd ℂ) (fourier (f : R3 → ℂ) ξ)) * fourier (f : R3 → ℂ) ξ
          = (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) ^ 2 * ((starRingEnd ℂ) (fourier (f : R3 → ℂ) ξ) * fourier (f : R3 → ℂ) ξ) := by ring
        _ = (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℂ) ^ 2 * ((‖fourier (f : R3 → ℂ) ξ‖ : ℂ) ^ 2) := by rw [Complex.conj_mul']
        _ = (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hofR : ∫ ξ : R3, (((Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) =
        ((∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_F2
    rw [heq, hofR, Complex.ofReal_re]
  rw [hG2_eq, hp1, hp2, hre1, hre2, plancherel_L2 f]
  have hcomb : (∫ ξ : R3, ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) -
      2 * (∫ ξ : R3, Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) +
      (∫ ξ : R3, (Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) =
      ∫ ξ : R3, (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
    have hsub := integral_sub hF2 (hint_F1.const_mul 2)
    have hadd := integral_add (hF2.sub (hint_F1.const_mul 2)) hint_F2
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [← integral_const_mul, ← hsub, ← hadd]
    congr 1; ext ξ; ring
  rw [hcomb]
  have hint_sq : Integrable (fun ξ : R3 => (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    refine ((hF2.sub (hint_F1.const_mul 2)).add hint_F2).congr (ae_of_all _ fun ξ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hint_kin : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
    have h1 : ∀ j : Fin 3, Integrable (fun ξ : R3 => ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
      have := ((fourier (schwartzPdc j f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
    have hsum := (integrable_finsetSum Finset.univ fun j _ => h1 j).const_mul (1 / (4 * Real.pi ^ 2))
    refine hsum.congr (ae_of_all _ fun ξ => ?_)
    have hcoord : ∑ j : Fin 3, ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2 =
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq_n : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hterm : ∀ j : Fin 3, ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2 =
          (4 * Real.pi ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) * (ξ j) ^ 2 := fun j => by
        rw [fourier_schwartzPdc, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsq_n]; ring
    dsimp only; rw [hcoord]; field_simp [Real.pi_pos.ne']
  have hkin := plancherel_kinetic_exact f
  have hint_j : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
    simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j f) (p := 2) (by norm_num)
  rw [integral_finsetSum Finset.univ fun j _ => hint_j j] at hkin
  have hkin_eq : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    rw [hkin]; field_simp [h4pi.ne']
  rw [mul_assoc, ← hkin_eq]
  calc ∫ ξ : R3, (1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2))) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2
      ≤ ∫ ξ : R3, M ^ (-2 : ℤ) * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by
        refine integral_mono hint_sq (hint_kin.const_mul _) fun ξ => ?_
        have hle := h1m (‖ξ‖ / M) (by positivity)
        have harg : -((‖ξ‖ / M) ^ 2) = -(‖ξ‖ ^ 2 / M ^ 2) := by ring
        rw [harg] at hle
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hle 2
        have hM2 : (‖ξ‖ / M) ^ 2 = M ^ (-2 : ℤ) * ‖ξ‖ ^ 2 := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv, mul_comm]
        rw [hM2] at hsq
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = M ^ (-2 : ℤ) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := integral_const_mul _ _

/-- Continuity of `t ↦ ∫ ‖F t‖^4` from `L^4` continuity of `t ↦ F t`. -/
private lemma continuousOn_L4_of_tendsto {a b : ℝ} {F : ℝ → R3 → ℂ}
    (hF4 : ∀ t ∈ Icc a b, MemLp (F t) 4 volume)
    (htend : ∀ t₀ ∈ Icc a b, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Icc a b, |t - t₀| < δ →
      (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) < ε) :
    ContinuousOn (fun t : ℝ => ∫ x : R3, ‖F t x‖ ^ 4) (Icc a b) := by
  have hnorm4 : ∀ t ∈ Icc a b, (∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ) = (eLpNorm (F t) 4 volume).toReal := fun t ht => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
    congr 2
    have hint : Integrable (fun x : R3 => ‖F t x‖ ^ 4) volume := by
      simpa [Real.rpow_ofNat] using (hF4 t ht).integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hcont_r : ContinuousOn (fun t : ℝ => (∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ)) (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hclose⟩ := htend t₀ ht₀ ε hε
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have htri : |(∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ) - (∫ x : R3, ‖F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ)| ≤
        (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) := by
      have hsub_mem : MemLp (F t - F t₀) 4 volume := (hF4 t ht).sub (hF4 t₀ ht₀)
      have hsub_eq : (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) = (eLpNorm (F t - F t₀) 4 volume).toReal := by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
        congr 2
        have hint : Integrable (fun x : R3 => ‖F t x - F t₀ x‖ ^ 4) volume := by
          simpa [Real.rpow_ofNat, Pi.sub_apply] using hsub_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
        refine lintegral_congr fun x => by
          simp only [Pi.sub_apply]
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [hnorm4 t ht, hnorm4 t₀ ht₀, hsub_eq, abs_sub_le_iff]
      constructor
      · have h1 : eLpNorm (F t) 4 volume ≤ eLpNorm (F t₀) 4 volume + eLpNorm (F t - F t₀) 4 volume := by
          have heq : F t = F t₀ + (F t - F t₀) := by ext x; simp
          conv_lhs => rw [heq]
          exact eLpNorm_add_le (hF4 t₀ ht₀).aestronglyMeasurable hsub_mem.aestronglyMeasurable (by norm_num)
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hF4 t₀ ht₀).eLpNorm_ne_top, hsub_mem.eLpNorm_ne_top⟩) h1
        rw [ENNReal.toReal_add (hF4 t₀ ht₀).eLpNorm_ne_top hsub_mem.eLpNorm_ne_top] at hto; linarith
      · have h1 : eLpNorm (F t₀) 4 volume ≤ eLpNorm (F t) 4 volume + eLpNorm (F t - F t₀) 4 volume := by
          have heq : F t₀ = F t - (F t - F t₀) := by ext x; simp
          conv_lhs => rw [heq]
          exact eLpNorm_sub_le (hF4 t ht).aestronglyMeasurable hsub_mem.aestronglyMeasurable (by norm_num)
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hF4 t ht).eLpNorm_ne_top, hsub_mem.eLpNorm_ne_top⟩) h1
        rw [ENNReal.toReal_add (hF4 t ht).eLpNorm_ne_top hsub_mem.eLpNorm_ne_top] at hto; linarith
    exact htri.trans_lt (hclose t ht hdist)
  have hpow4 := hcont_r.pow 4
  refine hpow4.congr fun t _ => ?_
  dsimp only [Pi.pow_apply]; symm
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num

/-- `L^4` interpolation from `L^2` and `L^6`: `∫ ‖h‖^4 ≤ (∫ ‖h‖^2)^(1/2) * (∫ ‖h‖^6)^(1/2)`. -/
private lemma L4_le_L2_L6 {h : R3 → ℂ} (hm : AEStronglyMeasurable h volume)
    (h2 : Integrable (fun x : R3 => ‖h x‖ ^ 2) volume)
    (h6 : Integrable (fun x : R3 => ‖h x‖ ^ 6) volume) :
    ∫ x : R3, ‖h x‖ ^ 4 ≤ (∫ x : R3, ‖h x‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ x : R3, ‖h x‖ ^ 6) ^ (1 / 2 : ℝ) := by
  have h4_int : Integrable (fun x : R3 => ‖h x‖ ^ 4) volume := by
    refine ((h2.add h6).const_mul (1 / 2)).mono' (hm.norm.pow 4) (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖h x‖ - ‖h x‖ ^ 3)]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _))]
  rw [ofReal_integral_eq_lintegral_ofReal h4_int (ae_of_all _ fun _ => by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => by positivity),
    ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ fun _ => by positivity)]
  have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c (hm.enorm) (hm.enorm.pow_const (3 : ℝ))
  have hL : ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 4) = ∫⁻ x : R3, ‖h x‖ₑ * ‖h x‖ₑ ^ (3 : ℝ) := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast _ 4,
      show ((4 : ℕ) : ℝ) = 4 by norm_num]
    conv_rhs => lhs; rw [← ENNReal.rpow_one ‖h x‖ₑ]
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖h x‖ₑ) 1 3 (by norm_num) (by norm_num)]; norm_num
  have hR1 : ∫⁻ x : R3, ‖h x‖ₑ ^ (2 : ℝ) = ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 2) := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hR2 : ∫⁻ x : R3, (‖h x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) = ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 6) := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul, show (3 : ℝ) * 2 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [Pi.mul_apply] at hH
  rw [hL, ← hR1, ← hR2]
  exact hH

set_option maxHeartbeats 2400000 in
/-- Explicit `C_4` for `FLIM.R1.H4`. -/
private lemma P_leS_sup_aemeasurable {l a b M : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
    (s : LocalSchwartzSolution l) (uS : ℝ → SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ)) :
    AEMeasurable (fun t : ℝ => ⨆ x : R3, ‖(P_leS M hM (uS t) : R3 → ℂ) x‖ₑ) (volume.restrict (Icc a b)) := by
  set I := Icc a b
  have hcont_x : ∀ x : R3, ContinuousOn (fun t : ℝ => ‖(P_leS M hM (uS t) : R3 → ℂ) x‖ₑ) I := fun x => by
    have hc : ContinuousOn (fun t : ℝ => (P_leS M hM (uS t) : R3 → ℂ) x) I := by
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      obtain ⟨v, hv⟩ := s.C0H1
      have hvc := v.continuous.continuousAt (x := t₀)
      rw [Metric.continuousAt_iff] at hvc
      set K_L65 : ℝ := (∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
      set C_ev : ℝ := K_L65 * M ^ (1 / 2 : ℝ) * (110592 : ℝ) ^ (1 / 6 : ℝ) + 1
      have hK_nn : 0 ≤ K_L65 := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
      have hCev : 0 < C_ev := by positivity
      obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_ev) (div_pos hε hCev)
      refine ⟨δ, hδ, fun t ht hdist => ?_⟩
      rw [dist_eq_norm]
      set d : SchwartzMap R3 ℂ := uS t - uS t₀
      have hsub : (P_leS M hM (uS t) : R3 → ℂ) x - (P_leS M hM (uS t₀) : R3 → ℂ) x = (P_leS M hM d : R3 → ℂ) x := by
        rw [P_leS, P_leS, P_leS, multOp_eq_conv, multOp_eq_conv, multOp_eq_conv]
        have hKi : Integrable (fourierInv (φScaledS M hM : R3 → ℂ)) volume := by
          rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).integrable
        have hint_c : ∀ h : SchwartzMap R3 ℂ, Integrable (fun y : R3 => fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (h : R3 → ℂ) y) volume := fun h => by
          obtain ⟨C, hC⟩ := h.decay' 0 0
          have hmaj : Integrable (fun y : R3 => ‖fourierInv (φScaledS M hM : R3 → ℂ) (x - y)‖) volume :=
            (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hKi.norm
          refine (hmaj.const_mul (max C 0)).mono' ?_ (ae_of_all _ fun y => ?_)
          · have hc1 : Continuous (fourierInv (φScaledS M hM : R3 → ℂ)) := by
              rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous
            exact ((hc1.comp (continuous_const.sub continuous_id)).mul h.continuous).aestronglyMeasurable
          · rw [norm_mul, mul_comm]
            have hb' : ‖(h : R3 → ℂ) y‖ ≤ max C 0 :=
              (by change ‖h.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖(h : R3 → ℂ) y‖ ≤ C).trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
        rw [← integral_sub (hint_c (uS t)) (hint_c (uS t₀))]
        congr 1; ext y; change _ - _ = _ * ((uS t : R3 → ℂ) y - (uS t₀ : R3 → ℂ) y); ring
      rw [hsub, P_leS, multOp_eq_conv]
      have hH_le : ‖∫ y : R3, fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (d : R3 → ℂ) y‖ ≤
          K_L65 * M ^ (1 / 2 : ℝ) * (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) := by
        have h6c : (6 / 5 : ℝ).HolderConjugate 6 := by rw [Real.holderConjugate_iff]; norm_num
        have hKm : Measurable (fourierInv (φScaledS M hM : R3 → ℂ)) := by
          rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h6c
          (hKm.comp ((measurable_const (a := x)).sub measurable_id)).enorm.aemeasurable d.continuous.enorm.aemeasurable
        have hK_sc : (∫⁻ y : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) (x - y)‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) =
            ENNReal.ofReal (K_L65 * M ^ (1 / 2 : ℝ)) := by
          have hsh : ∫⁻ y : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) (x - y)‖ₑ ^ (6 / 5 : ℝ) =
              ∫⁻ z : R3, ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (6 / 5 : ℝ) :=
            lintegral_sub_left_eq_self (fun z => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ₑ ^ (6 / 5 : ℝ)) x
          rw [hsh]
          have hint_K : Integrable (fun z : R3 => ‖fourierInv (φScaledS M hM : R3 → ℂ) z‖ ^ (6 / 5 : ℝ)) volume := by
            have := schwartz_integrable_norm_rpow (fourierInv (φScaledS M hM)) (p := 6 / 5) (by norm_num)
            simpa [SchwartzMap.fourierInv_coe] using this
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
            refine lintegral_congr fun z => by
              rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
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
          congr 1; refine lintegral_congr fun y => by
            rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        have hKM_nn : 0 ≤ K_L65 * M ^ (1 / 2 : ℝ) := mul_nonneg hK_nn (by positivity)
        have hd_nn : 0 ≤ (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) :=
          Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKM_nn hd_nn), ofReal_norm,
          ENNReal.ofReal_mul hKM_nn, ← hK_sc, ← hd_sc]
        exact ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => enorm_mul _ _)).trans hH
      have hd6_le : (∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀) := by
        have h6 := u_diff_L6_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (huS_eq t ht) (huS_eq t₀ ht₀)
        have hp := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h6 (by positivity : (0 : ℝ) ≤ 1 / 6)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg] at hp
        have h616 : ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 := by norm_num
        rw [h616, Real.rpow_one] at hp; exact hp
      have hv_lt : dist (v t) (v t₀) < ε / C_ev := hclose hdist
      calc ‖∫ y : R3, fourierInv (φScaledS M hM : R3 → ℂ) (x - y) * (d : R3 → ℂ) y‖
          ≤ K_L65 * M ^ (1 / 2 : ℝ) * ((110592 : ℝ) ^ (1 / 6 : ℝ) * dist (v t) (v t₀)) :=
            hH_le.trans (mul_le_mul_of_nonneg_left hd6_le (mul_nonneg hK_nn (by positivity)))
        _ = (K_L65 * M ^ (1 / 2 : ℝ) * (110592 : ℝ) ^ (1 / 6 : ℝ)) * dist (v t) (v t₀) := by ring
        _ ≤ C_ev * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_ev]; linarith) dist_nonneg
        _ < C_ev * (ε / C_ev) := mul_lt_mul_of_pos_left hv_lt hCev
        _ = ε := by field_simp [hCev.ne']
    exact hc.enorm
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

private noncomputable def C4_val (C_L : ℝ) : ℝ :=
  2401 * (2 * (C_4infty) ^ (1 / 4 : ℝ) * ((3 * C_gauss2 * C_Kgrad) ^ 2 * 4) ^ (3 / 4 : ℝ) + 1) * C_L

set_option maxHeartbeats 2400000 in
private lemma flim_L4_compare {C_L J η l a b N₀ M_g : ℝ} {n : ℤ}
    (hCL : 0 < C_L) (hη : 0 < η) (ha : -l ≤ a) (hab : a < b) (hb : b ≤ l)
    (hN₀ : 0 < N₀) (hMg_pos : 0 < M_g)
    (s : LocalSchwartzSolution l) (N : ℝ → ℝ) (hN_ge : ∀ t ∈ Icc a b, N₀ ≤ N t)
    (uS : ℝ → SchwartzMap R3 ℂ) (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 → ℂ))
    (hM_le_Mg : (2 : ℝ) ^ n ≤ M_g)
    (hLTS : ∀ m : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ m) →
      ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
        (∫ y : R3, ‖fderiv ℝ (fourierInv (fun ξ : R3 =>
          ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
            Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ)) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
        C_L * (1 + ((2 : ℝ) ^ m) ^ 3 * ∫ t in Icc a b, (N t)⁻¹))
    (h56 : ∀ t ∈ Icc a b, ∃ x₀ : R3,
      (∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (fun y : R3 => s.u t y -
        fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) x (e3 j)‖ ^ 2) +
      ((2 : ℝ) ^ n) ^ 2 * (∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 2) +
      (∫ x in {x : R3 | (Real.exp J * (2 : ℝ) ^ n)⁻¹ / 2 < ‖x - x₀‖}, ∑ j : Fin 3,
        ‖fderiv ℝ (fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ)) x (e3 j)‖ ^ 2) ≤ η ^ 2) :
    ∫ t in Icc a b, ∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.exp (-(‖ξ‖ ^ 2 / M_g ^ 2)) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4 ≤
      16 * (∫ t in Icc a b, ∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4) +
      C4_val C_L * η ^ 2 * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + ∫ t in Icc a b, (N t)⁻¹) := by
  set I : Set ℝ := Icc a b
  set K : ℝ := ∫ t in I, (N t)⁻¹
  set M : ℝ := (2 : ℝ) ^ n
  have hM_pos : 0 < M := by positivity
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_Icc fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht))
  have hPgt_eq : ∀ t ∈ I, fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_gtS M hM_pos (uS t) : R3 → ℂ) := fun t ht => by
    ext x; rw [huS_eq t ht]; exact (P_gtS_eq_fourierInv hM_pos (uS t) x).symm
  have hPdy_eq : ∀ k : ℤ, ∀ t ∈ I, fourierInv (fun ξ : R3 =>
      ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
        Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_dyS k (uS t) : R3 → ℂ) := fun k t ht => by
    ext x; rw [huS_eq t ht]; exact (P_dyS_eq_fourierInv k (uS t) x).symm
  have hSub_eq : ∀ t ∈ I, (fun y : R3 => s.u t y -
      fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) =
      (P_leS M hM_pos (uS t) : R3 → ℂ) := fun t ht => by
    ext y; rw [hPgt_eq t ht, huS_eq t ht]
    have h1 := P_leS_add_P_gtS hM_pos (uS t) y; linear_combination -h1
  have hcont_grad : ∀ k : ℤ, ∀ j : Fin 3,
      ContinuousOn (fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) I := fun k j => by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨v, hv⟩ := s.C0H1
    have hvc := v.continuous.continuousAt (x := t₀)
    rw [Metric.continuousAt_iff] at hvc
    set c_lip : ℝ := C_B26 * (2 : ℝ) ^ k + 1
    have hc_pos : 0 < c_lip := by have := C_B26_nonneg; positivity
    obtain ⟨δ, hδ, hclose⟩ := hvc (ε / c_lip) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    rw [Real.dist_eq]
    have hdiff := diff_grad_Pdy_L6_le k j (uS t) (uS t₀)
    have hj_le : ∫ x : R3, ‖fderiv ℝ ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ dist (v t) (v t₀) ^ 2 :=
      grad_diff_L2_coord_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        (huS_eq t ht) (huS_eq t₀ ht₀) j
    have hj_sqrt : (∫ x : R3, ‖fderiv ℝ ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ dist (v t) (v t₀) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hj_le (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul dist_nonneg] at h1; norm_num at h1; exact h1
    have hv_lt : dist (v t) (v t₀) < ε / c_lip := hclose hdist
    calc |(∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) -
          (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t₀) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)|
        ≤ C_B26 * (2 : ℝ) ^ k * dist (v t) (v t₀) :=
          hdiff.trans (mul_le_mul_of_nonneg_left hj_sqrt (mul_nonneg C_B26_nonneg (by positivity)))
      _ ≤ c_lip * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < c_lip * (ε / c_lip) := mul_lt_mul_of_pos_left hv_lt hc_pos
      _ = ε := by field_simp [hc_pos.ne']
  have hint_Phi4 : IntegrableOn (fun t : ℝ => ∫ x : R3, ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4) I volume := by
    have hF4 : ∀ t ∈ I, MemLp (PhiOp M_g (uS t : R3 → ℂ)) 4 volume := fun t _ => by
      have hfeq : PhiOp M_g (uS t : R3 → ℂ) = T_G M_g (uS t : R3 → ℂ) := funext (phiOp_eq_sub_gaussConv hMg_pos (uS t))
      rw [hfeq]
      have hKm : Measurable (fun z : R3 => (gaussKernel M_g z : ℂ)) := by unfold gaussKernel; fun_prop
      have hKi : Integrable (fun z : R3 => (gaussKernel M_g z : ℂ)) volume := (integrable_gaussKernel hMg_pos).ofReal
      have hGm : AEStronglyMeasurable (Gconv M_g (uS t : R3 → ℂ)) volume :=
        (Gconv_integrable hMg_pos (uS t).integrable (uS t).continuous.measurable).aestronglyMeasurable
      have hy := (young_L1_Lp (p := 4) (by norm_num) hKi hKm (schwartz_integrable_norm_rpow (uS t) (by norm_num))
        (uS t).continuous.measurable hGm).1
      have hG4 : MemLp (Gconv M_g (uS t : R3 → ℂ)) 4 volume := by
        refine ⟨hGm, ?_⟩
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
        have hfi := hy.hasFiniteIntegral
        rw [HasFiniteIntegral] at hfi
        have heq : (fun x : R3 => ‖Gconv M_g (uS t : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) =
            fun x : R3 => ‖‖∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (uS t : R3 → ℂ) y‖ ^ (4 : ℝ)‖ₑ := by
          ext x; rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]; rfl
        simpa [Gconv, heq] using hfi
      exact ((uS t).memLp 4 volume).sub hG4
    have hcont := continuousOn_L4_of_tendsto hF4 (by
      intro t₀ ht₀ ε hε
      obtain ⟨v, hv⟩ := s.C0H1
      have hvc := v.continuous.continuousAt (x := t₀)
      rw [Metric.continuousAt_iff] at hvc
      set C_p : ℝ := (M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) * ((64 * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) + 1
      have hCp : 0 < C_p := by positivity
      obtain ⟨δ, hδ, hclose⟩ := hvc (min 1 (ε / C_p)) (lt_min one_pos (div_pos hε hCp))
      refine ⟨δ, hδ, fun t ht hdist => ?_⟩
      set d : SchwartzMap R3 ℂ := uS t - uS t₀
      have hsub : ∀ x : R3, PhiOp M_g (uS t : R3 → ℂ) x - PhiOp M_g (uS t₀ : R3 → ℂ) x = PhiOp M_g (d : R3 → ℂ) x :=
        fun x => (phiOp_sub hMg_pos (uS t) (uS t₀) x).symm
      simp_rw [hsub]
      have hL2_d : ∫ x : R3, ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 2 ≤
          (M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) * dist (v t) (v t₀) ^ 2 := by
        refine (phiOp_L2_le_grad hMg_pos d).trans ?_
        rw [mul_assoc (M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)))]
        exact mul_le_mul_of_nonneg_left (grad_diff_L2_sum_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (huS_eq t ht) (huS_eq t₀ ht₀)) (by positivity)
      have hKm : Measurable (fun z : R3 => (gaussKernel M_g z : ℂ)) := by unfold gaussKernel; fun_prop
      have hKi : Integrable (fun z : R3 => (gaussKernel M_g z : ℂ)) volume := (integrable_gaussKernel hMg_pos).ofReal
      have hK1 : ∫ z : R3, ‖(gaussKernel M_g z : ℂ)‖ = 1 := by
        have : (fun z : R3 => ‖(gaussKernel M_g z : ℂ)‖) = gaussKernel M_g := by
          ext z; rw [Complex.norm_real, Real.norm_of_nonneg (gaussKernel_nonneg hMg_pos z)]
        rw [this, integral_gaussKernel hMg_pos]
      have hG1 := Gconv_integrable hMg_pos d.integrable d.continuous.measurable
      have hy6 := young_L1_Lp (p := 6) (by norm_num) hKi hKm (schwartz_integrable_norm_rpow d (by norm_num))
        d.continuous.measurable hG1.aestronglyMeasurable
      rw [hK1, Real.one_rpow, one_mul] at hy6
      have hL6_d_int : Integrable (fun x : R3 => ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 6) volume := by
        have hd6 : Integrable (fun x : R3 => ‖(d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow d (p := 6) (by norm_num)
        have hG6 : Integrable (fun x : R3 => ‖Gconv M_g (d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat, Gconv] using hy6.1
        refine ((hd6.add hG6).const_mul 32).mono' ((hF4 t ht).sub (hF4 t₀ ht₀) |>.aestronglyMeasurable.congr
          (ae_of_all _ fun x => by simp [Pi.sub_apply, hsub x]) |>.norm.pow 6) (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity), phiOp_eq_sub_gaussConv hMg_pos d x]
        have htri : ‖(d : R3 → ℂ) x - ∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (d : R3 → ℂ) y‖ ≤
            ‖(d : R3 → ℂ) x‖ + ‖Gconv M_g (d : R3 → ℂ) x‖ := norm_sub_le _ _
        have h6le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 6 ≤ 32 * (p ^ 6 + q ^ 6) := fun p q hp hq => by
          nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 3 - q ^ 3),
            mul_nonneg hp hq, sq_nonneg (p * (p - q)), sq_nonneg (q * (p - q))]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 6).trans (h6le _ _ (norm_nonneg _) (norm_nonneg _))
      have hL6_d : ∫ x : R3, ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 6 ≤ 64 * (110592 * dist (v t) (v t₀) ^ 6) := by
        have hd6 : Integrable (fun x : R3 => ‖(d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow d (p := 6) (by norm_num)
        have hG6 : Integrable (fun x : R3 => ‖Gconv M_g (d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat, Gconv] using hy6.1
        have h1 : ∫ x : R3, ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 6 ≤ 32 * (∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6) +
            32 * (∫ x : R3, ‖Gconv M_g (d : R3 → ℂ) x‖ ^ 6) := by
          have hmono := integral_mono hL6_d_int ((hd6.const_mul 32).add (hG6.const_mul 32)) fun x => by
            dsimp only [Pi.add_apply]; rw [phiOp_eq_sub_gaussConv hMg_pos d x]
            have htri : ‖(d : R3 → ℂ) x - ∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (d : R3 → ℂ) y‖ ≤
                ‖(d : R3 → ℂ) x‖ + ‖Gconv M_g (d : R3 → ℂ) x‖ := norm_sub_le _ _
            have h6le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 6 ≤ 32 * (p ^ 6 + q ^ 6) := fun p q hp hq => by
              nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 3 - q ^ 3),
                mul_nonneg hp hq, sq_nonneg (p * (p - q)), sq_nonneg (q * (p - q))]
            have := (pow_le_pow_left₀ (norm_nonneg _) htri 6).trans (h6le _ _ (norm_nonneg _) (norm_nonneg _))
            linarith
          have hadd := integral_add (hd6.const_mul 32) (hG6.const_mul 32)
          simp only [Pi.add_apply] at hmono hadd
          rw [hadd, integral_const_mul, integral_const_mul] at hmono
          exact hmono
        have hG6_le : ∫ x : R3, ‖Gconv M_g (d : R3 → ℂ) x‖ ^ 6 ≤ ∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6 := by
          simpa [Real.rpow_ofNat, Gconv] using hy6.2
        have hd6_le := u_diff_L6_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (huS_eq t ht) (huS_eq t₀ ht₀)
        linarith
      have hL2_int : Integrable (fun x : R3 => ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 2) volume := by
        have hd2 : Integrable (fun x : R3 => ‖(d : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using schwartz_integrable_norm_rpow d (p := 2) (by norm_num)
        have hy2 := (young_L1_Lp (p := 2) (by norm_num) hKi hKm (by simpa [Real.rpow_two] using hd2)
          d.continuous.measurable hG1.aestronglyMeasurable).1
        have hG2 : Integrable (fun x : R3 => ‖Gconv M_g (d : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two, Gconv] using hy2
        refine ((hd2.add hG2).const_mul 2).mono' ((hF4 t ht).sub (hF4 t₀ ht₀) |>.aestronglyMeasurable.congr
          (ae_of_all _ fun x => by simp [Pi.sub_apply, hsub x]) |>.norm.pow 2) (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), phiOp_eq_sub_gaussConv hMg_pos d x]
        have htri : ‖(d : R3 → ℂ) x - ∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (d : R3 → ℂ) y‖ ≤
            ‖(d : R3 → ℂ) x‖ + ‖Gconv M_g (d : R3 → ℂ) x‖ := norm_sub_le _ _
        nlinarith [sq_nonneg (‖(d : R3 → ℂ) x‖ - ‖Gconv M_g (d : R3 → ℂ) x‖), norm_nonneg ((d : R3 → ℂ) x - ∫ y : R3, (gaussKernel M_g (x - y) : ℂ) * (d : R3 → ℂ) y)]
      have h4 := L4_le_L2_L6 ((hF4 t ht).sub (hF4 t₀ ht₀) |>.aestronglyMeasurable.congr
        (ae_of_all _ fun x => by simp [Pi.sub_apply, hsub x])) hL2_int hL6_d_int
      have h4_le : ∫ x : R3, ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 4 ≤
          ((M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 2 : ℝ) * (64 * 110592 : ℝ) ^ (1 / 2 : ℝ)) * dist (v t) (v t₀) ^ 4 := by
        have hA := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hL2_d (by positivity : (0 : ℝ) ≤ 1 / 2)
        have hB := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hL6_d (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (dist (v t) (v t₀)) 2, ← Real.rpow_mul dist_nonneg] at hA
        have h212 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h212, Real.rpow_one] at hA
        have h64 : 64 * (110592 * dist (v t) (v t₀) ^ 6) = (64 * 110592) * dist (v t) (v t₀) ^ 6 := by ring
        rw [h64, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg] at hB
        have h62 : ((6 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h62, Real.rpow_natCast] at hB
        have hmul := mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
        refine (h4.trans hmul).trans_eq ?_; ring
      have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h4_le (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 4, ← Real.rpow_mul dist_nonneg,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at hpow
      have h18 : (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 := by norm_num
      have h414 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h18, h414, Real.rpow_one] at hpow
      have hC_le : (M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
          ((64 * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) ≤ C_p := by dsimp only [C_p]; linarith
      have hv_lt : dist (v t) (v t₀) < ε / C_p := (hclose hdist).trans_le (min_le_right _ _)
      calc (∫ x : R3, ‖PhiOp M_g (d : R3 → ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
          ≤ ((M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
              ((64 * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ)) * dist (v t) (v t₀) := hpow
        _ ≤ C_p * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right hC_le dist_nonneg
        _ < C_p * (ε / C_p) := mul_lt_mul_of_pos_left hv_lt hCp
        _ = ε := by field_simp [hCp.ne'])
    exact ContinuousOn.integrableOn_Icc hcont
  have hint_Pgt4 : IntegrableOn (fun t : ℝ => ∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) I volume := by
    have hF4 : ∀ t ∈ I, MemLp (P_gtS M hM_pos (uS t) : R3 → ℂ) 4 volume := fun t _ => (P_gtS M hM_pos (uS t)).memLp 4 volume
    have hcont := continuousOn_L4_of_tendsto hF4 (by
      intro t₀ ht₀ ε hε
      obtain ⟨v, hv⟩ := s.C0H1
      have hvc := v.continuous.continuousAt (x := t₀)
      rw [Metric.continuousAt_iff] at hvc
      set C_q : ℝ := (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
          ((32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) + 1
      have hCq : 0 < C_q := by have := C_Kφ_nonneg; positivity
      obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_q) (div_pos hε hCq)
      refine ⟨δ, hδ, fun t ht hdist => ?_⟩
      set d : SchwartzMap R3 ℂ := uS t - uS t₀
      have hsub : ∀ x : R3, (P_gtS M hM_pos (uS t) : R3 → ℂ) x - (P_gtS M hM_pos (uS t₀) : R3 → ℂ) x =
          (P_gtS M hM_pos d : R3 → ℂ) x := fun x => by
        rw [P_gtS_eq_fourierInv hM_pos, P_gtS_eq_fourierInv hM_pos, P_gtS_eq_fourierInv hM_pos]
        simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
        have hint_m : ∀ h : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 =>
            (Real.fourierChar (inner ℝ ξ x) : ℂ) * (((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (h : R3 → ℂ) ξ)) volume := fun h => by
          have hfi : Integrable (fourier (h : R3 → ℂ)) volume := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).integrable
          refine hfi.norm.mono' ?_ (ae_of_all _ fun ξ => ?_)
          · have hc : Continuous (fourier (h : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier h).continuous
            exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
              ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_φBump.comp (continuous_id.const_smul M⁻¹)))).mul hc)).aestronglyMeasurable
          · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Real.smoothTransition.nonneg ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3)])
        rw [← integral_sub (hint_m (uS t)) (hint_m (uS t₀))]
        congr 1; ext ξ
        have hFd : fourier (d : R3 → ℂ) ξ = fourier (uS t : R3 → ℂ) ξ - fourier (uS t₀ : R3 → ℂ) ξ := by
          have hlin : (fourier (uS t - uS t₀) : SchwartzMap R3 ℂ) ξ =
              (fourier (uS t) : SchwartzMap R3 ℂ) ξ - (fourier (uS t₀) : SchwartzMap R3 ℂ) ξ := by
            change (SchwartzMap.fourierTransformCLM ℂ (uS t - uS t₀)) ξ = _
            rw [map_sub, SchwartzMap.sub_apply]; rfl
          rw [← congrFun (SchwartzMap.fourier_coe _) ξ, hlin,
            congrFun (SchwartzMap.fourier_coe _) ξ, congrFun (SchwartzMap.fourier_coe _) ξ]
        rw [hFd]; ring
      simp_rw [hsub]
      have hL2_d : ∫ x : R3, ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 2 ≤
          (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) * dist (v t) (v t₀) ^ 2 := by
        rw [plancherel_L2 (P_gtS M hM_pos d)]
        have hF_hi : ∀ ξ : R3, fourier (P_gtS M hM_pos d : R3 → ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (d : R3 → ℂ) ξ := fun ξ => by
          unfold P_gtS
          have hlin : (fourier (d - P_leS M hM_pos d) : SchwartzMap R3 ℂ) ξ =
              (fourier d : SchwartzMap R3 ℂ) ξ - (fourier (P_leS M hM_pos d) : SchwartzMap R3 ℂ) ξ := by
            change (SchwartzMap.fourierTransformCLM ℂ (d - P_leS M hM_pos d)) ξ = _
            rw [map_sub, SchwartzMap.sub_apply]; rfl
          rw [← congrFun (SchwartzMap.fourier_coe _) ξ, hlin,
            congrFun (SchwartzMap.fourier_coe _) ξ, congrFun (SchwartzMap.fourier_coe _) ξ,
            P_leS, fourier_multOp, φScaledS_apply]; push_cast; ring
        have hint_Fhi : Integrable (fun ξ : R3 => ‖fourier (P_gtS M hM_pos d : R3 → ℂ) ξ‖ ^ 2) volume := by
          have := ((fourier (P_gtS M hM_pos d)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
          simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
        have hint_Fkin : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2) volume := by
          have h1 : ∀ j : Fin 3, Integrable (fun ξ : R3 => ‖fourier (schwartzPdc j d : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
            have := ((fourier (schwartzPdc j d)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
            simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
          refine ((integrable_finsetSum Finset.univ fun j _ => h1 j).const_mul (1 / (4 * Real.pi ^ 2))).congr (ae_of_all _ fun ξ => ?_)
          have hsq_n : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          have hterm : ∀ j : Fin 3, ‖fourier (schwartzPdc j d : R3 → ℂ) ξ‖ ^ 2 =
              (4 * Real.pi ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2) * (ξ j) ^ 2 := fun j => by
            rw [fourier_schwartzPdc, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
          simp_rw [hterm, ← Finset.mul_sum, hsq_n]; field_simp [Real.pi_pos.ne']
        have h1 : ∫ ξ : R3, ‖fourier (P_gtS M hM_pos d : R3 → ℂ) ξ‖ ^ 2 ≤
            M ^ (-2 : ℤ) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2 := by
          rw [← integral_const_mul]
          refine integral_mono hint_Fhi (hint_Fkin.const_mul _) fun ξ => ?_
          rw [hF_hi ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
          by_cases hMξ : ‖ξ‖ ≤ M
          · have h1' : ‖M⁻¹ • ξ‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
              have := mul_le_mul_of_nonneg_left hMξ (inv_nonneg.mpr hM_pos.le)
              rwa [inv_mul_cancel₀ hM_pos.ne'] at this
            rw [φBump_eq_one h1']; simp; positivity
          · push_neg at hMξ
            have hle1 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)]
            have hM2 : 1 ≤ M ^ (-2 : ℤ) * ‖ξ‖ ^ 2 := by
              rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← div_eq_inv_mul, one_le_div (by positivity)]
              nlinarith [hM_pos]
            calc (1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2
                ≤ 1 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
              _ ≤ (M ^ (-2 : ℤ) * ‖ξ‖ ^ 2) * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
              _ = M ^ (-2 : ℤ) * (‖ξ‖ ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2) := by ring
        have hkin := plancherel_kinetic_exact d
        have hint_j : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (d : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
          simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j d) (p := 2) (by norm_num)
        rw [integral_finsetSum Finset.univ fun j _ => hint_j j] at hkin
        have hkin_eq : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (d : R3 → ℂ) ξ‖ ^ 2 =
            (1 / (4 * Real.pi ^ 2)) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (d : R3 → ℂ) x (e3 j)‖ ^ 2 := by
          rw [hkin]; field_simp [(by positivity : (0 : ℝ) < 4 * Real.pi ^ 2).ne']
        rw [hkin_eq, ← mul_assoc] at h1
        rw [mul_assoc (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)))]
        exact h1.trans (mul_le_mul_of_nonneg_left (grad_diff_L2_sum_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (huS_eq t ht) (huS_eq t₀ ht₀)) (by positivity))
      have hL6_d : ∫ x : R3, ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 6 ≤
          32 * (1 + C_Kφ ^ 6) * (110592 * dist (v t) (v t₀) ^ 6) := by
        have hd6 : Integrable (fun x : R3 => ‖(d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow d (p := 6) (by norm_num)
        have hlo6 : Integrable (fun x : R3 => ‖(P_leS M hM_pos d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow (P_leS M hM_pos d) (p := 6) (by norm_num)
        have hhi6 : Integrable (fun x : R3 => ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow (P_gtS M hM_pos d) (p := 6) (by norm_num)
        have h1 : ∫ x : R3, ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 6 ≤
            32 * (∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6) + 32 * (∫ x : R3, ‖(P_leS M hM_pos d : R3 → ℂ) x‖ ^ 6) := by
          have hmono := integral_mono hhi6 ((hd6.const_mul 32).add (hlo6.const_mul 32)) fun x => by
            dsimp only [Pi.add_apply]
            have htri : ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ≤ ‖(d : R3 → ℂ) x‖ + ‖(P_leS M hM_pos d : R3 → ℂ) x‖ :=
              norm_sub_le _ _
            have h6le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 6 ≤ 32 * (p ^ 6 + q ^ 6) := fun p q hp hq => by
              nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), sq_nonneg (p ^ 3 - q ^ 3),
                mul_nonneg hp hq, sq_nonneg (p * (p - q)), sq_nonneg (q * (p - q))]
            have := (pow_le_pow_left₀ (norm_nonneg _) htri 6).trans (h6le _ _ (norm_nonneg _) (norm_nonneg _))
            linarith
          have hadd := integral_add (hd6.const_mul 32) (hlo6.const_mul 32)
          simp only [Pi.add_apply] at hmono hadd
          rw [hadd, integral_const_mul, integral_const_mul] at hmono
          exact hmono
        have hlo6_le : ∫ x : R3, ‖(P_leS M hM_pos d : R3 → ℂ) x‖ ^ 6 ≤ C_Kφ ^ 6 * ∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6 := by
          have hb := bernstein_P_le_Lp (p := 6) hM_pos (by norm_num) d
          simpa [Real.rpow_ofNat] using hb
        have hd6_le := u_diff_L6_le s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (huS_eq t ht) (huS_eq t₀ ht₀)
        have h1' : 32 * (∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6) + 32 * (C_Kφ ^ 6 * ∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6) =
            32 * (1 + C_Kφ ^ 6) * ∫ x : R3, ‖(d : R3 → ℂ) x‖ ^ 6 := by ring
        nlinarith [pow_nonneg C_Kφ_nonneg 6]
      have h4 := L4_le_L2_L6 (P_gtS M hM_pos d).continuous.aestronglyMeasurable
        (by simpa [Real.rpow_two] using schwartz_integrable_norm_rpow (P_gtS M hM_pos d) (p := 2) (by norm_num))
        (by simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow (P_gtS M hM_pos d) (p := 6) (by norm_num))
      have h4_le : ∫ x : R3, ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 4 ≤
          ((M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 2 : ℝ) * (32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) * dist (v t) (v t₀) ^ 4 := by
        have hA := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hL2_d (by positivity : (0 : ℝ) ≤ 1 / 2)
        have hB := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hL6_d (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (dist (v t) (v t₀)) 2, ← Real.rpow_mul dist_nonneg] at hA
        have h212 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h212, Real.rpow_one] at hA
        have h64 : 32 * (1 + C_Kφ ^ 6) * (110592 * dist (v t) (v t₀) ^ 6) =
            (32 * (1 + C_Kφ ^ 6) * 110592) * dist (v t) (v t₀) ^ 6 := by ring
        rw [h64, Real.mul_rpow (by have := C_Kφ_nonneg; positivity) (by positivity),
          ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg] at hB
        have h62 : ((6 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h62, Real.rpow_natCast] at hB
        have hmul := mul_le_mul hA hB (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (by positivity)
        refine (h4.trans hmul).trans_eq ?_; ring
      have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h4_le (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (dist (v t) (v t₀)) 4, ← Real.rpow_mul dist_nonneg,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at hpow
      have h18 : (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 := by norm_num
      have h414 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h18, h414, Real.rpow_one] at hpow
      have hv_lt : dist (v t) (v t₀) < ε / C_q := hclose hdist
      calc (∫ x : R3, ‖(P_gtS M hM_pos d : R3 → ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
          ≤ ((M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
              ((32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ)) * dist (v t) (v t₀) := hpow
        _ ≤ C_q * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_q]; linarith) dist_nonneg
        _ < C_q * (ε / C_q) := mul_lt_mul_of_pos_left hv_lt hCq
        _ = ε := by field_simp [hCq.ne'])
    exact ContinuousOn.integrableOn_Icc hcont
  have hLHS_eq : ∫ t in I, ∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.exp (-(‖ξ‖ ^ 2 / M_g ^ 2)) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4 =
      ∫ t in I, ∫ x : R3, ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4 :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by
      congr 1; ext x; rw [huS_eq t ht]; rfl
  have hRHS_eq : ∫ t in I, ∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4 =
      ∫ t in I, ∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4 :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by
      congr 1; ext x; rw [hPgt_eq t ht]
  rw [hLHS_eq, hRHS_eq]
  have hC4_nn : 0 ≤ C4_val C_L := by
    unfold C4_val
    have h1 : 0 ≤ 2 * (C_4infty) ^ (1 / 4 : ℝ) * ((3 * C_gauss2 * C_Kgrad) ^ 2 * 4) ^ (3 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg C_4infty_nonneg _))
        (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) _)
    nlinarith
  have hRHS_nn : 0 ≤ 16 * (∫ t in I, ∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
      C4_val C_L * η ^ 2 * (M ^ (-3 : ℤ) + K) :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => by positivity))
      (mul_nonneg (mul_nonneg hC4_nn (sq_nonneg _)) (add_nonneg (by positivity) hK_nn))
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hint_Phi4 (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity),
    ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => by positivity))
      (mul_nonneg (mul_nonneg hC4_nn (sq_nonneg _)) (add_nonneg (by positivity) hK_nn)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    ofReal_integral_eq_lintegral_ofReal hint_Pgt4 (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity)]
  have hpt_t : ∀ t ∈ I, ENNReal.ofReal (∫ x : R3, ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4) ≤
      ENNReal.ofReal 16 * ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
      ENNReal.ofReal 2401 * ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ) := fun t _ => by
    have hsplit_u : uS t = P_gtS M hM_pos (uS t) + P_leS M hM_pos (uS t) := by
      refine SchwartzMap.ext fun x => ?_
      change (uS t : R3 → ℂ) x = (P_gtS M hM_pos (uS t) : R3 → ℂ) x + (P_leS M hM_pos (uS t) : R3 → ℂ) x
      rw [add_comm]; exact (P_leS_add_P_gtS hM_pos (uS t) x).symm
    have hPhi_int : Integrable (fun x : R3 => ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4) volume := by
      have hfeq : PhiOp M_g (uS t : R3 → ℂ) = T_G M_g (uS t : R3 → ℂ) := funext (phiOp_eq_sub_gaussConv hMg_pos (uS t))
      have hKm : Measurable (fun z : R3 => (gaussKernel M_g z : ℂ)) := by unfold gaussKernel; fun_prop
      have hKi : Integrable (fun z : R3 => (gaussKernel M_g z : ℂ)) volume := (integrable_gaussKernel hMg_pos).ofReal
      have hG1 := Gconv_integrable hMg_pos (uS t).integrable (uS t).continuous.measurable
      have hy4 := (young_L1_Lp (p := 4) (by norm_num) hKi hKm (schwartz_integrable_norm_rpow (uS t) (by norm_num))
        (uS t).continuous.measurable hG1.aestronglyMeasurable).1
      have hG4 : Integrable (fun x : R3 => ‖Gconv M_g (uS t : R3 → ℂ) x‖ ^ 4) volume := by simpa [Real.rpow_ofNat, Gconv] using hy4
      have hu4 : Integrable (fun x : R3 => ‖(uS t : R3 → ℂ) x‖ ^ 4) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow (uS t) (p := 4) (by norm_num)
      refine ((hu4.add hG4).const_mul 8).mono' ?_ (ae_of_all _ fun x => ?_)
      · rw [hfeq]; exact ((uS t).continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).norm.pow 4
      · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity), hfeq]
        have htri : ‖T_G M_g (uS t : R3 → ℂ) x‖ ≤ ‖(uS t : R3 → ℂ) x‖ + ‖Gconv M_g (uS t : R3 → ℂ) x‖ := norm_sub_le _ _
        have h4le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := fun p q hp hq => by
          nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), mul_nonneg hp hq]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (h4le _ _ (norm_nonneg _) (norm_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hPhi_int (ae_of_all _ fun _ => by positivity)]
    have hpt_x : ∀ x : R3, ENNReal.ofReal (‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
        ENNReal.ofReal 2401 * ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ) := fun x => by
      have hadd_x : PhiOp M_g (uS t : R3 → ℂ) x =
          PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x + PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x := by
        have h1 := phiOp_add hMg_pos (P_gtS M hM_pos (uS t)) (P_leS M hM_pos (uS t)) x
        rwa [← hsplit_u] at h1
      have htri : ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ≤
          ‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ + ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ := by
        rw [hadd_x]; exact norm_add_le _ _
      have hpow4 := (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (add_pow_four_le (norm_nonneg _) (norm_nonneg _))
      refine (ENNReal.ofReal_le_ofReal hpow4).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num)]
      congr 2
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    have hhi_int : Integrable (fun x : R3 => ‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) volume := by
      set g := P_gtS M hM_pos (uS t)
      have hfeq : PhiOp M_g (g : R3 → ℂ) = T_G M_g (g : R3 → ℂ) := funext (phiOp_eq_sub_gaussConv hMg_pos g)
      have hKm : Measurable (fun z : R3 => (gaussKernel M_g z : ℂ)) := by unfold gaussKernel; fun_prop
      have hKi : Integrable (fun z : R3 => (gaussKernel M_g z : ℂ)) volume := (integrable_gaussKernel hMg_pos).ofReal
      have hG1 := Gconv_integrable hMg_pos g.integrable g.continuous.measurable
      have hy4 := (young_L1_Lp (p := 4) (by norm_num) hKi hKm (schwartz_integrable_norm_rpow g (by norm_num))
        g.continuous.measurable hG1.aestronglyMeasurable).1
      have hG4 : Integrable (fun x : R3 => ‖Gconv M_g (g : R3 → ℂ) x‖ ^ 4) volume := by simpa [Real.rpow_ofNat, Gconv] using hy4
      have hu4 : Integrable (fun x : R3 => ‖(g : R3 → ℂ) x‖ ^ 4) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow g (p := 4) (by norm_num)
      refine ((hu4.add hG4).const_mul 8).mono' ?_ (ae_of_all _ fun x => ?_)
      · rw [hfeq]; exact (g.continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).norm.pow 4
      · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity), hfeq]
        have htri : ‖T_G M_g (g : R3 → ℂ) x‖ ≤ ‖(g : R3 → ℂ) x‖ + ‖Gconv M_g (g : R3 → ℂ) x‖ := norm_sub_le _ _
        have h4le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 4 ≤ 8 * (p ^ 4 + q ^ 4) := fun p q hp hq => by
          nlinarith [sq_nonneg (p - q), sq_nonneg (p ^ 2 - q ^ 2), mul_nonneg hp hq]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (h4le _ _ (norm_nonneg _) (norm_nonneg _))
    have hhi_aem : AEMeasurable (fun x : R3 => ENNReal.ofReal 2 * ENNReal.ofReal (‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4)) volume :=
      (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hhi_int.aestronglyMeasurable).aemeasurable.const_mul _
    calc ∫⁻ x : R3, ENNReal.ofReal (‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4)
        ≤ ∫⁻ x : R3, (ENNReal.ofReal 2 * ENNReal.ofReal (‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
            ENNReal.ofReal 2401 * ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) := lintegral_mono hpt_x
      _ = ENNReal.ofReal 2 * (∫⁻ x : R3, ENNReal.ofReal (‖PhiOp M_g (P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4)) +
          ENNReal.ofReal 2401 * (∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) := by
          rw [lintegral_add_left' hhi_aem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 16 * ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
          ENNReal.ofReal 2401 * (∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) := by
          refine add_le_add ?_ le_rfl
          rw [← ofReal_integral_eq_lintegral_ofReal hhi_int (ae_of_all _ fun _ => by positivity),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrt := phiOp_L4_le hMg_pos (P_gtS M hM_pos (uS t))
          have hnn : 0 ≤ ∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4 := integral_nonneg fun _ => by positivity
          linarith
  set A2 : ℝ := C_L * (1 + M ^ 3 * K)
  have hA2_nn : 0 ≤ A2 := mul_nonneg hCL.le (add_nonneg zero_le_one (mul_nonneg (by positivity) hK_nn))
  let g : ℤ → ℝ → ℝ := fun k t =>
    ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)
  have hg_nn : ∀ k t, 0 ≤ g k t := fun k t =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set C_l6 : ℝ := 3 * C_gauss2 * C_Kgrad
  have hCl6_nn : 0 ≤ C_l6 := mul_nonneg (mul_nonneg (by norm_num) C_gauss2_nonneg) C_Kgrad_nonneg
  let G2 : ℝ → ℝ≥0∞ := fun t =>
    ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)
  have hG2_aem : AEMeasurable G2 (volume.restrict I) := by
    refine AEMeasurable.iSup fun N => ?_
    have hc : ContinuousOn (fun t : ℝ => ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) I :=
      continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hcont_grad k j)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Icc
  have hPhi_L6_le_G2 : ∀ t ∈ I,
      (∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤ G2 t := fun t _ => by
    let H : ℕ → R3 → ℝ≥0∞ := fun N x =>
      ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ
    have hH_mono : Monotone H := fun N₁ N₂ hN x =>
      Finset.sum_le_sum_of_subset fun k hk => by simp only [Finset.mem_Ioc] at hk ⊢; omega
    have hH_aem : ∀ N : ℕ, AEMeasurable (fun x : R3 => (H N x) ^ (6 : ℝ)) volume := fun N => by
      have hm_k : ∀ k : ℤ, AEMeasurable (fun x : R3 => ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ) volume := fun k => by
        have hfeq : PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) = T_G M_g (P_dyS k (uS t) : R3 → ℂ) :=
          funext (phiOp_eq_sub_gaussConv hMg_pos _)
        have hG1 := Gconv_integrable hMg_pos (P_dyS k (uS t)).integrable (P_dyS k (uS t)).continuous.measurable
        rw [hfeq]; exact ((P_dyS k (uS t)).continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).enorm
      have hs : AEMeasurable (H N) volume := by
        have hfun : H N = ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, fun x : R3 => ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ := by
          ext x; simp only [H, Finset.sum_apply]
        rw [hfun]; exact Finset.aemeasurable_sum _ fun k _ => hm_k k
      exact hs.pow_const (6 : ℝ)
    have hpt_x : ∀ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ≤ ⨆ N : ℕ, H N x := fun x => by
      have htend := tendsto_phiOp_P_leS_neg_infty hMg_pos (uS t) x
      have htend_shift : Filter.Tendsto (fun N : ℕ => PhiOp M_g (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) : R3 → ℂ) x)
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at htend ⊢
        intro ε hε; obtain ⟨N₀, hN₀⟩ := htend ε hε
        refine ⟨N₀ + n.natAbs + 1, fun N hN => ?_⟩
        obtain ⟨K₀, hKeq, hKge⟩ : ∃ K₀ : ℕ, n - (N : ℤ) = -(K₀ : ℤ) ∧ N₀ ≤ K₀ := ⟨(N - n).toNat, by omega, by omega⟩
        simpa only [← hKeq] using hN₀ K₀ hKge
      have hle_N : ∀ N : ℕ, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ≤
          ‖PhiOp M_g (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) : R3 → ℂ) x‖ₑ + ⨆ K₀ : ℕ, H K₀ x := fun N => by
        have hsum_eq : P_leS M hM_pos (uS t) - P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) =
            ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, P_dyS k (uS t) := by
          refine SchwartzMap.ext fun y => ?_
          change (P_leS M hM_pos (uS t) : R3 → ℂ) y - (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) : R3 → ℂ) y =
            (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, P_dyS k (uS t) : SchwartzMap R3 ℂ) y
          rw [SchwartzMap.sum_apply]; exact P_leS_sub_eq_sum_P_dyS (by omega) (uS t) y
        have hphi_sum : ∀ S' : Finset ℤ, PhiOp M_g ((∑ k ∈ S', P_dyS k (uS t) : SchwartzMap R3 ℂ) : R3 → ℂ) x =
            ∑ k ∈ S', PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x := fun S' => by
          induction S' using Finset.cons_induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty, phiOp_eq_sub_gaussConv hMg_pos 0 x]; simp
          | cons a' s' ha' ih =>
            rw [Finset.sum_cons, Finset.sum_cons, phiOp_add hMg_pos, ih]
        have hdiff_eq : PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x =
            PhiOp M_g (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) : R3 → ℂ) x +
            ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x := by
          rw [← hphi_sum, ← hsum_eq, phiOp_sub hMg_pos]; ring
        rw [hdiff_eq]
        refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (enorm_sum_le _ _).trans (le_iSup (fun K₀ : ℕ => H K₀ x) N)
      have htend_e1 : Filter.Tendsto (fun N : ℕ => ‖PhiOp M_g (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (uS t) : R3 → ℂ) x‖ₑ)
          Filter.atTop (nhds 0) := by simpa only [enorm_zero] using htend_shift.enorm
      have hlim := ge_of_tendsto (htend_e1.add tendsto_const_nhds) (Filter.Eventually.of_forall hle_N)
      simpa only [zero_add] using hlim
    have hpow6 : ∀ x : R3, (⨆ N : ℕ, H N x) ^ (6 : ℝ) = ⨆ N : ℕ, (H N x) ^ (6 : ℝ) := fun x => by
      refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup (fun K₀ => H K₀ x) N) (by norm_num))
      have h1 : ⨆ N : ℕ, H N x ≤ (⨆ N : ℕ, (H N x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
        refine iSup_le fun N => ?_
        have h2 := ENNReal.rpow_le_rpow (le_iSup (fun K₀ => (H K₀ x) ^ (6 : ℝ)) N) (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← ENNReal.rpow_mul, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2; exact h2
      have h3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 6)
      rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * (6 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h3; exact h3
    have hint_le : ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (6 : ℝ) ≤
        ⨆ N : ℕ, ∫⁻ x : R3, (H N x) ^ (6 : ℝ) := by
      calc ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)
          ≤ ∫⁻ x : R3, (⨆ N : ℕ, H N x) ^ (6 : ℝ) :=
            lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt_x x) (by norm_num)
        _ = ∫⁻ x : R3, ⨆ N : ℕ, (H N x) ^ (6 : ℝ) := lintegral_congr hpow6
        _ = ⨆ N : ℕ, ∫⁻ x : R3, (H N x) ^ (6 : ℝ) :=
            lintegral_iSup' hH_aem (ae_of_all _ fun x N₁ N₂ hN => ENNReal.rpow_le_rpow (hH_mono hN x) (by norm_num))
    have hpow_16 := ENNReal.rpow_le_rpow hint_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hsup_16 : (⨆ N : ℕ, ∫⁻ x : R3, (H N x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ⨆ N : ℕ, (∫⁻ x : R3, (H N x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
      have h1 : ⨆ N : ℕ, ∫⁻ x : R3, (H N x) ^ (6 : ℝ) ≤ (⨆ N : ℕ, (∫⁻ x : R3, (H N x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) ^ (6 : ℝ) := by
        refine iSup_le fun N => ?_
        have h2 := ENNReal.rpow_le_rpow (le_iSup (fun K₀ => (∫⁻ x : R3, (H K₀ x) ^ (6 : ℝ)) ^ (1 / 6 : ℝ)) N) (by norm_num : (0 : ℝ) ≤ 6)
        rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * (6 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2; exact h2
      have h3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← ENNReal.rpow_mul, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h3; exact h3
    refine (hpow_16.trans hsup_16).trans (iSup_mono fun N => ?_)
    have hmink : ∀ S' : Finset ℤ,
        (∫⁻ x : R3, (∑ k ∈ S', ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ∑ k ∈ S', (∫⁻ x : R3, ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := fun S' => by
      induction S' using Finset.cons_induction with
      | empty => simp
      | cons a' s' ha' ih =>
        have hm_k : ∀ k : ℤ, AEMeasurable (fun x : R3 => ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ) volume := fun k => by
          have hfeq : PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) = T_G M_g (P_dyS k (uS t) : R3 → ℂ) :=
            funext (phiOp_eq_sub_gaussConv hMg_pos _)
          have hG1 := Gconv_integrable hMg_pos (P_dyS k (uS t)).integrable (P_dyS k (uS t)).continuous.measurable
          rw [hfeq]; exact ((P_dyS k (uS t)).continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).enorm
        simp_rw [Finset.sum_cons]
        have hms : AEMeasurable (fun x : R3 => ∑ k ∈ s', ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ) volume := by
          have hfun : (fun x : R3 => ∑ k ∈ s', ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ) =
              ∑ k ∈ s', fun x : R3 => ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ := by
            ext x; simp only [Finset.sum_apply]
          rw [hfun]; exact Finset.aemeasurable_sum _ fun k _ => hm_k k
        exact (ENNReal.lintegral_Lp_add_le (hm_k a') hms (by norm_num)).trans
          (add_le_add le_rfl ih)
    refine (hmink _).trans ?_
    calc ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, (∫⁻ x : R3, ‖PhiOp M_g (P_dyS k (uS t) : R3 → ℂ) x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
        ≤ ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, ENNReal.ofReal (C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) :=
          Finset.sum_le_sum fun k _ => phiOp_Pdy_L6_le hMg_pos k (uS t)
      _ = ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg hCl6_nn (by positivity)) (hg_nn k t)).symm
  have hG2_L2 : ∫⁻ t in I, (G2 t) ^ (2 : ℝ) ≤ ENNReal.ofReal (C_l6 ^ 2 * 4 * M ^ (-2 : ℤ) * A2) := by
    let F2 : ℕ → ℝ → ℝ≥0∞ := fun N t =>
      ENNReal.ofReal ((∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ^ 2)
    have hF2_mono : Monotone F2 := fun N₁ N₂ hN t =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hCl6_nn (by positivity)) (hg_nn _ _))
        (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [Finset.mem_Ioc] at hk ⊢; omega)
          fun _ _ _ => mul_nonneg (mul_nonneg hCl6_nn (by positivity)) (hg_nn _ _)) 2)
    have hF2_aem : ∀ N : ℕ, AEMeasurable (F2 N) (volume.restrict I) := fun N => by
      have hc : ContinuousOn (fun t : ℝ => (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ^ 2) I :=
        (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hcont_grad k j)).pow 2
      exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Icc
    have hG2_sq : ∀ t : ℝ, (G2 t) ^ (2 : ℝ) = ⨆ N : ℕ, F2 N t := fun t => by
      dsimp only [G2, F2]
      have h1 : (⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)) ^ (2 : ℝ) =
          ⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)) ^ (2 : ℝ) := by
        refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup (fun K₀ : ℕ => ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (K₀ : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)) N) (by norm_num))
        have ha : ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ≤
            (⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine iSup_le fun N => ?_
          have h2 := ENNReal.rpow_le_rpow (le_iSup (fun K₀ : ℕ => (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (K₀ : ℤ)) n, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t)) ^ (2 : ℝ)) N) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2; exact h2
        have hb := ENNReal.rpow_le_rpow ha (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hb; exact hb
      rw [h1]
      refine iSup_congr fun N => ?_
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hCl6_nn (by positivity)) (hg_nn _ _)),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    simp_rw [hG2_sq]
    rw [lintegral_iSup' hF2_aem (ae_of_all _ fun t N₁ N₂ hN => hF2_mono hN t)]
    refine iSup_le fun N => ?_
    set S : Finset ℤ := Finset.Ioc (n - (N : ℤ)) n
    have hint_F2 : IntegrableOn (fun t : ℝ => (∑ k ∈ S, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ^ 2) I volume :=
      ((continuousOn_finsetSum S fun k _ => continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hcont_grad k j)).pow 2).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_F2 (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt_cs : ∀ t ∈ I, (∑ k ∈ S, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ^ 2 ≤
        (C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ)) * ∑ k ∈ S, (g k t) ^ 2 := fun t _ => by
      have hfac : ∑ k ∈ S, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t =
          (C_l6 / M_g ^ 2) * ∑ k ∈ S, (2 : ℝ) ^ k * g k t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, mul_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => (2 : ℝ) ^ k) (fun k => g k t)
      have hgeom := geom_zpow_sq_sum_le (n - (N : ℤ)) n
      have hMMg : (C_l6 / M_g ^ 2) ^ 2 * ((4 / 3) * M ^ 2) ≤ C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ) := by
        have hM4 : M ^ 4 ≤ M_g ^ 4 := pow_le_pow_left₀ hM_pos.le hM_le_Mg 4
        have hinv : (M_g ^ 4)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) hM4
        have hL : (C_l6 / M_g ^ 2) ^ 2 * ((4 / 3) * M ^ 2) = C_l6 ^ 2 * (4 / 3) * M ^ 2 * (M_g ^ 4)⁻¹ := by ring
        have hR' : C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ) = C_l6 ^ 2 * (4 / 3) * M ^ 2 * (M ^ 4)⁻¹ := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]; field_simp [hM_pos.ne']
        rw [hL, hR']
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      calc (C_l6 / M_g ^ 2) ^ 2 * (∑ k ∈ S, (2 : ℝ) ^ k * g k t) ^ 2
          ≤ (C_l6 / M_g ^ 2) ^ 2 * ((∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2) * (∑ k ∈ S, (g k t) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (C_l6 / M_g ^ 2) ^ 2 * (((4 / 3) * M ^ 2) * (∑ k ∈ S, (g k t) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
        _ = ((C_l6 / M_g ^ 2) ^ 2 * ((4 / 3) * M ^ 2)) * ∑ k ∈ S, (g k t) ^ 2 := by ring
        _ ≤ (C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ)) * ∑ k ∈ S, (g k t) ^ 2 :=
            mul_le_mul_of_nonneg_right hMMg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hint_g2 : ∀ k ∈ S, IntegrableOn (fun t : ℝ => (g k t) ^ 2) I volume := fun k _ =>
      ((continuousOn_finsetSum _ fun j _ => hcont_grad k j).pow 2).integrableOn_Icc
    have hsum_g2_le : ∫ t in I, ∑ k ∈ S, (g k t) ^ 2 ≤ 3 * A2 := by
      rw [integral_finsetSum S hint_g2]
      have hk_le : ∀ k ∈ S, ∫ t in I, (g k t) ^ 2 ≤
          3 * ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := fun k hk => by
        have hint_j : ∀ j : Fin 3, IntegrableOn (fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)) I volume := fun j => by
          have heq : (fun t : ℝ => ((∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2) =
              fun t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
            ext t; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
          rw [← heq]; exact ((hcont_grad k j).pow 2).integrableOn_Icc
        calc ∫ t in I, (g k t) ^ 2
            ≤ ∫ t in I, 3 * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
              refine setIntegral_mono_on (hint_g2 k hk) ((integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul 3) measurableSet_Icc fun t _ => ?_
              dsimp only [g]; simp only [Fin.sum_univ_three]
              have hsq6 : ∀ j : Fin 3, ((∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 =
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := fun j => by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]; norm_num
              rw [← hsq6 0, ← hsq6 1, ← hsq6 2]
              nlinarith [sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ))]
          _ = 3 * ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hint_j j]
      have hLTS_S : ∑ k ∈ S, ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ A2 := by
        have h1 := hLTS n S fun k hk => (Finset.mem_Ioc.mp hk).2
        refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hPdy_eq k t ht]).symm.trans_le h1
      calc ∑ k ∈ S, ∫ t in I, (g k t) ^ 2
          ≤ ∑ k ∈ S, 3 * ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
            Finset.sum_le_sum hk_le
        _ = 3 * ∑ k ∈ S, ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 → ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * A2 := mul_le_mul_of_nonneg_left hLTS_S (by norm_num)
    calc ∫ t in I, (∑ k ∈ S, C_l6 * ((2 : ℝ) ^ k / M_g ^ 2) * g k t) ^ 2
        ≤ ∫ t in I, (C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ)) * ∑ k ∈ S, (g k t) ^ 2 :=
          setIntegral_mono_on hint_F2 ((integrable_finsetSum S hint_g2).const_mul _) measurableSet_Icc hpt_cs
      _ = (C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ)) * ∫ t in I, ∑ k ∈ S, (g k t) ^ 2 := integral_const_mul _ _
      _ ≤ (C_l6 ^ 2 * (4 / 3) * M ^ (-2 : ℤ)) * (3 * A2) := mul_le_mul_of_nonneg_left hsum_g2_le (by positivity)
      _ = C_l6 ^ 2 * 4 * M ^ (-2 : ℤ) * A2 := by ring
  have hSup_aem : AEMeasurable (fun t : ℝ => ⨆ x : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ) (volume.restrict I) :=
    P_leS_sup_aemeasurable ha hb hM_pos s uS huS_eq
  have hgrad_le_η : ∀ t ∈ I, ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (P_leS M hM_pos (uS t) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ η ^ 2 := fun t ht j => by
    obtain ⟨x₀, h56t⟩ := h56 t ht
    rw [hSub_eq t ht, hPgt_eq t ht] at h56t
    have h2 : 0 ≤ M ^ 2 * ∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    have h3 : 0 ≤ ∫ x in {x : R3 | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖},
        ∑ i : Fin 3, ‖fderiv ℝ (P_gtS M hM_pos (uS t) : R3 → ℂ) x (e3 i)‖ ^ 2 :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∫ x : R3, ∑ i : Fin 3, ‖fderiv ℝ (P_leS M hM_pos (uS t) : R3 → ℂ) x (e3 i)‖ ^ 2 ≤ η ^ 2 := by linarith
    have hint_i : ∀ i : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (P_leS M hM_pos (uS t) : R3 → ℂ) x (e3 i)‖ ^ 2) volume := fun i => by
      simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc i (P_leS M hM_pos (uS t))) (p := 2) (by norm_num)
    rw [integral_finsetSum Finset.univ fun i _ => hint_i i] at hsum
    exact (Finset.single_le_sum (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)).trans hsum
  have hL4inf := lemma_L4_Linfty_P_le hab.le n uS hη.le hA2_nn hgrad_le_η
    (fun k _ j => hcont_grad k j)
    (fun m _ => by
      have h1 := hLTS n (Finset.Ioc m n) fun k hk => (Finset.mem_Ioc.mp hk).2
      exact (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hPdy_eq k t ht]).symm.trans_le h1)
  have hspatial : ∀ t ∈ I,
      ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ) ≤
        ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) *
          ((2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) * (G2 t) ^ (3 / 2 : ℝ)) := fun t ht => by
    set f := PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ)
    have hf_aem : AEMeasurable (fun x : R3 => ‖f x‖ₑ) volume := by
      have hfeq : f = T_G M_g (P_leS M hM_pos (uS t) : R3 → ℂ) := funext (phiOp_eq_sub_gaussConv hMg_pos _)
      have hG1 := Gconv_integrable hMg_pos (P_leS M hM_pos (uS t)).integrable (P_leS M hM_pos (uS t)).continuous.measurable
      rw [hfeq]; exact ((P_leS M hM_pos (uS t)).continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).enorm
    have h43_c : (4 / 3 : ℝ).HolderConjugate 4 := by rw [Real.holderConjugate_iff]; norm_num
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43_c (hf_aem.pow_const (3 / 2 : ℝ)) (hf_aem.pow_const (3 / 2 : ℝ))
    simp only [Pi.mul_apply] at hH
    have hL2_f : (∫⁻ x : R3, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤
        ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) := by
      have heq : ∫⁻ x : R3, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ∫⁻ x : R3, ‖f x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr fun x => by rw [← ENNReal.rpow_mul]; norm_num
      rw [heq, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]
      have hf2_int : Integrable (fun x : R3 => ‖f x‖ ^ 2) volume := by
        have hfeq : f = T_G M_g (P_leS M hM_pos (uS t) : R3 → ℂ) := funext (phiOp_eq_sub_gaussConv hMg_pos _)
        have hKm : Measurable (fun z : R3 => (gaussKernel M_g z : ℂ)) := by unfold gaussKernel; fun_prop
        have hKi : Integrable (fun z : R3 => (gaussKernel M_g z : ℂ)) volume := (integrable_gaussKernel hMg_pos).ofReal
        have hG1 := Gconv_integrable hMg_pos (P_leS M hM_pos (uS t)).integrable (P_leS M hM_pos (uS t)).continuous.measurable
        have hlo2 : Integrable (fun x : R3 => ‖(P_leS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using schwartz_integrable_norm_rpow (P_leS M hM_pos (uS t)) (p := 2) (by norm_num)
        have hG2' : Integrable (fun x : R3 => ‖Gconv M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two, Gconv] using
            (young_L1_Lp (p := 2) (by norm_num) hKi hKm (by simpa [Real.rpow_two] using hlo2)
              (P_leS M hM_pos (uS t)).continuous.measurable hG1.aestronglyMeasurable).1
        refine ((hlo2.add hG2').const_mul 2).mono' ?_ (ae_of_all _ fun x => ?_)
        · rw [hfeq]; exact ((P_leS M hM_pos (uS t)).continuous.aestronglyMeasurable.sub hG1.aestronglyMeasurable).norm.pow 2
        · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), hfeq]
          have htri : ‖T_G M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ ≤
              ‖(P_leS M hM_pos (uS t) : R3 → ℂ) x‖ + ‖Gconv M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ := norm_sub_le _ _
          nlinarith [sq_nonneg (‖(P_leS M hM_pos (uS t) : R3 → ℂ) x‖ - ‖Gconv M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖),
            norm_nonneg (T_G M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x)]
      have hL2_bd : ∫ x : R3, ‖f x‖ ^ 2 ≤ (η / M) ^ 2 := by
        have h1 := phiOp_L2_le_grad hMg_pos (P_leS M hM_pos (uS t))
        have hsum3 : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM_pos (uS t) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * η ^ 2 := by
          have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hgrad_le_η t ht j
          simpa using this
        have h3pi : (1 / (4 * Real.pi ^ 2)) * (3 * η ^ 2) ≤ η ^ 2 := by
          have h4pi : 3 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          have h4pos : (0 : ℝ) < 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          rw [one_div, inv_mul_le_iff₀ h4pos]; nlinarith [sq_nonneg η]
        have hMMg : M_g ^ (-2 : ℤ) ≤ M ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hM_pos.le hM_le_Mg 2)
        have h2 : M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * (3 * η ^ 2) ≤ (η / M) ^ 2 := by
          calc M_g ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * (3 * η ^ 2)
              = M_g ^ (-2 : ℤ) * ((1 / (4 * Real.pi ^ 2)) * (3 * η ^ 2)) := by ring
            _ ≤ M_g ^ (-2 : ℤ) * η ^ 2 := mul_le_mul_of_nonneg_left h3pi (by positivity)
            _ ≤ M ^ (-2 : ℤ) * η ^ 2 := mul_le_mul_of_nonneg_right hMMg (sq_nonneg _)
            _ = (η / M) ^ 2 := by
                rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv, mul_comm]
        exact h1.trans ((mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans h2)
      have hli : ∫⁻ x : R3, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x : R3, ‖f x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hf2_int (ae_of_all _ fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [hli, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hL2_bd (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.rpow_natCast (η / M) 2, ← Real.rpow_mul (div_nonneg hη.le hM_pos.le)] at hp
      have h234 : ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
      rw [h234] at hp; exact hp
    have hL6_f : (∫⁻ x : R3, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (G2 t) ^ (3 / 2 : ℝ) := by
      have heq : ∫⁻ x : R3, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (4 : ℝ) = ∫⁻ x : R3, ‖f x‖ₑ ^ (6 : ℝ) :=
        lintegral_congr fun x => by rw [← ENNReal.rpow_mul]; norm_num
      rw [heq]
      have h1 := ENNReal.rpow_le_rpow (hPhi_L6_le_G2 t ht) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← ENNReal.rpow_mul, show (1 / 6 : ℝ) * (3 / 2 : ℝ) = 1 / 4 by norm_num] at h1
      exact h1
    calc ∫⁻ x : R3, ‖f x‖ₑ ^ (4 : ℝ)
        ≤ ∫⁻ x : R3, (⨆ z : R3, ‖f z‖ₑ) * (‖f x‖ₑ ^ (3 / 2 : ℝ) * ‖f x‖ₑ ^ (3 / 2 : ℝ)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (3 / 2) (3 / 2) (by norm_num) (by norm_num),
            show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
          have h4 : ‖f x‖ₑ ^ (4 : ℝ) = ‖f x‖ₑ * ‖f x‖ₑ ^ (3 : ℝ) := by
            conv_rhs => lhs; rw [← ENNReal.rpow_one ‖f x‖ₑ]
            rw [← ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) 1 3 (by norm_num) (by norm_num)]; norm_num
          rw [h4]
          exact mul_le_mul' (le_iSup (fun z : R3 => ‖f z‖ₑ) x) le_rfl
      _ = (⨆ z : R3, ‖f z‖ₑ) * ∫⁻ x : R3, ‖f x‖ₑ ^ (3 / 2 : ℝ) * ‖f x‖ₑ ^ (3 / 2 : ℝ) :=
          lintegral_const_mul'' _ ((hf_aem.pow_const (3 / 2)).mul (hf_aem.pow_const (3 / 2)))
      _ ≤ (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) *
            (ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) * (G2 t) ^ (3 / 2 : ℝ)) :=
          mul_le_mul' (sup_phiOp_le_two_mul_sup hMg_pos (P_leS M hM_pos (uS t)))
            (hH.trans (mul_le_mul' hL2_f hL6_f))
      _ = ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) *
            ((2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) * (G2 t) ^ (3 / 2 : ℝ)) := by ring
  have htime_lo : ∫⁻ t in I, ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ) ≤
      ENNReal.ofReal (2 * (C_4infty) ^ (1 / 4 : ℝ) * (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * C_L * η ^ 2 * (M ^ (-3 : ℤ) + K)) := by
    have h4c : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hHt0 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) h4c
      (hSup_aem.const_mul 2) (hG2_aem.pow_const (3 / 2 : ℝ))
    have hHt : ∫⁻ t in I, (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) * (G2 t) ^ (3 / 2 : ℝ) ≤
        (∫⁻ t in I, (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) *
        (∫⁻ t in I, ((G2 t) ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) := hHt0
    have hSup_bd : (∫⁻ t in I, (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (2 * (C_4infty * η ^ 2 * A2) ^ (1 / 4 : ℝ)) := by
      have h1 : ∫⁻ t in I, (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) ^ (4 : ℝ) =
          (2 : ℝ≥0∞) ^ (4 : ℝ) * ∫⁻ t in I, (⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) ^ (4 : ℝ) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top)
      rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hL4inf (by norm_num))).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg C_4infty_nonneg (sq_nonneg _)) hA2_nn) (by norm_num),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    have hG2_bd : (∫⁻ t in I, ((G2 t) ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤
        ENNReal.ofReal ((C_l6 ^ 2 * 4 * M ^ (-2 : ℤ) * A2) ^ (3 / 4 : ℝ)) := by
      have heq : ∫⁻ t in I, ((G2 t) ^ (3 / 2 : ℝ)) ^ (4 / 3 : ℝ) = ∫⁻ t in I, (G2 t) ^ (2 : ℝ) :=
        lintegral_congr fun t => by rw [← ENNReal.rpow_mul]; norm_num
      rw [heq, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]
      refine (ENNReal.rpow_le_rpow hG2_L2 (by norm_num)).trans_eq ?_
      exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (by positivity : (0 : ℝ) ≤ M ^ (-2 : ℤ))) hA2_nn) (by norm_num)
    calc ∫⁻ t in I, ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)
        ≤ ∫⁻ t in I, ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) *
            ((2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) * (G2 t) ^ (3 / 2 : ℝ)) :=
          setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun t ht => hspatial t ht)
      _ = ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) *
            ∫⁻ t in I, (2 * ⨆ z : R3, ‖(P_leS M hM_pos (uS t) : R3 → ℂ) z‖ₑ) * (G2 t) ^ (3 / 2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((η / M) ^ (3 / 2 : ℝ)) *
            (ENNReal.ofReal (2 * (C_4infty * η ^ 2 * A2) ^ (1 / 4 : ℝ)) *
             ENNReal.ofReal ((C_l6 ^ 2 * 4 * M ^ (-2 : ℤ) * A2) ^ (3 / 4 : ℝ))) :=
          mul_le_mul' le_rfl (hHt.trans (mul_le_mul' hSup_bd hG2_bd))
      _ = ENNReal.ofReal (2 * (C_4infty) ^ (1 / 4 : ℝ) * (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * C_L * η ^ 2 * (M ^ (-3 : ℤ) + K)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (mul_nonneg C_4infty_nonneg (sq_nonneg _)) hA2_nn) _)),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          congr 1
          have h1 : (C_4infty * η ^ 2 * A2) ^ (1 / 4 : ℝ) = C_4infty ^ (1 / 4 : ℝ) * η ^ (1 / 2 : ℝ) * A2 ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg C_4infty_nonneg (sq_nonneg _)) hA2_nn,
              Real.mul_rpow C_4infty_nonneg (sq_nonneg _), ← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le]
            norm_num
          have h2 : (C_l6 ^ 2 * 4 * M ^ (-2 : ℤ) * A2) ^ (3 / 4 : ℝ) =
              (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * M ^ (-(3 / 2 : ℝ)) * A2 ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (by positivity)) hA2_nn,
              Real.mul_rpow (mul_nonneg (sq_nonneg _) (by norm_num)) (by positivity),
              ← Real.rpow_intCast M (-2 : ℤ), ← Real.rpow_mul hM_pos.le]
            norm_num
          have h3 : (η / M) ^ (3 / 2 : ℝ) = η ^ (3 / 2 : ℝ) * M ^ (-(3 / 2 : ℝ)) := by
            rw [Real.div_rpow hη.le hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
          have hη2 : η ^ (3 / 2 : ℝ) * η ^ (1 / 2 : ℝ) = η ^ 2 := by
            rw [← Real.rpow_add hη]; norm_num
          have hM3 : M ^ (-(3 / 2 : ℝ)) * M ^ (-(3 / 2 : ℝ)) = M ^ (-3 : ℤ) := by
            rw [← Real.rpow_add hM_pos, show -(3 / 2 : ℝ) + -(3 / 2 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          have hA2_1 : A2 ^ (1 / 4 : ℝ) * A2 ^ (3 / 4 : ℝ) = A2 := by
            by_cases hAz : A2 = 0
            · rw [hAz, Real.zero_rpow (by norm_num), zero_mul]
            · rw [← Real.rpow_add (lt_of_le_of_ne hA2_nn (Ne.symm hAz))]; norm_num
          have hMA : M ^ (-3 : ℤ) * A2 = C_L * (M ^ (-3 : ℤ) + K) := by
            dsimp only [A2]
            have hM33 : M ^ (-3 : ℤ) * M ^ 3 = 1 := by
              rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
            calc M ^ (-3 : ℤ) * (C_L * (1 + M ^ 3 * K))
                = C_L * (M ^ (-3 : ℤ) + (M ^ (-3 : ℤ) * M ^ 3) * K) := by ring
              _ = C_L * (M ^ (-3 : ℤ) + K) := by rw [hM33, one_mul]
          rw [h1, h2, h3]
          calc η ^ (3 / 2 : ℝ) * M ^ (-(3 / 2 : ℝ)) *
                (2 * (C_4infty ^ (1 / 4 : ℝ) * η ^ (1 / 2 : ℝ) * A2 ^ (1 / 4 : ℝ)) *
                 ((C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * M ^ (-(3 / 2 : ℝ)) * A2 ^ (3 / 4 : ℝ)))
              = 2 * C_4infty ^ (1 / 4 : ℝ) * (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) *
                (η ^ (3 / 2 : ℝ) * η ^ (1 / 2 : ℝ)) * ((M ^ (-(3 / 2 : ℝ)) * M ^ (-(3 / 2 : ℝ))) * (A2 ^ (1 / 4 : ℝ) * A2 ^ (3 / 4 : ℝ))) := by ring
            _ = 2 * C_4infty ^ (1 / 4 : ℝ) * (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * η ^ 2 * (M ^ (-3 : ℤ) * A2) := by
                rw [hη2, hM3, hA2_1]
            _ = 2 * C_4infty ^ (1 / 4 : ℝ) * (C_l6 ^ 2 * 4) ^ (3 / 4 : ℝ) * C_L * η ^ 2 * (M ^ (-3 : ℤ) + K) := by
                rw [hMA]; ring
  have hPgt_aem : AEMeasurable (fun t : ℝ => ENNReal.ofReal 16 * ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4)) (volume.restrict I) :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hint_Pgt4.aestronglyMeasurable).aemeasurable.const_mul _
  calc ∫⁻ t in I, ENNReal.ofReal (∫ x : R3, ‖PhiOp M_g (uS t : R3 → ℂ) x‖ ^ 4)
      ≤ ∫⁻ t in I, (ENNReal.ofReal 16 * ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4) +
          ENNReal.ofReal 2401 * ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) :=
        setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun t ht => hpt_t t ht)
    _ = ENNReal.ofReal 16 * (∫⁻ t in I, ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4)) +
        ENNReal.ofReal 2401 * (∫⁻ t in I, ∫⁻ x : R3, ‖PhiOp M_g (P_leS M hM_pos (uS t) : R3 → ℂ) x‖ₑ ^ (4 : ℝ)) := by
        rw [lintegral_add_left' hPgt_aem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 16 * (∫⁻ t in I, ENNReal.ofReal (∫ x : R3, ‖(P_gtS M hM_pos (uS t) : R3 → ℂ) x‖ ^ 4)) +
        ENNReal.ofReal (C4_val C_L * η ^ 2 * (M ^ (-3 : ℤ) + K)) := by
        refine add_le_add le_rfl ?_
        refine (mul_le_mul' le_rfl htime_lo).trans ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold C4_val
        have hpos_f : 0 ≤ C_L * η ^ 2 * (M ^ (-3 : ℤ) + K) :=
          mul_nonneg (mul_nonneg hCL.le (sq_nonneg _)) (add_nonneg (by positivity) hK_nn)
        nlinarith


set_option maxHeartbeats 2400000 in
theorem main : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro E C_L hE hCL R hR
  refine ⟨C4_val C_L, ?_, ?_⟩
  · unfold C4_val
    have h1 : 0 ≤ 2 * (C_4infty) ^ (1 / 4 : ℝ) * ((3 * C_gauss2 * C_Kgrad) ^ 2 * 4) ^ (3 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg C_4infty_nonneg _))
        (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) _)
    nlinarith
  intro J η c_max hJ hη hη1 hcmax
  set η' : ℝ := min 1 (η ^ 2 / (200 * (Real.pi ^ 2 + 1)))
  have hη'_pos : 0 < η' := lt_min one_pos (div_pos (sq_pos_of_pos hη) (by positivity))
  have hη'_le1 : η' ≤ 1 := min_le_left _ _
  have hη'_le : η' ≤ η ^ 2 / (200 * (Real.pi ^ 2 + 1)) := min_le_right _ _
  have hRη' : 1 ≤ R η' := hR η' hη'_pos
  have hRη'_pos : 0 < R η' := lt_of_lt_of_le one_pos hRη'
  set c_f : ℝ := min c_max (min ((2 * Real.exp J * R η')⁻¹) (η / (10 * R η' * Real.sqrt (E + 1))))
  have hcf_pos : 0 < c_f := lt_min hcmax (lt_min (inv_pos.mpr (by positivity)) (div_pos hη (by positivity)))
  refine ⟨η', hη'_pos, c_f, hcf_pos, min_le_left _ _, ?_⟩
  intro l hl s a b hla hab hbl N hN_cont N₀ hN₀ hN_lb
  set I : Set ℝ := Icc a b
  set K : ℝ := ∫ t in I, (N t)⁻¹
  set M_g : ℝ := c_f * N₀
  have hMg_pos : 0 < M_g := mul_pos hcf_pos hN₀
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_Icc fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_lb t ht))
  dsimp only
  intro hEall hTight hLTS
  set n : ℤ := Int.floor (Real.logb 2 M_g)
  set M : ℝ := (2 : ℝ) ^ n
  have hM_pos : 0 < M := by positivity
  have hM_le_Mg : M ≤ M_g := by
    have hfl : (n : ℝ) ≤ Real.logb 2 M_g := Int.floor_le _
    calc M = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_intCast 2 n).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 M_g) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      _ = M_g := Real.rpow_logb (by norm_num) (by norm_num) hMg_pos
  have hMg_le_2M : M_g ≤ 2 * M := by
    have hfl : Real.logb 2 M_g < (n : ℝ) + 1 := Int.lt_floor_add_one _
    calc M_g = (2 : ℝ) ^ (Real.logb 2 M_g) := (Real.rpow_logb (by norm_num) (by norm_num) hMg_pos).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl.le
      _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * M := by rw [Real.rpow_intCast, Real.rpow_one]; ring
  have hcf_half : (c_f / 2) * N₀ ≤ M := by linarith
  let uS : ℝ → SchwartzMap R3 ℂ := fun t =>
    if h : t ∈ Icc (-l) l then Classical.choose (s.schwartz t h) else 0
  have huS_eq : ∀ t ∈ I, s.u t = (uS t : R3 → ℂ) := fun t ht => by
    have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [uS]; rw [dif_pos htl]; exact Classical.choose_spec (s.schwartz t htl)
  have hPgt_eq : ∀ t ∈ I,
      fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_gtS M hM_pos (uS t) : R3 → ℂ) := fun t ht => by
    ext x; rw [huS_eq t ht, P_gtS_eq_fourierInv hM_pos (uS t) x]
  have hSub_eq : ∀ t ∈ I,
      (fun y : R3 => s.u t y -
        fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) =
      (P_leS M hM_pos (uS t) : R3 → ℂ) := fun t ht => by
    ext x; rw [hPgt_eq t ht, huS_eq t ht]; linear_combination -P_leS_add_P_gtS hM_pos (uS t) x
  have hPdy_eq : ∀ k : ℤ, ∀ t ∈ I,
      fourierInv (fun ξ : R3 =>
        ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
          Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_dyS k (uS t) : R3 → ℂ) := fun k t ht => by
    ext x; rw [huS_eq t ht, P_dyS_eq_fourierInv k (uS t) x]
  have hcf_Rm : c_f ≤ (2 * Real.exp J * R η')⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hcf_E : c_f ≤ η / (10 * R η' * Real.sqrt (E + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hRm_sub : ∀ t ∈ I, R η' / N t ≤ (Real.exp J * M)⁻¹ / 2 := fun t ht => by
    have hNt : 0 < N t := lt_of_lt_of_le hN₀ (hN_lb t ht)
    have hM_le : M ≤ (2 * Real.exp J * R η')⁻¹ * N t := by
      calc M ≤ c_f * N₀ := hM_le_Mg
        _ ≤ c_f * N t := mul_le_mul_of_nonneg_left (hN_lb t ht) hcf_pos.le
        _ ≤ (2 * Real.exp J * R η')⁻¹ * N t := mul_le_mul_of_nonneg_right hcf_Rm hNt.le
    have h1 : 2 * Real.exp J * M * R η' ≤ N t := by
      have hmul := mul_le_mul_of_nonneg_left hM_le (by positivity : (0 : ℝ) ≤ 2 * Real.exp J * R η')
      have hrew : 2 * Real.exp J * R η' * ((2 * Real.exp J * R η')⁻¹ * N t) = N t := by
        field_simp [(by positivity : (0 : ℝ) < 2 * Real.exp J * R η').ne']
      linarith
    rw [div_le_div_iff₀ hNt (by norm_num : (0 : ℝ) < 2)]
    rw [← mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < Real.exp J * M)]
    have hL : R η' * 2 * (Real.exp J * M) = 2 * Real.exp J * M * R η' := by ring
    have hR' : (Real.exp J * M)⁻¹ * N t * (Real.exp J * M) = N t := by
      field_simp [(by positivity : (0 : ℝ) < Real.exp J * M).ne']
    linarith
  have h2M_le_NR : ∀ t ∈ I, 2 * M ≤ N t / R η' := fun t ht => by
    have hexp1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
    have hNt : 0 < N t := lt_of_lt_of_le hN₀ (hN_lb t ht)
    rw [le_div_iff₀ hRη'_pos]
    have hmul : 2 * M * R η' ≤ 2 * Real.exp J * M * R η' := by
      nlinarith [mul_pos hM_pos hRη'_pos]
    have h2 : 2 * Real.exp J * M * R η' ≤ N t := by
      have hcf1 := hM_le_Mg.trans (mul_le_mul_of_nonneg_left (hN_lb t ht) hcf_pos.le)
      have hcf2 := hcf1.trans (mul_le_mul_of_nonneg_right hcf_Rm hNt.le)
      have h3 := mul_le_mul_of_nonneg_left hcf2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp J * R η')
      have hrew : 2 * Real.exp J * R η' * ((2 * Real.exp J * R η')⁻¹ * N t) = N t := by
        field_simp [(by positivity : (0 : ℝ) < 2 * Real.exp J * R η').ne']
      linarith
    linarith
  have h56 : ∀ t ∈ I, ∃ x₀ : R3,
      (∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (fun y : R3 => s.u t y -
        fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) x (e3 j)‖ ^ 2) +
      M ^ 2 * (∫ x : R3, ‖fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 2) +
      (∫ x in {x : R3 | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖}, ∑ j : Fin 3,
        ‖fderiv ℝ (fourierInv (fun ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ)) x (e3 j)‖ ^ 2) ≤ η ^ 2 := fun t ht => by
    obtain ⟨x₀, hTsp, hTfr⟩ := hTight η' le_rfl t ht
    refine ⟨x₀, ?_⟩
    rw [hSub_eq t ht, hPgt_eq t ht]
    set f : SchwartzMap R3 ℂ := uS t
    set u_lo : SchwartzMap R3 ℂ := P_leS M hM_pos f
    set u_hi : SchwartzMap R3 ℂ := P_gtS M hM_pos f
    have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hEt : energy (s.u t) ≤ (6 / 5) * E := hEall t htl
    have hgrad_tot : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 3 * (E + 1) := by
      have hint_j : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
        simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j f) (p := 2) (by norm_num)
      have hint_6' : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow f (p := 6) (by norm_num)
      have hint_6 : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(f : R3 → ℂ) x‖ ^ 6) volume := hint_6'.const_mul _
      have hint_k : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
        (integrable_finsetSum Finset.univ fun j _ => hint_j j).const_mul _
      have hE_eq : energy (s.u t) = (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
          ∫ x : R3, (1 / 6 : ℝ) * ‖(f : R3 → ℂ) x‖ ^ 6 := by
        unfold energy; rw [huS_eq t ht, integral_add hint_k hint_6, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ => hint_j j]
      have h6_nn : 0 ≤ ∫ x : R3, (1 / 6 : ℝ) * ‖(f : R3 → ℂ) x‖ ^ 6 := integral_nonneg fun _ => by positivity
      linarith
    have hkin_F : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 ≤ E + 1 := by
      have h1 := plancherel_kinetic_exact f
      have hint_j : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
        simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j f) (p := 2) (by norm_num)
      rw [integral_finsetSum Finset.univ fun j _ => hint_j j] at h1
      have h4pi : 4 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hnn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := integral_nonneg fun _ => by positivity
      nlinarith
    have hint_Fkin : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) volume := by
      have h1 : ∀ j : Fin 3, Integrable (fun ξ : R3 => ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
        have := ((fourier (schwartzPdc j f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
        simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
      refine ((integrable_finsetSum Finset.univ fun j _ => h1 j).const_mul (1 / (4 * Real.pi ^ 2))).congr (ae_of_all _ fun ξ => ?_)
      have hsq_n : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have hterm : ∀ j : Fin 3, ‖fourier (schwartzPdc j f : R3 → ℂ) ξ‖ ^ 2 =
          (4 * Real.pi ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) * (ξ j) ^ 2 := fun j => by
        rw [fourier_schwartzPdc, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsq_n]; field_simp [Real.pi_pos.ne']
    have hTerm1 : ∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η' := by
      rw [plancherel_kinetic_exact u_lo]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set Slo : Set R3 := {ξ : R3 | ‖ξ‖ ≤ N t / R η' ∨ R η' * N t ≤ ‖ξ‖}
      have hSlo_m : MeasurableSet Slo :=
        (measurableSet_le continuous_norm.measurable measurable_const).union
          (measurableSet_le measurable_const continuous_norm.measurable)
      have hsupp : ∀ ξ : R3, ξ ∉ Slo → ‖ξ‖ ^ 2 * ‖fourier (u_lo : R3 → ℂ) ξ‖ ^ 2 = 0 := fun ξ hξ => by
        have hgt : N t / R η' < ‖ξ‖ := by
          by_contra hle; push_neg at hle; exact hξ (Or.inl hle)
        have h2M : 2 ≤ ‖M⁻¹ • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
          have h1 : 2 * M ≤ ‖ξ‖ := (h2M_le_NR t ht).trans hgt.le
          have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
          have hrew : M⁻¹ * (2 * M) = 2 := by field_simp [hM_pos.ne']
          linarith
        dsimp only [u_lo]; rw [P_leS, fourier_multOp, φScaledS_apply, φBump_eq_zero h2M]; simp
      have hint_loF : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u_lo : R3 → ℂ) ξ‖ ^ 2) volume := by
        refine hint_Fkin.mono' ?_ (ae_of_all _ fun ξ => ?_)
        · have hc : Continuous (fourier (u_lo : R3 → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier u_lo).continuous
          exact ((continuous_norm.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
        · dsimp only [u_lo]; rw [Real.norm_of_nonneg (by positivity), P_leS, fourier_multOp, φScaledS_apply, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), mul_pow, ← mul_assoc, mul_comm (‖ξ‖ ^ 2), mul_assoc]
          have hle1 : φBump (M⁻¹ • ξ) ^ 2 ≤ 1 := by nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)]
          exact mul_le_of_le_one_left (by positivity) hle1
      have heq_set : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (u_lo : R3 → ℂ) ξ‖ ^ 2 =
          ∫ ξ in Slo, ‖ξ‖ ^ 2 * ‖fourier (u_lo : R3 → ℂ) ξ‖ ^ 2 := by
        rw [← integral_add_compl hSlo_m hint_loF]
        have hz : ∫ ξ in Sloᶜ, ‖ξ‖ ^ 2 * ‖fourier (u_lo : R3 → ℂ) ξ‖ ^ 2 = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ => hsupp ξ hξ
        rw [hz, add_zero]
      rw [heq_set]
      refine (setIntegral_mono_on hint_loF.integrableOn hint_Fkin.integrableOn hSlo_m fun ξ _ => ?_).trans ?_
      · dsimp only [u_lo]; rw [P_leS, fourier_multOp, φScaledS_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _),
          mul_pow, ← mul_assoc, mul_comm (‖ξ‖ ^ 2), mul_assoc]
        have hle1 : φBump (M⁻¹ • ξ) ^ 2 ≤ 1 := by nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)]
        exact mul_le_of_le_one_left (by positivity) hle1
      · rwa [huS_eq t ht] at hTfr
    have hTerm2 : M ^ 2 * ∫ x : R3, ‖(u_hi : R3 → ℂ) x‖ ^ 2 ≤ η' + η ^ 2 / 100 := by
      rw [plancherel_L2 u_hi, ← integral_const_mul]
      have hF_hi : ∀ ξ : R3, fourier (u_hi : R3 → ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ := fun ξ => by
        unfold u_hi P_gtS
        have hlin : (fourier (f - P_leS M hM_pos f) : SchwartzMap R3 ℂ) ξ =
            (fourier f : SchwartzMap R3 ℂ) ξ - (fourier (P_leS M hM_pos f) : SchwartzMap R3 ℂ) ξ := by
          change (SchwartzMap.fourierTransformCLM ℂ (f - P_leS M hM_pos f)) ξ = _
          rw [map_sub, SchwartzMap.sub_apply]; rfl
        rw [← congrFun (SchwartzMap.fourier_coe _) ξ, hlin,
          congrFun (SchwartzMap.fourier_coe _) ξ, congrFun (SchwartzMap.fourier_coe _) ξ,
          P_leS, fourier_multOp, φScaledS_apply]
        push_cast; ring
      have hint_hi : Integrable (fun ξ : R3 => M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2) volume := by
        have h1 : Integrable (fun ξ : R3 => ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2) volume := by
          simpa [SchwartzMap.fourier_coe, Real.rpow_two] using ((fourier u_hi).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
        exact h1.const_mul _
      set A : Set R3 := {ξ : R3 | ‖ξ‖ ≤ N t / R η'}
      have hAm : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
      rw [← integral_add_compl hAm hint_hi]
      have hA_le : ∫ ξ in A, M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2 ≤ η' := by
        have h1 : ∫ ξ in A, M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2 ≤
            ∫ ξ in A, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
          refine setIntegral_mono_on hint_hi.integrableOn hint_Fkin.integrableOn hAm fun ξ _ => ?_
          rw [hF_hi ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
          by_cases hMξ : ‖ξ‖ ≤ M
          · have h1 : ‖M⁻¹ • ξ‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
              have := mul_le_mul_of_nonneg_left hMξ (inv_nonneg.mpr hM_pos.le)
              rwa [inv_mul_cancel₀ hM_pos.ne'] at this
            rw [φBump_eq_one h1]; simp; positivity
          · push_neg at hMξ
            have hle1 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
              nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)]
            have hM2 : M ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [hM_pos]
            calc M ^ 2 * ((1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2)
                ≤ M ^ 2 * (1 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)) (sq_nonneg _)
              _ = M ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by ring
              _ ≤ ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
        have hsub : A ⊆ {ξ : R3 | ‖ξ‖ ≤ N t / R η' ∨ R η' * N t ≤ ‖ξ‖} := fun _ h => Or.inl h
        refine (h1.trans (setIntegral_mono_set hint_Fkin.integrableOn (ae_of_all _ fun _ => by positivity) hsub.eventuallyLE)).trans ?_
        rwa [huS_eq t ht] at hTfr
      have hAc_le : ∫ ξ in Aᶜ, M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2 ≤ η ^ 2 / 100 := by
        have hNt : 0 < N t := lt_of_lt_of_le hN₀ (hN_lb t ht)
        have hratio : M * R η' / N t ≤ η / (10 * Real.sqrt (E + 1)) := by
          have h1 : M ≤ c_f * N t := hM_le_Mg.trans (mul_le_mul_of_nonneg_left (hN_lb t ht) hcf_pos.le)
          have h2 : M * R η' / N t ≤ c_f * R η' := by
            rw [div_le_iff₀ hNt]; nlinarith [hRη'_pos]
          have h3 : c_f * R η' ≤ η / (10 * Real.sqrt (E + 1)) := by
            have := mul_le_mul_of_nonneg_right hcf_E hRη'_pos.le
            have hrew : η / (10 * R η' * Real.sqrt (E + 1)) * R η' = η / (10 * Real.sqrt (E + 1)) := by
              field_simp [hRη'_pos.ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < E + 1)).ne']
            linarith
          exact h2.trans h3
        have hratio2 : (M * R η' / N t) ^ 2 ≤ η ^ 2 / (100 * (E + 1)) := by
          have h1 := pow_le_pow_left₀ (by positivity) hratio 2
          rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E + 1)] at h1
          rw [div_pow, mul_pow]
          simpa only [show (10 : ℝ) ^ 2 = 100 by norm_num] using h1
        have h1 : ∫ ξ in Aᶜ, M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2 ≤
            ∫ ξ in Aᶜ, (η ^ 2 / (100 * (E + 1))) * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by
          refine setIntegral_mono_on hint_hi.integrableOn (hint_Fkin.const_mul _).integrableOn hAm.compl fun ξ hξ => ?_
          have hgt : N t / R η' < ‖ξ‖ := by simpa only [A, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] using hξ
          rw [hF_hi ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
          have hle1 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
            nlinarith [φBump_nonneg (M⁻¹ • ξ), φBump_le_one (M⁻¹ • ξ)]
          have hM_le_ξ : M ≤ (M * R η' / N t) * ‖ξ‖ := by
            have hmul := mul_le_mul_of_nonneg_left hgt.le (by positivity : (0 : ℝ) ≤ M * R η' / N t)
            have hrew : (M * R η' / N t) * (N t / R η') = M := by field_simp [hNt.ne', hRη'_pos.ne']
            linarith
          have hM2_le : M ^ 2 ≤ (η ^ 2 / (100 * (E + 1))) * ‖ξ‖ ^ 2 := by
            have hsq := pow_le_pow_left₀ hM_pos.le hM_le_ξ 2
            rw [mul_pow] at hsq
            exact hsq.trans (mul_le_mul_of_nonneg_right hratio2 (sq_nonneg _))
          calc M ^ 2 * ((1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2)
              ≤ M ^ 2 * (1 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)) (sq_nonneg _)
            _ = M ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by ring
            _ ≤ ((η ^ 2 / (100 * (E + 1))) * ‖ξ‖ ^ 2) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hM2_le (sq_nonneg _)
            _ = (η ^ 2 / (100 * (E + 1))) * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by ring
        calc ∫ ξ in Aᶜ, M ^ 2 * ‖fourier (u_hi : R3 → ℂ) ξ‖ ^ 2
            ≤ ∫ ξ in Aᶜ, (η ^ 2 / (100 * (E + 1))) * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := h1
          _ ≤ ∫ ξ : R3, (η ^ 2 / (100 * (E + 1))) * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) :=
              setIntegral_le_integral (hint_Fkin.const_mul _) (ae_of_all _ fun _ => by positivity)
          _ = (η ^ 2 / (100 * (E + 1))) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := integral_const_mul _ _
          _ ≤ (η ^ 2 / (100 * (E + 1))) * (E + 1) := mul_le_mul_of_nonneg_left hkin_F (by positivity)
          _ = η ^ 2 / 100 := by field_simp [(by linarith : (0 : ℝ) < E + 1).ne']
      linarith
    have hTerm3 : ∫ x in {x : R3 | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖},
        ∑ j : Fin 3, ‖fderiv ℝ (u_hi : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ (4 + 8 * Real.pi ^ 2) * η' := by
      set B_out : Set R3 := {x : R3 | (Real.exp J * M)⁻¹ / 2 < ‖x - x₀‖}
      set B_sp : Set R3 := {y : R3 | R η' / N t ≤ ‖y - x₀‖}
      have hBout_m : MeasurableSet B_out :=
        measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
      have hsub_B : B_out ⊆ B_sp := fun y hy => (hRm_sub t ht).trans (le_of_lt hy)
      have hint_hi_g : Integrable (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ (u_hi : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ => by
          simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j u_hi) (p := 2) (by norm_num)
      have hint_f_g : Integrable (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ => by
          simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j f) (p := 2) (by norm_num)
      have hint_lo_g : Integrable (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun j _ => by
          simpa [schwartzPdc_apply, Real.rpow_two] using schwartz_integrable_norm_rpow (schwartzPdc j u_lo) (p := 2) (by norm_num)
      have hpt_split : ∀ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (u_hi : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
          2 * (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
          2 * (∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2) := fun x => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hderiv : fderiv ℝ (u_hi : R3 → ℂ) x (e3 j) =
            fderiv ℝ (f : R3 → ℂ) x (e3 j) - fderiv ℝ (u_lo : R3 → ℂ) x (e3 j) := by
          have heq : (u_hi : R3 → ℂ) = (f : R3 → ℂ) - (u_lo : R3 → ℂ) := rfl
          rw [heq, fderiv_sub ((f.smooth 2).differentiable (by norm_num) x) ((u_lo.smooth 2).differentiable (by norm_num) x)]; rfl
        rw [hderiv]
        have htri := norm_sub_le (fderiv ℝ (f : R3 → ℂ) x (e3 j)) (fderiv ℝ (u_lo : R3 → ℂ) x (e3 j))
        nlinarith [sq_nonneg (‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ - ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖),
          norm_nonneg (fderiv ℝ (f : R3 → ℂ) x (e3 j) - fderiv ℝ (u_lo : R3 → ℂ) x (e3 j))]
      have h1 : ∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (u_hi : R3 → ℂ) x (e3 j)‖ ^ 2 ≤
          2 * (∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
          2 * (∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2) := by
        have hsum_int : IntegrableOn (fun x : R3 => 2 * (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
            2 * (∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2)) B_out volume :=
          (hint_f_g.const_mul 2).integrableOn.add (hint_lo_g.const_mul 2).integrableOn
        calc ∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (u_hi : R3 → ℂ) x (e3 j)‖ ^ 2
            ≤ ∫ x in B_out, (2 * (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
                2 * (∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2)) :=
              setIntegral_mono_on hint_hi_g.integrableOn hsum_int hBout_m fun x _ => hpt_split x
          _ = (∫ x in B_out, 2 * (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2)) +
              (∫ x in B_out, 2 * (∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2)) :=
              integral_add (hint_f_g.const_mul 2).integrableOn (hint_lo_g.const_mul 2).integrableOn
          _ = 2 * (∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) +
              2 * (∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2) := by
              rw [integral_const_mul, integral_const_mul]
      have h2 : ∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 2 * η' := by
        have hsub_int := setIntegral_mono_set hint_f_g.integrableOn (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsub_B.eventuallyLE
        have hint_f6 : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using schwartz_integrable_norm_rpow f (p := 6) (by norm_num)
        have hint_pot : Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖ ^ 6) volume :=
          (hint_f_g.const_mul _).add (hint_f6.const_mul _)
        have hBsp_m : MeasurableSet B_sp :=
          measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
        have hkin_le : (1 / 2 : ℝ) * ∫ y in B_sp, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) y (e3 j)‖ ^ 2 ≤ η' := by
          rw [← integral_const_mul]
          refine (setIntegral_mono_on (hint_f_g.const_mul _).integrableOn hint_pot.integrableOn hBsp_m fun y _ => ?_).trans ?_
          · linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖ ^ 6 by positivity]
          · rwa [huS_eq t ht] at hTsp
        linarith
      have h3 : ∫ x in B_out, ∑ j : Fin 3, ‖fderiv ℝ (u_lo : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * η' :=
        (setIntegral_le_integral hint_lo_g (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hTerm1
      linarith
    have hη'_bd : (12 * Real.pi ^ 2 + 5) * η' ≤ (12 / 200 : ℝ) * η ^ 2 := by
      have h1 : (12 * Real.pi ^ 2 + 5) * η' ≤ (12 * Real.pi ^ 2 + 5) * (η ^ 2 / (200 * (Real.pi ^ 2 + 1))) :=
        mul_le_mul_of_nonneg_left hη'_le (by positivity)
      have h2 : (12 * Real.pi ^ 2 + 5) / (200 * (Real.pi ^ 2 + 1)) ≤ 12 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg Real.pi]
      have h3 : (12 * Real.pi ^ 2 + 5) * (η ^ 2 / (200 * (Real.pi ^ 2 + 1))) =
          ((12 * Real.pi ^ 2 + 5) / (200 * (Real.pi ^ 2 + 1))) * η ^ 2 := by ring
      nlinarith [sq_nonneg η]
    linarith [hTerm1, hTerm2, hTerm3, hη'_bd, sq_nonneg η]
  exact ⟨n, hcf_half, hM_le_Mg, h56, flim_L4_compare hCL hη hla hab hbl hN₀ hMg_pos s N hN_lb uS huS_eq hM_le_Mg hLTS h56⟩
end OMA.FLIM_H4

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 :=
  OMA.FLIM_H4.main


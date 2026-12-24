import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
namespace OMA.Energy3D
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)
noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)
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
noncomputable def P_leS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  multOp (φScaledS M hM) f
noncomputable def P_gtS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  f - P_leS M hM f
lemma P_leS_coe (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x =
      fourierInv (fun ξ : R3 => ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ) x :=
  multOp_coe (φScaledS M hM) f x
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
end OMA.LPToolkit
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit
open scoped ENNReal NNReal BigOperators ContDiff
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
lemma P_leS_add_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x + (P_gtS M hM f : R3 → ℂ) x = (f : R3 → ℂ) x := by
  unfold P_gtS
  change (P_leS M hM f : R3 → ℂ) x + ((f : R3 → ℂ) x - (P_leS M hM f : R3 → ℂ) x) = (f : R3 → ℂ) x
  ring
lemma P_gtS_eq_fourierInv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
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
lemma continuousOn_L4_of_tendsto {a b : ℝ} {F : ℝ → R3 → ℂ}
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
lemma L4_le_L2_L6 {h : R3 → ℂ} (hm : AEStronglyMeasurable h volume)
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
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit
open scoped ENNReal NNReal BigOperators ContDiff
lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0)]
  · rw [integral_undef hf, ENNReal.ofReal_zero]; exact bot_le
lemma schwartz_fourierInv_fourier (g : SchwartzMap R3 ℂ) :
    fourierInv (fourier g : SchwartzMap R3 ℂ) = g :=
  FourierTransform.fourierInv_fourier_eq g
lemma ofReal_abs_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ENNReal.ofReal |∫ a, f a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |f a| ∂μ := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_integral_le_lintegral_ofReal fun _ => abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
lemma ofReal_norm_integral_le_lintegral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) :
    ENNReal.ofReal ‖∫ a, f a ∂μ‖ ≤ ∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ :=
  (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)).trans
    (ofReal_integral_le_lintegral_ofReal fun _ => norm_nonneg _)
lemma fourier_schwartz_sub (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier ((f - g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = fourier (f : R3 → ℂ) ξ - fourier (g : R3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (f - g)) ξ = _
  rw [map_sub, SchwartzMap.sub_apply]; rfl
lemma fourier_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_gtS M hM f : R3 → ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 → ℂ) ξ := by
  unfold P_gtS; rw [fourier_schwartz_sub, fourier_P_leS]; push_cast; ring
lemma P_leS_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_leS M hM (f + g) = P_leS M hM f + P_leS M hM g := by
  refine SchwartzMap.ext fun x => ?_
  have hF : ∀ ξ : R3, fourier (P_leS M hM (f + g) : R3 → ℂ) ξ =
      fourier ((P_leS M hM f + P_leS M hM g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
    have hadd : ∀ a b : SchwartzMap R3 ℂ,
        fourier ((a + b : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = fourier (a : R3 → ℂ) ξ + fourier (b : R3 → ℂ) ξ := fun a b => by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
      change (SchwartzMap.fourierTransformCLM ℂ (a + b)) ξ = _
      rw [map_add, SchwartzMap.add_apply]; rfl
    rw [fourier_P_leS, hadd f g, hadd (P_leS M hM f) (P_leS M hM g), fourier_P_leS, fourier_P_leS]; ring
  have hL := congr_arg (fun h : SchwartzMap R3 ℂ => h x) (schwartz_fourierInv_fourier (P_leS M hM (f + g)))
  have hR := congr_arg (fun h : SchwartzMap R3 ℂ => h x) (schwartz_fourierInv_fourier (P_leS M hM f + P_leS M hM g))
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (fun h : R3 → ℂ => fourierInv h x) (funext hF)
lemma P_gtS_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_gtS M hM (f + g) = P_gtS M hM f + P_gtS M hM g := by
  unfold P_gtS; rw [P_leS_add]; abel
lemma P_gtS_sub {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_gtS M hM (f - g) = P_gtS M hM f - P_gtS M hM g := by
  have h := P_gtS_add hM (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm
noncomputable def schwartzMul (f g : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ (f : R3 → ℂ) g
lemma schwartzMul_apply (f g : SchwartzMap R3 ℂ) (x : R3) :
    (schwartzMul f g : R3 → ℂ) x = (f : R3 → ℂ) x * (g : R3 → ℂ) x := by
  change SchwartzMap.smulLeftCLM ℂ (f : R3 → ℂ) g x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]
noncomputable def schwartzConj (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ where
  toFun x := starRingEnd ℂ ((f : R3 → ℂ) x)
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, fun x => ?_⟩
    have hf_cd : ContDiffAt ℝ n (f : R3 → ℂ) x :=
      f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : iteratedFDeriv ℝ n (fun y => starRingEnd ℂ ((f : R3 → ℂ) y)) x =
        Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 → ℂ) x) :=
      Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hf_cd (by simp)
    rw [h2]
    have h3 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 → ℂ) x)‖ ≤
        ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (f : R3 → ℂ) x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    have h4 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    have h5 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 → ℂ) x)‖ ≤
        ‖iteratedFDeriv ℝ n (f : R3 → ℂ) x‖ := h3.trans (mul_le_of_le_one_left (norm_nonneg _) h4)
    exact (mul_le_mul_of_nonneg_left h5 (pow_nonneg (norm_nonneg x) k)).trans (hC x)
noncomputable def schwartzQuintic (us : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  let sq := schwartzMul us (schwartzConj us)
  schwartzMul (schwartzMul sq sq) us
lemma schwartzQuintic_apply (us : SchwartzMap R3 ℂ) (x : R3) :
    (schwartzQuintic us : R3 → ℂ) x = ((‖(us : R3 → ℂ) x‖ ^ 4 : ℝ) : ℂ) * (us : R3 → ℂ) x := by
  dsimp only [schwartzQuintic]
  rw [schwartzMul_apply, schwartzMul_apply, schwartzMul_apply]
  change (((us : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x)) *
    ((us : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x))) * (us : R3 → ℂ) x = _
  have hmc : (us : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x) = ((‖(us : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmc, ← Complex.ofReal_mul]
  congr 2; ring
lemma P_gtS_L2_le_grad {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_gtS M hM f : R3 → ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 * π * M)⁻¹ * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : ∫ x : R3, ‖(P_gtS M hM f : R3 → ℂ) x‖ ^ 2 ≤
      (2 * π * M)⁻¹ ^ 2 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
    rw [plancherel_L2 (P_gtS M hM f)]
    have hkin := plancherel_kinetic_exact f
    have hint_j : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
      simpa [schwartzPdc_apply] using ((schwartzPdc j f).memLp 2 volume).norm.integrable_sq
    rw [integral_finset_sum Finset.univ fun j _ => hint_j j] at hkin
    have hle : ∫ ξ : R3, ‖fourier (P_gtS M hM f : R3 → ℂ) ξ‖ ^ 2 ≤
        M⁻¹ ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      have hiL : Integrable (fun ξ : R3 => ‖fourier (P_gtS M hM f : R3 → ℂ) ξ‖ ^ 2) volume := by
        have := ((fourier (P_gtS M hM f)).memLp 2 volume).norm.integrable_sq
        simpa [SchwartzMap.fourier_coe] using this
      refine integral_mono hiL ((freq_kin_integrable f).const_mul (M⁻¹ ^ 2)) fun ξ => ?_
      rw [fourier_P_gtS hM f ξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
      by_cases hleM : ‖ξ‖ ≤ M
      · have h1 : ‖M⁻¹ • ξ‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_iff₀ hM]; linarith
        rw [φBump_eq_one h1, sub_self, zero_pow two_ne_zero, zero_mul]
        positivity
      · push Not at hleM
        have h01 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
          have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
        have hM2 : 1 ≤ M⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
          rw [← mul_pow, inv_mul_eq_div, one_le_sq_iff_one_le_abs, abs_of_pos (div_pos (hM.trans hleM) hM),
            one_le_div hM]
          exact hleM.le
        calc (1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2
            ≤ 1 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
          _ ≤ (M⁻¹ ^ 2 * ‖ξ‖ ^ 2) * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
          _ = M⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2) := by ring
    refine hle.trans_eq ?_
    have hpi : 4 * π ^ 2 ≠ 0 := by positivity
    have hkin' : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 → ℂ) ξ‖ ^ 2 =
        (4 * π ^ 2)⁻¹ * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 := by
      field_simp [hpi]; linarith
    rw [hkin']; field_simp [Real.pi_pos.ne', hM.ne']; ring
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
end OMA.KV_FLIM_H3

namespace OMA.FLIMH1
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian

noncomputable def g2 (g : R3 → ℂ) (x : R3) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ g x (e3 j)‖ ^ 2

lemma g2_nonneg (g : R3 → ℂ) (x : R3) : 0 ≤ g2 g x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma g2_integrable (f : SchwartzMap R3 ℂ) : Integrable (g2 (f : R3 → ℂ)) volume := by
  unfold g2
  refine integrable_finset_sum Finset.univ fun j _ => ?_
  simpa [schwartzPdc_apply] using ((schwartzPdc j f).memLp 2 volume).norm.integrable_sq

lemma g2_add_le (f g : SchwartzMap R3 ℂ) (x : R3) :
    g2 (fun y => (f : R3 → ℂ) y + (g : R3 → ℂ) y) x ≤ 2 * g2 (f : R3 → ℂ) x + 2 * g2 (g : R3 → ℂ) x := by
  unfold g2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd : fderiv ℝ (fun y => (f : R3 → ℂ) y + (g : R3 → ℂ) y) x (e3 j) =
      fderiv ℝ (f : R3 → ℂ) x (e3 j) + fderiv ℝ (g : R3 → ℂ) x (e3 j) := by
    rw [fderiv_fun_add ((f.smooth 2).differentiable (by norm_num) x) ((g.smooth 2).differentiable (by norm_num) x)]
    rfl
  rw [hd]
  have htri : ‖fderiv ℝ (f : R3 → ℂ) x (e3 j) + fderiv ℝ (g : R3 → ℂ) x (e3 j)‖ ≤
      ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ + ‖fderiv ℝ (g : R3 → ℂ) x (e3 j)‖ := norm_add_le _ _
  nlinarith [sq_nonneg (‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ - ‖fderiv ℝ (g : R3 → ℂ) x (e3 j)‖),
    norm_nonneg (fderiv ℝ (f : R3 → ℂ) x (e3 j) + fderiv ℝ (g : R3 → ℂ) x (e3 j))]

lemma g2_P_leS_le (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, g2 (P_leS M hM f : R3 → ℂ) x ≤ ∫ x : R3, g2 (f : R3 → ℂ) x := by
  unfold g2
  rw [plancherel_kinetic_exact (P_leS M hM f), plancherel_kinetic_exact f]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (freq_kin_integrable (P_leS M hM f)) (freq_kin_integrable f) fun ξ => ?_
  rw [fourier_P_leS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), mul_pow]
  have hle1 : φBump (M⁻¹ • ξ) ^ 2 ≤ 1 := by
    have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hle1) (sq_nonneg _)

lemma g2_P_gtS_le (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, g2 (P_gtS M hM f : R3 → ℂ) x ≤ ∫ x : R3, g2 (f : R3 → ℂ) x := by
  unfold g2
  rw [plancherel_kinetic_exact (P_gtS M hM f), plancherel_kinetic_exact f]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (freq_kin_integrable (P_gtS M hM f)) (freq_kin_integrable f) fun ξ => ?_
  rw [OMA.KV_FLIM_H3.fourier_P_gtS, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _)), mul_pow]
  have hle1 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
    have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hle1) (sq_nonneg _)

lemma energy_eq_split (f : SchwartzMap R3 ℂ) :
    energy (f : R3 → ℂ) = (1 / 2) * (∫ x : R3, g2 (f : R3 → ℂ) x) + (1 / 6) * (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6) := by
  unfold energy g2
  have h1 : Integrable (fun x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2) volume :=
    (g2_integrable f).const_mul _
  have h2 : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(f : R3 → ℂ) x‖ ^ 6) volume :=
    (OMA.Energy3D.schwartz_integrable_pow f 6 (by norm_num)).const_mul _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

noncomputable def pd (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)
noncomputable def pdc (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)
noncomputable def rho (u : R3 → ℂ) (x : R3) : ℝ := ‖u x‖ ^ 2
noncomputable def mom (u : R3 → ℂ) (j : Fin 3) (x : R3) : ℝ := (starRingEnd ℂ (u x) * pdc j u x).im
noncomputable def stressTensor (u : R3 → ℂ) (j k : Fin 3) (x : R3) : ℝ :=
  (1 / 2) * pd j (pd k (rho u)) x - 2 * (starRingEnd ℂ (pdc j u x) * pdc k u x).re
noncomputable def quintic (u : R3 → ℂ) (x : R3) : ℂ := ((‖u x‖ ^ 4 : ℝ) : ℂ) * u x

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
    HasCompactSupport (fun x => fderiv ℝ f x v) :=
  (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (v : R3) :
    ContDiff ℝ n (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

lemma contDiff_infty_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 → F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pd_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
  simp only [pd, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

lemma pd_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y - g y) x = pd j f x - pd j g x := by
  simp only [pd, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

lemma pd_const_mul {f : R3 → ℝ} {x : R3} (c : ℝ) (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    pd j (fun y => c * f y) x = c * pd j f x := by
  simp only [pd, fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma pd_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd j (fun y => f y * g y) x = pd j f x * g x + f x * pd j g x := by
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [pd, h, add_apply, smul_apply, smul_eq_mul]; ring

lemma pd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ} {x : R3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    pd j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd j (f i) x := by
  simp only [pd, fderiv_fun_sum hf, sum_apply]

lemma pd_swap {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    pd j (pd k f) x = pd k (pd j f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3, pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (e3 a) (e3 b) := fun a b => by
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x =
        (ContinuousLinearMap.apply ℝ ℝ (e3 b)).comp (fderiv ℝ (fderiv ℝ f) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (e3 b)).hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x (e3 a) = _
    rw [hcomp]; rfl
  rw [h1 j k, h1 k j, hsym.eq (e3 j) (e3 k)]

lemma pdc_swap {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (j k : Fin 3) :
    pdc j (pdc k f) x = pdc k (pdc j f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : ∀ a b : Fin 3, pdc a (pdc b f) x = fderiv ℝ (fderiv ℝ f) x (e3 a) (e3 b) := fun a b => by
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hcomp : fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x =
        (ContinuousLinearMap.apply ℝ ℂ (e3 b)).comp (fderiv ℝ (fderiv ℝ f) x) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e3 b)).hasFDerivAt.comp x hfd_at.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (e3 b)) x (e3 a) = _
    rw [hcomp]; rfl
  rw [h1 j k, h1 k j, hsym.eq (e3 j) (e3 k)]

lemma laplacian_eq_sum_pdc {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Δ u x = ∑ j : Fin 3, pdc j (pdc j u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hcomp : fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hfd_u.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j) = fderiv ℝ (fun y => fderiv ℝ u y (e3 j)) x (e3 j)
  rw [hcomp]; rfl

lemma pd_translate {f : R3 → ℝ} {x y : R3} (hf : DifferentiableAt ℝ f (x - y)) (k : Fin 3) :
    pd k (fun z => f (z - y)) x = pd k f (x - y) := by
  have hcomp : fderiv ℝ (fun z => f (z - y)) x = (fderiv ℝ f (x - y)).comp (ContinuousLinearMap.id ℝ R3) :=
    (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv
  change fderiv ℝ (fun z => f (z - y)) x (e3 k) = _; rw [hcomp]; rfl

lemma pd_sub_right {f : R3 → ℝ} {x y : R3} (hf : DifferentiableAt ℝ f (x - y)) (k : Fin 3) :
    pd k (fun z => f (x - z)) y = - pd k f (x - y) := by
  have h1 : HasFDerivAt (fun z : R3 => x - z) (0 - ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  rw [zero_sub] at h1
  have hcomp : HasFDerivAt (fun z : R3 => f (x - z)) ((fderiv ℝ f (x - y)).comp (-ContinuousLinearMap.id ℝ R3)) y :=
    hf.hasFDerivAt.comp y h1
  change fderiv ℝ (fun z => f (x - z)) y (e3 k) = _; rw [hcomp.fderiv]; simp [pd]

lemma pdc_sub_right {f : R3 → ℂ} {x y : R3} (hf : DifferentiableAt ℝ f (x - y)) (k : Fin 3) :
    pdc k (fun z => f (x - z)) y = - pdc k f (x - y) := by
  have h1 : HasFDerivAt (fun z : R3 => x - z) (0 - ContinuousLinearMap.id ℝ R3) y :=
    (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  rw [zero_sub] at h1
  have hcomp : HasFDerivAt (fun z : R3 => f (x - z)) ((fderiv ℝ f (x - y)).comp (-ContinuousLinearMap.id ℝ R3)) y :=
    hf.hasFDerivAt.comp y h1
  change fderiv ℝ (fun z => f (x - z)) y (e3 k) = _; rw [hcomp.fderiv]; simp [pdc]

lemma ibp_line_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (x₀ : R3) :
    ∫ s : ℝ, g (x₀ + s • e3 j) * pd j f (x₀ + s • e3 j) =
      - ∫ s : ℝ, pd j g (x₀ + s • e3 j) * f (x₀ + s • e3 j) := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hline_at : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x₀ + r • e3 j) (e3 j) s := fun s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x₀
  have hcont_line : Continuous (fun s : ℝ => x₀ + s • e3 j) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsupp_slice : ∀ {φ : R3 → ℝ}, HasCompactSupport φ →
      HasCompactSupport (fun s : ℝ => φ (x₀ + s • e3 j)) := fun {φ} hφ => by
    obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
    intro s hs
    have hleR : ‖x₀ + s • e3 j‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (subset_tsupport φ hs)
    have habs : |s| ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := by
      have hne3 : ‖e3 j‖ = 1 := by simp [e3]
      have h1 : |s| = ‖s • e3 j‖ := by rw [norm_smul, Real.norm_eq_abs, hne3, mul_one]
      calc |s| = ‖(x₀ + s • e3 j) - x₀‖ := by rw [h1]; congr 1; abel
        _ ≤ ‖x₀ + s • e3 j‖ + ‖x₀‖ := norm_sub_le _ _
    exact abs_le.mp (by linarith [le_max_left R 0])
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ => (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (fun s _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline_at s))
    (((hg.continuous.comp hcont_line).mul (hdf_cont.comp hcont_line)).integrable_of_hasCompactSupport (hsupp_slice hg_supp).mul_right)
    (((hdg_cont.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport (hsupp_slice hdg_supp).mul_right)
    (((hg.continuous.comp hcont_line).mul (hf.continuous.comp hcont_line)).integrable_of_hasCompactSupport (hsupp_slice hg_supp).mul_right)

lemma ibp_coord_real {g f : R3 → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pd j f x = - ∫ x : R3, pd j g x * f x := by
  have hdg_cont : Continuous (pd j g) := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf_cont : Continuous (pd j f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg_supp : HasCompactSupport (pd j g) := hasCompactSupport_fderiv_apply hg_supp (e3 j)
  have hint_lhs : Integrable (fun x : R3 => g x * pd j f x) volume :=
    (hg.continuous.mul hdf_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_rhs : Integrable (fun x : R3 => pd j g x * f x) volume :=
    (hdg_cont.mul hf.continuous).integrable_of_hasCompactSupport hdg_supp.mul_right
  let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hrewrite : ∀ (F : R3 → ℝ), Integrable F volume →
      ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, F (e_j.symm (s, y)) := fun F hF => by
    rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
    exact integral_prod_symm _ ((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF)
  rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hslice : ∀ s : ℝ, e_j.symm (s, y) = e_j.symm (0, y) + s • e3 j := fun s => by
    ext i
    dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [e3]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp [e3, Fin.succAbove_ne]
  have hL : (fun s : ℝ => g (e_j.symm (s, y)) * pd j f (e_j.symm (s, y))) =
      fun s => g (e_j.symm (0, y) + s • e3 j) * pd j f (e_j.symm (0, y) + s • e3 j) :=
    funext fun s => by rw [hslice s]
  have hR : (fun s : ℝ => pd j g (e_j.symm (s, y)) * f (e_j.symm (s, y))) =
      fun s => pd j g (e_j.symm (0, y) + s • e3 j) * f (e_j.symm (0, y) + s • e3 j) :=
    funext fun s => by rw [hslice s]
  dsimp only; rw [hL, hR]
  exact ibp_line_real hg hg_supp hf j (e_j.symm (0, y))

lemma ibp_coord_complex {g f : R3 → ℂ} (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    ∫ x : R3, g x * pdc j f x = - ∫ x : R3, pdc j g x * f x := by
  have hre : ∀ (h : R3 → ℂ), ContDiff ℝ 1 h → ∀ x, (pdc j h x).re = pd j (fun y => (h y).re) x := fun h hh x => by
    have hcomp := (Complex.reCLM.hasFDerivAt.comp x (hh.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ h x (e3 j)).re = fderiv ℝ (Complex.reCLM ∘ h) x (e3 j)
    rw [hcomp]; rfl
  have him : ∀ (h : R3 → ℂ), ContDiff ℝ 1 h → ∀ x, (pdc j h x).im = pd j (fun y => (h y).im) x := fun h hh x => by
    have hcomp := (Complex.imCLM.hasFDerivAt.comp x (hh.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ h x (e3 j)).im = fderiv ℝ (Complex.imCLM ∘ h) x (e3 j)
    rw [hcomp]; rfl
  have hg_re : ContDiff ℝ 1 (fun x => (g x).re) := Complex.reCLM.contDiff.comp hg
  have hg_im : ContDiff ℝ 1 (fun x => (g x).im) := Complex.imCLM.contDiff.comp hg
  have hf_re : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hf_im : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hs_re : HasCompactSupport (fun x => (g x).re) := hg_supp.comp_left Complex.zero_re
  have hs_im : HasCompactSupport (fun x => (g x).im) := hg_supp.comp_left Complex.zero_im
  have hint_l : Integrable (fun x : R3 => g x * pdc j f x) volume :=
    (hg.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hint_r : Integrable (fun x : R3 => pdc j g x * f x) volume :=
    (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hg_supp (e3 j)).mul_right
  have hI : ∀ (F G : R3 → ℝ), ContDiff ℝ 1 F → HasCompactSupport F → ContDiff ℝ 1 G →
      Integrable (fun x => F x * pd j G x) volume ∧ Integrable (fun x => pd j F x * G x) volume := fun F G hF hsF hG =>
    ⟨(hF.continuous.mul ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hsF.mul_right,
     (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hG.continuous).integrable_of_hasCompactSupport
       (hasCompactSupport_fderiv_apply hsF (e3 j)).mul_right⟩
  apply Complex.ext
  · rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_l, ← Complex.reCLM.integral_comp_comm hint_r]
    simp only [Complex.reCLM_apply, Complex.mul_re, hre g hg, him g hg, hre f hf, him f hf]
    rw [integral_sub (hI _ _ hg_re hs_re hf_re).1 (hI _ _ hg_im hs_im hf_im).1,
      integral_sub (hI _ _ hg_re hs_re hf_re).2 (hI _ _ hg_im hs_im hf_im).2,
      ibp_coord_real hg_re hs_re hf_re j, ibp_coord_real hg_im hs_im hf_im j]; ring
  · rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint_l, ← Complex.imCLM.integral_comp_comm hint_r]
    simp only [Complex.imCLM_apply, Complex.mul_im, hre g hg, him g hg, hre f hf, him f hf]
    rw [integral_add (hI _ _ hg_re hs_re hf_im).1 (hI _ _ hg_im hs_im hf_re).1,
      integral_add (hI _ _ hg_re hs_re hf_im).2 (hI _ _ hg_im hs_im hf_re).2,
      ibp_coord_real hg_re hs_re hf_im j, ibp_coord_real hg_im hs_im hf_re j]; ring

lemma ibp_coord_real_3 {φ h : R3 → ℝ} (hφ : ContDiff ℝ 3 φ) (hφ_supp : HasCompactSupport φ)
    (hh : ContDiff ℝ 3 h) (j k : Fin 3) :
    ∫ x : R3, φ x * pd k (pd j (pd k h)) x = - ∫ x : R3, pd k (pd j (pd k φ)) x * h x := by
  have hφ1 : ContDiff ℝ 2 (pd k φ) := contDiff_fderiv_apply (n := 2) hφ (e3 k)
  have hφ2 : ContDiff ℝ 1 (pd j (pd k φ)) := contDiff_fderiv_apply (n := 1) hφ1 (e3 j)
  have hh1 : ContDiff ℝ 2 (pd k h) := contDiff_fderiv_apply (n := 2) hh (e3 k)
  have hh2 : ContDiff ℝ 1 (pd j (pd k h)) := contDiff_fderiv_apply (n := 1) hh1 (e3 j)
  have hs1 : HasCompactSupport (pd k φ) := hasCompactSupport_fderiv_apply hφ_supp (e3 k)
  have hs2 : HasCompactSupport (pd j (pd k φ)) := hasCompactSupport_fderiv_apply hs1 (e3 j)
  rw [ibp_coord_real (hφ.of_le (by norm_num)) hφ_supp hh2 k,
    ibp_coord_real (hφ1.of_le (by norm_num)) hs1 (hh1.of_le (by norm_num)) j,
    ibp_coord_real hφ2 hs2 (hh.of_le (by norm_num)) k]; ring

lemma pd3_mul {f g : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (j k m : Fin 3) (x : R3) :
    pd m (pd k (pd j (fun y => f y * g y))) x =
      f x * pd m (pd k (pd j g)) x +
      (pd m f x * pd k (pd j g) x + pd k f x * pd m (pd j g) x + pd j f x * pd m (pd k g) x +
       pd m (pd k f) x * pd j g x + pd m (pd j f) x * pd k g x + pd k (pd j f) x * pd m g x +
       pd m (pd k (pd j f)) x * g x) := by
  have hf1 : ∀ a, ContDiff ℝ 2 (pd a f) := fun a => contDiff_fderiv_apply (n := 2) hf (e3 a)
  have hg1 : ∀ a, ContDiff ℝ 2 (pd a g) := fun a => contDiff_fderiv_apply (n := 2) hg (e3 a)
  have hf2 : ∀ a b, ContDiff ℝ 1 (pd b (pd a f)) := fun a b => contDiff_fderiv_apply (n := 1) (hf1 a) (e3 b)
  have hg2 : ∀ a b, ContDiff ℝ 1 (pd b (pd a g)) := fun a b => contDiff_fderiv_apply (n := 1) (hg1 a) (e3 b)
  have h1 : pd j (fun y => f y * g y) = fun y => pd j f y * g y + f y * pd j g y :=
    funext fun y => pd_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) j
  have h2 : pd k (pd j (fun y => f y * g y)) = fun y =>
      (pd k (pd j f) y * g y + pd j f y * pd k g y) + (pd k f y * pd j g y + f y * pd k (pd j g) y) := by
    ext y; rw [h1]
    have ha1 := (hf1 j).differentiable (by norm_num) y
    have ha2 := hg.differentiable (by norm_num) y
    have hb1 := hf.differentiable (by norm_num) y
    have hb2 := (hg1 j).differentiable (by norm_num) y
    rw [pd_add (show DifferentiableAt ℝ (fun z => pd j f z * g z) y from ha1.mul ha2)
        (show DifferentiableAt ℝ (fun z => f z * pd j g z) y from hb1.mul hb2) k,
      pd_mul ha1 ha2 k, pd_mul hb1 hb2 k]
  rw [h2]
  have d_f := hf.differentiable (by norm_num) x
  have d_g := hg.differentiable (by norm_num) x
  have d_fj := (hf1 j).differentiable (by norm_num) x
  have d_fk := (hf1 k).differentiable (by norm_num) x
  have d_gj := (hg1 j).differentiable (by norm_num) x
  have d_gk := (hg1 k).differentiable (by norm_num) x
  have d_fkj := (hf2 j k).differentiable (by simp) x
  have d_gkj := (hg2 j k).differentiable (by simp) x
  have dm1 : DifferentiableAt ℝ (fun y => pd k (pd j f) y * g y) x := d_fkj.mul d_g
  have dm2 : DifferentiableAt ℝ (fun y => pd j f y * pd k g y) x := d_fj.mul d_gk
  have dm3 : DifferentiableAt ℝ (fun y => pd k f y * pd j g y) x := d_fk.mul d_gj
  have dm4 : DifferentiableAt ℝ (fun y => f y * pd k (pd j g) y) x := d_f.mul d_gkj
  rw [pd_add (show DifferentiableAt ℝ (fun y => pd k (pd j f) y * g y + pd j f y * pd k g y) x from dm1.add dm2)
      (show DifferentiableAt ℝ (fun y => pd k f y * pd j g y + f y * pd k (pd j g) y) x from dm3.add dm4) m,
    pd_add dm1 dm2 m, pd_add dm3 dm4 m,
    pd_mul d_fkj d_g m, pd_mul d_fj d_gk m, pd_mul d_fk d_gj m, pd_mul d_f d_gkj m]; ring

/- Smooth radial cutoff χ_R -/

noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ := cutoffBump (R⁻¹ • x)
lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ ∞ (cutoffFun R) :=
  (cutoffBump.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul R⁻¹)
lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one
lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) : cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]; exact hx
lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) : cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, le_inv_mul_iff₀ hR]; linarith
lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx; simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt; exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma pd_cutoffFun_eq {R : ℝ} (j : Fin 3) (x : R3) :
    pd j (cutoffFun R) x = R⁻¹ * pd j cutoffBump (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x := (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := ((cutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : R3 => cutoffBump (R⁻¹ • y)) _ x := h2.comp x h1
  change fderiv ℝ (fun y => cutoffBump (R⁻¹ • y)) x (e3 j) = _
  rw [hcomp.fderiv]; simp [pd, map_smul, smul_eq_mul]

lemma pd2_cutoffFun_eq {R : ℝ} (j k : Fin 3) (x : R3) :
    pd k (pd j (cutoffFun R)) x = R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • x) := by
  have hfun : pd j (cutoffFun R) = fun y => R⁻¹ * pd j cutoffBump (R⁻¹ • y) := funext (pd_cutoffFun_eq j)
  rw [hfun]
  have hcd := contDiff_infty_fderiv_apply (cutoffBump.contDiff (n := (⊤ : ℕ∞))) (e3 j)
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x := (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := (hcd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : R3 => R⁻¹ * pd j cutoffBump (R⁻¹ • y)) _ x := (h2.comp x h1).const_mul R⁻¹
  change fderiv ℝ (fun y => R⁻¹ * pd j cutoffBump (R⁻¹ • y)) x (e3 k) = _
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pd]
  ring_nf; rfl

lemma pd3_cutoffFun_eq {R : ℝ} (j k m : Fin 3) (x : R3) :
    pd m (pd k (pd j (cutoffFun R))) x = R⁻¹ ^ 3 * pd m (pd k (pd j cutoffBump)) (R⁻¹ • x) := by
  have hfun : pd k (pd j (cutoffFun R)) = fun y => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y) := funext (pd2_cutoffFun_eq j k)
  rw [hfun]
  have hcd := contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (cutoffBump.contDiff (n := (⊤ : ℕ∞))) (e3 j)) (e3 k)
  have h1 : HasFDerivAt (fun y : R3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ R3) x := (hasFDerivAt_id x).const_smul R⁻¹
  have h2 := (hcd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : R3 => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y)) _ x := (h2.comp x h1).const_mul (R⁻¹ ^ 2)
  change fderiv ℝ (fun y => R⁻¹ ^ 2 * pd k (pd j cutoffBump) (R⁻¹ • y)) x (e3 m) = _
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pd]
  ring_nf; rfl

lemma cutoffFun_pd_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j k m : Fin 3) (x : R3),
      |pd j (cutoffFun R) x| ≤ M / R ∧
      |pd k (pd j (cutoffFun R)) x| ≤ M / R ^ 2 ∧
      |pd m (pd k (pd j (cutoffFun R))) x| ≤ M / R ^ 3 := by
  have hχ : ContDiff ℝ ∞ cutoffBump := cutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hb1 : ∀ j : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd j cutoffBump y| ≤ C := fun j => by
    obtain ⟨C, hC⟩ := (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)).exists_bound_of_continuous
      (contDiff_infty_fderiv_apply hχ (e3 j)).continuous
    exact ⟨C, fun y => by unfold pd; simpa [Real.norm_eq_abs] using hC y⟩
  have hb2 : ∀ j k : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd k (pd j cutoffBump) y| ≤ C := fun j k => by
    obtain ⟨C, hC⟩ := (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)) (e3 k)).exists_bound_of_continuous
      (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hχ (e3 j)) (e3 k)).continuous
    exact ⟨C, fun y => by unfold pd; simpa [Real.norm_eq_abs] using hC y⟩
  have hb3 : ∀ j k m : Fin 3, ∃ C : ℝ, ∀ y : R3, |pd m (pd k (pd j cutoffBump)) y| ≤ C := fun j k m => by
    obtain ⟨C, hC⟩ := (hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply
      (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport (e3 j)) (e3 k)) (e3 m)).exists_bound_of_continuous
      (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply hχ (e3 j)) (e3 k)) (e3 m)).continuous
    exact ⟨C, fun y => by unfold pd; simpa [Real.norm_eq_abs] using hC y⟩
  choose C1 hC1 using hb1; choose C2 hC2 using hb2; choose C3 hC3 using hb3
  let M : ℝ := 1 + (∑ j : Fin 3, max (C1 j) 0) + (∑ j : Fin 3, ∑ k : Fin 3, max (C2 j k) 0) +
    ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, max (C3 j k m) 0
  have hs1 : 0 ≤ ∑ j : Fin 3, max (C1 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hs2 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, max (C2 j k) 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hs3 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, max (C3 j k m) 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨M, by linarith, fun R hR j k m x => ?_⟩
  have h1 : C1 j ≤ M := by
    have := Finset.single_le_sum (fun a _ => le_max_right (C1 a) 0) (Finset.mem_univ j)
    linarith [le_max_left (C1 j) 0]
  have h2 : C2 j k ≤ M := by
    have ha := Finset.single_le_sum (f := fun b : Fin 3 => max (C2 j b) 0) (fun b _ => le_max_right (C2 j b) 0) (Finset.mem_univ k)
    have hb := Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, max (C2 a b) 0)
      (fun a _ => Finset.sum_nonneg fun b _ => le_max_right (C2 a b) 0) (Finset.mem_univ j)
    linarith [le_max_left (C2 j k) 0]
  have h3 : C3 j k m ≤ M := by
    have ha := Finset.single_le_sum (f := fun c : Fin 3 => max (C3 j k c) 0) (fun c _ => le_max_right (C3 j k c) 0) (Finset.mem_univ m)
    have hb := Finset.single_le_sum (f := fun b : Fin 3 => ∑ c : Fin 3, max (C3 j b c) 0)
      (fun b _ => Finset.sum_nonneg fun c _ => le_max_right (C3 j b c) 0) (Finset.mem_univ k)
    have hc := Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, ∑ c : Fin 3, max (C3 a b c) 0)
      (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => le_max_right (C3 a b c) 0) (Finset.mem_univ j)
    linarith [le_max_left (C3 j k m) 0]
  refine ⟨?_, ?_, ?_⟩
  · rw [pd_cutoffFun_eq, abs_mul, abs_inv, abs_of_pos hR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC1 j _).trans h1) (inv_nonneg.mpr hR.le)
  · rw [pd2_cutoffFun_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hR, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((hC2 j k _).trans h2) (pow_nonneg (inv_nonneg.mpr hR.le) 2)
  · rw [pd3_cutoffFun_eq, abs_mul, abs_pow, abs_inv, abs_of_pos hR, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((hC3 j k m _).trans h3) (pow_nonneg (inv_nonneg.mpr hR.le) 3)

lemma pd_cutoff_zero {R : ℝ} (hR : 0 < R) (j k m : Fin 3) {x : R3} (hx : 2 * R < ‖x‖) :
    pd j (cutoffFun R) x = 0 ∧ pd k (pd j (cutoffFun R)) x = 0 ∧ pd m (pd k (pd j (cutoffFun R))) x = 0 := by
  have hev0 : cutoffFun R =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
      (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hx]))
      fun y hy => cutoffFun_eq_zero_of_le_norm hR (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
  have hev1 : pd j (cutoffFun R) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev0.eventuallyEq_nhds] with y hy
    change fderiv ℝ (cutoffFun R) y (e3 j) = 0; rw [hy.fderiv_eq]; simp
  have hev2 : pd k (pd j (cutoffFun R)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hev1.eventuallyEq_nhds] with y hy
    change fderiv ℝ (pd j (cutoffFun R)) y (e3 k) = 0; rw [hy.fderiv_eq]; simp
  have h3 : pd m (pd k (pd j (cutoffFun R))) x = 0 := by
    change fderiv ℝ (pd k (pd j (cutoffFun R))) x (e3 m) = 0; rw [hev2.fderiv_eq]; simp
  exact ⟨hev1.self_of_nhds, hev2.self_of_nhds, h3⟩

lemma continuousOn_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F : ℝ → E → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0) :
    ContinuousOn (fun t => ∫ x : E, F t x ∂μ) (Icc (-l) l) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK_comp).exists_bound_of_continuousOn
    (hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  refine MeasureTheory.continuousOn_of_dominated (bound := Set.indicator K (fun _ => max M 0)) ?_ ?_
    ((integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas) ?_
  · intro t ht
    exact (continuousOn_univ.mp (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, mem_univ x⟩))).aestronglyMeasurable
  · intro t ht; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]; exact (hM (t, x) ⟨ht, hx⟩).trans (le_max_left M 0)
    · simp only [Set.indicator_of_notMem hx, hsupp t ht x hx, norm_zero, le_refl]
  · refine Eventually.of_forall fun x =>
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ x⟩)

lemma hasDerivAt_integral_compact {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  let δ : ℝ := min (t - (-l)) (l - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) two_pos
  have hball_sub : Metric.ball t δ ⊆ Ioo (-l) l := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hcb_sub : Metric.closedBall t δ ⊆ Icc (-l) l := fun τ hτ => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    have h1 : δ ≤ (t - (-l)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (l - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t δ).prod hK_comp).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hcb_sub (subset_univ _)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (F := F) (F' := F') (bound := Set.indicator K (fun _ => max M 0)) ?_ ?_ ?_ ?_
    ((integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas) ?_).2
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun τ hτ =>
      (continuousOn_univ.mp (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨Ioo_subset_Icc_self (hball_sub hτ), mem_univ x⟩))).aestronglyMeasurable
  · have hc : Continuous (F t) := continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    refine ((integrableOn_const (C := max M0 0) (hs := hK_fin)).integrable_indicator hK_meas).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]; exact (hM0 x hx).trans (le_max_left M0 0)
    · simp only [Set.indicator_of_notMem hx, (hsupp t (Ioo_subset_Icc_self ht) x hx).1, norm_zero, le_refl]
  · exact (continuousOn_univ.mp (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩))).aestronglyMeasurable
  · refine Eventually.of_forall fun x τ hτ => ?_
    have hτ_cb : τ ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hτ
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]; exact (hM (τ, x) ⟨hτ_cb, hx⟩).trans (le_max_left M 0)
    · simp only [Set.indicator_of_notMem hx, (hsupp τ (hcb_sub hτ_cb) x hx).2, norm_zero, le_refl]
  · exact Eventually.of_forall fun x τ hτ => hderiv τ (hball_sub hτ) x

lemma hasDerivAt_integral_compact_complex {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {l : ℝ} {K : Set E} (hK_comp : IsCompact K)
    (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ⊤)
    {F F' : ℝ → E → ℂ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ))
    (hsupp : ∀ t ∈ Icc (-l) l, ∀ x : E, x ∉ K → F t x = 0 ∧ F' t x = 0)
    (hderiv : ∀ t ∈ Ioo (-l) l, ∀ x : E, HasDerivAt (fun τ => F τ x) (F' t x) t)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ x : E, F τ x ∂μ) (∫ x : E, F' t x ∂μ) t := by
  have hre := hasDerivAt_integral_compact hK_comp hK_meas hK_fin
    (F := fun τ x => (F τ x).re) (F' := fun τ x => (F' τ x).re)
    (Complex.continuous_re.comp_continuousOn hF_cont) (Complex.continuous_re.comp_continuousOn hF'_cont)
    (fun τ hτ x hx => ⟨by rw [(hsupp τ hτ x hx).1]; rfl, by rw [(hsupp τ hτ x hx).2]; rfl⟩)
    (fun τ hτ x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hderiv τ hτ x)) ht
  have him := hasDerivAt_integral_compact hK_comp hK_meas hK_fin
    (F := fun τ x => (F τ x).im) (F' := fun τ x => (F' τ x).im)
    (Complex.continuous_im.comp_continuousOn hF_cont) (Complex.continuous_im.comp_continuousOn hF'_cont)
    (fun τ hτ x hx => ⟨by rw [(hsupp τ hτ x hx).1]; rfl, by rw [(hsupp τ hτ x hx).2]; rfl⟩)
    (fun τ hτ x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hderiv τ hτ x)) ht
  have hint_of : ∀ (G : ℝ → E → ℂ), ContinuousOn (Function.uncurry G) (Icc (-l) l ×ˢ univ) →
      (∀ τ ∈ Icc (-l) l, ∀ x, x ∉ K → G τ x = 0) → ∀ τ ∈ Icc (-l) l, Integrable (G τ) μ := fun G hGc hGs τ hτ => by
    have hc : Continuous (G τ) := continuousOn_univ.mp
      (hGc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hτ, mem_univ x⟩))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
    refine ((integrableOn_const (C := max M0 0) (hs := hK_fin)).integrable_indicator hK_meas).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]; exact (hM0 x hx).trans (le_max_left M0 0)
    · simp only [Set.indicator_of_notMem hx, hGs τ hτ x hx, norm_zero, le_refl]
  have heq : ∀ᶠ τ in 𝓝 t, (∫ x : E, F τ x ∂μ) = ((∫ x : E, (F τ x).re ∂μ : ℝ) : ℂ) + ((∫ x : E, (F τ x).im ∂μ : ℝ) : ℂ) * Complex.I := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have hi := hint_of F hF_cont (fun σ hσ x hx => (hsupp σ hσ x hx).1) τ (Ioo_subset_Icc_self hτ)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hi).symm
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
      simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hi).symm
  have hval : (∫ x : E, F' t x ∂μ) = ((∫ x : E, (F' t x).re ∂μ : ℝ) : ℂ) + ((∫ x : E, (F' t x).im ∂μ : ℝ) : ℂ) * Complex.I := by
    have hi := hint_of F' hF'_cont (fun σ hσ x hx => (hsupp σ hσ x hx).2) t (Ioo_subset_Icc_self ht)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hi).symm
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
      simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hi).symm
  rw [hval]
  have htot := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I)
  exact htot.congr_of_eventuallyEq heq

lemma sol_contDiffAt_open {l : ℝ} (s : LocalSchwartzSolution l) {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry s.u) (t, x) := by
  have hmem : Icc (-l) l ×ˢ (univ : Set R3) ∈ 𝓝 (t, x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (s.smooth (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).contDiffAt hmem

lemma contDiffOn_spatial_pdc {l : ℝ} (hl : 0 < l) {F : ℝ × R3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (Icc (-l) l ×ˢ univ)) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × R3 => pdc j (fun y => F (p.1, y)) p.2) (Icc (-l) l ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc (-l) l ×ˢ (univ : Set R3)) := (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have hclm := (hF.fderivWithin hud (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0 : ℝ), e3 j)))
  refine hclm.congr fun p hp => ?_
  have hline : HasFDerivWithinAt (fun y : R3 => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ R3) univ p.2 :=
    (hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun y : R3 => F (p.1, y))
      ((fderivWithin ℝ F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ R3)) p.2 := by
    rw [← hasFDerivWithinAt_univ]
    exact ((hF.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp p.2 hline
      (fun y _ => show (p.1, y) ∈ Icc (-l) l ×ˢ (univ : Set R3) from ⟨hp.1, mem_univ y⟩)
  change fderiv ℝ (fun y => F (p.1, y)) p.2 (e3 j) = _; rw [hcomp.fderiv]; rfl

lemma time_spatial_comm {F : ℝ × R3 → ℂ} {t : ℝ} {x : R3}
    (hF : ContDiffAt ℝ 2 F (t, x)) (j : Fin 3) :
    HasDerivAt (fun τ => pdc j (fun y => F (τ, y)) x)
      (pdc j (fun y => deriv (fun τ => F (τ, y)) t) x) t := by
  have hev : ∀ᶠ p : ℝ × R3 in 𝓝 (t, x), DifferentiableAt ℝ F p :=
    ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hfd_pdc : ∀ᶠ τ in 𝓝 t, pdc j (fun y => F (τ, y)) x = fderiv ℝ F (τ, x) (0, e3 j) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with τ hτ
    have hcomp : HasFDerivAt (fun y : R3 => F (τ, y)) _ x :=
      hτ.hasFDerivAt.comp x ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (fun y => F (τ, y)) x (e3 j) = _; rw [hcomp.fderiv]; rfl
  have hfd_dt : (fun y : R3 => deriv (fun τ => F (τ, y)) t) =ᶠ[𝓝 x] (fun y : R3 => fderiv ℝ F (t, y) (1, 0)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, x) := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hL : HasDerivAt (fun τ => fderiv ℝ F (τ, x) (0, e3 j)) (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, e3 j)) t := by
    simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), e3 j)).hasFDerivAt.comp (t, x)
      hfd_diff.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hR : pdc j (fun y => deriv (fun τ => F (τ, y)) t) x = fderiv ℝ (fderiv ℝ F) (t, x) (0, e3 j) (1, 0) := by
    change fderiv ℝ (fun y => deriv (fun τ => F (τ, y)) t) x (e3 j) = _
    rw [hfd_dt.fderiv_eq]
    have hcomp : HasFDerivAt (fun y : R3 => fderiv ℝ F (t, y) (1, 0)) _ x :=
      ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : R3))).hasFDerivAt.comp (t, x)
        hfd_diff.hasFDerivAt).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (fun y => fderiv ℝ F (t, y) (1, 0)) x (e3 j) = _; rw [hcomp.fderiv]; rfl
  rw [hR, ← (hF.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), (0 : R3)) ((0 : ℝ), e3 j)]
  exact hL.congr_of_eventuallyEq hfd_pdc

lemma pd_rho_eq {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) (k : Fin 3) (x : R3) :
    pd k (rho u) x = 2 * (starRingEnd ℂ (u x) * pdc k u x).re := by
  have hu_d := (hu.differentiable (by simp) x).hasFDerivAt
  have hfun : rho u = fun y => (u y).re ^ 2 + (u y).im ^ 2 := by
    ext y; rw [rho, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_d : HasFDerivAt (fun y => (u y).re ^ 2 + (u y).im ^ 2) _ x :=
    ((Complex.reCLM.hasFDerivAt.comp x hu_d).pow 2).add ((Complex.imCLM.hasFDerivAt.comp x hu_d).pow 2)
  change fderiv ℝ (rho u) x (e3 k) = _; rw [hfun, hsq_d.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, nsmul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Function.comp_apply, pdc]
  norm_num; ring

lemma pd_re_conj_mul {f g : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : Fin 3) (x : R3) :
    pd m (fun y => (starRingEnd ℂ (f y) * g y).re) x =
      (starRingEnd ℂ (pdc m f x) * g x + starRingEnd ℂ (f x) * pdc m g x).re := by
  have hre_d : HasFDerivAt (fun y => (starRingEnd ℂ (f y) * g y).re) _ x :=
    Complex.reCLM.hasFDerivAt.comp x
      ((Complex.conjCLE.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).mul
        (hg.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => (starRingEnd ℂ (f y) * g y).re) x (e3 m) = _
  rw [hre_d.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  change (starRingEnd ℂ (f x) * pdc m g x + g x * starRingEnd ℂ (pdc m f x)).re = _
  rw [mul_comm (g x), add_comm]

lemma pd_stressTensor_eq {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) (j k : Fin 3) (x : R3) :
    pd k (stressTensor u j k) x =
      (starRingEnd ℂ (u x) * pdc j (pdc k (pdc k u)) x -
       starRingEnd ℂ (pdc k (pdc k u) x) * pdc j u x).re := by
  have hdu : ∀ a, ContDiff ℝ ∞ (pdc a u) := fun a => contDiff_infty_fderiv_apply hu (e3 a)
  have hd2u : ∀ a b, ContDiff ℝ ∞ (pdc b (pdc a u)) := fun a b => contDiff_infty_fderiv_apply (hdu a) (e3 b)
  have hst : stressTensor u j k = fun y =>
      (starRingEnd ℂ (u y) * pdc j (pdc k u) y).re - (starRingEnd ℂ (pdc j u y) * pdc k u y).re := by
    ext y; dsimp only [stressTensor]
    rw [show pd k (rho u) = fun w => 2 * (starRingEnd ℂ (u w) * pdc k u w).re from funext (pd_rho_eq hu k)]
    have hd_re : DifferentiableAt ℝ (fun w => (starRingEnd ℂ (u w) * pdc k u w).re) y :=
      (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hdu k))).differentiable (by simp) y
    rw [pd_const_mul 2 hd_re j, pd_re_conj_mul hu (hdu k) j y, Complex.add_re]; ring
  rw [hst]
  have hd1 : DifferentiableAt ℝ (fun y => (starRingEnd ℂ (u y) * pdc j (pdc k u) y).re) x :=
    (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hu).mul (hd2u k j))).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y => (starRingEnd ℂ (pdc j u y) * pdc k u y).re) x :=
    (Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (hdu j)).mul (hdu k))).differentiable (by simp) x
  rw [pd_sub hd1 hd2 k, pd_re_conj_mul hu (hd2u k j) k x, pd_re_conj_mul (hdu j) (hdu k) k x,
    pdc_swap (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j,
    pdc_swap ((hdu k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j,
    Complex.add_re, Complex.add_re, Complex.sub_re]
  have hcs : ∀ a b : ℂ, (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := fun a b => by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hcs (pdc k u x), hcs (pdc j u x)]; ring

/- Joint continuity & exact time derivative for Schwartz convolutions against `LocalSchwartzSolution` -/

lemma schwartz_tail_small (K : SchwartzMap R3 ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ (∫ z in {z : R3 | R₀ < ‖z‖}, ‖(K : R3 → ℂ) z‖) ≤ ε ∧
      ∀ z : R3, R₀ < ‖z‖ → ‖(K : R3 → ℂ) z‖ ≤ ε := by
  obtain ⟨C1, hC1⟩ := K.decay' 1 0
  have hlim : Tendsto (fun n : ℕ => ∫ z : R3, {w : R3 | ((n : ℝ) + 1) < ‖w‖}.indicator (fun w => ‖(K : R3 → ℂ) w‖) z)
      atTop (𝓝 (∫ _z : R3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖(K : R3 → ℂ) z‖) ?_ K.integrable.norm ?_ ?_
    · intro n; exact K.integrable.norm.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const continuous_norm.measurable)
    · intro n; refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z)]
      by_cases hz : z ∈ {w : R3 | ((n : ℝ) + 1) < ‖w‖}
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]; exact norm_nonneg _
    · refine ae_of_all _ fun z => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hnot : z ∉ {w : R3 | ((n : ℝ) + 1) < ‖w‖} := by
        simp only [Set.mem_setOf_eq, not_lt]
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact (Set.indicator_of_notMem hnot _).symm
  rw [integral_zero] at hlim
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  obtain ⟨N2, hN2⟩ := exists_nat_gt (max C1 0 / ε)
  set N := max N1 N2
  refine ⟨(N : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) N], ?_, fun z hz => ?_⟩
  · have h1 := hN1 N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => norm_nonneg _) w),
      integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)] at h1
    exact h1.le
  · have hKz : ‖z‖ * ‖(K : R3 → ℂ) z‖ ≤ max C1 0 := by
      have h1 := hC1 z; rw [pow_one, norm_iteratedFDeriv_zero] at h1
      exact h1.trans (le_max_left _ _)
    have hz_pos : 0 < ‖z‖ := lt_trans (by positivity) hz
    have hgt : max C1 0 / ε < ‖z‖ := by
      have hN' : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N1 N2
      linarith
    have hmul : max C1 0 < ‖z‖ * ε := (div_lt_iff₀ hε).mp hgt
    nlinarith

lemma conv_continuousOn_of_L6 {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E)
    (K : SchwartzMap R3 ℂ) {F : ℝ → R3 → ℂ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ))
    (hF_bd : ∀ τ ∈ Icc (-l) l, ∀ y : R3, ‖F τ y‖ ≤ 1 + ‖s.u τ y‖ ^ 6) :
    ContinuousOn (fun p : ℝ × R3 => ∫ w : R3, (K : R3 → ℂ) (p.2 - w) * F p.1 w) (Icc (-l) l ×ˢ univ) := by
  have hu6_bd : ∀ τ ∈ Icc (-l) l, ∫ y : R3, ‖s.u τ y‖ ^ 6 ≤ 8 * E := fun τ hτ => by
    obtain ⟨f, hf⟩ := s.schwartz τ hτ
    have he := energy_eq_split f
    have hEt : energy (f : R3 → ℂ) ≤ (6 / 5) * E := by rw [← hf]; exact hE_bd τ hτ
    have hKnn : 0 ≤ ∫ x : R3, g2 (f : R3 → ℂ) x := integral_nonneg fun _ => g2_nonneg _ _
    rw [hf]; linarith
  have hrew : ∀ p : ℝ × R3, ∫ w : R3, (K : R3 → ℂ) (p.2 - w) * F p.1 w =
      ∫ z : R3, (K : R3 → ℂ) z * F p.1 (p.2 - z) := fun p => by
    have h1 := integral_sub_left_eq_self (fun w : R3 => (K : R3 → ℂ) (p.2 - w) * F p.1 w) volume p.2
    simpa only [sub_sub_cancel] using h1.symm
  simp_rw [hrew]
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  have hC_pos : (0 : ℝ) < 1 + 8 * E := by positivity
  obtain ⟨R₀, hR₀1, htail_int, htail_sup⟩ := schwartz_tail_small K (ε := ε / (6 * (1 + 8 * E))) (by positivity)
  set B : Set R3 := Metric.closedBall (0 : R3) R₀
  have hBm : MeasurableSet B := measurableSet_closedBall
  -- Tail integral bound uniformly for ALL `p ∈ Icc (-l) l ×ˢ univ`
  have htail_bd : ∀ p ∈ Icc (-l) l ×ˢ (univ : Set R3),
      ‖∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)‖ ≤ ε / 3 := fun p hp => by
    obtain ⟨f, hf⟩ := s.schwartz p.1 hp.1
    have hu6_shift : Integrable (fun z : R3 => ‖s.u p.1 (p.2 - z)‖ ^ 6) volume := by
      have hmp : MeasurePreserving (fun z : R3 => p.2 + (-z)) volume volume :=
        (measurePreserving_add_left (volume : Measure R3) p.2).comp (Measure.measurePreserving_neg (volume : Measure R3))
      have h1 : Integrable (fun w : R3 => ‖s.u p.1 w‖ ^ 6) volume := by
        rw [hf]; exact OMA.Energy3D.schwartz_integrable_pow f 6 (by norm_num)
      exact (hmp.integrable_comp_of_integrable h1).congr (ae_of_all _ fun z => by simp [sub_eq_add_neg])
    have hF_int : IntegrableOn (fun z : R3 => (K : R3 → ℂ) z * F p.1 (p.2 - z)) Bᶜ volume := by
      obtain ⟨CK, hCK⟩ := K.decay' 0 0
      have hCK' : ∀ z, ‖(K : R3 → ℂ) z‖ ≤ max CK 0 := fun z =>
        (show ‖(K : R3 → ℂ) z‖ ≤ CK by change ‖K.toFun z‖ ≤ CK; simpa [norm_iteratedFDeriv_zero] using hCK z).trans (le_max_left _ _)
      have hFc : Continuous (fun z : R3 => F p.1 (p.2 - z)) :=
        (continuousOn_univ.mp (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun w _ => ⟨hp.1, mem_univ w⟩))).comp (continuous_const.sub continuous_id)
      refine (K.integrable.norm.add (hu6_shift.const_mul (max CK 0))).integrableOn.mono'
        (K.continuous.mul hFc).aestronglyMeasurable.restrict (ae_of_all _ fun z => ?_)
      rw [norm_mul]
      calc ‖(K : R3 → ℂ) z‖ * ‖F p.1 (p.2 - z)‖
          ≤ ‖(K : R3 → ℂ) z‖ * (1 + ‖s.u p.1 (p.2 - z)‖ ^ 6) := mul_le_mul_of_nonneg_left (hF_bd p.1 hp.1 _) (norm_nonneg _)
        _ = ‖(K : R3 → ℂ) z‖ + ‖(K : R3 → ℂ) z‖ * ‖s.u p.1 (p.2 - z)‖ ^ 6 := by ring
        _ ≤ ‖(K : R3 → ℂ) z‖ + max CK 0 * ‖s.u p.1 (p.2 - z)‖ ^ 6 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hCK' z) (by positivity))
    have hu6_shift_int : ∫ z : R3, ‖s.u p.1 (p.2 - z)‖ ^ 6 ≤ 8 * E := by
      rw [integral_sub_left_eq_self (fun w : R3 => ‖s.u p.1 w‖ ^ 6) volume p.2]
      exact hu6_bd p.1 hp.1
    have hBc_eq : Bᶜ = {z : R3 | R₀ < ‖z‖} := by ext z; simp [B, Metric.mem_closedBall, dist_zero_right]
    calc ‖∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)‖
        ≤ ∫ z in Bᶜ, ‖(K : R3 → ℂ) z * F p.1 (p.2 - z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Bᶜ, (‖(K : R3 → ℂ) z‖ + (ε / (6 * (1 + 8 * E))) * ‖s.u p.1 (p.2 - z)‖ ^ 6) := by
          refine setIntegral_mono_on hF_int.norm
            (K.integrable.norm.integrableOn.add (hu6_shift.integrableOn.const_mul _)) hBm.compl fun z hz => ?_
          have hgt : R₀ < ‖z‖ := by rwa [hBc_eq] at hz
          rw [norm_mul]
          calc ‖(K : R3 → ℂ) z‖ * ‖F p.1 (p.2 - z)‖
              ≤ ‖(K : R3 → ℂ) z‖ * (1 + ‖s.u p.1 (p.2 - z)‖ ^ 6) := mul_le_mul_of_nonneg_left (hF_bd p.1 hp.1 _) (norm_nonneg _)
            _ = ‖(K : R3 → ℂ) z‖ + ‖(K : R3 → ℂ) z‖ * ‖s.u p.1 (p.2 - z)‖ ^ 6 := by ring
            _ ≤ ‖(K : R3 → ℂ) z‖ + (ε / (6 * (1 + 8 * E))) * ‖s.u p.1 (p.2 - z)‖ ^ 6 :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right (htail_sup z hgt) (by positivity))
      _ = (∫ z in {z : R3 | R₀ < ‖z‖}, ‖(K : R3 → ℂ) z‖) + (ε / (6 * (1 + 8 * E))) * ∫ z in Bᶜ, ‖s.u p.1 (p.2 - z)‖ ^ 6 := by
          rw [integral_add K.integrable.norm.integrableOn (hu6_shift.integrableOn.const_mul _), integral_const_mul, hBc_eq]
      _ ≤ ε / (6 * (1 + 8 * E)) + (ε / (6 * (1 + 8 * E))) * (8 * E) :=
          add_le_add htail_int (mul_le_mul_of_nonneg_left
            ((setIntegral_le_integral hu6_shift (ae_of_all _ fun _ => by positivity)).trans hu6_shift_int) (by positivity))
      _ = ε / 6 := by field_simp [hC_pos.ne']
      _ ≤ ε / 3 := by linarith
  -- Continuity of the ball integral `∫ z in B, K z * F p.1 (p.2 - z)` on a compact neighborhood of `p₀`
  set S_loc : Set (ℝ × R3) := (Icc (-l) l ∩ Metric.closedBall p₀.1 1) ×ˢ Metric.closedBall p₀.2 1
  have hSloc_sub : S_loc ⊆ Icc (-l) l ×ˢ (univ : Set R3) :=
    Set.prod_mono Set.inter_subset_left (subset_univ _)
  have hSloc_comp : IsCompact S_loc :=
    (isCompact_Icc.inter_right isClosed_closedBall).prod (isCompact_closedBall p₀.2 1)
  have hmap : ContinuousOn (fun q : (ℝ × R3) × R3 => (q.1.1, q.1.2 - q.2))
      ((Icc (-l) l ×ˢ (univ : Set R3)) ×ˢ (univ : Set R3)) :=
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).sub continuous_snd)).continuousOn
  have hKc : Continuous (fun q : (ℝ × R3) × R3 => (K : R3 → ℂ) q.2) := K.continuous.comp continuous_snd
  have hFc : ContinuousOn (fun q : (ℝ × R3) × R3 => F q.1.1 (q.1.2 - q.2))
      ((Icc (-l) l ×ˢ (univ : Set R3)) ×ˢ (univ : Set R3)) :=
    hF_cont.comp hmap (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  have hprod_c := hKc.continuousOn.mul hFc
  obtain ⟨M_loc, hM_loc⟩ := (hSloc_comp.prod (isCompact_closedBall (0 : R3) R₀)).exists_bound_of_continuousOn
    (hprod_c.mono (Set.prod_mono hSloc_sub (subset_univ _)))
  have hB_cont_loc : ContinuousOn (fun p : ℝ × R3 => ∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) S_loc := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => max M_loc 0) ?_ ?_
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
    · intro p hp
      have hc : Continuous (fun z : R3 => (K : R3 → ℂ) z * F p.1 (p.2 - z)) :=
        continuousOn_univ.mp (hprod_c.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun z _ => ⟨hSloc_sub hp, mem_univ z⟩))
      exact hc.aestronglyMeasurable.restrict
    · intro p hp
      filter_upwards [ae_restrict_mem hBm] with z hz
      exact (hM_loc (p, z) ⟨hp, hz⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem hBm] with z _
      exact (hprod_c.mono (Set.prod_mono hSloc_sub (subset_univ _))).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun p hp => ⟨hp, mem_univ z⟩)
  have hp₀_loc : p₀ ∈ S_loc := ⟨⟨hp₀.1, Metric.mem_closedBall_self zero_le_one⟩, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hB_cont_loc p₀ hp₀_loc (ε / 3) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, fun p hp hdist => ?_⟩
  have hp_loc : p ∈ S_loc := by
    rw [Prod.dist_eq] at hdist
    have hd1 : dist p.1 p₀.1 ≤ 1 := ((le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))).le
    have hd2 : dist p.2 p₀.2 ≤ 1 := ((le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))).le
    exact ⟨⟨hp.1, Metric.mem_closedBall.mpr hd1⟩, Metric.mem_closedBall.mpr hd2⟩
  have hB_lt : ‖(∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) -
      ∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ₁ p hp_loc (hdist.trans_le (min_le_left _ _))
  have hint_full : ∀ q ∈ Icc (-l) l ×ˢ (univ : Set R3),
      Integrable (fun z : R3 => (K : R3 → ℂ) z * F q.1 (q.2 - z)) volume := fun q hq => by
    obtain ⟨f, hf⟩ := s.schwartz q.1 hq.1
    have hmp : MeasurePreserving (fun z : R3 => q.2 + (-z)) volume volume :=
      (measurePreserving_add_left (volume : Measure R3) q.2).comp (Measure.measurePreserving_neg (volume : Measure R3))
    have hu6_shift : Integrable (fun z : R3 => ‖s.u q.1 (q.2 - z)‖ ^ 6) volume := by
      have h1 : Integrable (fun w : R3 => ‖s.u q.1 w‖ ^ 6) volume := by
        rw [hf]; exact OMA.Energy3D.schwartz_integrable_pow f 6 (by norm_num)
      exact (hmp.integrable_comp_of_integrable h1).congr (ae_of_all _ fun z => by simp [sub_eq_add_neg])
    obtain ⟨CK, hCK⟩ := K.decay' 0 0
    have hCK' : ∀ z, ‖(K : R3 → ℂ) z‖ ≤ max CK 0 := fun z =>
      (show ‖(K : R3 → ℂ) z‖ ≤ CK by change ‖K.toFun z‖ ≤ CK; simpa [norm_iteratedFDeriv_zero] using hCK z).trans (le_max_left _ _)
    have hFc_q : Continuous (fun z : R3 => F q.1 (q.2 - z)) :=
      (continuousOn_univ.mp (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w _ => ⟨hq.1, mem_univ w⟩))).comp (continuous_const.sub continuous_id)
    refine (K.integrable.norm.add (hu6_shift.const_mul (max CK 0))).mono'
      (K.continuous.mul hFc_q).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    calc ‖(K : R3 → ℂ) z‖ * ‖F q.1 (q.2 - z)‖
        ≤ ‖(K : R3 → ℂ) z‖ * (1 + ‖s.u q.1 (q.2 - z)‖ ^ 6) := mul_le_mul_of_nonneg_left (hF_bd q.1 hq.1 _) (norm_nonneg _)
      _ = ‖(K : R3 → ℂ) z‖ + ‖(K : R3 → ℂ) z‖ * ‖s.u q.1 (q.2 - z)‖ ^ 6 := by ring
      _ ≤ ‖(K : R3 → ℂ) z‖ + max CK 0 * ‖s.u q.1 (q.2 - z)‖ ^ 6 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hCK' z) (by positivity))
  have hsplit : ∀ q ∈ Icc (-l) l ×ˢ (univ : Set R3),
      ∫ z : R3, (K : R3 → ℂ) z * F q.1 (q.2 - z) =
        (∫ z in B, (K : R3 → ℂ) z * F q.1 (q.2 - z)) + ∫ z in Bᶜ, (K : R3 → ℂ) z * F q.1 (q.2 - z) := fun q hq =>
    (integral_add_compl hBm (hint_full q hq)).symm
  rw [dist_eq_norm, hsplit p hp, hsplit p₀ hp₀]
  have hrearr : ((∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) + ∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)) -
      ((∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)) + ∫ z in Bᶜ, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)) =
      ((∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)) +
      ((∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in Bᶜ, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)) := by ring
  rw [hrearr]
  calc ‖((∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)) +
        ((∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in Bᶜ, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z))‖
      ≤ ‖(∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)‖ +
        ‖(∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in Bᶜ, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)‖ := norm_add_le _ _
    _ ≤ ‖(∫ z in B, (K : R3 → ℂ) z * F p.1 (p.2 - z)) - ∫ z in B, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)‖ +
        (‖∫ z in Bᶜ, (K : R3 → ℂ) z * F p.1 (p.2 - z)‖ + ‖∫ z in Bᶜ, (K : R3 → ℂ) z * F p₀.1 (p₀.2 - z)‖) :=
          add_le_add le_rfl (norm_sub_le _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_lt_of_le hB_lt (add_le_add (htail_bd p hp) (htail_bd p₀ hp₀))
    _ = ε := by ring

noncomputable def lpKernelS (M : ℝ) (hM : 0 < M) : SchwartzMap R3 ℂ := fourierInv (φScaledS M hM)

lemma P_leS_eq_conv {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 → ℂ) x = ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (x - w) * (f : R3 → ℂ) w := by
  dsimp only [P_leS, lpKernelS]
  rw [multOp_eq_conv]
  congr 1; ext w
  rw [congrFun (SchwartzMap.fourierInv_coe (φScaledS M hM)) (x - w)]

lemma schwartz_conv_eq_multOp (K f : SchwartzMap R3 ℂ) (x : R3) :
    ∫ w : R3, (K : R3 → ℂ) (x - w) * (f : R3 → ℂ) w = (multOp (fourier K) f : R3 → ℂ) x := by
  rw [multOp_eq_conv]
  congr 1; ext w
  have h1 : fourierInv ((fourier K : SchwartzMap R3 ℂ) : R3 → ℂ) (x - w) = (K : R3 → ℂ) (x - w) := by
    rw [← congrFun (SchwartzMap.fourierInv_coe (fourier K)) (x - w)]
    exact congr_arg (fun g : SchwartzMap R3 ℂ => g (x - w)) (FourierTransform.fourierInv_fourier_eq K)
  rw [h1]

lemma pdc_schwartz_conv (K f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    pdc j (fun y => ∫ w : R3, (K : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x =
      ∫ w : R3, (schwartzPdc j K : R3 → ℂ) (x - w) * (f : R3 → ℂ) w := by
  have heq : (fun y : R3 => ∫ w : R3, (K : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) = (multOp (fourier K) f : R3 → ℂ) :=
    funext (schwartz_conv_eq_multOp K f)
  rw [heq, schwartz_conv_eq_multOp]
  change (schwartzPdc j (multOp (fourier K) f) : R3 → ℂ) x = (multOp (fourier (schwartzPdc j K)) f : R3 → ℂ) x
  have hF : ∀ ξ : R3, fourier ((schwartzPdc j (multOp (fourier K) f) : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      fourier ((multOp (fourier (schwartzPdc j K)) f : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := fun ξ => by
    rw [fourier_schwartzPdc, fourier_multOp, fourier_multOp, congrFun (SchwartzMap.fourier_coe K) ξ,
      congrFun (SchwartzMap.fourier_coe (schwartzPdc j K)) ξ, fourier_schwartzPdc]; ring
  have hL := congr_arg (fun g : SchwartzMap R3 ℂ => g x) (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap R3 ℂ) (schwartzPdc j (multOp (fourier K) f)))
  have hR := congr_arg (fun g : SchwartzMap R3 ℂ => g x) (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap R3 ℂ) (multOp (fourier (schwartzPdc j K)) f))
  rw [← hL, ← hR,
    congrFun (SchwartzMap.fourierInv_coe (fourier (schwartzPdc j (multOp (fourier K) f)))) x,
    congrFun (SchwartzMap.fourierInv_coe (fourier (multOp (fourier (schwartzPdc j K)) f))) x,
    SchwartzMap.fourier_coe (schwartzPdc j (multOp (fourier K) f)),
    SchwartzMap.fourier_coe (multOp (fourier (schwartzPdc j K)) f)]
  rw [funext hF]

lemma pdc_schwartz_conv_right (K f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    pdc j (fun y => ∫ w : R3, (K : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x =
      ∫ w : R3, (K : R3 → ℂ) (x - w) * (schwartzPdc j f : R3 → ℂ) w := by
  have heq : (fun y : R3 => ∫ w : R3, (K : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) = (multOp (fourier K) f : R3 → ℂ) :=
    funext (schwartz_conv_eq_multOp K f)
  rw [heq, schwartz_conv_eq_multOp]
  change (schwartzPdc j (multOp (fourier K) f) : R3 → ℂ) x = (multOp (fourier K) (schwartzPdc j f) : R3 → ℂ) x
  rw [schwartzPdc_multOp]

lemma norm_le_one_add_pow6 (z : ℂ) : ‖z‖ ≤ 1 + ‖z‖ ^ 6 := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  by_cases h1 : ‖z‖ ≤ 1
  · linarith [pow_nonneg hn 6]
  · push Not at h1
    have h2 : ‖z‖ ≤ ‖z‖ ^ 6 := by
      have : 1 ≤ ‖z‖ ^ 5 := one_le_pow₀ h1.le
      nlinarith
    linarith

lemma norm_quintic_le_one_add_pow6 (z : ℂ) : ‖((‖z‖ ^ 4 : ℝ) : ℂ) * z‖ ≤ 1 + ‖z‖ ^ 6 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have h5 : ‖z‖ ^ 4 * ‖z‖ = ‖z‖ ^ 5 := by ring
  rw [h5]
  by_cases h1 : ‖z‖ ≤ 1
  · have : ‖z‖ ^ 5 ≤ 1 := pow_le_one₀ hn h1
    linarith [pow_nonneg hn 6]
  · push Not at h1
    have : ‖z‖ ^ 5 ≤ ‖z‖ ^ 6 := by
      have hnn : 0 ≤ ‖z‖ ^ 5 := by positivity
      nlinarith
    linarith

lemma sol_deriv_eq_nls {l : ℝ} (s : LocalSchwartzSolution l) {t : ℝ} (ht : t ∈ Icc (-l) l) (x : R3) :
    deriv (fun τ => s.u τ x) t = Complex.I * (Δ (s.u t) x - quintic (s.u t) x) := by
  have hsol : Complex.I * deriv (fun τ => s.u τ x) t + Δ (s.u t) x = quintic (s.u t) x := by
    have h := s.solution t ht x; dsimp only [quintic]; push_cast; exact h
  calc deriv (fun τ => s.u τ x) t
      = (-Complex.I) * (Complex.I * deriv (fun τ => s.u τ x) t) := by rw [← mul_assoc]; simp
    _ = (-Complex.I) * (quintic (s.u t) x - Δ (s.u t) x) := by congr 1; exact eq_sub_of_add_eq hsol
    _ = Complex.I * (Δ (s.u t) x - quintic (s.u t) x) := by ring

lemma continuousOn_integral_compact_complex {l : ℝ} {H : R3 → ℂ} {F : ℝ → R3 → ℂ}
    (hHc : Continuous H) (hHs : HasCompactSupport H)
    (hFc : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ)) :
    ContinuousOn (fun σ => ∫ w : R3, H w * F σ w) (Icc (-l) l) := by
  obtain ⟨R_H, hRH⟩ := hHs.isBounded.subset_closedBall (0 : R3)
  have hK_c : IsCompact (Metric.closedBall (0 : R3) (max R_H 1)) := isCompact_closedBall _ _
  have hsupp_H : ∀ σ ∈ Icc (-l) l, ∀ w : R3, w ∉ Metric.closedBall (0 : R3) (max R_H 1) → H w * F σ w = 0 := fun _ _ w hw => by
    have hnot : w ∉ tsupport H := fun hm => hw (Metric.closedBall_subset_closedBall (le_max_left _ _) (hRH hm))
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hre := continuousOn_integral_compact (μ := volume) hK_c measurableSet_closedBall measure_closedBall_lt_top.ne
    (F := fun σ w => (H w * F σ w).re)
    (Complex.continuous_re.comp_continuousOn ((hHc.comp continuous_snd).continuousOn.mul hFc))
    (fun σ hσ w hw => by rw [hsupp_H σ hσ w hw]; rfl)
  have him := continuousOn_integral_compact (μ := volume) hK_c measurableSet_closedBall measure_closedBall_lt_top.ne
    (F := fun σ w => (H w * F σ w).im)
    (Complex.continuous_im.comp_continuousOn ((hHc.comp continuous_snd).continuousOn.mul hFc))
    (fun σ hσ w hw => by rw [hsupp_H σ hσ w hw]; rfl)
  refine ((Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul (continuousOn_const (c := Complex.I)))).congr fun σ hσ => ?_
  have hint : Integrable (fun w : R3 => H w * F σ w) volume := by
    have hFcσ : Continuous (F σ) := continuousOn_univ.mp
      (hFc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w _ => ⟨hσ, mem_univ w⟩))
    exact (hHc.mul hFcσ).integrable_of_hasCompactSupport hHs.mul_right
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
    simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hint).symm

lemma integrable_conv_u_dom {l E : ℝ} (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E)
    (H : SchwartzMap R3 ℂ) (x : R3) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧ ∀ σ ∈ Icc (-l) l,
      Integrable (fun w : R3 => ‖(H : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)) volume ∧
      ∫ w : R3, ‖(H : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6) ≤ C_H := by
  obtain ⟨CH, hCH⟩ := H.decay' 0 0
  have hCH' : ∀ z, ‖(H : R3 → ℂ) z‖ ≤ max CH 0 := fun z => by
    have h := hCH z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  refine ⟨(∫ z : R3, ‖(H : R3 → ℂ) z‖) + max CH 0 * (8 * E), by positivity, fun σ hσ => ?_⟩
  obtain ⟨f, hf⟩ := s.schwartz σ hσ
  have hu6_bd : ∫ w : R3, ‖s.u σ w‖ ^ 6 ≤ 8 * E := by
    have he := energy_eq_split f
    have hEt : energy (f : R3 → ℂ) ≤ (6 / 5) * E := by rw [← hf]; exact hE_bd σ hσ
    have hKnn : 0 ≤ ∫ y : R3, g2 (f : R3 → ℂ) y := integral_nonneg fun _ => g2_nonneg _ _
    rw [hf]; linarith
  have hmp : MeasurePreserving (fun w : R3 => x + (-w)) volume volume :=
    (measurePreserving_add_left (volume : Measure R3) x).comp (Measure.measurePreserving_neg (volume : Measure R3))
  have hH_shift : Integrable (fun w : R3 => ‖(H : R3 → ℂ) (x - w)‖) volume :=
    (hmp.integrable_comp_of_integrable H.integrable.norm).congr (ae_of_all _ fun w => by simp [sub_eq_add_neg])
  have hH_eq : ∫ w : R3, ‖(H : R3 → ℂ) (x - w)‖ = ∫ z : R3, ‖(H : R3 → ℂ) z‖ :=
    integral_sub_left_eq_self (fun z : R3 => ‖(H : R3 → ℂ) z‖) volume x
  have hu6_int : Integrable (fun w : R3 => ‖s.u σ w‖ ^ 6) volume := by
    rw [hf]; exact OMA.Energy3D.schwartz_integrable_pow f 6 (by norm_num)
  have hint : Integrable (fun w : R3 => ‖(H : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)) volume := by
    refine (hH_shift.add (hu6_int.const_mul (max CH 0))).mono'
      (((H.continuous.comp (continuous_const.sub continuous_id)).norm).mul
        (continuous_const.add (by rw [hf]; exact f.continuous.norm.pow 6))).aestronglyMeasurable
      (ae_of_all _ fun w => by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (by positivity), mul_add, mul_one]
        have := mul_le_mul_of_nonneg_right (hCH' (x - w)) (pow_nonneg (norm_nonneg (s.u σ w)) 6)
        linarith)
  refine ⟨hint, ?_⟩
  calc ∫ w : R3, ‖(H : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)
      ≤ ∫ w : R3, (‖(H : R3 → ℂ) (x - w)‖ + max CH 0 * ‖s.u σ w‖ ^ 6) :=
        integral_mono hint (hH_shift.add (hu6_int.const_mul _)) fun w => by
          rw [mul_add, mul_one]
          have := mul_le_mul_of_nonneg_right (hCH' (x - w)) (pow_nonneg (norm_nonneg (s.u σ w)) 6)
          linarith
    _ = (∫ w : R3, ‖(H : R3 → ℂ) (x - w)‖) + max CH 0 * ∫ w : R3, ‖s.u σ w‖ ^ 6 := by
        rw [integral_add hH_shift (hu6_int.const_mul _), integral_const_mul]
    _ ≤ (∫ z : R3, ‖(H : R3 → ℂ) z‖) + max CH 0 * (8 * E) := by
        rw [hH_eq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu6_bd (le_max_right _ _))

noncomputable def cutoffErrK (K : SchwartzMap R3 ℂ) (x : R3) (R : ℝ) (m : Fin 3) (w : R3) : ℂ :=
  ((pd m (pd m (cutoffFun R)) w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w) -
    2 * ((pd m (cutoffFun R) w : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - w)

lemma cutoffErrK_cont_supp (K : SchwartzMap R3 ℂ) (x : R3) {R : ℝ} (hR : 0 < R) (m : Fin 3) :
    Continuous (cutoffErrK K x R m) ∧ HasCompactSupport (cutoffErrK K x R m) := by
  refine ⟨((Complex.continuous_ofReal.comp
      (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 m)) (e3 m)).continuous).mul
      (K.continuous.comp (continuous_const.sub continuous_id))).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 m)).continuous)).mul
      ((schwartzPdc m K).continuous.comp (continuous_const.sub continuous_id))), ?_⟩
  exact (((hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply (hasCompactSupport_cutoffFun hR) (e3 m)) (e3 m)).comp_left Complex.ofReal_zero).mul_right).sub
    ((((hasCompactSupport_fderiv_apply (hasCompactSupport_cutoffFun hR) (e3 m)).comp_left Complex.ofReal_zero).mul_left).mul_right)

lemma pdc2_cutoff_mul_K (K : SchwartzMap R3 ℂ) (x : R3) (R : ℝ) (m : Fin 3) (w : R3) :
    pdc m (pdc m (fun y => ((cutoffFun R y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y))) w =
      ((cutoffFun R w : ℝ) : ℂ) * (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w) + cutoffErrK K x R m w := by
  have hchi_c : ContDiff ℝ ∞ (fun y : R3 => ((cutoffFun R y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)
  have hK_c : ContDiff ℝ ∞ (fun y : R3 => (K : R3 → ℂ) (x - y)) :=
    (K.smooth ⊤).comp (contDiff_const.sub contDiff_id)
  have hdp_chi : ∀ y, pdc m (fun z => ((cutoffFun R z : ℝ) : ℂ)) y = ((pd m (cutoffFun R) y : ℝ) : ℂ) := fun y => by
    have hcomp : HasFDerivAt (fun z => ((cutoffFun R z : ℝ) : ℂ)) _ y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (((contDiff_cutoffFun R).differentiable (by simp) y).hasFDerivAt)
    change fderiv ℝ (fun z => ((cutoffFun R z : ℝ) : ℂ)) y (e3 m) = _; rw [hcomp.fderiv]; rfl
  have hdp_chi2 : ∀ y, pdc m (fun z => ((pd m (cutoffFun R) z : ℝ) : ℂ)) y = ((pd m (pd m (cutoffFun R)) y : ℝ) : ℂ) := fun y => by
    have hcomp : HasFDerivAt (fun z => ((pd m (cutoffFun R) z : ℝ) : ℂ)) _ y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        (((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 m)).differentiable (by simp) y).hasFDerivAt)
    change fderiv ℝ (fun z => ((pd m (cutoffFun R) z : ℝ) : ℂ)) y (e3 m) = _; rw [hcomp.fderiv]; rfl
  have hdp_K : ∀ y, pdc m (fun z => (K : R3 → ℂ) (x - z)) y = -(schwartzPdc m K : R3 → ℂ) (x - y) := fun y => by
    rw [pdc_sub_right ((K.smooth ⊤).differentiable (by simp) (x - y)) m]; rfl
  have hdp_K2 : ∀ y, pdc m (fun z => (schwartzPdc m K : R3 → ℂ) (x - z)) y =
      -(schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - y) := fun y => by
    rw [pdc_sub_right (((schwartzPdc m K).smooth ⊤).differentiable (by simp) (x - y)) m]; rfl
  have hpdc_mul : ∀ {F1 F2 : R3 → ℂ} {y : R3}, DifferentiableAt ℝ F1 y → DifferentiableAt ℝ F2 y →
      pdc m (fun z => F1 z * F2 z) y = pdc m F1 y * F2 y + F1 y * pdc m F2 y := fun {F1 F2 y} hF1 hF2 => by
    have h : HasFDerivAt (fun z => F1 z * F2 z) _ y := hF1.hasFDerivAt.mul hF2.hasFDerivAt
    simp only [pdc, h.fderiv, add_apply, smul_apply, smul_eq_mul]; ring
  have hfirst : pdc m (fun y => ((cutoffFun R y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y)) =
      fun y => ((pd m (cutoffFun R) y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y) -
        ((cutoffFun R y : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - y) := by
    ext y
    rw [hpdc_mul (hchi_c.differentiable (by simp) y) (hK_c.differentiable (by simp) y), hdp_chi y, hdp_K y]; ring
  rw [hfirst]
  have hd_pdchi : DifferentiableAt ℝ (fun y => ((pd m (cutoffFun R) y : ℝ) : ℂ)) w :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 m))).differentiable (by simp) w
  have hd_K1 : DifferentiableAt ℝ (fun y => (schwartzPdc m K : R3 → ℂ) (x - y)) w :=
    (((schwartzPdc m K).smooth ⊤).comp (contDiff_const.sub contDiff_id)).differentiable (by simp) w
  have hA_d : DifferentiableAt ℝ (fun y => ((pd m (cutoffFun R) y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y)) w :=
    hd_pdchi.mul (hK_c.differentiable (by simp) w)
  have hB_d : DifferentiableAt ℝ (fun y => ((cutoffFun R y : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - y)) w :=
    (hchi_c.differentiable (by simp) w).mul hd_K1
  have hsub_d : pdc m (fun y => ((pd m (cutoffFun R) y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y) -
      ((cutoffFun R y : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - y)) w =
      pdc m (fun y => ((pd m (cutoffFun R) y : ℝ) : ℂ) * (K : R3 → ℂ) (x - y)) w -
      pdc m (fun y => ((cutoffFun R y : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - y)) w := by
    simp only [pdc, fderiv_fun_sub hA_d hB_d, sub_apply]
  rw [hsub_d, hpdc_mul hd_pdchi (hK_c.differentiable (by simp) w),
    hpdc_mul (hchi_c.differentiable (by simp) w) hd_K1,
    hdp_chi w, hdp_chi2 w, hdp_K w, hdp_K2 w]
  dsimp only [cutoffErrK]; ring

lemma conv_u_hasDerivAt_time {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E)
    (K : SchwartzMap R3 ℂ) (x : R3) {t : ℝ} (ht : t ∈ Ioo (-l) l) :
    HasDerivAt (fun τ => ∫ w : R3, (K : R3 → ℂ) (x - w) * s.u τ w)
      (Complex.I * ((∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w)) * s.u t w) -
        (∫ w : R3, (K : R3 → ℂ) (x - w) * quintic (s.u t) w))) t := by
  set K_lap : SchwartzMap R3 ℂ := ∑ m : Fin 3, schwartzPdc m (schwartzPdc m K)
  have hKlap_apply : ∀ z : R3, (K_lap : R3 → ℂ) z = ∑ m : Fin 3, (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) z := fun z => by
    dsimp only [K_lap]
    induction (Finset.univ : Finset (Fin 3)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  set G : ℝ → ℂ := fun τ => ∫ w : R3, (K : R3 → ℂ) (x - w) * s.u τ w
  set G' : ℝ → ℂ := fun τ => Complex.I * ((∫ w : R3, (K_lap : R3 → ℂ) (x - w) * s.u τ w) -
    ∫ w : R3, (K : R3 → ℂ) (x - w) * quintic (s.u τ) w)
  have hq_cont : ContinuousOn (Function.uncurry fun τ y => quintic (s.u τ) y) (Icc (-l) l ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn ((s.smooth.continuousOn.norm).pow 4)).mul s.smooth.continuousOn
  have hG'_cont : ContinuousOn G' (Icc (-l) l) := by
    have h1 := (conv_continuousOn_of_L6 hl hE s hE_bd K_lap s.smooth.continuousOn
      (fun _ _ _ => norm_le_one_add_pow6 _)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun τ hτ => ⟨hτ, mem_univ x⟩)
    have h2 := (conv_continuousOn_of_L6 hl hE s hE_bd K hq_cont
      (fun _ _ _ => norm_quintic_le_one_add_pow6 _)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun τ hτ => ⟨hτ, mem_univ x⟩)
    exact continuousOn_const.mul (h1.sub h2)
  obtain ⟨M_χ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bounds
  obtain ⟨C_lap, hClap_nn, hClap⟩ := integrable_conv_u_dom hE s hE_bd K_lap x
  obtain ⟨C_K, hCK_nn, hCK⟩ := integrable_conv_u_dom hE s hE_bd K x
  choose C_d1 hCd1_nn hCd1 using fun m : Fin 3 => integrable_conv_u_dom hE s hE_bd (schwartzPdc m K) x
  let G_R : ℝ → ℝ → ℂ := fun R σ => ∫ w : R3, ((cutoffFun R w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w) * s.u σ w
  let G'_R : ℝ → ℝ → ℂ := fun R σ =>
    Complex.I * ((∫ w : R3, ((cutoffFun R w : ℝ) : ℂ) * (K_lap : R3 → ℂ) (x - w) * s.u σ w) +
      (∑ m : Fin 3, ∫ w : R3, cutoffErrK K x R m w * s.u σ w) -
      (∫ w : R3, ((cutoffFun R w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w) * quintic (s.u σ) w))
  have hG'R_contOn : ∀ R : ℝ, 0 < R → ContinuousOn (G'_R R) (Icc (-l) l) := fun R hR => by
    have h1 := continuousOn_integral_compact_complex
      (H := fun w : R3 => ((cutoffFun R w : ℝ) : ℂ) * (K_lap : R3 → ℂ) (x - w)) (F := s.u)
      ((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul (K_lap.continuous.comp (continuous_const.sub continuous_id)))
      (((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right) s.smooth.continuousOn
    have h2 : ContinuousOn (fun σ => ∑ m : Fin 3, ∫ w : R3, cutoffErrK K x R m w * s.u σ w) (Icc (-l) l) :=
      continuousOn_finset_sum Finset.univ fun m _ =>
        continuousOn_integral_compact_complex (H := cutoffErrK K x R m) (F := s.u)
          (cutoffErrK_cont_supp K x hR m).1 (cutoffErrK_cont_supp K x hR m).2 s.smooth.continuousOn
    have h3 := continuousOn_integral_compact_complex
      (H := fun w : R3 => ((cutoffFun R w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w)) (F := fun σ w => quintic (s.u σ) w)
      ((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul (K.continuous.comp (continuous_const.sub continuous_id)))
      (((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right) hq_cont
    exact continuousOn_const.mul ((h1.add h2).sub h3)
  have herr_bd : ∀ (R : ℝ), 1 ≤ R → ∀ σ ∈ Icc (-l) l, ∀ m : Fin 3,
      ‖∫ w : R3, cutoffErrK K x R m w * s.u σ w‖ ≤ (M_χ * C_K + 2 * M_χ * C_d1 m) / R := fun R hR σ hσ m => by
    have hR_pos : 0 < R := by linarith
    obtain ⟨f, hf⟩ := s.schwartz σ hσ
    have hint_e : Integrable (fun w : R3 => ‖cutoffErrK K x R m w * s.u σ w‖) volume :=
      ((cutoffErrK_cont_supp K x hR_pos m).1.mul (by rw [hf]; exact f.continuous)).integrable_of_hasCompactSupport
        (cutoffErrK_cont_supp K x hR_pos m).2.mul_right |>.norm
    have hdom := ((hCK σ hσ).1.const_mul (M_χ / R)).add ((hCd1 m σ hσ).1.const_mul (2 * M_χ / R))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_e hdom fun w => ?_).trans ?_)
    · have ⟨hd1, hd2, _⟩ := hMχ R hR_pos m m m w
      have hd2' : |pd m (pd m (cutoffFun R)) w| ≤ M_χ / R :=
        hd2.trans (div_le_div_of_nonneg_left hMχ_pos.le hR_pos (by nlinarith))
      rw [norm_mul]
      have hne : ‖cutoffErrK K x R m w‖ ≤ (M_χ / R) * ‖(K : R3 → ℂ) (x - w)‖ +
          (2 * M_χ / R) * ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ := by
        dsimp only [cutoffErrK]
        calc ‖((pd m (pd m (cutoffFun R)) w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w) -
              2 * ((pd m (cutoffFun R) w : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - w)‖
            ≤ ‖((pd m (pd m (cutoffFun R)) w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w)‖ +
              ‖2 * ((pd m (cutoffFun R) w : ℝ) : ℂ) * (schwartzPdc m K : R3 → ℂ) (x - w)‖ := norm_sub_le _ _
          _ = |pd m (pd m (cutoffFun R)) w| * ‖(K : R3 → ℂ) (x - w)‖ +
              2 * |pd m (cutoffFun R) w| * ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ := by simp [norm_mul, Complex.norm_real]
          _ ≤ (M_χ / R) * ‖(K : R3 → ℂ) (x - w)‖ + 2 * (M_χ / R) * ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hd2' (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 (by norm_num)) (norm_nonneg _))
          _ = (M_χ / R) * ‖(K : R3 → ℂ) (x - w)‖ + (2 * M_χ / R) * ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ := by ring
      calc ‖cutoffErrK K x R m w‖ * ‖s.u σ w‖
          ≤ ((M_χ / R) * ‖(K : R3 → ℂ) (x - w)‖ + (2 * M_χ / R) * ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖) *
              (1 + ‖s.u σ w‖ ^ 6) := mul_le_mul hne (norm_le_one_add_pow6 _) (norm_nonneg _) (by positivity)
        _ = (M_χ / R) * (‖(K : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)) +
            (2 * M_χ / R) * (‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)) := by ring
    · simp only [Pi.add_apply]
      rw [integral_add ((hCK σ hσ).1.const_mul _) ((hCd1 m σ hσ).1.const_mul _), integral_const_mul, integral_const_mul]
      calc ((M_χ / R) * ∫ w : R3, ‖(K : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6)) +
            ((2 * M_χ / R) * ∫ w : R3, ‖(schwartzPdc m K : R3 → ℂ) (x - w)‖ * (1 + ‖s.u σ w‖ ^ 6))
          ≤ (M_χ / R) * C_K + (2 * M_χ / R) * C_d1 m :=
            add_le_add (mul_le_mul_of_nonneg_left (hCK σ hσ).2 (by positivity))
              (mul_le_mul_of_nonneg_left (hCd1 m σ hσ).2 (by positivity))
        _ = (M_χ * C_K + 2 * M_χ * C_d1 m) / R := by ring
  have hGR_deriv : ∀ R : ℝ, 1 ≤ R → ∀ σ ∈ Ioo (-l) l, HasDerivAt (G_R R) (G'_R R σ) σ := fun R hR σ hσ => by
    have hR_pos : 0 < R := by linarith
    set g : R3 → ℂ := fun w => ((cutoffFun R w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w)
    have hg_cd : ContDiff ℝ ∞ g :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun R)).mul ((K.smooth ⊤).comp (contDiff_const.sub contDiff_id))
    have hg_supp : HasCompactSupport g := ((hasCompactSupport_cutoffFun hR_pos).comp_left Complex.ofReal_zero).mul_right
    have hdt_cont : ContinuousOn (Function.uncurry fun σ' w => deriv (fun r => s.u r w) σ') (Icc (-l) l ×ˢ univ) := by
      have hlap_c : ContinuousOn (Function.uncurry fun σ' w => Δ (s.u σ') w) (Icc (-l) l ×ˢ univ) := by
        have hsum_c : ContinuousOn (fun p : ℝ × R3 => ∑ m : Fin 3, pdc m (pdc m (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ) :=
          continuousOn_finset_sum Finset.univ fun m _ =>
            (contDiffOn_spatial_pdc hl (contDiffOn_spatial_pdc hl s.smooth m) m).continuousOn
        refine hsum_c.congr fun p hp => ?_
        obtain ⟨f, hf⟩ := s.schwartz p.1 hp.1
        dsimp only [Function.uncurry]; rw [hf]; exact laplacian_eq_sum_pdc ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p.2
      exact (continuousOn_const.mul (hlap_c.sub hq_cont)).congr fun p hp => sol_deriv_eq_nls s hp.1 p.2
    have hraw := hasDerivAt_integral_compact_complex (K := Metric.closedBall (0 : R3) (2 * R))
      (isCompact_closedBall _ _) measurableSet_closedBall (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne
      (F := fun σ' w => g w * s.u σ' w) (F' := fun σ' w => g w * deriv (fun r => s.u r w) σ')
      ((hg_cd.continuous.comp continuous_snd).continuousOn.mul s.smooth.continuousOn)
      ((hg_cd.continuous.comp continuous_snd).continuousOn.mul hdt_cont)
      (fun _ _ w hw => by
        have hgt : 2 * R < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        simp [g, cutoffFun_eq_zero_of_le_norm hR_pos hgt.le])
      (fun σ' hσ' w => by
        have hcd_t := (sol_contDiffAt_open s hσ' w).comp σ' ((contDiffAt_id (x := σ')).prodMk contDiffAt_const)
        have hd : HasDerivAt (fun r => s.u r w) (deriv (fun r => s.u r w) σ') σ' :=
          (hcd_t.differentiableAt (by simp)).hasDerivAt
        exact hd.const_mul (g w))
      hσ
    obtain ⟨f, hf⟩ := s.schwartz σ (Ioo_subset_Icc_self hσ)
    have hstep : ∫ w : R3, g w * deriv (fun r => s.u r w) σ = G'_R R σ := by
      have hsub : (fun w : R3 => g w * deriv (fun r => s.u r w) σ) =
          fun w => Complex.I * ((∑ m : Fin 3, g w * pdc m (pdc m (s.u σ)) w) - g w * quintic (s.u σ) w) := by
        ext w; rw [sol_deriv_eq_nls s (Ioo_subset_Icc_self hσ) w, hf,
          laplacian_eq_sum_pdc ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) w, ← hf, ← Finset.mul_sum]; ring
      rw [hsub, integral_const_mul]; congr 1
      have hint_m : ∀ m : Fin 3, Integrable (fun w : R3 => g w * pdc m (pdc m (s.u σ)) w) volume := fun m => by
        have hcd : ContDiff ℝ ∞ (pdc m (pdc m (s.u σ))) := by
          rw [hf]; exact contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (f.smooth ⊤) (e3 m)) (e3 m)
        exact (hg_cd.continuous.mul hcd.continuous).integrable_of_hasCompactSupport hg_supp.mul_right
      have hint_q : Integrable (fun w : R3 => g w * quintic (s.u σ) w) volume := by
        have hc : Continuous (quintic (s.u σ)) := by rw [hf]; exact (Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous
        exact (hg_cd.continuous.mul hc).integrable_of_hasCompactSupport hg_supp.mul_right
      rw [integral_sub (integrable_finset_sum Finset.univ fun m _ => hint_m m) hint_q,
        integral_finset_sum Finset.univ fun m _ => hint_m m]
      have hibp_m : ∀ m : Fin 3, ∫ w : R3, g w * pdc m (pdc m (s.u σ)) w =
          (∫ w : R3, ((cutoffFun R w : ℝ) : ℂ) * (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w) * s.u σ w) +
          ∫ w : R3, cutoffErrK K x R m w * s.u σ w := fun m => by
        have hf_cd : ContDiff ℝ ∞ (s.u σ) := by rw [hf]; exact f.smooth ⊤
        have h1 := ibp_coord_complex (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hg_supp
          ((contDiff_infty_fderiv_apply hf_cd (e3 m)).of_le (WithTop.coe_le_coe.mpr le_top)) m
        have h2 := ibp_coord_complex ((contDiff_infty_fderiv_apply hg_cd (e3 m)).of_le (WithTop.coe_le_coe.mpr le_top))
          (hasCompactSupport_fderiv_apply hg_supp (e3 m)) (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)) m
        have h1' : ∫ w : R3, g w * pdc m (pdc m (s.u σ)) w = - ∫ w : R3, pdc m g w * pdc m (s.u σ) w := h1
        have h2' : ∫ w : R3, pdc m g w * pdc m (s.u σ) w = - ∫ w : R3, pdc m (pdc m g) w * s.u σ w := h2
        rw [h1', h2', neg_neg]
        have hadd : (fun w => pdc m (pdc m g) w * s.u σ w) = fun w =>
            ((cutoffFun R w : ℝ) : ℂ) * (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w) * s.u σ w +
            cutoffErrK K x R m w * s.u σ w := funext fun w => by rw [pdc2_cutoff_mul_K K x R m w, add_mul]
        rw [hadd]
        have ha : Integrable (fun w => ((cutoffFun R w : ℝ) : ℂ) * (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w) * s.u σ w) volume :=
          (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
            ((schwartzPdc m (schwartzPdc m K)).continuous.comp (continuous_const.sub continuous_id))).mul
            (by rw [hf]; exact f.continuous)).integrable_of_hasCompactSupport
            (((hasCompactSupport_cutoffFun hR_pos).comp_left Complex.ofReal_zero).mul_right.mul_right)
        have hb : Integrable (fun w => cutoffErrK K x R m w * s.u σ w) volume :=
          ((cutoffErrK_cont_supp K x hR_pos m).1.mul (by rw [hf]; exact f.continuous)).integrable_of_hasCompactSupport
            (cutoffErrK_cont_supp K x hR_pos m).2.mul_right
        exact integral_add ha hb
      simp_rw [hibp_m, Finset.sum_add_distrib]; congr 1; congr 1
      have hint_lap_m : ∀ m : Fin 3, Integrable (fun w : R3 => ((cutoffFun R w : ℝ) : ℂ) *
          (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w) * s.u σ w) volume := fun m =>
        (((Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul
          ((schwartzPdc m (schwartzPdc m K)).continuous.comp (continuous_const.sub continuous_id))).mul
          (by rw [hf]; exact f.continuous)).integrable_of_hasCompactSupport
          (((hasCompactSupport_cutoffFun hR_pos).comp_left Complex.ofReal_zero).mul_right.mul_right)
      rw [← integral_finset_sum Finset.univ fun m _ => hint_lap_m m]
      congr 1; ext w; rw [hKlap_apply, Finset.mul_sum, Finset.sum_mul]
    rwa [hstep] at hraw
  set B_unif : ℝ := C_lap + C_K + ∑ m : Fin 3, (M_χ * C_K + 2 * M_χ * C_d1 m)
  have hint_id : ∀ τ ∈ Ioo (-l) l, G τ - G t = ∫ σ in t..τ, G' σ := fun τ hτ => by
    have huIcc_sub : Set.uIcc t τ ⊆ Ioo (-l) l := fun σ hσ =>
      ⟨lt_of_lt_of_le (lt_min ht.1 hτ.1) hσ.1, lt_of_le_of_lt hσ.2 (max_lt ht.2 hτ.2)⟩
    have hftc : ∀ n : ℕ, G_R ((n : ℝ) + 1) τ - G_R ((n : ℝ) + 1) t = ∫ σ in t..τ, G'_R ((n : ℝ) + 1) σ := fun n =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun σ hσ => hGR_deriv ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) σ (huIcc_sub hσ))
        ((hG'R_contOn ((n : ℝ) + 1) (by positivity)).mono (huIcc_sub.trans Ioo_subset_Icc_self) |>.intervalIntegrable)).symm
    have hlim_conv : ∀ (H : SchwartzMap R3 ℂ) (F : ℝ → R3 → ℂ),
        (∀ σ ∈ Icc (-l) l, Continuous (F σ) ∧ Integrable (fun w => ‖F σ w‖) volume) →
        ∀ σ ∈ Icc (-l) l, Tendsto (fun n : ℕ => ∫ w : R3, ((cutoffFun ((n : ℝ) + 1) w : ℝ) : ℂ) * (H : R3 → ℂ) (x - w) * F σ w)
          atTop (𝓝 (∫ w : R3, (H : R3 → ℂ) (x - w) * F σ w)) := fun H F hF σ hσ => by
      obtain ⟨CH, hCH⟩ := H.decay' 0 0
      have hCH' : ∀ z, ‖(H : R3 → ℂ) z‖ ≤ max CH 0 := fun z => by
        have h := hCH z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      refine tendsto_integral_of_dominated_convergence (fun w => max CH 0 * ‖F σ w‖) ?_ ((hF σ hσ).2.const_mul _) ?_ ?_
      · intro n; exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun _).continuous).mul
          (H.continuous.comp (continuous_const.sub continuous_id))).mul (hF σ hσ).1).aestronglyMeasurable
      · intro n; refine ae_of_all _ fun w => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans (hCH' _)) (norm_nonneg _)
      · refine ae_of_all _ fun w => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : ‖w‖ ≤ (n : ℝ) + 1 := by linarith
        dsimp only
        rw [cutoffFun_eq_one_of_norm_le (by positivity) hle]; simp
    have hu_F : ∀ σ ∈ Icc (-l) l, Continuous (s.u σ) ∧ Integrable (fun w => ‖s.u σ w‖) volume := fun σ hσ => by
      obtain ⟨f, hf⟩ := s.schwartz σ hσ; rw [hf]; exact ⟨f.continuous, f.integrable.norm⟩
    have hq_F : ∀ σ ∈ Icc (-l) l, Continuous (fun w => quintic (s.u σ) w) ∧ Integrable (fun w => ‖quintic (s.u σ) w‖) volume := fun σ hσ => by
      obtain ⟨f, hf⟩ := s.schwartz σ hσ
      have heq : ∀ w : R3, quintic (s.u σ) w = (schwartzQuintic f : R3 → ℂ) w := fun w => by rw [hf, schwartzQuintic_apply]; rfl
      simp_rw [heq]; exact ⟨(schwartzQuintic f).continuous, ((schwartzQuintic f).integrable (μ := volume)).norm⟩
    have hLHS : Tendsto (fun n : ℕ => G_R ((n : ℝ) + 1) τ - G_R ((n : ℝ) + 1) t) atTop (𝓝 (G τ - G t)) :=
      (hlim_conv K s.u hu_F τ (Ioo_subset_Icc_self hτ)).sub (hlim_conv K s.u hu_F t (Ioo_subset_Icc_self ht))
    have hRHS : Tendsto (fun n : ℕ => ∫ σ in t..τ, G'_R ((n : ℝ) + 1) σ) atTop (𝓝 (∫ σ in t..τ, G' σ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B_unif) ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun n =>
          ((hG'R_contOn ((n : ℝ) + 1) (by positivity)).mono
            (Set.uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self))).aestronglyMeasurable measurableSet_uIoc
      · refine Filter.Eventually.of_forall fun n => ae_of_all _ fun σ hσ => ?_
        have hσ_cc : σ ∈ Icc (-l) l := (Set.uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self)) hσ
        have hRn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hRn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hb1 : ‖∫ w : R3, ((cutoffFun ((n : ℝ) + 1) w : ℝ) : ℂ) * (K_lap : R3 → ℂ) (x - w) * s.u σ w‖ ≤ C_lap := by
          refine (norm_integral_le_integral_norm _).trans ((integral_mono ?_ (hClap σ hσ_cc).1 fun w => ?_).trans (hClap σ hσ_cc).2)
          · exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun _).continuous).mul
              (K_lap.continuous.comp (continuous_const.sub continuous_id))).mul (hu_F σ hσ_cc).1).integrable_of_hasCompactSupport
              (((hasCompactSupport_cutoffFun hRn_pos).comp_left Complex.ofReal_zero).mul_right.mul_right) |>.norm
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
            exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _))
              (norm_le_one_add_pow6 _) (norm_nonneg _) (norm_nonneg _)
        have hb3 : ‖∫ w : R3, ((cutoffFun ((n : ℝ) + 1) w : ℝ) : ℂ) * (K : R3 → ℂ) (x - w) * quintic (s.u σ) w‖ ≤ C_K := by
          refine (norm_integral_le_integral_norm _).trans ((integral_mono ?_ (hCK σ hσ_cc).1 fun w => ?_).trans (hCK σ hσ_cc).2)
          · exact (((Complex.continuous_ofReal.comp (contDiff_cutoffFun _).continuous).mul
              (K.continuous.comp (continuous_const.sub continuous_id))).mul (hq_F σ hσ_cc).1).integrable_of_hasCompactSupport
              (((hasCompactSupport_cutoffFun hRn_pos).comp_left Complex.ofReal_zero).mul_right.mul_right) |>.norm
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
            exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _))
              (norm_quintic_le_one_add_pow6 _) (norm_nonneg _) (norm_nonneg _)
        have hb2 : ‖∑ m : Fin 3, ∫ w : R3, cutoffErrK K x ((n : ℝ) + 1) m w * s.u σ w‖ ≤
            ∑ m : Fin 3, (M_χ * C_K + 2 * M_χ * C_d1 m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
            (herr_bd ((n : ℝ) + 1) hRn1 σ hσ_cc m).trans (div_le_self (by have := hCd1_nn m; positivity) hRn1))
        dsimp only [G'_R]; rw [norm_mul, Complex.norm_I, one_mul]
        calc ‖_ + _ - _‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ C_lap + (∑ m : Fin 3, (M_χ * C_K + 2 * M_χ * C_d1 m)) + C_K := add_le_add (add_le_add hb1 hb2) hb3
          _ = B_unif := by dsimp only [B_unif]; ring
      · refine ae_of_all _ fun σ hσ => ?_
        have hσ_cc : σ ∈ Icc (-l) l := (Set.uIoc_subset_uIcc.trans (huIcc_sub.trans Ioo_subset_Icc_self)) hσ
        have h2 : Tendsto (fun n : ℕ => ∑ m : Fin 3, ∫ w : R3, cutoffErrK K x ((n : ℝ) + 1) m w * s.u σ w) atTop (𝓝 0) := by
          rw [show (0 : ℂ) = ∑ _m : Fin 3, (0 : ℂ) by simp]
          refine tendsto_finset_sum Finset.univ fun m _ => ?_
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _)
            (fun n => herr_bd ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) σ hσ_cc m) ?_
          have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv] using hinv.const_mul (M_χ * C_K + 2 * M_χ * C_d1 m)
        simpa only [G'_R, G', add_zero] using
          (((hlim_conv K_lap s.u hu_F σ hσ_cc).add h2).sub (hlim_conv K (fun r => quintic (s.u r)) hq_F σ hσ_cc)).const_mul Complex.I
    exact tendsto_nhds_unique (hLHS.congr fun n => hftc n) hRHS
  have hG'_at : ContinuousAt G' t := hG'_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hG'_meas : StronglyMeasurableAtFilter G' (𝓝 t) volume :=
    (hG'_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hI_deriv : HasDerivAt (fun τ => G t + ∫ σ in t..τ, G' σ) (G' t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (f := G') (a := t) (b := t)
      (hG'_cont.mono (by simp [ht.1.le, ht.2.le]) |>.intervalIntegrable) hG'_meas hG'_at
    simpa using h1.const_add (G t)
  have hev : (fun τ => G τ) =ᶠ[𝓝 t] fun τ => G t + ∫ σ in t..τ, G' σ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    have h := hint_id τ hτ; linear_combination h
  have hres := hI_deriv.congr_of_eventuallyEq hev
  have hG'_eq : G' t = Complex.I * ((∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m K) : R3 → ℂ) (x - w)) * s.u t w) -
      ∫ w : R3, (K : R3 → ℂ) (x - w) * quintic (s.u t) w) := by
    dsimp only [G']
    refine congr_arg (Complex.I * ·) (congr_arg (· - _) (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)))
    dsimp only; rw [hKlap_apply]
  rwa [hG'_eq] at hres

/- High-frequency projection `uh_conv` and error `ef_conv`, joint continuity, PDE, and mass/momentum identities -/

noncomputable def uh_conv {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M) (τ : ℝ) (x : R3) : ℂ :=
  s.u τ x - ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (x - w) * s.u τ w

noncomputable def ef_conv {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M) (τ : ℝ) (x : R3) : ℂ :=
  (quintic (s.u τ) x - ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (x - w) * quintic (s.u τ) w) -
    quintic (uh_conv s hM τ) x

lemma uh_conv_eq_P_gtS {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} {f : SchwartzMap R3 ℂ} (hf : s.u τ = f) (x : R3) :
    uh_conv s hM τ x = (P_gtS M hM f : R3 → ℂ) x := by
  dsimp only [uh_conv, P_gtS]
  rw [hf, SchwartzMap.sub_apply, P_leS_eq_conv hM f x]

lemma ef_conv_eq_P_gtS {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} {f : SchwartzMap R3 ℂ} (hf : s.u τ = f) (x : R3) :
    ef_conv s hM τ x = (P_gtS M hM (schwartzQuintic f) : R3 → ℂ) x - quintic (P_gtS M hM f : R3 → ℂ) x := by
  dsimp only [ef_conv, P_gtS]
  have hq : quintic (s.u τ) = (schwartzQuintic f : R3 → ℂ) := by
    ext w; rw [hf, schwartzQuintic_apply]; rfl
  have huh : uh_conv s hM τ = (P_gtS M hM f : R3 → ℂ) := funext (uh_conv_eq_P_gtS s hM hf)
  rw [hq, huh, SchwartzMap.sub_apply, P_leS_eq_conv hM (schwartzQuintic f) x]; rfl

lemma uh_conv_schwartz {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) : ∃ h : SchwartzMap R3 ℂ, uh_conv s hM τ = h := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  exact ⟨P_gtS M hM f, funext (uh_conv_eq_P_gtS s hM hf)⟩

lemma ef_conv_schwartz {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) : ∃ h : SchwartzMap R3 ℂ, ef_conv s hM τ = h := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  refine ⟨P_gtS M hM (schwartzQuintic f) - schwartzQuintic (P_gtS M hM f), funext fun x => ?_⟩
  rw [ef_conv_eq_P_gtS s hM hf x, SchwartzMap.sub_apply, schwartzQuintic_apply]; rfl

lemma pdc_uh_conv_eq {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) (j : Fin 3) (x : R3) :
    pdc j (uh_conv s hM τ) x =
      pdc j (s.u τ) x - ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (x - w) * s.u τ w := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have hsub : uh_conv s hM τ = fun y => (f : R3 → ℂ) y - ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (y - w) * (f : R3 → ℂ) w := by
    ext y; dsimp only [uh_conv]; rw [hf]
  rw [hsub, hf]
  have hd1 := ((f.smooth ⊤).differentiable (by simp) x)
  have hconv_eq : (fun y => ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) = (P_leS M hM f : R3 → ℂ) :=
    funext fun y => (P_leS_eq_conv hM f y).symm
  have hd2 : DifferentiableAt ℝ (fun y => ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    rw [hconv_eq]; exact ((P_leS M hM f).smooth ⊤).differentiable (by simp) x
  have hdp : pdc j (fun y => (f : R3 → ℂ) y - ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x =
      pdc j (f : R3 → ℂ) x - pdc j (fun y => ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    simp only [pdc, fderiv_fun_sub hd1 hd2, sub_apply]
  rw [hdp, pdc_schwartz_conv]

lemma pdc2_uh_conv_eq {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) (j k : Fin 3) (x : R3) :
    pdc k (pdc j (uh_conv s hM τ)) x =
      pdc k (pdc j (s.u τ)) x -
        ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (x - w) * s.u τ w := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have hfun : pdc j (uh_conv s hM τ) = fun y =>
      pdc j (f : R3 → ℂ) y - ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w := by
    ext y; rw [pdc_uh_conv_eq s hM hτ j y, hf]
  rw [hfun, hf]
  have hd1 : DifferentiableAt ℝ (pdc j (f : R3 → ℂ)) x :=
    (contDiff_infty_fderiv_apply (f.smooth ⊤) (e3 j)).differentiable (by simp) x
  have hconv_eq : (fun y => ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) =
      (multOp (fourier (schwartzPdc j (lpKernelS M hM))) f : R3 → ℂ) :=
    funext (schwartz_conv_eq_multOp _ _)
  have hd2 : DifferentiableAt ℝ (fun y => ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    rw [hconv_eq]; exact ((multOp _ f).smooth ⊤).differentiable (by simp) x
  have hdp : pdc k (fun y => pdc j (f : R3 → ℂ) y -
      ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x =
      pdc k (pdc j (f : R3 → ℂ)) x -
      pdc k (fun y => ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    change fderiv ℝ (fun y => pdc j (f : R3 → ℂ) y -
      ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x (e3 k) = _
    rw [fderiv_fun_sub hd1 hd2]; rfl
  rw [hdp, pdc_schwartz_conv]

lemma pdc3_uh_conv_eq {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) (j k m : Fin 3) (x : R3) :
    pdc m (pdc k (pdc j (uh_conv s hM τ))) x =
      pdc m (pdc k (pdc j (s.u τ))) x -
        ∫ w : R3, (schwartzPdc m (schwartzPdc k (schwartzPdc j (lpKernelS M hM))) : R3 → ℂ) (x - w) * s.u τ w := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have hfun : pdc k (pdc j (uh_conv s hM τ)) = fun y =>
      pdc k (pdc j (f : R3 → ℂ)) y -
        ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w := by
    ext y; rw [pdc2_uh_conv_eq s hM hτ j k y, hf]
  rw [hfun, hf]
  have hd1 : DifferentiableAt ℝ (pdc k (pdc j (f : R3 → ℂ))) x :=
    (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (f.smooth ⊤) (e3 j)) (e3 k)).differentiable (by simp) x
  have hconv_eq : (fun y => ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) =
      (multOp (fourier (schwartzPdc k (schwartzPdc j (lpKernelS M hM)))) f : R3 → ℂ) :=
    funext (schwartz_conv_eq_multOp _ _)
  have hd2 : DifferentiableAt ℝ (fun y => ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    rw [hconv_eq]; exact ((multOp _ f).smooth ⊤).differentiable (by simp) x
  have hdp : pdc m (fun y => pdc k (pdc j (f : R3 → ℂ)) y -
      ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x =
      pdc m (pdc k (pdc j (f : R3 → ℂ))) x -
      pdc m (fun y => ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x := by
    change fderiv ℝ (fun y => pdc k (pdc j (f : R3 → ℂ)) y -
      ∫ w : R3, (schwartzPdc k (schwartzPdc j (lpKernelS M hM)) : R3 → ℂ) (y - w) * (f : R3 → ℂ) w) x (e3 m) = _
    rw [fderiv_fun_sub hd1 hd2]; rfl
  rw [hdp, pdc_schwartz_conv]

lemma pdc_quintic_eq {u : R3 → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin 3) (x : R3) :
    pdc j (quintic u) x =
      2 * ((‖u x‖ ^ 2 : ℝ) : ℂ) * ((pd j (rho u) x : ℝ) : ℂ) * u x + ((‖u x‖ ^ 4 : ℝ) : ℂ) * pdc j u x := by
  have hu_d := (hu.differentiable (by simp) x).hasFDerivAt
  have hrho_cd : ContDiff ℝ ∞ (rho u) := by
    have heq : rho u = fun y => (u y).re ^ 2 + (u y).im ^ 2 := by
      ext y; rw [rho, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]; exact ((Complex.reCLM.contDiff.comp hu).pow 2).add ((Complex.imCLM.contDiff.comp hu).pow 2)
  have hrho_d := (hrho_cd.differentiable (by simp) x).hasFDerivAt
  have hq_eq : quintic u = fun y => ((rho u y ^ 2 : ℝ) : ℂ) * u y := by
    ext y; dsimp only [quintic, rho]; congr 2; ring
  have hsq_d : HasFDerivAt (fun y => ((rho u y ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (((2 : ℕ) • (rho u x ^ (2 - 1))) • fderiv ℝ (rho u) x)) x := by
    have h1 := hrho_d.pow 2
    rw [← hrho_d.fderiv] at h1
    exact Complex.ofRealCLM.hasFDerivAt.comp x h1
  have hmul_d : HasFDerivAt (fun y => ((rho u y ^ 2 : ℝ) : ℂ) * u y) _ x := hsq_d.mul hu_d
  change fderiv ℝ (quintic u) x (e3 j) = _
  rw [hq_eq, hmul_d.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, nsmul_eq_mul, rho, pd, pdc]
  push_cast; norm_num; ring

lemma pdc_ef_conv_eq {l : ℝ} (s : LocalSchwartzSolution l) {M : ℝ} (hM : 0 < M)
    {τ : ℝ} (hτ : τ ∈ Icc (-l) l) (j : Fin 3) (x : R3) :
    pdc j (ef_conv s hM τ) x =
      pdc j (quintic (s.u τ)) x -
      (∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (x - w) * quintic (s.u τ) w) -
      pdc j (quintic (uh_conv s hM τ)) x := by
  obtain ⟨f, hf⟩ := s.schwartz τ hτ
  have hqf : quintic (s.u τ) = (schwartzQuintic f : R3 → ℂ) := by ext w; rw [hf, schwartzQuintic_apply]; rfl
  have huhf : uh_conv s hM τ = (P_gtS M hM f : R3 → ℂ) := funext (uh_conv_eq_P_gtS s hM hf)
  have hquh_eq : quintic (uh_conv s hM τ) = (schwartzQuintic (P_gtS M hM f) : R3 → ℂ) := by
    ext w; rw [huhf, schwartzQuintic_apply]; rfl
  have hconv_eq : (fun y => ∫ w, (lpKernelS M hM : R3 → ℂ) (y - w) * (schwartzQuintic f : R3 → ℂ) w) =
      (P_leS M hM (schwartzQuintic f) : R3 → ℂ) := funext fun y => (P_leS_eq_conv hM (schwartzQuintic f) y).symm
  have hef_eq : ef_conv s hM τ = fun y => (schwartzQuintic f : R3 → ℂ) y -
      (∫ w, (lpKernelS M hM : R3 → ℂ) (y - w) * (schwartzQuintic f : R3 → ℂ) w) -
      (schwartzQuintic (P_gtS M hM f) : R3 → ℂ) y := by
    ext y; dsimp only [ef_conv]; rw [hqf, hquh_eq]
  have hd1 := ((schwartzQuintic f).smooth ⊤).differentiable (by simp) x
  have hd2 : DifferentiableAt ℝ (fun y => ∫ w, (lpKernelS M hM : R3 → ℂ) (y - w) * (schwartzQuintic f : R3 → ℂ) w) x := by
    rw [hconv_eq]; exact ((P_leS M hM (schwartzQuintic f)).smooth ⊤).differentiable (by simp) x
  have hd3 := ((schwartzQuintic (P_gtS M hM f)).smooth ⊤).differentiable (by simp) x
  have hd12 : DifferentiableAt ℝ (fun y => (schwartzQuintic f : R3 → ℂ) y -
      ∫ w, (lpKernelS M hM : R3 → ℂ) (y - w) * (schwartzQuintic f : R3 → ℂ) w) x := hd1.sub hd2
  have hdp : pdc j (ef_conv s hM τ) x =
      pdc j (schwartzQuintic f : R3 → ℂ) x -
      pdc j (fun y => ∫ w, (lpKernelS M hM : R3 → ℂ) (y - w) * (schwartzQuintic f : R3 → ℂ) w) x -
      pdc j (schwartzQuintic (P_gtS M hM f) : R3 → ℂ) x := by
    rw [hef_eq]; simp only [pdc, fderiv_fun_sub hd12 hd3, fderiv_fun_sub hd1 hd2, sub_apply]
  rw [hdp, pdc_schwartz_conv, ← hqf, ← hquh_eq]

set_option maxHeartbeats 600000 in
lemma uh_conv_continuousOn {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) {M : ℝ} (hM : 0 < M) :
    ContinuousOn (Function.uncurry (uh_conv s hM)) (Icc (-l) l ×ˢ univ) ∧
    (∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (uh_conv s hM τ) x) (Icc (-l) l ×ˢ univ)) ∧
    (∀ j k : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc k (pdc j (uh_conv s hM τ)) x) (Icc (-l) l ×ˢ univ)) ∧
    (∀ j k m : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc m (pdc k (pdc j (uh_conv s hM τ))) x) (Icc (-l) l ×ˢ univ)) ∧
    ContinuousOn (Function.uncurry (ef_conv s hM)) (Icc (-l) l ×ˢ univ) ∧
    (∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (ef_conv s hM τ) x) (Icc (-l) l ×ˢ univ)) := by
  have h0 : ContinuousOn (Function.uncurry (uh_conv s hM)) (Icc (-l) l ×ˢ univ) :=
    s.smooth.continuousOn.sub (conv_continuousOn_of_L6 hl hE s hE_bd (lpKernelS M hM)
      s.smooth.continuousOn fun _ _ _ => norm_le_one_add_pow6 _)
  have h1 : ∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (uh_conv s hM τ) x) (Icc (-l) l ×ˢ univ) := fun j =>
    ((contDiffOn_spatial_pdc hl s.smooth j).continuousOn.sub
      (conv_continuousOn_of_L6 hl hE s hE_bd (schwartzPdc j (lpKernelS M hM))
        s.smooth.continuousOn fun _ _ _ => norm_le_one_add_pow6 _)).congr fun p hp => pdc_uh_conv_eq s hM hp.1 j p.2
  have h2 : ∀ j k : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc k (pdc j (uh_conv s hM τ)) x) (Icc (-l) l ×ˢ univ) := fun j k =>
    ((contDiffOn_spatial_pdc hl (contDiffOn_spatial_pdc hl s.smooth j) k).continuousOn.sub
      (conv_continuousOn_of_L6 hl hE s hE_bd (schwartzPdc k (schwartzPdc j (lpKernelS M hM)))
        s.smooth.continuousOn fun _ _ _ => norm_le_one_add_pow6 _)).congr fun p hp => pdc2_uh_conv_eq s hM hp.1 j k p.2
  have h3 : ∀ j k m : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc m (pdc k (pdc j (uh_conv s hM τ))) x) (Icc (-l) l ×ˢ univ) := fun j k m =>
    ((contDiffOn_spatial_pdc hl (contDiffOn_spatial_pdc hl (contDiffOn_spatial_pdc hl s.smooth j) k) m).continuousOn.sub
      (conv_continuousOn_of_L6 hl hE s hE_bd (schwartzPdc m (schwartzPdc k (schwartzPdc j (lpKernelS M hM))))
        s.smooth.continuousOn fun _ _ _ => norm_le_one_add_pow6 _)).congr fun p hp => pdc3_uh_conv_eq s hM hp.1 j k m p.2
  have hq_c : ContinuousOn (Function.uncurry fun τ x => quintic (s.u τ) x) (Icc (-l) l ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn (s.smooth.continuousOn.norm.pow 4)).mul s.smooth.continuousOn
  have hquh_c : ContinuousOn (Function.uncurry fun τ x => quintic (uh_conv s hM τ) x) (Icc (-l) l ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn (h0.norm.pow 4)).mul h0
  have hef0 : ContinuousOn (Function.uncurry (ef_conv s hM)) (Icc (-l) l ×ˢ univ) :=
    (hq_c.sub (conv_continuousOn_of_L6 hl hE s hE_bd (lpKernelS M hM) hq_c
      fun _ _ _ => norm_quintic_le_one_add_pow6 _)).sub hquh_c
  have hpd_quintic_of : ∀ (v : ℝ → R3 → ℂ),
      (∀ τ ∈ Icc (-l) l, ∃ f : SchwartzMap R3 ℂ, v τ = (f : R3 → ℂ)) →
      ContinuousOn (Function.uncurry v) (Icc (-l) l ×ˢ univ) →
      (∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (v τ) x) (Icc (-l) l ×ˢ univ)) →
      ∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (quintic (v τ)) x) (Icc (-l) l ×ˢ univ) := by
    intro v hv_sch hv0 hv1 j
    have hv0' : ContinuousOn (fun p : ℝ × R3 => v p.1 p.2) (Icc (-l) l ×ˢ univ) := hv0
    have hv1' : ContinuousOn (fun p : ℝ × R3 => pdc j (v p.1) p.2) (Icc (-l) l ×ˢ univ) := hv1 j
    have hrho_rhs : ContinuousOn (fun p : ℝ × R3 => 2 * (starRingEnd ℂ (v p.1 p.2) * pdc j (v p.1) p.2).re) (Icc (-l) l ×ˢ univ) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hv0').mul hv1'))
    have hrho_c : ContinuousOn (fun p : ℝ × R3 => pd j (rho (v p.1)) p.2) (Icc (-l) l ×ˢ univ) :=
      hrho_rhs.congr fun p hp => by
        obtain ⟨f, hf⟩ := hv_sch p.1 hp.1
        dsimp only; rw [hf]; exact pd_rho_eq (f.smooth ⊤) j p.2
    have hq_rhs : ContinuousOn (fun p : ℝ × R3 =>
        2 * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ) * ((pd j (rho (v p.1)) p.2 : ℝ) : ℂ) * v p.1 p.2 +
          ((‖v p.1 p.2‖ ^ 4 : ℝ) : ℂ) * pdc j (v p.1) p.2) (Icc (-l) l ×ˢ univ) :=
      (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hv0'.norm.pow 2))).mul
        (Complex.continuous_ofReal.comp_continuousOn hrho_c)).mul hv0').add
        ((Complex.continuous_ofReal.comp_continuousOn (hv0'.norm.pow 4)).mul hv1')
    exact hq_rhs.congr fun p hp => by
      obtain ⟨f, hf⟩ := hv_sch p.1 hp.1
      change pdc j (quintic (v p.1)) p.2 = _
      dsimp only; rw [hf]; exact pdc_quintic_eq (f.smooth ⊤) j p.2
  have hef1 : ∀ j : Fin 3, ContinuousOn (Function.uncurry fun τ x => pdc j (ef_conv s hM τ) x) (Icc (-l) l ×ˢ univ) := fun j => by
    have hpd_q := hpd_quintic_of s.u (fun τ hτ => s.schwartz τ hτ) s.smooth.continuousOn
      (fun m => (contDiffOn_spatial_pdc hl s.smooth m).continuousOn) j
    have hpd_quh := hpd_quintic_of (uh_conv s hM) (fun τ hτ => uh_conv_schwartz s hM hτ) h0 h1 j
    have hconv_j := conv_continuousOn_of_L6 hl hE s hE_bd (schwartzPdc j (lpKernelS M hM)) hq_c
      fun _ _ _ => norm_quintic_le_one_add_pow6 _
    refine ContinuousOn.congr (f := fun p : ℝ × R3 => pdc j (quintic (s.u p.1)) p.2 -
        (∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (p.2 - w) * quintic (s.u p.1) w) -
        pdc j (quintic (uh_conv s hM p.1)) p.2) ((hpd_q.sub hconv_j).sub hpd_quh) fun p hp => ?_
    exact pdc_ef_conv_eq s hM hp.1 j p.2
  exact ⟨h0, h1, h2, h3, hef0, hef1⟩

lemma uh_conv_hasDerivAt_time {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) {M : ℝ} (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    HasDerivAt (fun τ => uh_conv s hM τ x)
      (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x)) t := by
  have ht_cc : t ∈ Icc (-l) l := Ioo_subset_Icc_self ht
  have hu_d : HasDerivAt (fun τ => s.u τ x) (Complex.I * (Δ (s.u t) x - quintic (s.u t) x)) t := by
    have hcd := (sol_contDiffAt_open s ht x).comp t ((contDiffAt_id (x := t)).prodMk contDiffAt_const)
    have hd : HasDerivAt (fun τ => s.u τ x) (deriv (fun τ => s.u τ x) t) t :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    rwa [sol_deriv_eq_nls s ht_cc x] at hd
  have hsub := hu_d.sub (conv_u_hasDerivAt_time hl hE s hE_bd (lpKernelS M hM) x ht)
  obtain ⟨f, hf⟩ := s.schwartz t ht_cc
  obtain ⟨h, hh⟩ := uh_conv_schwartz s hM ht_cc
  have hlap_u : Δ (s.u t) x = ∑ m : Fin 3, pdc m (pdc m (s.u t)) x := by
    rw [hf]; exact laplacian_eq_sum_pdc ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x
  have hlap_uh : Δ (uh_conv s hM t) x = ∑ m : Fin 3, pdc m (pdc m (uh_conv s hM t)) x := by
    rw [hh]; exact laplacian_eq_sum_pdc ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x
  have hsum_conv : ∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m (lpKernelS M hM)) : R3 → ℂ) (x - w)) * s.u t w =
      ∑ m : Fin 3, ∫ w : R3, (schwartzPdc m (schwartzPdc m (lpKernelS M hM)) : R3 → ℂ) (x - w) * s.u t w := by
    simp_rw [Finset.sum_mul]
    exact integral_finset_sum Finset.univ fun m _ => by
      set H := schwartzPdc m (schwartzPdc m (lpKernelS M hM))
      obtain ⟨CK, hCK⟩ := H.decay' 0 0
      have hCK' : ∀ z, ‖(H : R3 → ℂ) z‖ ≤ max CK 0 := fun z => by
        have h1 := hCK z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
        exact h1.trans (le_max_left _ _)
      refine ((by rw [hf]; exact f.integrable.norm : Integrable (fun w => ‖s.u t w‖) volume).const_mul (max CK 0)).mono'
        ((H.continuous.comp (continuous_const.sub continuous_id)).mul (by rw [hf]; exact f.continuous)).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCK' _) (norm_nonneg _))
  have hrhs_eq : Complex.I * (Δ (s.u t) x - quintic (s.u t) x) -
      Complex.I * ((∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m (lpKernelS M hM)) : R3 → ℂ) (x - w)) * s.u t w) -
        ∫ w : R3, (lpKernelS M hM : R3 → ℂ) (x - w) * quintic (s.u t) w) =
      Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x) := by
    rw [hlap_u, hlap_uh, hsum_conv]
    simp_rw [pdc2_uh_conv_eq s hM ht_cc]
    rw [Finset.sum_sub_distrib]; dsimp only [ef_conv]; ring
  rwa [hrhs_eq] at hsub

lemma pdc_uh_conv_hasDerivAt_time {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) {M : ℝ} (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (j : Fin 3) (x : R3) :
    HasDerivAt (fun τ => pdc j (uh_conv s hM τ) x)
      (Complex.I * (pdc j (Δ (uh_conv s hM t)) x - pdc j (quintic (uh_conv s hM t)) x - pdc j (ef_conv s hM t) x)) t := by
  have ht_cc : t ∈ Icc (-l) l := Ioo_subset_Icc_self ht
  have hu_j : HasDerivAt (fun τ => pdc j (s.u τ) x) (Complex.I * (pdc j (Δ (s.u t)) x - pdc j (quintic (s.u t)) x)) t := by
    have hcomm : HasDerivAt (fun τ => pdc j (s.u τ) x) (pdc j (fun y => deriv (fun τ => s.u τ y) t) x) t :=
      time_spatial_comm ((sol_contDiffAt_open s ht x).of_le (WithTop.coe_le_coe.mpr le_top)) j
    have heq_dt : (fun y : R3 => deriv (fun τ => s.u τ y) t) = fun y => Complex.I * (Δ (s.u t) y - quintic (s.u t) y) :=
      funext (sol_deriv_eq_nls s ht_cc)
    have hval : pdc j (fun y => deriv (fun τ => s.u τ y) t) x =
        Complex.I * (pdc j (Δ (s.u t)) x - pdc j (quintic (s.u t)) x) := by
      obtain ⟨f, hf⟩ := s.schwartz t ht_cc
      have hlap_cd : ContDiff ℝ ∞ (Δ (s.u t)) := by
        have h1 : Δ (s.u t) = fun y => ∑ m : Fin 3, pdc m (pdc m (f : R3 → ℂ)) y := by
          ext y; rw [hf]; exact laplacian_eq_sum_pdc ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
        rw [h1]; exact ContDiff.sum fun m _ => contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (f.smooth ⊤) (e3 m)) (e3 m)
      have hq_cd : ContDiff ℝ ∞ (quintic (s.u t)) := by
        have h1 : quintic (s.u t) = (schwartzQuintic f : R3 → ℂ) := by ext y; rw [hf, schwartzQuintic_apply]; rfl
        rw [h1]; exact (schwartzQuintic f).smooth ⊤
      rw [heq_dt]
      have hd1 := hlap_cd.differentiable (by simp) x
      have hd2 := hq_cd.differentiable (by simp) x
      have hsub_d : DifferentiableAt ℝ (fun y => Δ (s.u t) y - quintic (s.u t) y) x := hd1.sub hd2
      change fderiv ℝ (fun y => Complex.I * (Δ (s.u t) y - quintic (s.u t) y)) x (e3 j) = _
      rw [fderiv_const_mul hsub_d, fderiv_fun_sub hd1 hd2]; rfl
    rwa [hval] at hcomm
  have hconv_d := conv_u_hasDerivAt_time hl hE s hE_bd (schwartzPdc j (lpKernelS M hM)) x ht
  have hev : (fun τ => pdc j (uh_conv s hM τ) x) =ᶠ[𝓝 t]
      fun τ => pdc j (s.u τ) x - ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (x - w) * s.u τ w := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact pdc_uh_conv_eq s hM (Ioo_subset_Icc_self hτ) j x
  have hsub := (hu_j.sub hconv_d).congr_of_eventuallyEq hev
  obtain ⟨f, hf⟩ := s.schwartz t ht_cc
  obtain ⟨h, hh⟩ := uh_conv_schwartz s hM ht_cc
  have hlap_u : pdc j (Δ (s.u t)) x = ∑ m : Fin 3, pdc j (pdc m (pdc m (s.u t))) x := by
    have h1 : Δ (s.u t) = fun y => ∑ m : Fin 3, pdc m (pdc m (s.u t)) y :=
      funext fun y => by rw [hf]; exact laplacian_eq_sum_pdc ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
    have hdm : ∀ m : Fin 3, DifferentiableAt ℝ (fun y => pdc m (pdc m (s.u t)) y) x := fun m => by
      rw [hf]; exact (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (f.smooth ⊤) (e3 m)) (e3 m)).differentiable (by simp) x
    rw [h1]; change fderiv ℝ (fun y => ∑ m : Fin 3, pdc m (pdc m (s.u t)) y) x (e3 j) = _
    rw [fderiv_fun_sum fun m _ => hdm m]; simp only [sum_apply]; rfl
  have hlap_uh : pdc j (Δ (uh_conv s hM t)) x = ∑ m : Fin 3, pdc j (pdc m (pdc m (uh_conv s hM t))) x := by
    have h1 : Δ (uh_conv s hM t) = fun y => ∑ m : Fin 3, pdc m (pdc m (uh_conv s hM t)) y :=
      funext fun y => by rw [hh]; exact laplacian_eq_sum_pdc ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
    have hdm : ∀ m : Fin 3, DifferentiableAt ℝ (fun y => pdc m (pdc m (uh_conv s hM t)) y) x := fun m => by
      rw [hh]; exact (contDiff_infty_fderiv_apply (contDiff_infty_fderiv_apply (h.smooth ⊤) (e3 m)) (e3 m)).differentiable (by simp) x
    rw [h1]; change fderiv ℝ (fun y => ∑ m : Fin 3, pdc m (pdc m (uh_conv s hM t)) y) x (e3 j) = _
    rw [fderiv_fun_sum fun m _ => hdm m]; simp only [sum_apply]; rfl
  have hswap_K : ∀ m : Fin 3, schwartzPdc m (schwartzPdc m (schwartzPdc j (lpKernelS M hM))) =
      schwartzPdc j (schwartzPdc m (schwartzPdc m (lpKernelS M hM))) := fun m => by
    ext y
    have hK := (lpKernelS M hM).smooth ⊤
    have h1 : pdc m (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) = pdc j (schwartzPdc m (lpKernelS M hM) : R3 → ℂ) :=
      funext fun w => pdc_swap (hK.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) m j
    change pdc m (pdc m (schwartzPdc j (lpKernelS M hM) : R3 → ℂ)) y = pdc j (pdc m (schwartzPdc m (lpKernelS M hM) : R3 → ℂ)) y
    rw [h1]
    exact pdc_swap ((contDiff_infty_fderiv_apply hK (e3 m)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) m j
  have hsum_conv : ∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m (schwartzPdc j (lpKernelS M hM))) : R3 → ℂ) (x - w)) * s.u t w =
      ∑ m : Fin 3, ∫ w : R3, (schwartzPdc j (schwartzPdc m (schwartzPdc m (lpKernelS M hM))) : R3 → ℂ) (x - w) * s.u t w := by
    simp_rw [hswap_K, Finset.sum_mul]
    exact integral_finset_sum Finset.univ fun m _ => by
      set H := schwartzPdc j (schwartzPdc m (schwartzPdc m (lpKernelS M hM)))
      obtain ⟨CK, hCK⟩ := H.decay' 0 0
      have hCK' : ∀ z, ‖(H : R3 → ℂ) z‖ ≤ max CK 0 := fun z => by
        have h1 := hCK z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
        exact h1.trans (le_max_left _ _)
      refine ((by rw [hf]; exact f.integrable.norm : Integrable (fun w => ‖s.u t w‖) volume).const_mul (max CK 0)).mono'
        ((H.continuous.comp (continuous_const.sub continuous_id)).mul (by rw [hf]; exact f.continuous)).aestronglyMeasurable
        (ae_of_all _ fun w => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCK' _) (norm_nonneg _))
  have hrhs_eq : Complex.I * (pdc j (Δ (s.u t)) x - pdc j (quintic (s.u t)) x) -
      Complex.I * ((∫ w : R3, (∑ m : Fin 3, (schwartzPdc m (schwartzPdc m (schwartzPdc j (lpKernelS M hM))) : R3 → ℂ) (x - w)) * s.u t w) -
        ∫ w : R3, (schwartzPdc j (lpKernelS M hM) : R3 → ℂ) (x - w) * quintic (s.u t) w) =
      Complex.I * (pdc j (Δ (uh_conv s hM t)) x - pdc j (quintic (uh_conv s hM t)) x - pdc j (ef_conv s hM t) x) := by
    rw [hlap_u, hlap_uh, hsum_conv, pdc_ef_conv_eq s hM ht_cc j x]
    simp_rw [pdc3_uh_conv_eq s hM ht_cc]
    rw [Finset.sum_sub_distrib]; ring
  rwa [hrhs_eq] at hsub

lemma perturbed_mass_continuity {l E : ℝ} (hl : 0 < l) (hE : 0 < E) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) {M : ℝ} (hM : 0 < M)
    {t : ℝ} (ht : t ∈ Ioo (-l) l) (x : R3) :
    HasDerivAt (fun τ => rho (uh_conv s hM τ) x)
      (-2 * (∑ j : Fin 3, pd j (mom (uh_conv s hM t) j) x) +
        2 * (ef_conv s hM t x * starRingEnd ℂ (uh_conv s hM t x)).im) t := by
  have hu_d := uh_conv_hasDerivAt_time hl hE s hE_bd hM ht x
  have hre : HasDerivAt (fun τ => (starRingEnd ℂ (uh_conv s hM τ x) * uh_conv s hM τ x).re)
      (2 * (starRingEnd ℂ (uh_conv s hM t x) *
        (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x))).re) t := by
    have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hu_d
    have hmul : HasDerivAt (fun τ => (starRingEnd ℂ (uh_conv s hM τ x) * uh_conv s hM τ x).re)
        ((starRingEnd ℂ (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x)) * uh_conv s hM t x +
          starRingEnd ℂ (uh_conv s hM t x) * (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x))).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hconj.mul hu_d)
    have hval : (starRingEnd ℂ (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x)) * uh_conv s hM t x +
          starRingEnd ℂ (uh_conv s hM t x) * (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x))).re =
        2 * (starRingEnd ℂ (uh_conv s hM t x) *
          (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x))).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rwa [hval] at hmul
  have hrho_eq : (fun τ => rho (uh_conv s hM τ) x) =
      fun τ => (starRingEnd ℂ (uh_conv s hM τ x) * uh_conv s hM τ x).re := by
    ext τ; rw [rho, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hrho_eq]
  obtain ⟨h, hh⟩ := uh_conv_schwartz s hM (Ioo_subset_Icc_self ht)
  have hdiv_mom : ∑ j : Fin 3, pd j (mom (uh_conv s hM t) j) x =
      (starRingEnd ℂ (uh_conv s hM t x) * Δ (uh_conv s hM t) x).im := by
    have hpd_j : ∀ j : Fin 3, pd j (mom (uh_conv s hM t) j) x =
        (starRingEnd ℂ (uh_conv s hM t x) * pdc j (pdc j (uh_conv s hM t)) x).im := fun j => by
      have hcd : ContDiff ℝ ∞ (uh_conv s hM t) := by rw [hh]; exact h.smooth ⊤
      have hd1 : HasFDerivAt (fun y => starRingEnd ℂ (uh_conv s hM t y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (uh_conv s hM t) x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x (hcd.differentiable (by simp) x).hasFDerivAt
      have hd2 := (contDiff_infty_fderiv_apply hcd (e3 j)).differentiable (by simp) x |>.hasFDerivAt
      have him_d : HasFDerivAt (fun y => (starRingEnd ℂ (uh_conv s hM t y) * pdc j (uh_conv s hM t) y).im) _ x :=
        Complex.imCLM.hasFDerivAt.comp x (hd1.mul hd2)
      change fderiv ℝ (fun y => (starRingEnd ℂ (uh_conv s hM t y) * pdc j (uh_conv s hM t) y).im) x (e3 j) = _
      rw [him_d.fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
        ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
      change (starRingEnd ℂ (uh_conv s hM t x) * pdc j (pdc j (uh_conv s hM t)) x +
        pdc j (uh_conv s hM t) x * starRingEnd ℂ (pdc j (uh_conv s hM t) x)).im = _
      have hself : (pdc j (uh_conv s hM t) x * starRingEnd ℂ (pdc j (uh_conv s hM t) x)).im = 0 := by
        rw [Complex.mul_conj, Complex.ofReal_im]
      rw [Complex.add_im, hself, add_zero]
    simp_rw [hpd_j]
    rw [show Δ (uh_conv s hM t) x = ∑ j : Fin 3, pdc j (pdc j (uh_conv s hM t)) x from by
      rw [hh]; exact laplacian_eq_sum_pdc ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x]
    rw [Finset.mul_sum, Complex.im_sum]
  have hval_eq : 2 * (starRingEnd ℂ (uh_conv s hM t x) *
        (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x))).re =
      -2 * (∑ j : Fin 3, pd j (mom (uh_conv s hM t) j) x) +
        2 * (ef_conv s hM t x * starRingEnd ℂ (uh_conv s hM t x)).im := by
    rw [hdiv_mom]
    have hq_im : (starRingEnd ℂ (uh_conv s hM t x) * quintic (uh_conv s hM t) x).im = 0 := by
      dsimp only [quintic]
      have : starRingEnd ℂ (uh_conv s hM t x) * (((‖uh_conv s hM t x‖ ^ 4 : ℝ) : ℂ) * uh_conv s hM t x) =
          ((‖uh_conv s hM t x‖ ^ 6 : ℝ) : ℂ) := by
        have h1 : starRingEnd ℂ (uh_conv s hM t x) * uh_conv s hM t x = ((‖uh_conv s hM t x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc _ = ((‖uh_conv s hM t x‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ (uh_conv s hM t x) * uh_conv s hM t x) := by ring
          _ = ((‖uh_conv s hM t x‖ ^ 4 : ℝ) : ℂ) * ((‖uh_conv s hM t x‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
          _ = ((‖uh_conv s hM t x‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_im]
    have hI_re : ∀ z : ℂ, (Complex.I * z).re = -z.im := fun z => by simp [Complex.mul_re]
    rw [show starRingEnd ℂ (uh_conv s hM t x) * (Complex.I * (Δ (uh_conv s hM t) x - quintic (uh_conv s hM t) x - ef_conv s hM t x)) =
        Complex.I * (starRingEnd ℂ (uh_conv s hM t x) * Δ (uh_conv s hM t) x -
          starRingEnd ℂ (uh_conv s hM t x) * quintic (uh_conv s hM t) x -
          ef_conv s hM t x * starRingEnd ℂ (uh_conv s hM t x)) by ring]
    rw [hI_re, Complex.sub_im, Complex.sub_im, hq_im]; ring
  rwa [hval_eq] at hre


lemma aestronglyMeasurable_integral_of_continuousOn {l a b : ℝ} (hla : -l ≤ a) (hbl : b ≤ l)
    {F : ℝ → R3 → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ)) :
    AEStronglyMeasurable (fun τ => ∫ x : R3, F τ x) (volume.restrict (Icc a b)) := by
  have hm : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Icc a b)).prod volume) := by
    have hsub : Icc a b ×ˢ (univ : Set R3) ⊆ Icc (-l) l ×ˢ univ :=
      Set.prod_mono (fun τ hτ => ⟨hla.trans hτ.1, hτ.2.trans hbl⟩) Subset.rfl
    have hmeas_eq : (volume.restrict (Icc a b)).prod (volume : Measure R3) =
        ((volume : Measure ℝ).prod volume).restrict (Icc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeas_eq]
    exact (hF.mono hsub).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  exact hm.integral_prod_right'


lemma uh_conv_bounds {l E M : ℝ} (hE : 0 < E) (hM : 0 < M) (s : LocalSchwartzSolution l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) {t : ℝ} (ht : t ∈ Icc (-l) l) :
    Integrable (fun x => ‖uh_conv s hM t x‖ ^ 2) volume ∧
    Integrable (fun x => ‖uh_conv s hM t x‖ ^ 6) volume ∧
    Integrable (g2 (uh_conv s hM t)) volume ∧
    (∫ x, ‖uh_conv s hM t x‖ ^ 2 ≤ 3 * E / (4 * Real.pi ^ 2 * M ^ 2)) ∧
    (∫ x, ‖uh_conv s hM t x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3) ∧
    (∫ x, g2 (uh_conv s hM t) x ≤ 3 * E) := by
  obtain ⟨f, hf⟩ := s.schwartz t ht
  have huhf : uh_conv s hM t = (P_gtS M hM f : R3 → ℂ) := funext (uh_conv_eq_P_gtS s hM hf)
  have hKu : ∫ x, g2 (f : R3 → ℂ) x ≤ 3 * E := by
    have he := energy_eq_split f
    have hEt : energy (f : R3 → ℂ) ≤ (6 / 5) * E := by rw [← hf]; exact hE_bd t ht
    have h6nn : 0 ≤ ∫ x, ‖(f : R3 → ℂ) x‖ ^ 6 := integral_nonneg fun _ => by positivity
    linarith
  have hKuh : ∫ x, g2 (uh_conv s hM t) x ≤ 3 * E := by rw [huhf]; exact (g2_P_gtS_le M hM f).trans hKu
  have hL2 : ∫ x, ‖uh_conv s hM t x‖ ^ 2 ≤ 3 * E / (4 * Real.pi ^ 2 * M ^ 2) := by
    rw [huhf]; have h1 := P_gtS_L2_le_grad hM f
    have hnn_l : 0 ≤ ∫ x, ‖(P_gtS M hM f : R3 → ℂ) x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsum_g2 : ∑ j : Fin 3, ∫ x, ‖fderiv ℝ (f : R3 → ℂ) x (e3 j)‖ ^ 2 = ∫ x, g2 (f : R3 → ℂ) x := by
      unfold g2; exact (integral_finset_sum Finset.univ fun j _ =>
        ((schwartzPdc j f).memLp 2 volume).norm.integrable_sq.congr
          (ae_of_all _ fun x => by simp [schwartzPdc_apply])).symm
    rw [hsum_g2] at h1
    have hnn_r : 0 ≤ ∫ x, g2 (f : R3 → ℂ) x := integral_nonneg fun _ => g2_nonneg _ _
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hnn_l _) h1 2
    rw [← Real.rpow_natCast ((∫ x, ‖(P_gtS M hM f : R3 → ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hnn_l, mul_pow,
      ← Real.rpow_natCast ((∫ x, g2 (f : R3 → ℂ) x) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hnn_r] at hsq
    have h12 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
    rw [h12, Real.rpow_one, Real.rpow_one] at hsq
    refine (hsq.trans (mul_le_mul_of_nonneg_left hKu (sq_nonneg _))).trans_eq ?_
    field_simp [Real.pi_pos.ne', hM.ne']; ring
  have hL6 : ∫ x, ‖uh_conv s hM t x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 := by
    rw [huhf]; have hsob := OMA.Energy3D.sobolev_L6_le_H1 (P_gtS M hM f)
    have hsum : ∑ j : Fin 3, ∫ x, ‖OMA.Energy3D.pdc j (P_gtS M hM f : R3 → ℂ) x‖ ^ 2 = ∫ x, g2 (P_gtS M hM f : R3 → ℂ) x := by
      have hint : ∀ j : Fin 3, Integrable (fun x : R3 => ‖OMA.Energy3D.pdc j (P_gtS M hM f : R3 → ℂ) x‖ ^ 2) volume := fun j =>
        ((schwartzPdc j (P_gtS M hM f)).memLp 2 volume).norm.integrable_sq.congr
          (ae_of_all _ fun x => by simp [OMA.Energy3D.pdc, OMA.Energy3D.e3, schwartzPdc_apply, e3])
      rw [← integral_finset_sum Finset.univ fun j _ => hint j]
      rfl
    rw [hsum] at hsob
    have hkin' : ∫ x, g2 (P_gtS M hM f : R3 → ℂ) x ≤ 3 * E := by rwa [← huhf]
    exact hsob.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => g2_nonneg _ _) hkin' 3) (by norm_num))
  exact ⟨by rw [huhf]; exact OMA.Energy3D.schwartz_integrable_pow _ 2 (by norm_num),
    by rw [huhf]; exact OMA.Energy3D.schwartz_integrable_pow _ 6 (by norm_num),
    by rw [huhf]; exact g2_integrable _, hL2, hL6, hKuh⟩


end OMA.FLIMH1

/-!
Tail proof for Leaf 13 (`Cascade.H3.R1.H2` — Mass conservation for finite-mass H^1 limit solutions).
Relies on `OMA.Energy3D` (`R3`, `e3`, `pdc`, `sobolev_L6_le_H1`, `plancherel_L2`, `plancherel_kinetic_exact`,
`P_gtS`, `P_leS`, `φScaled`, `fourier_P_gtS`, `schwartzQuintic`, `c0h1_grad_L2_le`) and
`OMA.FLIMH1` (`cutoffFun`, `cutoffFun_pd_bounds`, `ibp_coord_real`, `hasDerivAt_integral_compact`,
`continuousOn_integral_compact`, `uh_conv`, `ef_conv`, `uh_conv_continuousOn`, `perturbed_mass_continuity`,
`uh_conv_schwartz`, `ef_conv_schwartz`, `lpKernelS`, `P_leS_eq_conv`).
-/

namespace OMA.CascadeH3H2

open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.KV_FLIM_H3 OMA.FLIMH1
open scoped ENNReal NNReal BigOperators ContDiff

lemma plancherel_inner_schwartz (f g : SchwartzMap R3 ℂ) :
    ∫ x : R3, (f : R3 → ℂ) x * starRingEnd ℂ ((g : R3 → ℂ) x) =
      ∫ ξ : R3, fourier (f : R3 → ℂ) ξ * starRingEnd ℂ (fourier (g : R3 → ℂ) ξ) := by
  -- Polarization from `plancherel_L2`
  have hpol : ∀ a b : ℂ, a * starRingEnd ℂ b =
      (1 / 4 : ℂ) * (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) - ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ))) := fun a b => by
    have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h1, map_add, map_sub, map_mul, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hL2 : ∀ h : SchwartzMap R3 ℂ,
      ∫ x : R3, ((‖(h : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : R3, ((‖fourier (h : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := fun h => by
    have h1 := Complex.ofRealCLM.integral_comp_comm (OMA.Energy3D.schwartz_integrable_pow h 2 (by norm_num))
    have h2 := Complex.ofRealCLM.integral_comp_comm (OMA.Energy3D.schwartz_integrable_pow (SchwartzMap.fourierTransformCLM ℂ h) 2 (by norm_num))
    change ∫ x : R3, Complex.ofRealCLM (‖(h : R3 → ℂ) x‖ ^ 2) = ∫ ξ : R3, Complex.ofRealCLM (‖fourier (h : R3 → ℂ) ξ‖ ^ 2)
    rw [h1, ← SchwartzMap.fourier_coe h]
    change Complex.ofRealCLM (∫ x : R3, ‖(h : R3 → ℂ) x‖ ^ 2) =
      ∫ ξ : R3, Complex.ofRealCLM (‖((SchwartzMap.fourierTransformCLM ℂ h) : R3 → ℂ) ξ‖ ^ 2)
    rw [h2]
    congr 1
    have hpl := plancherel_L2 h
    rwa [← SchwartzMap.fourier_coe h] at hpl
  have hi_x : ∀ h : SchwartzMap R3 ℂ, Integrable (fun x : R3 => ((‖(h : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) volume :=
    fun h => (OMA.Energy3D.schwartz_integrable_pow h 2 (by norm_num)).ofReal
  have hi_ξ : ∀ h : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => ((‖fourier (h : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    fun h => (OMA.Energy3D.schwartz_integrable_pow (SchwartzMap.fourierTransformCLM ℂ h) 2 (by norm_num)).ofReal
  have hf_add : ∀ a b : SchwartzMap R3 ℂ, ∀ ξ : R3,
      fourier ((a + b : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = fourier (a : R3 → ℂ) ξ + fourier (b : R3 → ℂ) ξ := fun a b ξ => by
    change (SchwartzMap.fourierTransformCLM ℂ (a + b)) ξ = _
    rw [map_add]; rfl
  have hf_sub : ∀ a b : SchwartzMap R3 ℂ, ∀ ξ : R3,
      fourier ((a - b : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = fourier (a : R3 → ℂ) ξ - fourier (b : R3 → ℂ) ξ := fun a b ξ => by
    change (SchwartzMap.fourierTransformCLM ℂ (a - b)) ξ = _
    rw [map_sub]; rfl
  have hf_smul : ∀ (c : ℂ) (b : SchwartzMap R3 ℂ) (ξ : R3),
      fourier ((c • b : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = c * fourier (b : R3 → ℂ) ξ := fun c b ξ => by
    change (SchwartzMap.fourierTransformCLM ℂ (c • b)) ξ = _
    rw [map_smul]; rfl
  let s1 : SchwartzMap R3 ℂ := f + g
  let s2 : SchwartzMap R3 ℂ := f - g
  let s3 : SchwartzMap R3 ℂ := f + Complex.I • g
  let s4 : SchwartzMap R3 ℂ := f - Complex.I • g
  have hLHS : ∫ x : R3, (f : R3 → ℂ) x * starRingEnd ℂ ((g : R3 → ℂ) x) =
      (1 / 4 : ℂ) * ((∫ x : R3, ((‖(s1 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) -
        (∫ x : R3, ((‖(s2 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((∫ x : R3, ((‖(s3 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) -
          (∫ x : R3, ((‖(s4 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)))) := by
    have h12 : Integrable (fun x : R3 => ((‖(s1 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) - ((‖(s2 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) volume :=
      (hi_x s1).sub (hi_x s2)
    have h34 : Integrable (fun x : R3 => Complex.I * (((‖(s3 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) - ((‖(s4 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ))) volume :=
      ((hi_x s3).sub (hi_x s4)).const_mul Complex.I
    have heq : (fun x : R3 => (f : R3 → ℂ) x * starRingEnd ℂ ((g : R3 → ℂ) x)) =
        fun x => (1 / 4 : ℂ) * ((((‖(s1 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) - ((‖(s2 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ)) +
          Complex.I * (((‖(s3 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) - ((‖(s4 : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ))) := by
      ext x; simpa only [s1, s2, s3, s4, SchwartzMap.add_apply, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul] using hpol (f x) (g x)
    rw [heq, integral_const_mul, integral_add h12 h34,
      integral_sub (hi_x s1) (hi_x s2), integral_const_mul, integral_sub (hi_x s3) (hi_x s4)]
  have hRHS : ∫ ξ : R3, fourier (f : R3 → ℂ) ξ * starRingEnd ℂ (fourier (g : R3 → ℂ) ξ) =
      (1 / 4 : ℂ) * ((∫ ξ : R3, ((‖fourier (s1 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) -
        (∫ ξ : R3, ((‖fourier (s2 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((∫ ξ : R3, ((‖fourier (s3 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) -
          (∫ ξ : R3, ((‖fourier (s4 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)))) := by
    have h12 : Integrable (fun ξ : R3 => ((‖fourier (s1 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) - ((‖fourier (s2 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
      (hi_ξ s1).sub (hi_ξ s2)
    have h34 : Integrable (fun ξ : R3 => Complex.I * (((‖fourier (s3 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) - ((‖fourier (s4 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ))) volume :=
      ((hi_ξ s3).sub (hi_ξ s4)).const_mul Complex.I
    have h1 : ∀ ξ, fourier (f : R3 → ℂ) ξ + fourier (g : R3 → ℂ) ξ = fourier (s1 : R3 → ℂ) ξ := fun ξ => (hf_add f g ξ).symm
    have h2 : ∀ ξ, fourier (f : R3 → ℂ) ξ - fourier (g : R3 → ℂ) ξ = fourier (s2 : R3 → ℂ) ξ := fun ξ => (hf_sub f g ξ).symm
    have h3 : ∀ ξ, fourier (f : R3 → ℂ) ξ + Complex.I * fourier (g : R3 → ℂ) ξ = fourier (s3 : R3 → ℂ) ξ := fun ξ => by
      rw [← hf_smul, ← hf_add]
    have h4 : ∀ ξ, fourier (f : R3 → ℂ) ξ - Complex.I * fourier (g : R3 → ℂ) ξ = fourier (s4 : R3 → ℂ) ξ := fun ξ => by
      rw [← hf_smul, ← hf_sub]
    have heq : (fun ξ : R3 => fourier (f : R3 → ℂ) ξ * starRingEnd ℂ (fourier (g : R3 → ℂ) ξ)) =
        fun ξ => (1 / 4 : ℂ) * ((((‖fourier (s1 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) - ((‖fourier (s2 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) +
          Complex.I * (((‖fourier (s3 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) - ((‖fourier (s4 : R3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ))) := by
      ext ξ; rw [hpol, h1, h2, h3, h4]
    rw [heq, integral_const_mul, integral_add h12 h34,
      integral_sub (hi_ξ s1) (hi_ξ s2), integral_const_mul, integral_sub (hi_ξ s3) (hi_ξ s4)]
  rw [hLHS, hRHS, hL2 s1, hL2 s2, hL2 s3, hL2 s4]

/-- Young's inequality `L^1 * L^(6/5) → L^(6/5)` for Schwartz convolution `K * f`. -/
lemma conv_L65_le_L1_L65 (K f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
      (∫ z : R3, ‖(K : R3 → ℂ) z‖) * (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
  have hp : (6 : ℝ).HolderConjugate (6 / 5 : ℝ) := by constructor <;> norm_num
  have hK_nn : 0 ≤ ∫ z : R3, ‖(K : R3 → ℂ) z‖ := integral_nonneg fun _ => norm_nonneg _
  have hK_int : Integrable (fun z : R3 => ‖(K : R3 → ℂ) z‖) volume := K.integrable.norm
  have hK_l : ∫⁻ z : R3, ENNReal.ofReal ‖(K : R3 → ℂ) z‖ = ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) :=
    (ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun _ => norm_nonneg _)).symm
  have hf_int : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) volume := by
    have hle : ∀ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ + ‖(f : R3 → ℂ) y‖ ^ 2 := fun y => by
      by_cases h1 : ‖(f : R3 → ℂ) y‖ ≤ 1
      · have : ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this; linarith [sq_nonneg ‖(f : R3 → ℂ) y‖]
      · push Not at h1
        have : ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        linarith [norm_nonneg ((f : R3 → ℂ) y)]
    refine (f.integrable.norm.add (OMA.Energy3D.schwartz_integrable_pow f 2 (by norm_num))).mono'
      (f.continuous.norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
  have hf_l : ∫⁻ y : R3, ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) =
      ENNReal.ofReal (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => by positivity)).symm
  -- Pointwise Hölder on `y`:
  have hpt : ∀ x : R3, ENNReal.ofReal (‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) ≤
      ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) ^ (1 / 5 : ℝ) *
        ∫⁻ y : R3, ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := fun x => by
    have hnorm : ENNReal.ofReal ‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ≤
        ∫⁻ y : R3, ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (1 / 6 : ℝ)) *
          ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (5 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖) := by
      refine (ofReal_norm_integral_le_lintegral _).trans (lintegral_mono fun y => ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, ← mul_assoc, ← Real.rpow_add' (norm_nonneg _) (by norm_num)]
      norm_num
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp
      (f := fun y : R3 => ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (1 / 6 : ℝ)))
      (g := fun y : R3 => ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (5 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖))
      (ENNReal.continuous_ofReal.measurable.comp ((K.continuous.comp (continuous_const.sub continuous_id)).norm.rpow_const
        fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 6)).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp (((K.continuous.comp (continuous_const.sub continuous_id)).norm.rpow_const
        fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 6)).mul f.continuous.norm).measurable).aemeasurable
    have hA : (∫⁻ y : R3, ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (1 / 6 : ℝ)) ^ (6 : ℝ)) =
        ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) := by
      have h1 : ∀ y : R3, ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (1 / 6 : ℝ)) ^ (6 : ℝ) =
          ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ := fun y => by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      simp_rw [h1]
      have hmp : MeasurePreserving (fun y : R3 => x + (-y)) volume volume :=
        (measurePreserving_add_left (volume : Measure R3) x).comp (Measure.measurePreserving_neg (volume : Measure R3))
      have hcmp := hmp.lintegral_comp (ENNReal.continuous_ofReal.measurable.comp K.continuous.norm.measurable)
      have heq : (fun y : R3 => ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖) =
          fun y : R3 => (ENNReal.ofReal ∘ fun z : R3 => ‖(K : R3 → ℂ) z‖) (x + -y) := by
        ext y; simp [sub_eq_add_neg]
      rw [heq]; exact hcmp.trans hK_l
    have hB : (∫⁻ y : R3, ENNReal.ofReal (‖(K : R3 → ℂ) (x - y)‖ ^ (5 / 6 : ℝ) * ‖(f : R3 → ℂ) y‖) ^ (6 / 5 : ℝ)) =
        ∫⁻ y : R3, ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.mul_rpow (by positivity) (norm_nonneg _),
        ← Real.rpow_mul (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
      norm_num
    dsimp only [Pi.mul_apply] at hhold
    rw [hA, hB] at hhold
    have hle := hnorm.trans hhold
    have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 6 : ℝ) * (6 / 5) = 1 / 5 by norm_num,
      show (1 / (6 / 5) : ℝ) * (6 / 5) = 1 by norm_num, ENNReal.rpow_one] at hr
    exact hr
  have hton : ∫⁻ x : R3, ∫⁻ y : R3, ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) =
      ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) * ENNReal.ofReal (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := by
    rw [lintegral_lintegral_swap]
    · have hinner : ∀ y : R3, ∫⁻ x : R3, ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) =
          ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := fun y => by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hmp : MeasurePreserving (fun x : R3 => x - y) volume volume := measurePreserving_sub_right volume y
        have hcmp := hmp.lintegral_comp (ENNReal.continuous_ofReal.measurable.comp K.continuous.norm.measurable)
        exact hcmp.trans hK_l
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf_l]
    · exact ((ENNReal.continuous_ofReal.measurable.comp
        (K.continuous.comp (continuous_fst.sub continuous_snd)).norm.measurable).mul
        (ENNReal.continuous_ofReal.measurable.comp
          ((f.continuous.comp continuous_snd).norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)).measurable)).aemeasurable
  have hl_tot : ∫⁻ x : R3, ENNReal.ofReal (‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) ≤
      ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) ^ (6 / 5 : ℝ) * ENNReal.ofReal (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := by
    calc ∫⁻ x : R3, ENNReal.ofReal (‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ))
        ≤ ∫⁻ x : R3, ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) ^ (1 / 5 : ℝ) *
            ∫⁻ y : R3, ENNReal.ofReal ‖(K : R3 → ℂ) (x - y)‖ * ENNReal.ofReal (‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) ^ (1 / 5 : ℝ) *
            (ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) * ENNReal.ofReal (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ))) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), hton]
      _ = ENNReal.ofReal (∫ z : R3, ‖(K : R3 → ℂ) z‖) ^ (6 / 5 : ℝ) * ENNReal.ofReal (∫ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) := by
          rw [← mul_assoc]; congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg hK_nn (by norm_num), ENNReal.ofReal_rpow_of_nonneg hK_nn (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add_one' hK_nn (by norm_num)]
          norm_num
  have hconv_s : ∃ g : SchwartzMap R3 ℂ, ∀ x : R3, ∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y = g x :=
    ⟨multOp (SchwartzMap.fourierTransformCLM ℂ K) f, fun x => schwartz_conv_eq_multOp K f x⟩
  obtain ⟨g, hg⟩ := hconv_s
  have hg_int : Integrable (fun x : R3 => ‖∫ y : R3, (K : R3 → ℂ) (x - y) * (f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ)) volume := by
    simp_rw [hg]
    have hle : ∀ y : R3, ‖(g : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(g : R3 → ℂ) y‖ + ‖(g : R3 → ℂ) y‖ ^ 2 := fun y => by
      by_cases h1 : ‖(g : R3 → ℂ) y‖ ≤ 1
      · have : ‖(g : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(g : R3 → ℂ) y‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this; linarith [sq_nonneg ‖(g : R3 → ℂ) y‖]
      · push Not at h1
        have : ‖(g : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(g : R3 → ℂ) y‖ ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        linarith [norm_nonneg ((g : R3 → ℂ) y)]
    refine (g.integrable.norm.add (OMA.Energy3D.schwartz_integrable_pow g 2 (by norm_num))).mono'
      (g.continuous.norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ => by positivity),
    ENNReal.ofReal_rpow_of_nonneg hK_nn (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)] at hl_tot
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl_tot
  have hr := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hreal (by norm_num : (0 : ℝ) ≤ 5 / 6)
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity), ← Real.rpow_mul hK_nn] at hr
  simpa [show (6 / 5 : ℝ) * (5 / 6) = 1 by norm_num] using hr

/-- Hölder `(6/5, 6)` for Schwartz functions: `∫ ‖f‖ * ‖g‖ ≤ (∫ ‖f‖^(6/5))^(5/6) * (∫ ‖g‖^6)^(1/6)`. -/
lemma holder_65_6_schwartz (f g : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(f : R3 → ℂ) x‖ * ‖(g : R3 → ℂ) x‖ ≤
      (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) *
        (∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
  have hp : (6 / 5 : ℝ).HolderConjugate (6 : ℝ) := by constructor <;> norm_num
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp
    (f := fun x : R3 => ENNReal.ofReal ‖(f : R3 → ℂ) x‖)
    (g := fun x : R3 => ENNReal.ofReal ‖(g : R3 → ℂ) x‖)
    (ENNReal.continuous_ofReal.measurable.comp f.continuous.norm.measurable).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp g.continuous.norm.measurable).aemeasurable
  dsimp only [Pi.mul_apply] at hhold
  have hfg_int : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ * ‖(g : R3 → ℂ) x‖) volume := by
    have : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ 2 + ‖(g : R3 → ℂ) x‖ ^ 2) volume :=
      (OMA.Energy3D.schwartz_integrable_pow f 2 (by norm_num)).add (OMA.Energy3D.schwartz_integrable_pow g 2 (by norm_num))
    refine this.mono' (f.continuous.norm.mul g.continuous.norm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖(f : R3 → ℂ) x‖ - ‖(g : R3 → ℂ) x‖)]
  have hf_int : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) volume := by
    have hle : ∀ y : R3, ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ + ‖(f : R3 → ℂ) y‖ ^ 2 := fun y => by
      by_cases h1 : ‖(f : R3 → ℂ) y‖ ≤ 1
      · have : ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h1 (by norm_num) (by norm_num)
        rw [Real.rpow_one] at this; linarith [sq_nonneg ‖(f : R3 → ℂ) y‖]
      · push Not at h1
        have : ‖(f : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) ≤ ‖(f : R3 → ℂ) y‖ ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        linarith [norm_nonneg ((f : R3 → ℂ) y)]
    refine (f.integrable.norm.add (OMA.Energy3D.schwartz_integrable_pow f 2 (by norm_num))).mono'
      (f.continuous.norm.rpow_const fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 6 / 5)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
  have hg_int : Integrable (fun x : R3 => ‖(g : R3 → ℂ) x‖ ^ 6) volume := OMA.Energy3D.schwartz_integrable_pow g 6 (by norm_num)
  have hL : ∫⁻ x : R3, ENNReal.ofReal ‖(f : R3 → ℂ) x‖ * ENNReal.ofReal ‖(g : R3 → ℂ) x‖ =
      ENNReal.ofReal (∫ x : R3, ‖(f : R3 → ℂ) x‖ * ‖(g : R3 → ℂ) x‖) := by
    simp_rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hfg_int (ae_of_all _ fun _ => by positivity)).symm
  have hR1 : (∫⁻ x : R3, ENNReal.ofReal ‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) =
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)) := by
    have hf65 : ∀ x : R3, ENNReal.ofReal ‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ) = ENNReal.ofReal (‖(f : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) := fun x =>
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
    simp_rw [hf65]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
    norm_num
  have hR2 : (∫⁻ x : R3, ENNReal.ofReal ‖(g : R3 → ℂ) x‖ ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) =
      ENNReal.ofReal ((∫ x : R3, ‖(g : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) := by
    have h6 : ∀ x : R3, ENNReal.ofReal ‖(g : R3 → ℂ) x‖ ^ (6 : ℝ) = ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 6) := fun x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [h6]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ => by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num)]
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hhold
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hhold

/-- Weighted `L^2` triangle inequality (no case splits via `c = (B + ε) / (A + ε)`):
`|√(∫ w ‖f‖^2 ∂μ) - √(∫ w ‖g‖^2 ∂μ)| ≤ √(∫ w ‖f - g‖^2 ∂μ)`. -/
lemma weighted_L2_sqrt_sub_le {μ : Measure R3} {w : R3 → ℝ} (hw : ∀ ξ, 0 ≤ w ξ)
    {f g : R3 → ℂ}
    (hf : Integrable (fun ξ => w ξ * ‖f ξ‖ ^ 2) μ)
    (hg : Integrable (fun ξ => w ξ * ‖g ξ‖ ^ 2) μ)
    (hfg : Integrable (fun ξ => w ξ * ‖f ξ - g ξ‖ ^ 2) μ) :
    |Real.sqrt (∫ ξ, w ξ * ‖f ξ‖ ^ 2 ∂μ) - Real.sqrt (∫ ξ, w ξ * ‖g ξ‖ ^ 2 ∂μ)| ≤
      Real.sqrt (∫ ξ, w ξ * ‖f ξ - g ξ‖ ^ 2 ∂μ) := by
  have h1way : ∀ (a b : R3 → ℂ),
      Integrable (fun ξ => w ξ * ‖a ξ‖ ^ 2) μ →
      Integrable (fun ξ => w ξ * ‖b ξ‖ ^ 2) μ →
      Integrable (fun ξ => w ξ * ‖a ξ - b ξ‖ ^ 2) μ →
      Real.sqrt (∫ ξ, w ξ * ‖a ξ‖ ^ 2 ∂μ) ≤
        Real.sqrt (∫ ξ, w ξ * ‖b ξ‖ ^ 2 ∂μ) + Real.sqrt (∫ ξ, w ξ * ‖a ξ - b ξ‖ ^ 2 ∂μ) := fun a b ha hb hab => by
    set A := Real.sqrt (∫ ξ, w ξ * ‖b ξ‖ ^ 2 ∂μ)
    set B := Real.sqrt (∫ ξ, w ξ * ‖a ξ - b ξ‖ ^ 2 ∂μ)
    have hA : 0 ≤ A := Real.sqrt_nonneg _
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = ∫ ξ, w ξ * ‖b ξ‖ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ξ => mul_nonneg (hw ξ) (sq_nonneg _))
    have hB2 : B ^ 2 = ∫ ξ, w ξ * ‖a ξ - b ξ‖ ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun ξ => mul_nonneg (hw ξ) (sq_nonneg _))
    suffices hsq : ∫ ξ, w ξ * ‖a ξ‖ ^ 2 ∂μ ≤ (A + B) ^ 2 by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith)] at h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := ε / (A + B + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    set c : ℝ := (B + δ) / (A + δ)
    have hc : 0 < c := div_pos (by linarith) (by linarith)
    have hpt : ∀ ξ : R3, w ξ * ‖a ξ‖ ^ 2 ≤
        (1 + c) * (w ξ * ‖b ξ‖ ^ 2) + (1 + c⁻¹) * (w ξ * ‖a ξ - b ξ‖ ^ 2) := fun ξ => by
      have htr : ‖a ξ‖ ≤ ‖b ξ‖ + ‖a ξ - b ξ‖ := by
        simpa [sub_add_cancel, add_comm] using norm_add_le (a ξ - b ξ) (b ξ)
      have hsq1 : ‖a ξ‖ ^ 2 ≤ (‖b ξ‖ + ‖a ξ - b ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htr 2
      have ham : 2 * ‖b ξ‖ * ‖a ξ - b ξ‖ ≤ c * ‖b ξ‖ ^ 2 + c⁻¹ * ‖a ξ - b ξ‖ ^ 2 := by
        have h := sq_nonneg (Real.sqrt c * ‖b ξ‖ - (1 / Real.sqrt c) * ‖a ξ - b ξ‖)
        have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
        have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
        have hinv : (1 / Real.sqrt c) ^ 2 = c⁻¹ := by rw [div_pow, one_pow, hsc, one_div]
        have hmid : Real.sqrt c * ‖b ξ‖ * ((1 / Real.sqrt c) * ‖a ξ - b ξ‖) = ‖b ξ‖ * ‖a ξ - b ξ‖ := by
          field_simp [hne]
        nlinarith [h, hsc, hinv, hmid]
      have h2 : ‖a ξ‖ ^ 2 ≤ (1 + c) * ‖b ξ‖ ^ 2 + (1 + c⁻¹) * ‖a ξ - b ξ‖ ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (hw ξ)
      linarith
    have hint := integral_mono ha ((hb.const_mul (1 + c)).add (hab.const_mul (1 + c⁻¹))) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add (hb.const_mul _) (hab.const_mul _), integral_const_mul, integral_const_mul, ← hA2, ← hB2] at hint
    have hcA : c * A ^ 2 ≤ (B + δ) * A := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < A + δ)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ B + δ) (mul_nonneg hA hδ.le)]
    have hcB : c⁻¹ * B ^ 2 ≤ (A + δ) * B := by
      have hcinv : c⁻¹ = (A + δ) / (B + δ) := inv_div (B + δ) (A + δ)
      rw [hcinv, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < B + δ)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ A + δ) (mul_nonneg hB hδ.le)]
    have hδ_bd : δ * (A + B) ≤ ε := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < A + B + 1)]
      nlinarith
    nlinarith
  have h1 := h1way f g hf hg hfg
  have hfg' : Integrable (fun ξ => w ξ * ‖g ξ - f ξ‖ ^ 2) μ := by
    refine hfg.congr (ae_of_all _ fun ξ => by dsimp only; rw [norm_sub_rev])
  have h2 := h1way g f hg hf hfg'
  have heq : ∫ ξ, w ξ * ‖g ξ - f ξ‖ ^ 2 ∂μ = ∫ ξ, w ξ * ‖f ξ - g ξ‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [norm_sub_rev])
  rw [heq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Key frequency-cutoff mass variation bound for any `LocalSchwartzSolution l` on `[a, b]`:
`|∫ (1 - φ(ξ/r))² ‖û(b, ξ)‖² - ∫ (1 - φ(ξ/r))² ‖û(a, ξ)‖²|
 ≤ 16 * π * ((36/5) * E)^(5/6) * ∫_{t ∈ [a, b]} √(∫_{‖ξ‖ ≤ 2 r} ‖ξ‖² ‖û(t, ξ)‖²)`. -/
lemma highpass_mass_diff_le {l E r a b : ℝ} (hl : 0 < l) (hE : 0 < E) (hr : 0 < r)
    (s : LocalSchwartzSolution l) (hla : -l ≤ a) (hab : a ≤ b) (hbl : b ≤ l)
    (hE_bd : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ (6 / 5) * E) :
    |(∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u b) ξ‖ ^ 2) -
     (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u a) ξ‖ ^ 2)| ≤
      16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
        ∫ t in Icc a b, Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := by
  by_cases heq_ab : a = b
  · subst heq_ab; rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.sqrt_nonneg _)
  have hab_lt : a < b := lt_of_le_of_ne hab heq_ab
  have hsub : Icc a b ⊆ Icc (-l) l := fun t ht => ⟨hla.trans ht.1, ht.2.trans hbl⟩
  obtain ⟨h0c, h1c, h2c, _, hef0c, _⟩ := uh_conv_continuousOn hl hE s hE_bd hr
  obtain ⟨M_χ, hMχ_pos, hMχ⟩ := cutoffFun_pd_bounds
  -- Step 1: Pointwise bound on `|2 * ∫ x, (ef_conv * conj uh_conv).im|` via Plancherel + Hölder + Sobolev
  have hpt_ef : ∀ t ∈ Icc a b,
      |2 * ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| ≤
        16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
          Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := fun t ht => by
    obtain ⟨us, hus⟩ := s.schwartz t (hsub ht)
    have huh_eq : uh_conv s hr t = (P_gtS r hr us : R3 → ℂ) := by
      ext x; exact uh_conv_eq_P_gtS s hr hus x
    have hef_eq : ef_conv s hr t = fun x => (P_gtS r hr (schwartzQuintic us) : R3 → ℂ) x - quintic (P_gtS r hr us : R3 → ℂ) x := by
      ext x; exact ef_conv_eq_P_gtS s hr hus x
    set uh : SchwartzMap R3 ℂ := P_gtS r hr us
    set fs : SchwartzMap R3 ℂ := schwartzQuintic us
    set uh2 : SchwartzMap R3 ℂ := P_gtS r hr uh
    set rem : SchwartzMap R3 ℂ := us - uh2
    have him_eq : ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im =
        -(∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)).im := by
      have h1 : ∀ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im =
          ((P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)).im := fun x => by
        rw [hef_eq, huh_eq]
        have hq : (quintic (uh : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)).im = 0 := by
          dsimp only [quintic]
          rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_im]
        rw [sub_mul, Complex.sub_im, hq, sub_zero]
      simp_rw [h1]
      have hi1 : Integrable (fun x : R3 => (P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)) volume := by
        have : Integrable (fun x : R3 => ‖(P_gtS r hr fs : R3 → ℂ) x‖ ^ 2 + ‖(uh : R3 → ℂ) x‖ ^ 2) volume :=
          (OMA.Energy3D.schwartz_integrable_pow (P_gtS r hr fs) 2 (by norm_num)).add (OMA.Energy3D.schwartz_integrable_pow uh 2 (by norm_num))
        refine this.mono' ((P_gtS r hr fs).continuous.mul (Complex.continuous_conj.comp uh.continuous)).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [norm_mul, RingHomIsometric.norm_map]; nlinarith [sq_nonneg (‖(P_gtS r hr fs : R3 → ℂ) x‖ - ‖(uh : R3 → ℂ) x‖)])
      have hreim : ∫ x : R3, ((P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)).im =
          (∫ x : R3, (P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)).im := by
        change ∫ x : R3, Complex.imCLM ((P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x)) =
          Complex.imCLM (∫ x : R3, (P_gtS r hr fs : R3 → ℂ) x * starRingEnd ℂ ((uh : R3 → ℂ) x))
        exact Complex.imCLM.integral_comp_comm hi1
      rw [hreim, plancherel_inner_schwartz (P_gtS r hr fs) uh]
      have hfour : ∫ ξ : R3, fourier ((P_gtS r hr fs : R3 → ℂ)) ξ * starRingEnd ℂ (fourier ((uh : R3 → ℂ)) ξ) =
          ∫ ξ : R3, fourier (fs : R3 → ℂ) ξ * starRingEnd ℂ (fourier (uh2 : R3 → ℂ) ξ) := by
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only; rw [fourier_P_gtS r hr fs ξ, fourier_P_gtS r hr uh ξ, fourier_P_gtS r hr us ξ]
        simp only [map_mul, Complex.conj_ofReal]; ring
      rw [hfour, ← plancherel_inner_schwartz fs uh2]
      have hi_fs : ∀ g : SchwartzMap R3 ℂ, Integrable (fun x : R3 => (fs : R3 → ℂ) x * starRingEnd ℂ ((g : R3 → ℂ) x)) volume := fun g => by
        have : Integrable (fun x : R3 => ‖(fs : R3 → ℂ) x‖ ^ 2 + ‖(g : R3 → ℂ) x‖ ^ 2) volume :=
          (OMA.Energy3D.schwartz_integrable_pow fs 2 (by norm_num)).add (OMA.Energy3D.schwartz_integrable_pow g 2 (by norm_num))
        refine this.mono' (fs.continuous.mul (Complex.continuous_conj.comp g.continuous)).aestronglyMeasurable
          (ae_of_all _ fun x => by rw [norm_mul, RingHomIsometric.norm_map]; nlinarith [sq_nonneg (‖(fs : R3 → ℂ) x‖ - ‖(g : R3 → ℂ) x‖)])
      have hzero : (∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x)).im = 0 := by
        change Complex.imCLM (∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x)) = 0
        rw [← Complex.imCLM.integral_comp_comm (hi_fs us)]
        convert integral_zero R3 ℝ using 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change ((fs : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x)).im = 0
        rw [schwartzQuintic_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_im]
      have hsub_i : (∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)) =
          (∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x)) -
          (∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((uh2 : R3 → ℂ) x)) := by
        rw [← integral_sub (hi_fs us) (hi_fs uh2)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (fs : R3 → ℂ) x * starRingEnd ℂ ((us : R3 → ℂ) x - (uh2 : R3 → ℂ) x) = _
        rw [map_sub, mul_sub]
      rw [hsub_i, Complex.sub_im, hzero, zero_sub, neg_neg]
    rw [him_eq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hnorm_im : |(∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)).im| ≤
        ∫ x : R3, ‖(fs : R3 → ℂ) x‖ * ‖(rem : R3 → ℂ) x‖ := by
      calc |(∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)).im|
          ≤ ‖∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)‖ := Complex.abs_im_le_norm _
        _ ≤ ∫ x : R3, ‖(fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)‖ := norm_integral_le_integral_norm _
        _ = ∫ x : R3, ‖(fs : R3 → ℂ) x‖ * ‖(rem : R3 → ℂ) x‖ := by
            refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [norm_mul, RingHomIsometric.norm_map])
    have hhold := holder_65_6_schwartz fs rem
    have hfs65 : (∫ x : R3, ‖(fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ ((36 / 5) * E) ^ (5 / 6 : ℝ) := by
      have h6eq : (fun x : R3 => ‖(fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) = fun x : R3 => ‖(us : R3 → ℂ) x‖ ^ 6 := by
        ext x
        rw [schwartzQuintic_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          show ‖(us : R3 → ℂ) x‖ ^ 4 * ‖(us : R3 → ℂ) x‖ = ‖(us : R3 → ℂ) x‖ ^ 5 by ring,
          ← Real.rpow_natCast ‖(us : R3 → ℂ) x‖ 5, ← Real.rpow_mul (norm_nonneg _),
          show ((5 : ℕ) : ℝ) * (6 / 5) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h6eq]
      have hL6_le : ∫ x : R3, ‖(us : R3 → ℂ) x‖ ^ 6 ≤ (36 / 5) * E := by
        have he := hE_bd t (hsub ht)
        rw [hus] at he
        have h1 : (1 / 6) * ∫ x : R3, ‖(us : R3 → ℂ) x‖ ^ 6 ≤ energy (us : R3 → ℂ) := by
          rw [← integral_const_mul]
          refine integral_mono ((OMA.Energy3D.schwartz_integrable_pow us 6 (by norm_num)).const_mul _) ?_ fun x => by
            have : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (us : R3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          exact ((integrable_finset_sum Finset.univ fun j _ => OMA.Energy3D.schwartz_integrable_pow (schwartzPdc j us) 2 (by norm_num)).const_mul _).add
            ((OMA.Energy3D.schwartz_integrable_pow us 6 (by norm_num)).const_mul _)
        linarith
      exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hL6_le (by norm_num)
    have hrem6 : (∫ x : R3, ‖(rem : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
        8 * Real.pi * Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := by
      have hsob := OMA.Energy3D.sobolev_L6_le_H1 rem
      have hkin := plancherel_kinetic_exact rem
      have hfour_rem : ∀ ξ : R3, ‖fourier (rem : R3 → ℂ) ξ‖ ≤ if ‖ξ‖ ≤ 2 * r then ‖fourier (us : R3 → ℂ) ξ‖ else 0 := fun ξ => by
        rw [fourier_schwartz_sub us uh2 ξ, fourier_P_gtS r hr uh ξ, fourier_P_gtS r hr us ξ]
        have hfac : fourier (us : R3 → ℂ) ξ - ((1 - φBump (r⁻¹ • ξ) : ℝ) : ℂ) * (((1 - φBump (r⁻¹ • ξ) : ℝ) : ℂ) * fourier (us : R3 → ℂ) ξ) =
            ((1 - (1 - φBump (r⁻¹ • ξ)) ^ 2 : ℝ) : ℂ) * fourier (us : R3 → ℂ) ξ := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real]
        have hφ0 : 0 ≤ φBump (r⁻¹ • ξ) := Real.smoothTransition.nonneg _
        have hφ1 : φBump (r⁻¹ • ξ) ≤ 1 := Real.smoothTransition.le_one _
        split_ifs with hle
        · have hbd : |1 - (1 - φBump (r⁻¹ • ξ)) ^ 2| ≤ 1 := by
            rw [abs_of_nonneg (by nlinarith)]; nlinarith
          exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (one_mul _)
        · push Not at hle
          have hφ0' : φBump (r⁻¹ • ξ) = 0 := by
            dsimp only [φBump]
            refine Real.smoothTransition.zero_of_nonpos ?_
            have h1 : 2 < ‖r⁻¹ • ξ‖ := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, lt_div_iff₀ hr]
              linarith
            nlinarith
          simp [hφ0']
      have hfreq_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (us : R3 → ℂ) ξ‖ ^ 2) volume :=
        freq_kin_integrable us
      have hfreq_rem_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (rem : R3 → ℂ) ξ‖ ^ 2) volume :=
        freq_kin_integrable rem
      have hfreq_le : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (rem : R3 → ℂ) ξ‖ ^ 2 ≤
          ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 := by
        rw [hus]
        have hm_set : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ 2 * r} := measurableSet_le continuous_norm.measurable measurable_const
        rw [← integral_indicator hm_set]
        refine integral_mono hfreq_rem_int (hfreq_int.indicator hm_set) fun ξ => ?_
        have hfr := hfour_rem ξ
        by_cases hξ : ‖ξ‖ ≤ 2 * r
        · have hmem : ξ ∈ {ξ : R3 | ‖ξ‖ ≤ 2 * r} := hξ
          rw [Set.indicator_of_mem hmem]
          simp only [hξ, ↓reduceIte] at hfr
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfr 2) (sq_nonneg _)
        · have hmem : ξ ∉ {ξ : R3 | ‖ξ‖ ≤ 2 * r} := hξ
          rw [Set.indicator_of_notMem hmem]
          simp only [hξ, ↓reduceIte] at hfr
          have h0 : ‖fourier (rem : R3 → ℂ) ξ‖ = 0 := le_antisymm hfr (norm_nonneg _)
          simp [h0]
      have hkin_le : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (rem : R3 → ℂ) x‖ ^ 2 ≤
          4 * Real.pi ^ 2 * ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 := by
        have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (rem : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j =>
          OMA.Energy3D.schwartz_integrable_pow (schwartzPdc j rem) 2 (by norm_num)
        have hsum_eq : ∑ j : Fin 3, ∫ x : R3, ‖pdc j (rem : R3 → ℂ) x‖ ^ 2 =
            ∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (rem : R3 → ℂ) x (e3 j)‖ ^ 2 :=
          (integral_finset_sum Finset.univ fun j _ => hdj_int j).symm
        rw [hsum_eq, hkin]
        exact mul_le_mul_of_nonneg_left hfreq_le (by positivity)
      have h6_le : ∫ x : R3, ‖(rem : R3 → ℂ) x‖ ^ 6 ≤
          4096 * (4 * Real.pi ^ 2 * ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) ^ 3 :=
        hsob.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hkin_le 3) (by norm_num))
      have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h6_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have hI_nn : 0 ≤ ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 :=
        integral_nonneg fun _ => by positivity
      have hrhs_eq : (4096 * (4 * Real.pi ^ 2 * ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) ^ 3) ^ (1 / 6 : ℝ) =
          8 * Real.pi * Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (4096 : ℝ) * (4 * Real.pi ^ 2 * ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) ^ 3 =
            (8 * Real.pi) ^ 6 * (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) ^ 3 := by ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (8 * Real.pi) 6, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul hI_nn]
        norm_num
      rwa [hrhs_eq] at hpow
    calc 2 * |(∫ x : R3, (fs : R3 → ℂ) x * starRingEnd ℂ ((rem : R3 → ℂ) x)).im|
        ≤ 2 * (∫ x : R3, ‖(fs : R3 → ℂ) x‖ * ‖(rem : R3 → ℂ) x‖) := mul_le_mul_of_nonneg_left hnorm_im (by norm_num)
      _ ≤ 2 * (((36 / 5) * E) ^ (5 / 6 : ℝ) *
            (8 * Real.pi * Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul hfs65 hrem6 (by positivity) (by positivity))) (by norm_num)
      _ = 16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
            Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := by ring
  -- Step 2: Uniform `L^1_x` bound on `ef_conv * conj uh_conv` for `R → ∞` DCT
  set K_L1 : ℝ := ∫ z : R3, ‖(lpKernelS r hr : R3 → ℂ) z‖
  have hKL1_nn : 0 ≤ K_L1 := integral_nonneg fun _ => norm_nonneg _
  have hef_L1_bd : ∀ t ∈ Icc a b,
      Integrable (fun x : R3 => (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im) volume ∧
      ∫ x : R3, |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| ≤
        (1 + K_L1) * ((36 / 5) * E) ^ (5 / 6 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 6 : ℝ) + 4096 * (3 * E) ^ 3 := fun t ht => by
    obtain ⟨us, hus⟩ := s.schwartz t (hsub ht)
    have huh_eq : uh_conv s hr t = (P_gtS r hr us : R3 → ℂ) := by
      ext x; exact uh_conv_eq_P_gtS s hr hus x
    have hef_eq : ef_conv s hr t = fun x => (P_gtS r hr (schwartzQuintic us) : R3 → ℂ) x - quintic (P_gtS r hr us : R3 → ℂ) x := by
      ext x; exact ef_conv_eq_P_gtS s hr hus x
    obtain ⟨hef_s, hhef_s⟩ := ef_conv_schwartz s hr (hsub ht)
    obtain ⟨huh_s, hhuh_s⟩ := uh_conv_schwartz s hr (hsub ht)
    have hi_c : Integrable (fun x : R3 => ‖ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)‖) volume := by
      rw [hhef_s, hhuh_s]
      have : Integrable (fun x : R3 => ‖(hef_s : R3 → ℂ) x‖ ^ 2 + ‖(huh_s : R3 → ℂ) x‖ ^ 2) volume :=
        (OMA.Energy3D.schwartz_integrable_pow hef_s 2 (by norm_num)).add (OMA.Energy3D.schwartz_integrable_pow huh_s 2 (by norm_num))
      refine this.mono' (hef_s.continuous.mul (Complex.continuous_conj.comp huh_s.continuous)).norm.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RingHomIsometric.norm_map]; nlinarith [sq_nonneg (‖(hef_s : R3 → ℂ) x‖ - ‖(huh_s : R3 → ℂ) x‖)])
    have hi_im : Integrable (fun x : R3 => (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im) volume :=
      hi_c.mono' (by rw [hhef_s, hhuh_s]; exact (Complex.continuous_im.comp (hef_s.continuous.mul (Complex.continuous_conj.comp huh_s.continuous))).aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
    refine ⟨hi_im, ?_⟩
    set fs : SchwartzMap R3 ℂ := schwartzQuintic us
    set uh : SchwartzMap R3 ℂ := P_gtS r hr us
    have hpt_bd : ∀ x : R3, |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| ≤
        ‖(fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ + ‖(uh : R3 → ℂ) x‖ ^ 6 := fun x => by
      have h1 := Complex.abs_im_le_norm (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x))
      rw [hef_eq, huh_eq, norm_mul, RingHomIsometric.norm_map] at h1
      dsimp only at h1
      have hsub_fs : (P_gtS r hr fs : R3 → ℂ) x = (fs : R3 → ℂ) x - (P_leS r hr fs : R3 → ℂ) x :=
        eq_sub_of_add_eq' (P_leS_add_P_gtS hr fs x)
      have htr : ‖(P_gtS r hr fs : R3 → ℂ) x - quintic (uh : R3 → ℂ) x‖ ≤
          ‖(fs : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖ + ‖(uh : R3 → ℂ) x‖ ^ 5 := by
        rw [hsub_fs]
        have hq : ‖quintic (uh : R3 → ℂ) x‖ = ‖(uh : R3 → ℂ) x‖ ^ 5 := by
          dsimp only [quintic]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
        calc ‖(fs : R3 → ℂ) x - (P_leS r hr fs : R3 → ℂ) x - quintic (uh : R3 → ℂ) x‖
            ≤ ‖(fs : R3 → ℂ) x - (P_leS r hr fs : R3 → ℂ) x‖ + ‖quintic (uh : R3 → ℂ) x‖ := norm_sub_le _ _
          _ ≤ (‖(fs : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖) + ‖(uh : R3 → ℂ) x‖ ^ 5 := by
              rw [hq]; linarith [norm_sub_le ((fs : R3 → ℂ) x) ((P_leS r hr fs : R3 → ℂ) x)]
      calc |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im|
          ≤ ‖(P_gtS r hr fs : R3 → ℂ) x - quintic (uh : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ := by
            simpa only [hef_eq, huh_eq] using h1
        _ ≤ (‖(fs : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖ + ‖(uh : R3 → ℂ) x‖ ^ 5) * ‖(uh : R3 → ℂ) x‖ :=
            mul_le_mul_of_nonneg_right htr (norm_nonneg _)
        _ = ‖(fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ + ‖(uh : R3 → ℂ) x‖ ^ 6 := by ring
    have hi_prod : ∀ g : SchwartzMap R3 ℂ, Integrable (fun x : R3 => ‖(g : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖) volume := fun g => by
      refine ((OMA.Energy3D.schwartz_integrable_pow g 2 (by norm_num)).add (OMA.Energy3D.schwartz_integrable_pow uh 2 (by norm_num))).mono'
        (g.continuous.norm.mul uh.continuous.norm).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖(g : R3 → ℂ) x‖ - ‖(uh : R3 → ℂ) x‖)])
    have hi_u6 := OMA.Energy3D.schwartz_integrable_pow uh 6 (by norm_num)
    have h12_int : Integrable (fun x : R3 => ‖(fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖ + ‖(P_leS r hr fs : R3 → ℂ) x‖ * ‖(uh : R3 → ℂ) x‖) volume :=
      (hi_prod fs).add (hi_prod (P_leS r hr fs))
    have hmon := integral_mono hi_im.abs (h12_int.add hi_u6) hpt_bd
    dsimp only [Pi.add_apply] at hmon
    rw [integral_add h12_int hi_u6, integral_add (hi_prod fs) (hi_prod (P_leS r hr fs))] at hmon
    have hfs65 : (∫ x : R3, ‖(fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ ((36 / 5) * E) ^ (5 / 6 : ℝ) := by
      have h6eq : (fun x : R3 => ‖(fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) = fun x : R3 => ‖(us : R3 → ℂ) x‖ ^ 6 := by
        ext x
        rw [schwartzQuintic_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          show ‖(us : R3 → ℂ) x‖ ^ 4 * ‖(us : R3 → ℂ) x‖ = ‖(us : R3 → ℂ) x‖ ^ 5 by ring,
          ← Real.rpow_natCast ‖(us : R3 → ℂ) x‖ 5, ← Real.rpow_mul (norm_nonneg _),
          show ((5 : ℕ) : ℝ) * (6 / 5) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h6eq]
      have hL6_le : ∫ x : R3, ‖(us : R3 → ℂ) x‖ ^ 6 ≤ (36 / 5) * E := by
        have he := hE_bd t (hsub ht); rw [hus] at he
        have h1 : (1 / 6) * ∫ x : R3, ‖(us : R3 → ℂ) x‖ ^ 6 ≤ energy (us : R3 → ℂ) := by
          rw [← integral_const_mul]
          refine integral_mono ((OMA.Energy3D.schwartz_integrable_pow us 6 (by norm_num)).const_mul _) ?_ fun x => by
            have : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (us : R3 → ℂ) x (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          exact ((integrable_finset_sum Finset.univ fun j _ => OMA.Energy3D.schwartz_integrable_pow (schwartzPdc j us) 2 (by norm_num)).const_mul _).add
            ((OMA.Energy3D.schwartz_integrable_pow us 6 (by norm_num)).const_mul _)
        linarith
      exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hL6_le (by norm_num)
    have huh_L6 : ∫ x : R3, ‖(uh : R3 → ℂ) x‖ ^ 6 ≤ 4096 * (3 * E) ^ 3 := by
      have hb := (uh_conv_bounds hE hr s hE_bd (hsub ht)).2.2.2.2.1
      rwa [huh_eq] at hb
    have huh_L6_16 : (∫ x : R3, ‖(uh : R3 → ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ (4096 * (3 * E) ^ 3) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) huh_L6 (by norm_num)
    have hP_L65 : (∫ x : R3, ‖(P_leS r hr fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ K_L1 * ((36 / 5) * E) ^ (5 / 6 : ℝ) := by
      have hconv_eq : (fun x : R3 => ‖(P_leS r hr fs : R3 → ℂ) x‖ ^ (6 / 5 : ℝ)) =
          fun x : R3 => ‖∫ y : R3, (lpKernelS r hr : R3 → ℂ) (x - y) * (fs : R3 → ℂ) y‖ ^ (6 / 5 : ℝ) :=
        funext fun x => by rw [P_leS_eq_conv hr fs x]
      rw [hconv_eq]
      exact (conv_L65_le_L1_L65 (lpKernelS r hr) fs).trans (mul_le_mul_of_nonneg_left hfs65 hKL1_nn)
    have hT1 := (holder_65_6_schwartz fs uh).trans (mul_le_mul hfs65 huh_L6_16 (by positivity) (by positivity))
    have hT2 := (holder_65_6_schwartz (P_leS r hr fs) uh).trans (mul_le_mul hP_L65 huh_L6_16 (by positivity) (by positivity))
    linarith [hmon, hT1, hT2, huh_L6]
  -- Step 3: For each `R ≥ 1`, FTC + IBP on `∫ x, cutoffFun R x * rho (uh_conv s hr t) x`
  have hcut_eq : ∀ R : ℝ, 1 ≤ R →
      (∫ x : R3, cutoffFun R x * ‖uh_conv s hr b x‖ ^ 2) - (∫ x : R3, cutoffFun R x * ‖uh_conv s hr a x‖ ^ 2) =
        (2 * ∫ t in Icc a b, ∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun R) x * mom (uh_conv s hr t) j x) +
        (2 * ∫ t in Icc a b, ∫ x : R3, cutoffFun R x * (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im) := fun R hR1 => by
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
    let F : ℝ → R3 → ℝ := fun τ x => cutoffFun R x * rho (uh_conv s hr τ) x
    let F' : ℝ → R3 → ℝ := fun τ x => cutoffFun R x *
      (-2 * (∑ j : Fin 3, pd j (mom (uh_conv s hr τ) j) x) + 2 * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im)
    have hF_c : ContinuousOn (Function.uncurry F) (Icc (-l) l ×ˢ univ) :=
      ((((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn).mul (h0c.norm.pow 2)).congr fun ⟨_, _⟩ _ => rfl
    have hdiv_c : ∀ j : Fin 3, ContinuousOn (fun q : ℝ × R3 => pd j (mom (uh_conv s hr q.1) j) q.2) (Icc (-l) l ×ˢ univ) := fun j => by
      have hrhs : ContinuousOn (fun q : ℝ × R3 => (starRingEnd ℂ (uh_conv s hr q.1 q.2) * pdc j (pdc j (uh_conv s hr q.1)) q.2).im) (Icc (-l) l ×ˢ univ) :=
        Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn h0c).mul (h2c j j))
      refine hrhs.congr fun q hq => ?_
      obtain ⟨h, hh⟩ := uh_conv_schwartz s hr hq.1
      have hcd : ContDiff ℝ ∞ (uh_conv s hr q.1) := by rw [hh]; exact h.smooth ⊤
      have hd1 : HasFDerivAt (fun y => starRingEnd ℂ (uh_conv s hr q.1 y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (uh_conv s hr q.1) q.2)) q.2 :=
        Complex.conjCLE.hasFDerivAt.comp q.2 (hcd.differentiable (by simp) q.2).hasFDerivAt
      have hd2 := (contDiff_infty_fderiv_apply hcd (e3 j)).differentiable (by simp) q.2 |>.hasFDerivAt
      have him_d := Complex.imCLM.hasFDerivAt.comp q.2 (hd1.mul hd2)
      change fderiv ℝ (Complex.imCLM ∘ ((fun y => starRingEnd ℂ (uh_conv s hr q.1 y)) * fun y => fderiv ℝ (uh_conv s hr q.1) y (e3 j))) q.2 (e3 j) = _
      rw [him_d.fderiv]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Complex.imCLM_apply,
        ContinuousLinearMap.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
      change (starRingEnd ℂ (uh_conv s hr q.1 q.2) * pdc j (pdc j (uh_conv s hr q.1)) q.2 +
        pdc j (uh_conv s hr q.1) q.2 * starRingEnd ℂ (pdc j (uh_conv s hr q.1) q.2)).im = _
      rw [Complex.add_im, Complex.mul_conj, Complex.ofReal_im, add_zero]
    have hF'_c : ContinuousOn (Function.uncurry F') (Icc (-l) l ×ˢ univ) :=
      ((((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn).mul
        ((continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ => hdiv_c j)).add
          (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
            (hef0c.mul (Complex.continuous_conj.comp_continuousOn h0c)))))).congr fun ⟨_, _⟩ _ => rfl
    have hsupp : ∀ τ ∈ Icc (-l) l, ∀ x : R3, x ∉ Metric.closedBall (0 : R3) (2 * R) → F τ x = 0 ∧ F' τ x = 0 := fun _ _ x hx => by
      have hgt : 2 * R < ‖x‖ := by
        by_contra h; push Not at h
        exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
      simp [F, F', cutoffFun_eq_zero_of_le_norm hR_pos hgt.le]
    have hderiv : ∀ τ ∈ Ioo (-l) l, ∀ x : R3, HasDerivAt (fun σ => F σ x) (F' τ x) τ := fun τ hτ x =>
      (perturbed_mass_continuity hl hE s hE_bd hr hτ x).const_mul (cutoffFun R x)
    have hcont_F := continuousOn_integral_compact (μ := volume) (isCompact_closedBall (0 : R3) (2 * R)) measurableSet_closedBall
      measure_closedBall_lt_top.ne hF_c (fun τ hτ x hx => (hsupp τ hτ x hx).1)
    have hcont_F' := continuousOn_integral_compact (μ := volume) (isCompact_closedBall (0 : R3) (2 * R)) measurableSet_closedBall
      measure_closedBall_lt_top.ne hF'_c (fun τ hτ x hx => (hsupp τ hτ x hx).2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hcont_F.mono hsub)
      (fun τ hτ => hasDerivAt_integral_compact (μ := volume) (isCompact_closedBall (0 : R3) (2 * R)) measurableSet_closedBall
        measure_closedBall_lt_top.ne hF_c hF'_c hsupp hderiv ⟨hla.trans_lt hτ.1, hτ.2.trans_le hbl⟩)
      ((hcont_F'.mono (by rwa [Set.uIcc_of_le hab])).intervalIntegrable)
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hftc
    -- Now rewrite `∫ x, F' τ x` by IBP!
    have hibp_t : ∀ τ ∈ Icc a b, ∫ x : R3, F' τ x =
        2 * (∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun R) x * mom (uh_conv s hr τ) j x) +
        2 * (∫ x : R3, cutoffFun R x * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im) := fun τ hτ => by
      obtain ⟨h, hh⟩ := uh_conv_schwartz s hr (hsub hτ)
      obtain ⟨he, hhe⟩ := ef_conv_schwartz s hr (hsub hτ)
      have hcd : ContDiff ℝ ∞ (uh_conv s hr τ) := by rw [hh]; exact h.smooth ⊤
      have hmom_cd : ∀ j : Fin 3, ContDiff ℝ 1 (mom (uh_conv s hr τ) j) := fun j =>
        (Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hcd).mul
          (contDiff_infty_fderiv_apply hcd (e3 j)))).of_le (by simp)
      have hi_div : ∀ j : Fin 3, Integrable (fun x : R3 => cutoffFun R x * pd j (mom (uh_conv s hr τ) j) x) volume := fun j =>
        ((contDiff_cutoffFun R).continuous.mul (((hmom_cd j).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (hasCompactSupport_cutoffFun hR_pos).mul_right
      have hi_ef : Integrable (fun x : R3 => cutoffFun R x * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im) volume := by
        rw [hh, hhe]
        exact ((contDiff_cutoffFun R).continuous.mul
          (Complex.continuous_im.comp (he.continuous.mul (Complex.continuous_conj.comp h.continuous)))).integrable_of_hasCompactSupport
            (hasCompactSupport_cutoffFun hR_pos).mul_right
      have hi_bd : ∀ j : Fin 3, Integrable (fun x : R3 => pd j (cutoffFun R) x * mom (uh_conv s hr τ) j x) volume := fun j =>
        ((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)).continuous.mul (hmom_cd j).continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply (hasCompactSupport_cutoffFun hR_pos) (e3 j)).mul_right
      have hsp : (fun x : R3 => F' τ x) = fun x : R3 =>
          -2 * (∑ j : Fin 3, cutoffFun R x * pd j (mom (uh_conv s hr τ) j) x) +
          2 * (cutoffFun R x * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im) := by
        ext x; dsimp only [F']
        rw [mul_add, ← mul_assoc, mul_comm (cutoffFun R x) (-2), mul_assoc, Finset.mul_sum]
        ring
      rw [hsp, integral_add ((integrable_finset_sum Finset.univ fun j _ => hi_div j).const_mul _) (hi_ef.const_mul _),
        integral_const_mul, integral_const_mul, integral_finset_sum Finset.univ fun j _ => hi_div j]
      have hibp_j : ∀ j : Fin 3, ∫ x : R3, cutoffFun R x * pd j (mom (uh_conv s hr τ) j) x =
          -∫ x : R3, pd j (cutoffFun R) x * mom (uh_conv s hr τ) j x := fun j =>
        ibp_coord_real ((contDiff_cutoffFun R).of_le (by simp)) (hasCompactSupport_cutoffFun hR_pos) (hmom_cd j) j
      simp_rw [hibp_j, Finset.sum_neg_distrib]
      rw [← integral_finset_sum Finset.univ fun j _ => hi_bd j]; ring
    have hc_bd : ContinuousOn (fun τ => ∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun R) x * mom (uh_conv s hr τ) j x) (Icc a b) := by
      have hc1 : ContinuousOn (Function.uncurry fun τ x => ∑ j : Fin 3, pd j (cutoffFun R) x * mom (uh_conv s hr τ) j x) (Icc (-l) l ×ˢ univ) :=
        (continuousOn_finset_sum Finset.univ fun j _ =>
          (((contDiff_infty_fderiv_apply (contDiff_cutoffFun R) (e3 j)).continuous.comp continuous_snd).continuousOn).mul
            (Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn h0c).mul (h1c j)))).congr fun ⟨_, _⟩ _ => rfl
      exact (continuousOn_integral_compact (μ := volume) (isCompact_closedBall (0 : R3) (2 * R)) measurableSet_closedBall
        measure_closedBall_lt_top.ne hc1 fun _ _ x hx => by
          have hgt : 2 * R < ‖x‖ := by
            by_contra h; push Not at h
            exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [(pd_cutoff_zero hR_pos j j j hgt).1, zero_mul]).mono hsub
    have hc_ef : ContinuousOn (fun τ => ∫ x : R3, cutoffFun R x * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im) (Icc a b) := by
      have hc1 : ContinuousOn (Function.uncurry fun τ x => cutoffFun R x * (ef_conv s hr τ x * starRingEnd ℂ (uh_conv s hr τ x)).im) (Icc (-l) l ×ˢ univ) :=
        ((((contDiff_cutoffFun R).continuous.comp continuous_snd).continuousOn).mul
          (Complex.continuous_im.comp_continuousOn (hef0c.mul (Complex.continuous_conj.comp_continuousOn h0c)))).congr fun ⟨_, _⟩ _ => rfl
      exact (continuousOn_integral_compact (μ := volume) (isCompact_closedBall (0 : R3) (2 * R)) measurableSet_closedBall
        measure_closedBall_lt_top.ne hc1 fun _ _ x hx => by
          have hgt : 2 * R < ‖x‖ := by
            by_contra h; push Not at h
            exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
          rw [cutoffFun_eq_zero_of_le_norm hR_pos hgt.le, zero_mul]).mono hsub
    change (∫ x : R3, F b x) - (∫ x : R3, F a x) = _
    rw [← hftc, setIntegral_congr_fun measurableSet_Icc hibp_t,
      integral_add (hc_bd.integrableOn_Icc.const_mul _) (hc_ef.integrableOn_Icc.const_mul _),
      integral_const_mul, integral_const_mul]
  -- Step 4: Pass `R_n = n + 1 → ∞`!
  have hlim_end : ∀ t ∈ Icc a b,
      Tendsto (fun n : ℕ => ∫ x : R3, cutoffFun ((n : ℝ) + 1) x * ‖uh_conv s hr t x‖ ^ 2)
        atTop (𝓝 (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2)) := fun t ht => by
    obtain ⟨us, hus⟩ := s.schwartz t (hsub ht)
    have huh_eq : uh_conv s hr t = (P_gtS r hr us : R3 → ℂ) := by
      ext x; exact uh_conv_eq_P_gtS s hr hus x
    have hpl : ∫ x : R3, ‖uh_conv s hr t x‖ ^ 2 = ∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 := by
      rw [huh_eq, plancherel_L2 (P_gtS r hr us), hus]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only; rw [fourier_P_gtS r hr us ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← hpl]
    have hint : Integrable (fun x : R3 => ‖uh_conv s hr t x‖ ^ 2) volume := (uh_conv_bounds hE hr s hE_bd (hsub ht)).1
    refine tendsto_integral_of_dominated_convergence (fun x : R3 => ‖uh_conv s hr t x‖ ^ 2) ?_ hint ?_ ?_
    · intro n
      rw [huh_eq]
      exact ((contDiff_cutoffFun _).continuous.mul ((P_gtS r hr us).continuous.norm.pow 2)).aestronglyMeasurable
    · intro n; refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (cutoffFun_nonneg _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (cutoffFun_le_one _ _)
    · refine ae_of_all _ fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only; rw [cutoffFun_eq_one_of_norm_le (by positivity) (by linarith [hN, hn']), one_mul]
  have hlim_bd : Tendsto (fun n : ℕ => 2 * ∫ t in Icc a b, ∫ x : R3, ∑ j : Fin 3,
      pd j (cutoffFun ((n : ℝ) + 1)) x * mom (uh_conv s hr t) j x) atTop (𝓝 0) := by
    set C_L2 : ℝ := 3 * E / (4 * Real.pi ^ 2 * r ^ 2)
    have hbound : ∀ n : ℕ, |2 * ∫ t in Icc a b, ∫ x : R3, ∑ j : Fin 3,
        pd j (cutoffFun ((n : ℝ) + 1)) x * mom (uh_conv s hr t) j x| ≤
        6 * (b - a) * M_χ * (3 * E + C_L2) / ((n : ℝ) + 1) := by
      intro n
      set Rn : ℝ := (n : ℝ) + 1
      have hRn_pos : 0 < Rn := by positivity
      have hpt_t : ∀ t ∈ Icc a b, |∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x| ≤
          (3 * M_χ * (3 * E + C_L2)) / Rn := fun t ht => by
        have hbds := uh_conv_bounds hE hr s hE_bd (hsub ht)
        obtain ⟨h, hh⟩ := uh_conv_schwartz s hr (hsub ht)
        have hdom : Integrable (fun x : R3 => (M_χ / Rn) * (3 * g2 (uh_conv s hr t) x + 3 * ‖uh_conv s hr t x‖ ^ 2)) volume :=
          ((hbds.2.2.1.const_mul 3).add (hbds.1.const_mul 3)).const_mul _
        have hsum_bd : ∀ x : R3, ‖∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x‖ ≤
            (M_χ / Rn) * (3 * g2 (uh_conv s hr t) x + 3 * ‖uh_conv s hr t x‖ ^ 2) := fun x => by
          have h1 : ∀ j : Fin 3, ‖pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x‖ ≤
              (M_χ / Rn) * (g2 (uh_conv s hr t) x + ‖uh_conv s hr t x‖ ^ 2) := fun j => by
            rw [Real.norm_eq_abs, abs_mul]
            have hpd := (hMχ Rn hRn_pos j j j x).1
            have hmom : |mom (uh_conv s hr t) j x| ≤ g2 (uh_conv s hr t) x + ‖uh_conv s hr t x‖ ^ 2 := by
              have hm1 : |mom (uh_conv s hr t) j x| ≤ ‖uh_conv s hr t x‖ * ‖pdc j (uh_conv s hr t) x‖ := by
                dsimp only [mom]
                exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RingHomIsometric.norm_map])
              have hdj : ‖pdc j (uh_conv s hr t) x‖ ^ 2 ≤ g2 (uh_conv s hr t) x :=
                Finset.single_le_sum (f := fun k : Fin 3 => ‖fderiv ℝ (uh_conv s hr t) x (e3 k)‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              nlinarith [sq_nonneg (‖uh_conv s hr t x‖ - ‖pdc j (uh_conv s hr t) x‖)]
            exact mul_le_mul hpd hmom (abs_nonneg _) (by positivity)
          have h2 := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => h1 j)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
          push_cast at h2; linarith
        have hi_norm : Integrable (fun x : R3 => ‖∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x‖) volume := by
          refine hdom.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hsum_bd x)
          exact (Finset.measurable_sum Finset.univ fun j _ =>
            (contDiff_infty_fderiv_apply (contDiff_cutoffFun Rn) (e3 j)).continuous.measurable.mul
              (by rw [hh]; exact (Complex.continuous_im.comp ((Complex.continuous_conj.comp h.continuous).mul
                (contDiff_infty_fderiv_apply (h.smooth ⊤) (e3 j)).continuous)).measurable)).norm
        calc |∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x|
            ≤ ∫ x : R3, ‖∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ x : R3, (M_χ / Rn) * (3 * g2 (uh_conv s hr t) x + 3 * ‖uh_conv s hr t x‖ ^ 2) :=
              integral_mono hi_norm hdom hsum_bd
          _ = (M_χ / Rn) * (3 * (∫ x : R3, g2 (uh_conv s hr t) x) + 3 * (∫ x : R3, ‖uh_conv s hr t x‖ ^ 2)) := by
              rw [integral_const_mul, integral_add (hbds.2.2.1.const_mul 3) (hbds.1.const_mul 3),
                integral_const_mul, integral_const_mul]
          _ ≤ (M_χ / Rn) * (3 * (3 * E) + 3 * C_L2) :=
              mul_le_mul_of_nonneg_left (by linarith [hbds.2.2.2.2.2, hbds.2.2.2.1]) (by positivity)
          _ = (3 * M_χ * (3 * E + C_L2)) / Rn := by ring
      have h1 : |∫ t in Icc a b, ∫ x : R3, ∑ j : Fin 3, pd j (cutoffFun Rn) x * mom (uh_conv s hr t) j x| ≤
          (b - a) * ((3 * M_χ * (3 * E + C_L2)) / Rn) := by
        rw [← Real.norm_eq_abs]
        have hbd_int := norm_setIntegral_le_of_norm_le_const (μ := volume) (hs := measure_Icc_lt_top)
          (C := (3 * M_χ * (3 * E + C_L2)) / Rn) (fun t ht => by rw [Real.norm_eq_abs]; exact hpt_t t ht)
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hbd_int
        linarith [hbd_int, mul_comm ((3 * M_χ * (3 * E + C_L2)) / Rn) (b - a)]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [show 2 * ((b - a) * (3 * M_χ * (3 * E + C_L2) / Rn)) = 6 * (b - a) * M_χ * (3 * E + C_L2) / Rn by ring]
    have hzero : Tendsto (fun n : ℕ => 6 * (b - a) * M_χ * (3 * E + C_L2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using hinv.const_mul (6 * (b - a) * M_χ * (3 * E + C_L2))
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hzero
  set C_ef_dom : ℝ := (1 + K_L1) * ((36 / 5) * E) ^ (5 / 6 : ℝ) * (4096 * (3 * E) ^ 3) ^ (1 / 6 : ℝ) + 4096 * (3 * E) ^ 3
  have hlim_ef : Tendsto (fun n : ℕ => 2 * ∫ t in Icc a b, ∫ x : R3,
      cutoffFun ((n : ℝ) + 1) x * (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im)
      atTop (𝓝 (2 * ∫ t in Icc a b, ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im)) := by
    refine (tendsto_integral_of_dominated_convergence (fun _ : ℝ => C_ef_dom) ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_).const_mul 2
    · intro n
      exact aestronglyMeasurable_integral_of_continuousOn hla hbl
        ((((contDiff_cutoffFun _).continuous.comp continuous_snd).continuousOn).mul
          (Complex.continuous_im.comp_continuousOn (hef0c.mul (Complex.continuous_conj.comp_continuousOn h0c))))
    · intro n; filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h1 := (hef_L1_bd t ht).1
      have h2 := (hef_L1_bd t ht).2
      rw [Real.norm_eq_abs]
      calc |∫ x : R3, cutoffFun ((n : ℝ) + 1) x * (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im|
          ≤ ∫ x : R3, ‖cutoffFun ((n : ℝ) + 1) x * (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x : R3, |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| := by
            refine integral_mono ?_ h1.abs fun x => ?_
            · refine h1.abs.mono' (((contDiff_cutoffFun _).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable).norm)
                (ae_of_all _ fun x => ?_)
              rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_of_le_one_left (abs_nonneg _) (cutoffFun_le_one _ _)
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_of_le_one_left (abs_nonneg _) (cutoffFun_le_one _ _)
        _ ≤ C_ef_dom := h2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h1 := (hef_L1_bd t ht).1
      refine tendsto_integral_of_dominated_convergence (fun x : R3 => |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im|)
        (fun n => (contDiff_cutoffFun _).continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable) h1.abs ?_ ?_
      · intro n; refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFun_nonneg _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cutoffFun_le_one _ _)
      · refine ae_of_all _ fun x => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only; rw [cutoffFun_eq_one_of_norm_le (by positivity) (by linarith [hN, hn']), one_mul]
  have hLHS_lim := (hlim_end b (right_mem_Icc.mpr hab)).sub (hlim_end a (left_mem_Icc.mpr hab))
  have hRHS_lim := hlim_bd.add hlim_ef
  rw [zero_add] at hRHS_lim
  have heq_lim : (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u b) ξ‖ ^ 2) -
      (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier (s.u a) ξ‖ ^ 2) =
      2 * ∫ t in Icc a b, ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im :=
    tendsto_nhds_unique hLHS_lim
      (hRHS_lim.congr fun n => (hcut_eq ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).symm)
  -- Step 5: Bound `|2 * ∫ t in Icc a b, ∫ x, (ef_conv * conj uh_conv).im|` using `hpt_ef` + continuity of `t ↦ √(∫_{‖ξ‖ ≤ 2 r} ‖ξ‖² ‖û(t)‖²)`!
  have hcont_sqrt : ContinuousOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2)) (Icc a b) := by
    obtain ⟨v, hv⟩ := s.C0H1
    have hlip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
        |Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ‖ ^ 2) -
         Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t₂) ξ‖ ^ 2)| ≤
        (1 / (2 * Real.pi)) * Real.sqrt (3 * ‖v t₁ - v t₂‖ ^ 2) := fun t₁ ht₁ t₂ ht₂ => by
      obtain ⟨u1, hu1⟩ := s.schwartz t₁ (hsub ht₁)
      obtain ⟨u2, hu2⟩ := s.schwartz t₂ (hsub ht₂)
      have hdiff_kin : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ - fourier (s.u t₂) ξ‖ ^ 2 ≤
          (1 / (4 * Real.pi ^ 2)) * (3 * ‖v t₁ - v t₂‖ ^ 2) := by
        have h1 : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ - fourier (s.u t₂) ξ‖ ^ 2 ≤
            ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
          have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ - fourier (s.u t₂) ξ‖ ^ 2) =
              fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
            funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
          rw [heq]
          exact setIntegral_le_integral (freq_kin_integrable (u1 - u2)) (ae_of_all _ fun _ => by positivity)
        have hkin := plancherel_kinetic_exact (u1 - u2)
        have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j =>
          OMA.Energy3D.schwartz_integrable_pow (schwartzPdc j (u1 - u2)) 2 (by norm_num)
        have hgrad : ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ≤ 3 * ‖v t₁ - v t₂‖ ^ 2 := by
          rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
          have hj : ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := fun j => by
            have h2 := grad_diff_L2_coord_le s hv (hsub ht₁) (hsub ht₂) hu1 hu2 j
            rwa [dist_eq_norm] at h2
          have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hj j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
          push_cast at hs; exact hs
        calc ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ - fourier (s.u t₂) ξ‖ ^ 2
            ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := h1
          _ = (1 / (4 * Real.pi ^ 2)) * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) := by
              rw [hkin]; field_simp [Real.pi_ne_zero]
          _ ≤ (1 / (4 * Real.pi ^ 2)) * (3 * ‖v t₁ - v t₂‖ ^ 2) := mul_le_mul_of_nonneg_left hgrad (by positivity)
      have hhi : ∀ u : SchwartzMap R3 ℂ, IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2)
          {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume := fun u => (freq_kin_integrable u).integrableOn
      have htri := weighted_L2_sqrt_sub_le (μ := volume.restrict {ξ : R3 | ‖ξ‖ ≤ 2 * r})
        (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
        (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu1]; exact hhi u1)
        (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (s.u t₂) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu2]; exact hhi u2)
        (by
          have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (s.u t₁) ξ - fourier (s.u t₂) ξ‖ ^ 2) =
              fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
            funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
          rw [heq]; exact hhi (u1 - u2))
      have hsqrt_le := Real.sqrt_le_sqrt hdiff_kin
      rw [Real.sqrt_mul (by positivity),
        show (1 / (4 * Real.pi ^ 2) : ℝ) = (1 / (2 * Real.pi)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at hsqrt_le
      exact htri.trans hsqrt_le
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have hv_c := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := t₀)) (2 * Real.pi * ε / Real.sqrt 3) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := hv_c
    refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
    have hv_lt : ‖v t - v t₀‖ < 2 * Real.pi * ε / Real.sqrt 3 := by
      simpa [dist_eq_norm] using hδ hdist
    have h1 := hlip t ht t₀ ht₀
    have h2 : Real.sqrt (3 * ‖v t - v t₀‖ ^ 2) = Real.sqrt 3 * ‖v t - v t₀‖ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    rw [h2] at h1
    rw [Real.dist_eq]
    have h3 : (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v t - v t₀‖) < ε := by
      have hmul := mul_lt_mul_of_pos_left hv_lt (by positivity : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi))
      have hR : (Real.sqrt 3 / (2 * Real.pi)) * (2 * Real.pi * ε / Real.sqrt 3) = ε := by
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      linarith [hmul, hR, show (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v t - v t₀‖) =
        (Real.sqrt 3 / (2 * Real.pi)) * ‖v t - v t₀‖ by ring]
    exact lt_of_le_of_lt h1 h3
  rw [heq_lim]
  have hi_ef_lim : IntegrableOn (fun t => 2 * ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im) (Icc a b) volume := by
    have hcont_im : ContinuousOn (Function.uncurry fun t x => (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im) (Icc (-l) l ×ˢ univ) :=
      (Complex.continuous_im.comp_continuousOn (hef0c.mul (Complex.continuous_conj.comp_continuousOn h0c))).congr fun ⟨_, _⟩ _ => rfl
    refine ((integrableOn_const (C := 2 * C_ef_dom) (hs := measure_Icc_lt_top.ne)).mono'
      ((aestronglyMeasurable_integral_of_continuousOn hla hbl hcont_im).const_mul 2) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hni : |∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| ≤
        ∫ x : R3, |(ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    exact mul_le_mul_of_nonneg_left (hni.trans (hef_L1_bd t ht).2) (by norm_num)
  calc |2 * ∫ t in Icc a b, ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im|
      = |∫ t in Icc a b, 2 * ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im| := by rw [integral_const_mul]
    _ ≤ ∫ t in Icc a b, ‖2 * ∫ x : R3, (ef_conv s hr t x * starRingEnd ℂ (uh_conv s hr t x)).im‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Icc a b, 16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
          Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) :=
        setIntegral_mono_on hi_ef_lim.norm (hcont_sqrt.integrableOn_Icc.const_mul _) measurableSet_Icc
          fun t ht => by rw [Real.norm_eq_abs]; exact hpt_ef t ht
    _ = 16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
          ∫ t in Icc a b, Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) :=
        integral_const_mul _ _

set_option maxHeartbeats 1200000 in
/-- Main theorem for Leaf 13 (`Cascade.H3.R1.H2` — Mass conservation for finite-mass H^1 limit solutions). -/
theorem cascade_h3_h2_main : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro E C_M hE hCM T hT0 hTmono uhat l τ s huhat hEk hEcon hmk hconv hmass m
  have hTm_nn : 0 ≤ T m := by rw [← hT0]; exact hTmono.monotone (Nat.zero_le m)
  have h0_mem : (0 : ℝ) ∈ Icc 0 (T m) := ⟨le_rfl, hTm_nn⟩
  have hTm_mem : T m ∈ Icc 0 (T m) := ⟨hTm_nn, le_rfl⟩
  -- Step 1: For fixed `r > 0`, show `t ↦ √(∫_{‖ξ‖ ≤ 2 r} ‖ξ‖² ‖uhat t ξ‖²)` is continuous on `Icc 0 (T m)` (uniform limit of continuous functions!)
  have hsqrt_u_cont : ∀ r > (0 : ℝ),
      ContinuousOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) (Icc 0 (T m)) := fun r hr => by
    have hfk_cont : ∀ k : ℕ, m ≤ k →
        ContinuousOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) (Icc 0 (T m)) := fun k hkm => by
      obtain ⟨v, hv⟩ := (s k).C0H1
      have hsub_k : ∀ t ∈ Icc 0 (T m), τ k + t ∈ Icc (-(l k)) (l k) := fun t ht =>
        ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      have hvc0 : Continuous (fun t : ℝ => v (τ k + t)) := v.continuous.comp (continuous_const.add continuous_id)
      have hv_c := Metric.continuousAt_iff.mp (hvc0.continuousAt (x := t₀))
        (2 * Real.pi * ε / Real.sqrt 3) (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := hv_c
      refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
      obtain ⟨u1, hu1⟩ := (s k).schwartz (τ k + t) (hsub_k t ht)
      obtain ⟨u2, hu2⟩ := (s k).schwartz (τ k + t₀) (hsub_k t₀ ht₀)
      have hhi : ∀ u : SchwartzMap R3 ℂ, IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2)
          {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume := fun u => (freq_kin_integrable u).integrableOn
      have htri := weighted_L2_sqrt_sub_le (μ := volume.restrict {ξ : R3 | ‖ξ‖ ≤ 2 * r})
        (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
        (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu1]; exact hhi u1)
        (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu2]; exact hhi u2)
        (by
          have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) =
              fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
            funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
          rw [heq]; exact hhi (u1 - u2))
      have hdiff_kin : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2 ≤
          (1 / (4 * Real.pi ^ 2)) * (3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2) := by
        have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) =
            fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
          funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
        have hi_full : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2) volume :=
          freq_kin_integrable (u1 - u2)
        have hkin := plancherel_kinetic_exact (u1 - u2)
        have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
          have hm := (schwartzPdc j (u1 - u2)).memLp 2 volume
          simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
        have hgrad : ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ≤ 3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2 := by
          rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
          have hj : ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2 := fun j => by
            have h2 := grad_diff_L2_coord_le (s k) hv (hsub_k t ht) (hsub_k t₀ ht₀) hu1 hu2 j
            rwa [dist_eq_norm] at h2
          have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hj j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
          push_cast at hs; exact hs
        calc ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2
            ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
              rw [heq]; exact setIntegral_le_integral hi_full (ae_of_all _ fun _ => by positivity)
          _ = (1 / (4 * Real.pi ^ 2)) * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) := by
              rw [hkin]; field_simp [Real.pi_ne_zero]
          _ ≤ (1 / (4 * Real.pi ^ 2)) * (3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2) := mul_le_mul_of_nonneg_left hgrad (by positivity)
      have hv_lt : ‖v (τ k + t) - v (τ k + t₀)‖ < 2 * Real.pi * ε / Real.sqrt 3 := by
        simpa [dist_eq_norm] using hδ hdist
      have hsqrt_le := Real.sqrt_le_sqrt hdiff_kin
      rw [Real.sqrt_mul (by positivity), show (1 / (4 * Real.pi ^ 2) : ℝ) = (1 / (2 * Real.pi)) ^ 2 by ring,
        Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
      rw [Real.dist_eq]
      have h3 : (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v (τ k + t) - v (τ k + t₀)‖) < ε := by
        have hmul := mul_lt_mul_of_pos_left hv_lt (by positivity : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi))
        have hR : (Real.sqrt 3 / (2 * Real.pi)) * (2 * Real.pi * ε / Real.sqrt 3) = ε := by
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        linarith [hmul, hR, show (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v (τ k + t) - v (τ k + t₀)‖) =
          (Real.sqrt 3 / (2 * Real.pi)) * ‖v (τ k + t) - v (τ k + t₀)‖ by ring]
      exact lt_of_le_of_lt (htri.trans hsqrt_le) h3
    -- Uniform convergence on `Icc 0 (T m)`
    have hunif : TendstoUniformlyOn
        (fun k : ℕ => fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2))
        (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2))
        atTop (Icc 0 (T m)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hconv m ((ε / 2) ^ 2) (by positivity)
      refine Filter.eventually_atTop.mpr ⟨max m K₀, fun k hk t ht => ?_⟩
      have hkm : m ≤ k := le_of_max_le_left hk
      have hkK : K₀ ≤ k := le_of_max_le_right hk
      obtain ⟨us, hus⟩ := (s k).schwartz (τ k + t) ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
      have hus_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by
        rw [hus]; exact freq_kin_integrable us
      have hdiff_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume := by
        have hfk_a : AEStronglyMeasurable (fourier ((s k).u (τ k + t))) volume := by
          rw [hus]; exact (SchwartzMap.fourierTransformCLM ℂ us).continuous.aestronglyMeasurable
        refine ((hus_int.const_mul 2).add ((huhat t).2.const_mul 2)).mono'
          ((continuous_norm.pow 2).aestronglyMeasurable.mul ((hfk_a.sub (huhat t).1).norm.pow 2))
          (ae_of_all _ fun ξ => by
            rw [Real.norm_of_nonneg (by positivity)]
            dsimp only [Pi.add_apply]
            have h1 : ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 + 2 * ‖uhat t ξ‖ ^ 2 := by
              have htr := norm_sub_le (fourier ((s k).u (τ k + t)) ξ) (uhat t ξ)
              nlinarith [sq_nonneg (‖fourier ((s k).u (τ k + t)) ξ‖ - ‖uhat t ξ‖),
                pow_le_pow_left₀ (norm_nonneg _) htr 2]
            nlinarith [sq_nonneg ‖ξ‖])
      have htri := weighted_L2_sqrt_sub_le (μ := volume.restrict {ξ : R3 | ‖ξ‖ ≤ 2 * r})
        (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
        hus_int.integrableOn (huhat t).2.integrableOn hdiff_int.integrableOn
      have hle_diff : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ (ε / 2) ^ 2 :=
        (setIntegral_le_integral hdiff_int (ae_of_all _ fun _ => by positivity)).trans (hK₀ k hkK t ht)
      have hsqrt_le : Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) ≤ ε / 2 := by
        simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 2)] using Real.sqrt_le_sqrt hle_diff
      rw [Real.dist_eq, abs_sub_comm]
      linarith [htri, hsqrt_le]
    exact hunif.continuousOn (Filter.eventually_atTop.mpr ⟨m, fun k hkm => hfk_cont k hkm⟩).frequently
  -- Step 2: For fixed `r > 0`, pass `k → ∞` in `highpass_mass_diff_le`!
  have hdiff_r : ∀ r > (0 : ℝ),
      |(∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat (T m) ξ‖ ^ 2) -
       (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat 0 ξ‖ ^ 2)| ≤
        16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
          ∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) := fun r hr => by
    -- Helper: `∫ (1 - φ(ξ/r))² ‖fourier ((s k).u (τ k + t)) ξ‖² → ∫ (1 - φ(ξ/r))² ‖uhat t ξ‖²` as `k → ∞` for any `t ∈ Icc 0 (T m)`
    have hlim_hp : ∀ t ∈ Icc 0 (T m),
        Tendsto (fun k : ℕ => ∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)
          atTop (𝓝 (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat t ξ‖ ^ 2)) := fun t ht => by
      have hw_le : ∀ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 ≤ r⁻¹ ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
        by_cases hξ : ‖ξ‖ ≤ r
        · have hφ1 : φBump (r⁻¹ • ξ) = 1 := by
            dsimp only [φBump]
            refine Real.smoothTransition.one_of_one_le ?_
            have h1 : ‖r⁻¹ • ξ‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div, div_le_one hr]; exact hξ
            nlinarith [norm_nonneg (r⁻¹ • ξ)]
          rw [hφ1, sub_self, zero_pow (by norm_num)]; positivity
        · push Not at hξ
          have h0 : 0 ≤ φBump (r⁻¹ • ξ) := Real.smoothTransition.nonneg _
          have h1 : φBump (r⁻¹ • ξ) ≤ 1 := Real.smoothTransition.le_one _
          have hsq : (1 - φBump (r⁻¹ • ξ)) ^ 2 ≤ 1 := by nlinarith
          have hge1 : 1 ≤ r⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
            rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hr)]
            exact pow_le_pow_left₀ hr.le hξ.le 2
          linarith
      have hlim_sqrt : Tendsto (fun k : ℕ => Real.sqrt (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2))
          atTop (𝓝 (Real.sqrt (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat t ξ‖ ^ 2))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K₀, hK₀⟩ := hconv m ((r * (ε / 2)) ^ 2) (by positivity)
        refine ⟨max m K₀, fun k hk => ?_⟩
        have hkm : m ≤ k := le_of_max_le_left hk
        have hkK : K₀ ≤ k := le_of_max_le_right hk
        obtain ⟨us, hus⟩ := (s k).schwartz (τ k + t) ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
        have hus_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by
          rw [hus]; exact freq_kin_integrable us
        have hw_cont : Continuous (fun ξ : R3 => (1 - φBump (r⁻¹ • ξ)) ^ 2) :=
          (continuous_const.sub (contDiff_φBump_scaled r⁻¹).continuous).pow 2
        have hfk_a : AEStronglyMeasurable (fourier ((s k).u (τ k + t))) volume := by
          rw [hus]; exact (SchwartzMap.fourierTransformCLM ℂ us).continuous.aestronglyMeasurable
        have hfk_i : Integrable (fun ξ : R3 => (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume :=
          (hus_int.const_mul (r⁻¹ ^ 2)).mono'
            (hw_cont.aestronglyMeasurable.mul (hfk_a.norm.pow 2))
            (ae_of_all _ fun ξ => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_right (hw_le ξ) (sq_nonneg _)).trans_eq (by ring))
        have hu_i : Integrable (fun ξ : R3 => (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat t ξ‖ ^ 2) volume :=
          ((huhat t).2.const_mul (r⁻¹ ^ 2)).mono'
            (hw_cont.aestronglyMeasurable.mul ((huhat t).1.norm.pow 2))
            (ae_of_all _ fun ξ => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_right (hw_le ξ) (sq_nonneg _)).trans_eq (by ring))
        have hdiff_kin : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume := by
          refine ((hus_int.const_mul 2).add ((huhat t).2.const_mul 2)).mono'
            ((continuous_norm.pow 2).aestronglyMeasurable.mul ((hfk_a.sub (huhat t).1).norm.pow 2))
            (ae_of_all _ fun ξ => by
              rw [Real.norm_of_nonneg (by positivity)]
              dsimp only [Pi.add_apply]
              have h1 : ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 + 2 * ‖uhat t ξ‖ ^ 2 := by
                have htr := norm_sub_le (fourier ((s k).u (τ k + t)) ξ) (uhat t ξ)
                nlinarith [sq_nonneg (‖fourier ((s k).u (τ k + t)) ξ‖ - ‖uhat t ξ‖),
                  pow_le_pow_left₀ (norm_nonneg _) htr 2]
              nlinarith [sq_nonneg ‖ξ‖])
        have hdiff_i : Integrable (fun ξ : R3 => (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume :=
          (hdiff_kin.const_mul (r⁻¹ ^ 2)).mono'
            (hw_cont.aestronglyMeasurable.mul ((hfk_a.sub (huhat t).1).norm.pow 2))
            (ae_of_all _ fun ξ => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_right (hw_le ξ) (sq_nonneg _)).trans_eq (by ring))
        have htri := weighted_L2_sqrt_sub_le (μ := volume) (w := fun ξ : R3 => (1 - φBump (r⁻¹ • ξ)) ^ 2)
          (fun _ => sq_nonneg _) hfk_i hu_i hdiff_i
        have hle : ∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ (ε / 2) ^ 2 := by
          calc ∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2
              ≤ ∫ ξ : R3, r⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) :=
                integral_mono hdiff_i (hdiff_kin.const_mul _) fun ξ =>
                  (mul_le_mul_of_nonneg_right (hw_le ξ) (sq_nonneg _)).trans_eq (by ring)
            _ = r⁻¹ ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 := integral_const_mul _ _
            _ ≤ r⁻¹ ^ 2 * (r * (ε / 2)) ^ 2 := mul_le_mul_of_nonneg_left (hK₀ k hkK t ht) (by positivity)
            _ = (ε / 2) ^ 2 := by field_simp [hr.ne']
        have hsq_le : Real.sqrt (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) ≤ ε / 2 := by
          simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 2)] using Real.sqrt_le_sqrt hle
        rw [Real.dist_eq]; linarith
      have hsq := hlim_sqrt.pow 2
      have h1 : (fun k : ℕ => Real.sqrt (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) ^ 2) =
          fun k : ℕ => ∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 :=
        funext fun k => Real.sq_sqrt (integral_nonneg fun _ => by positivity)
      rw [h1, Real.sq_sqrt (integral_nonneg fun _ => by positivity)] at hsq
      exact hsq
    -- Now for any `ε > 0`, show LHS ≤ RHS + ε by taking `k` large!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C_cst : ℝ := 16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ)
    have hCc_pos : 0 < C_cst := by positivity
    set η_sq : ℝ := (ε / (3 * C_cst * (T m + 1))) ^ 2
    obtain ⟨K₀, hK₀⟩ := hconv m η_sq (by positivity)
    have hL_ev := Metric.tendsto_atTop.mp ((hlim_hp (T m) hTm_mem).sub (hlim_hp 0 h0_mem)).abs (ε / 3) (by positivity)
    obtain ⟨K₁, hK₁⟩ := hL_ev
    set k : ℕ := max m (max K₀ K₁)
    have hkm : m ≤ k := le_of_max_le_left le_rfl
    have hk0 : K₀ ≤ k := le_of_max_le_left (le_of_max_le_right le_rfl)
    have hk1 : K₁ ≤ k := le_of_max_le_right (le_of_max_le_right le_rfl)
    have hE_k : ∀ t ∈ Icc (-(l k)) (l k), energy ((s k).u t) ≤ (6 / 5) * E := fun t ht => by
      rw [hEcon k t ht]; exact (hEk k).2.2
    have hhp := highpass_mass_diff_le (hEk k).1 hE hr (s k) (hEk k).2.1 (by linarith) (hmk m k hkm) hE_k
    have hshift : ∫ t in Icc (τ k) (τ k + T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) =
        ∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) := by
      have hmp : MeasurePreserving (fun t : ℝ => τ k + t) volume volume := measurePreserving_add_left volume (τ k)
      have hpre : (fun t : ℝ => τ k + t) ⁻¹' Icc (τ k) (τ k + T m) = Icc 0 (T m) := by
        ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft (τ k))]
    rw [hshift] at hhp
    have hpt_t : ∀ t ∈ Icc 0 (T m),
        Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) ≤
        Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) +
          ε / (3 * C_cst * (T m + 1)) := fun t ht => by
      obtain ⟨us, hus⟩ := (s k).schwartz (τ k + t) ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
      have hus_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by
        rw [hus]
        obtain ⟨C, hC⟩ := (SchwartzMap.fourierTransformCLM ℂ us).decay' 2 0
        exact (((SchwartzMap.fourierTransformCLM ℂ us).integrable.norm).const_mul (max C 0)).mono'
          ((continuous_norm.pow 2).mul ((SchwartzMap.fourierTransformCLM ℂ us).continuous.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun ξ => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 := hC ξ; rw [norm_iteratedFDeriv_zero] at h1
            calc ‖ξ‖ ^ 2 * ‖(SchwartzMap.fourierTransformCLM ℂ us : R3 → ℂ) ξ‖ ^ 2
                = (‖ξ‖ ^ 2 * ‖(SchwartzMap.fourierTransformCLM ℂ us : R3 → ℂ) ξ‖) *
                    ‖(SchwartzMap.fourierTransformCLM ℂ us : R3 → ℂ) ξ‖ := by ring
              _ ≤ max C 0 * ‖(SchwartzMap.fourierTransformCLM ℂ us : R3 → ℂ) ξ‖ :=
                  mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (norm_nonneg _))
      have hdiff_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume := by
        have hfk_a : AEStronglyMeasurable (fourier ((s k).u (τ k + t))) volume := by
          rw [hus]; exact (SchwartzMap.fourierTransformCLM ℂ us).continuous.aestronglyMeasurable
        refine ((hus_int.const_mul 2).add ((huhat t).2.const_mul 2)).mono'
          ((continuous_norm.pow 2).aestronglyMeasurable.mul ((hfk_a.sub (huhat t).1).norm.pow 2))
          (ae_of_all _ fun ξ => by
            rw [Real.norm_of_nonneg (by positivity)]
            dsimp only [Pi.add_apply]
            have h1 : ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 + 2 * ‖uhat t ξ‖ ^ 2 := by
              have htr := norm_sub_le (fourier ((s k).u (τ k + t)) ξ) (uhat t ξ)
              nlinarith [sq_nonneg (‖fourier ((s k).u (τ k + t)) ξ‖ - ‖uhat t ξ‖),
                pow_le_pow_left₀ (norm_nonneg _) htr 2]
            nlinarith [sq_nonneg ‖ξ‖])
      have htri := weighted_L2_sqrt_sub_le (μ := volume.restrict {ξ : R3 | ‖ξ‖ ≤ 2 * r})
        (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
        hus_int.integrableOn (huhat t).2.integrableOn hdiff_int.integrableOn
      have hle_diff : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ η_sq :=
        (setIntegral_le_integral hdiff_int (ae_of_all _ fun _ => by positivity)).trans (hK₀ k hk0 t ht)
      have hsq : Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) ≤
          ε / (3 * C_cst * (T m + 1)) := by
        simpa [η_sq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / (3 * C_cst * (T m + 1)))] using Real.sqrt_le_sqrt hle_diff
      linarith [(abs_le.mp htri).2]
    have hi_k : IntegrableOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) (Icc 0 (T m)) volume := by
      -- Bounded by `hsqrt_u_cont r hr` + constant, measurable via continuous on `Icc 0 (T m)`
      have h1 : IntegrableOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) +
          ε / (3 * C_cst * (T m + 1))) (Icc 0 (T m)) volume :=
        (hsqrt_u_cont r hr).integrableOn_Icc.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hcont_k : ContinuousOn (fun t : ℝ => Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) (Icc 0 (T m)) := by
        -- Reuse the same `C0H1` continuity as above
        obtain ⟨v, hv⟩ := (s k).C0H1
        have hsub_k : ∀ t ∈ Icc 0 (T m), τ k + t ∈ Icc (-(l k)) (l k) := fun t ht =>
          ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
        rw [Metric.continuousOn_iff]
        intro t₀ ht₀ ε' hε'
        have hvc0 : Continuous (fun t : ℝ => v (τ k + t)) := v.continuous.comp (continuous_const.add continuous_id)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hvc0.continuousAt (x := t₀))
          (2 * Real.pi * ε' / Real.sqrt 3) (by positivity)
        refine ⟨δ, hδ_pos, fun t ht hdist => ?_⟩
        obtain ⟨u1, hu1⟩ := (s k).schwartz (τ k + t) (hsub_k t ht)
        obtain ⟨u2, hu2⟩ := (s k).schwartz (τ k + t₀) (hsub_k t₀ ht₀)
        have hhi : ∀ u : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (u : R3 → ℂ) ξ‖ ^ 2) volume :=
          fun u => freq_kin_integrable u
        have htri := weighted_L2_sqrt_sub_le (μ := volume.restrict {ξ : R3 | ‖ξ‖ ≤ 2 * r})
          (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
          (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu1]; exact (hhi u1).integrableOn)
          (show IntegrableOn (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) {ξ : R3 | ‖ξ‖ ≤ 2 * r} volume by rw [hu2]; exact (hhi u2).integrableOn)
          (by
            have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) =
                fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
              funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
            rw [heq]; exact (hhi (u1 - u2)).integrableOn)
        have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
          have hm := (schwartzPdc j (u1 - u2)).memLp 2 volume
          simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
        have hgrad : ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) ≤ 3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2 := by
          rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
          have hj : ∀ j : Fin 3, ∫ x : R3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2 ≤ ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2 := fun j => by
            have h2 := grad_diff_L2_coord_le (s k) hv (hsub_k t ht) (hsub_k t₀ ht₀) hu1 hu2 j
            rwa [dist_eq_norm] at h2
          have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hj j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
          push_cast at hs; exact hs
        have hdiff_kin : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2 ≤
            (1 / (4 * Real.pi ^ 2)) * (3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2) := by
          have heq : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2) =
              fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 :=
            funext fun ξ => by rw [hu1, hu2, fourier_schwartz_sub u1 u2 ξ]
          calc ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - fourier ((s k).u (τ k + t₀)) ξ‖ ^ 2
              ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
                rw [heq]; exact setIntegral_le_integral (hhi (u1 - u2)) (ae_of_all _ fun _ => by positivity)
            _ = (1 / (4 * Real.pi ^ 2)) * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ ((u1 - u2 : SchwartzMap R3 ℂ) : R3 → ℂ) x (e3 j)‖ ^ 2) := by
                rw [plancherel_kinetic_exact (u1 - u2)]; field_simp [Real.pi_ne_zero]
            _ ≤ (1 / (4 * Real.pi ^ 2)) * (3 * ‖v (τ k + t) - v (τ k + t₀)‖ ^ 2) := mul_le_mul_of_nonneg_left hgrad (by positivity)
        have hv_lt : ‖v (τ k + t) - v (τ k + t₀)‖ < 2 * Real.pi * ε' / Real.sqrt 3 := by
          simpa [dist_eq_norm] using hδ hdist
        have hsqrt_le := Real.sqrt_le_sqrt hdiff_kin
        rw [Real.sqrt_mul (by positivity), show (1 / (4 * Real.pi ^ 2) : ℝ) = (1 / (2 * Real.pi)) ^ 2 by ring,
          Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
        rw [Real.dist_eq]
        have h3 : (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v (τ k + t) - v (τ k + t₀)‖) < ε' := by
          have hmul := mul_lt_mul_of_pos_left hv_lt (by positivity : (0 : ℝ) < Real.sqrt 3 / (2 * Real.pi))
          have hR : (Real.sqrt 3 / (2 * Real.pi)) * (2 * Real.pi * ε' / Real.sqrt 3) = ε' := by
            field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
          linarith [hmul, hR, show (1 / (2 * Real.pi)) * (Real.sqrt 3 * ‖v (τ k + t) - v (τ k + t₀)‖) =
            (Real.sqrt 3 / (2 * Real.pi)) * ‖v (τ k + t) - v (τ k + t₀)‖ by ring]
        exact lt_of_le_of_lt (htri.trans hsqrt_le) h3
      exact hcont_k.integrableOn_Icc
    have hint_t := setIntegral_mono_on hi_k ((hsqrt_u_cont r hr).integrableOn_Icc.add (integrableOn_const (hs := measure_Icc_lt_top.ne)))
      measurableSet_Icc hpt_t
    dsimp only [Pi.add_apply] at hint_t
    rw [integral_add (hsqrt_u_cont r hr).integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hTm_nn] at hint_t
    have hL_close : |(|(∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + T m)) ξ‖ ^ 2) -
        (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k)) ξ‖ ^ 2)|) -
        (|(∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat (T m) ξ‖ ^ 2) -
        (∫ ξ : R3, (1 - φBump (r⁻¹ • ξ)) ^ 2 * ‖uhat 0 ξ‖ ^ 2)|)| < ε / 3 := by
      simpa [Real.dist_eq, add_zero] using hK₁ k hk1
    have h1 := (abs_lt.mp hL_close).1
    have h2 : C_cst * (T m * (ε / (3 * C_cst * (T m + 1)))) ≤ ε / 3 := by
      have hTm1 : T m / (T m + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : C_cst * (T m * (ε / (3 * C_cst * (T m + 1)))) = (ε / 3) * (T m / (T m + 1)) := by
        field_simp [hCc_pos.ne', (by linarith : T m + 1 ≠ 0)]
      rw [heq]; nlinarith
    have h3 : C_cst * ∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) ≤
        C_cst * (∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) + ε / 3 := by
      have hm := mul_le_mul_of_nonneg_left hint_t hCc_pos.le
      linarith [hm, h2, mul_add C_cst (∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * r}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2))
        (T m * (ε / (3 * C_cst * (T m + 1))))]
    linarith [hhp, h1, h3]
  -- Step 3: Pass `r_n = 1 / (n + 1) ↓ 0` by DCT!
  set rseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n => by positivity
  have hLHS_lim : ∀ t ∈ Icc 0 (T m),
      Tendsto (fun n : ℕ => ∫ ξ : R3, (1 - φBump ((rseq n)⁻¹ • ξ)) ^ 2 * ‖uhat t ξ‖ ^ 2)
        atTop (𝓝 (∫ ξ : R3, ‖uhat t ξ‖ ^ 2)) := fun t ht => by
    have hmt := (hmass m t ht).1
    refine tendsto_integral_of_dominated_convergence (fun ξ : R3 => ‖uhat t ξ‖ ^ 2) ?_ hmt ?_ ?_
    · intro n
      have hw_c : Continuous (fun ξ : R3 => (1 - φBump ((rseq n)⁻¹ • ξ)) ^ 2) :=
        (continuous_const.sub (contDiff_φBump_scaled (rseq n)⁻¹).continuous).pow 2
      exact hw_c.aestronglyMeasurable.mul ((huhat t).1.norm.pow 2)
    · intro n; refine ae_of_all _ fun ξ => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have h0 : 0 ≤ φBump ((rseq n)⁻¹ • ξ) := Real.smoothTransition.nonneg _
      have h1 : φBump ((rseq n)⁻¹ • ξ) ≤ 1 := Real.smoothTransition.le_one _
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp only [Classical.not_not, Set.setOf_eq_eq_singleton, measure_singleton]
      filter_upwards [hne] with ξ hξ
      have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖ξ‖)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2r : 2 * rseq n < ‖ξ‖ := by
        dsimp only [rseq]
        rw [mul_inv_lt_iff₀ (by positivity)]
        have h1 : 2 / ‖ξ‖ < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hξp] at h1; linarith [h1, mul_comm ((n : ℝ) + 1) ‖ξ‖]
      have hφ0 : φBump ((rseq n)⁻¹ • ξ) = 0 := by
        dsimp only [φBump]
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h1 : 2 < ‖(rseq n)⁻¹ • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrseq_pos n).le), inv_mul_eq_div, lt_div_iff₀ (hrseq_pos n)]
          linarith
        nlinarith
      simp [hφ0]
  have hkin_u_bd : ∀ t ∈ Icc 0 (T m), ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2 ≤ 3 * E := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ' : ℝ := min 1 (ε / (2 * (Real.sqrt (3 * E) + 1)))
    have hδ'_pos : 0 < δ' := lt_min one_pos (div_pos hε (by positivity))
    have hδ'_le1 : δ' ≤ 1 := min_le_left _ _
    have hδ'_le : δ' ≤ ε / (2 * (Real.sqrt (3 * E) + 1)) := min_le_right _ _
    obtain ⟨K₀, hK₀⟩ := hconv m (δ' ^ 2) (by positivity)
    set k : ℕ := max m K₀
    have hkm : m ≤ k := le_of_max_le_left le_rfl
    have hk0 : K₀ ≤ k := le_of_max_le_right le_rfl
    obtain ⟨us, hus⟩ := (s k).schwartz (τ k + t) ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩
    have hEk_t : energy ((s k).u (τ k + t)) ≤ (6 / 5) * E := by
      rw [hEcon k (τ k + t) ⟨by linarith [(hEk k).2.1, ht.1], by linarith [hmk m k hkm, ht.2]⟩]
      exact (hEk k).2.2
    have hkin_s : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ 3 * E := by
      rw [hus]
      have hpl := plancherel_kinetic_exact us
      have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (us : R3 → ℂ) x (e3 j)‖ ^ 2) volume := fun j => by
        have hm := (schwartzPdc j us).memLp 2 volume
        simpa [schwartzPdc_apply, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      have hgrad : (1 / 2) * ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (us : R3 → ℂ) x (e3 j)‖ ^ 2) ≤ energy (us : R3 → ℂ) := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _)
          (((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
            ((OMA.Energy3D.schwartz_integrable_pow us 6 (by norm_num)).const_mul _)) fun x => by
          dsimp only [Pi.add_apply]
          have : 0 ≤ (1 / 6 : ℝ) * ‖(us : R3 → ℂ) x‖ ^ 6 := by positivity
          linarith
      rw [hus] at hEk_t
      have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hInn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (us : R3 → ℂ) ξ‖ ^ 2 :=
        integral_nonneg (f := fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (us : R3 → ℂ) ξ‖ ^ 2) fun ξ => mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖fourier (us : R3 → ℂ) ξ‖)
      have h1 : (1 / 2 : ℝ) * ((4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (us : R3 → ℂ) ξ‖ ^ 2) ≤ (6 / 5) * E := by
        linarith [hpl, hgrad, hEk_t]
      nlinarith [hpi, hInn, h1, hE]
    have hus_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by
      rw [hus]; exact freq_kin_integrable us
    have hfk_a : AEStronglyMeasurable (fourier ((s k).u (τ k + t))) volume := by
      rw [hus]; exact (SchwartzMap.fourierTransformCLM ℂ us).continuous.aestronglyMeasurable
    have hdiff_int : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume := by
      refine ((hus_int.const_mul 2).add ((huhat t).2.const_mul 2)).mono'
        ((continuous_norm.pow 2).aestronglyMeasurable.mul ((hfk_a.sub (huhat t).1).norm.pow 2))
        (ae_of_all _ fun ξ => by
          rw [Real.norm_of_nonneg (by positivity)]
          dsimp only [Pi.add_apply]
          have h1 : ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 + 2 * ‖uhat t ξ‖ ^ 2 := by
            have htr := norm_sub_le (fourier ((s k).u (τ k + t)) ξ) (uhat t ξ)
            nlinarith [sq_nonneg (‖fourier ((s k).u (τ k + t)) ξ‖ - ‖uhat t ξ‖),
              pow_le_pow_left₀ (norm_nonneg _) htr 2]
          nlinarith [sq_nonneg ‖ξ‖])
    have htri := weighted_L2_sqrt_sub_le (μ := volume) (w := fun ξ : R3 => ‖ξ‖ ^ 2) (fun _ => sq_nonneg _)
      hus_int (huhat t).2 hdiff_int
    have hsq_s : Real.sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) ≤ Real.sqrt (3 * E) :=
      Real.sqrt_le_sqrt hkin_s
    have hsq_d : Real.sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) ≤ δ' := by
      simpa [Real.sqrt_sq hδ'_pos.le] using Real.sqrt_le_sqrt (hK₀ k hk0 t ht)
    have hsq_u : Real.sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) ≤ Real.sqrt (3 * E) + δ' := by
      linarith [(abs_le.mp htri).1, hsq_s, hsq_d]
    have hsq_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_u 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => by positivity)] at hsq_sq
    have h3E_sq : Real.sqrt (3 * E) ^ 2 = 3 * E := Real.sq_sqrt (by positivity)
    have h2 : δ' * (2 * (Real.sqrt (3 * E) + 1)) ≤ ε := by
      have h := mul_le_mul_of_nonneg_right hδ'_le (by positivity : (0 : ℝ) ≤ 2 * (Real.sqrt (3 * E) + 1))
      rwa [div_mul_cancel₀ _ (by positivity : (2 * (Real.sqrt (3 * E) + 1)) ≠ 0)] at h
    nlinarith [hsq_sq, h3E_sq, hδ'_le1, hδ'_pos, h2]
  have hRHS_lim : Tendsto (fun n : ℕ => 16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ) *
      ∫ t in Icc 0 (T m), Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2))
      atTop (𝓝 0) := by
    suffices h0 : Tendsto (fun n : ℕ => ∫ t in Icc 0 (T m),
        Real.sqrt (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) atTop (𝓝 0) by
      simpa using h0.const_mul (16 * Real.pi * ((36 / 5) * E) ^ (5 / 6 : ℝ))
    have hzero : ∫ _t in Icc 0 (T m), (0 : ℝ) = 0 := by simp
    conv_rhs => rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => Real.sqrt (3 * E))
      (fun n => (hsqrt_u_cont (rseq n) (hrseq_pos n)).aestronglyMeasurable measurableSet_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_
    · intro n; filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((setIntegral_le_integral (huhat t).2 (ae_of_all _ fun _ => by positivity)).trans (hkin_u_bd t ht))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      have hinner : Tendsto (fun n : ℕ => ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) atTop (𝓝 0) := by
        have h0' : ∫ _ξ : R3, (0 : ℝ) = 0 := by simp
        conv_rhs => rw [← h0']
        have heq_ind : ∀ n : ℕ, ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n}, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2 =
            ∫ ξ : R3, ({ξ : R3 | ‖ξ‖ ≤ 2 * rseq n}).indicator (fun ξ => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) ξ :=
          fun n => (integral_indicator (measurableSet_le continuous_norm.measurable measurable_const)).symm
        simp_rw [heq_ind]
        refine tendsto_integral_of_dominated_convergence (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) ?_ (huhat t).2 ?_ ?_
        · intro n
          exact (huhat t).2.aestronglyMeasurable.indicator (measurableSet_le continuous_norm.measurable measurable_const)
        · intro n; refine ae_of_all _ fun ξ => ?_
          by_cases hξ : ‖ξ‖ ≤ 2 * rseq n
          · rw [Set.indicator_of_mem (show ξ ∈ {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n} from hξ), Real.norm_of_nonneg (by positivity)]
          · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n} from hξ), norm_zero]; positivity
        · refine ae_of_all _ fun ξ => ?_
          by_cases hξ0 : ξ = 0
          · subst hξ0
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
            have h0m : (0 : R3) ∈ {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n} := by
              change ‖(0 : R3)‖ ≤ 2 * rseq n; rw [norm_zero]; positivity
            dsimp only
            rw [Set.indicator_of_mem h0m, norm_zero]; ring
          · have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
            obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖ξ‖)
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
            have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h2r : 2 * rseq n < ‖ξ‖ := by
              dsimp only [rseq]
              rw [mul_inv_lt_iff₀ (by positivity)]
              have h1 : 2 / ‖ξ‖ < (n : ℝ) + 1 := by linarith
              rw [div_lt_iff₀ hξp] at h1; linarith [h1, mul_comm ((n : ℝ) + 1) ‖ξ‖]
            exact (Set.indicator_of_notMem (show ξ ∉ {ξ : R3 | ‖ξ‖ ≤ 2 * rseq n} from not_le.mpr h2r) _).symm
      have hc := (Real.continuous_sqrt.tendsto 0).comp hinner
      rw [Real.sqrt_zero] at hc
      exact hc
  have hle_zero : |(∫ ξ : R3, ‖uhat (T m) ξ‖ ^ 2) - (∫ ξ : R3, ‖uhat 0 ξ‖ ^ 2)| ≤ 0 :=
    le_of_tendsto_of_tendsto ((hLHS_lim (T m) hTm_mem).sub (hLHS_lim 0 h0_mem)).abs hRHS_lim
      (Eventually.of_forall fun n => hdiff_r (rseq n) (hrseq_pos n))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)

end OMA.CascadeH3H2

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 :=
  OMA.CascadeH3H2.cascade_h3_h2_main


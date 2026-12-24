import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
namespace OMA.Energy3D
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)
noncomputable def pdc (j : Fin 3) (f : R3 -> ℂ) (x : R3) : ℂ := fderiv ℝ f x (e3 j)
lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := by
  simp [e3, PiLp.norm_single]
lemma z14_ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R3 -> F} (hf : ContDiff ℝ ∞ f) (v : R3) :
    ContDiff ℝ ∞ (λ x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma z76_ {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {t : ℝ} (ht : t ∈ Icc (-l) l) : ContDiff ℝ ∞ (s.u t) := by
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry s.u ∘ λ x : R3 => (t, x)) univ :=
    s.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (λ x _ => ⟨ht, mem_univ x⟩)
  exact contDiffOn_univ.mp hcomp
noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
lemma z37_ (f : SchwartzMap R3 ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (λ x : R3 => ‖f x‖ ^ k) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  have h1 : Integrable (λ x : R3 => ‖f x‖) volume := f.integrable.norm
  refine (h1.const_mul (C ^ (k - 1))).mono' (h1.aestronglyMeasurable.pow k)
    (Eventually.of_forall λ x => ?_)
  have hfx : ‖f x‖ ≤ C := by change ‖f.toFun x‖ ≤ C; simpa using hC x
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖f x‖ ^ k = ‖f x‖ ^ (k - 1) * ‖f x‖ := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx (k - 1)) (norm_nonneg _)
noncomputable def z136_ : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (λ _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
lemma z111_ :
    MeasurePreserving z136_ (volume : Measure R3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (λ _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
noncomputable def mkR3 (a b c : ℝ) : R3 := z136_.symm (a, (b, c))
lemma z145_ (a b c : ℝ) :
    (mkR3 a b c).ofLp 0 = a ∧ (mkR3 a b c).ofLp 1 = b ∧ (mkR3 a b c).ofLp 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 0 = a; simp
  · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 1 = b; simp
  · change (Fin.cons a ![b, c] : Fin 3 -> ℝ) 2 = c; simp
lemma z137_ (a b c s : ℝ) :
    mkR3 (a + s) b c = mkR3 a b c + s • e3 0 ∧
    mkR3 a (b + s) c = mkR3 a b c + s • e3 1 ∧
    mkR3 a b (c + s) = mkR3 a b c + s • e3 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e3, (z145_ (a + s) b c).1, (z145_ (a + s) b c).2.1,
        (z145_ (a + s) b c).2.2, (z145_ a b c).1, (z145_ a b c).2.1,
        (z145_ a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (z145_ a (b + s) c).1, (z145_ a (b + s) c).2.1,
        (z145_ a (b + s) c).2.2, (z145_ a b c).1, (z145_ a b c).2.1,
        (z145_ a b c).2.2]
  · ext i; fin_cases i <;>
      simp [e3, (z145_ a b (c + s)).1, (z145_ a b (c + s)).2.1,
        (z145_ a b (c + s)).2.2, (z145_ a b c).1, (z145_ a b c).2.1,
        (z145_ a b c).2.2]
lemma z43_ (F : R3 -> ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : R3, F x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, F (mkR3 a b c) := by
  rw [← z111_.symm.lintegral_comp_emb z136_.symm.measurableEmbedding F]
  have h1 : Measurable (λ p : ℝ × (ℝ × ℝ) => F (z136_.symm p)) :=
    hF.comp z136_.symm.measurable
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr λ a => ?_
  have h2 : Measurable (λ q : ℝ × ℝ => F (z136_.symm (a, q))) :=
    h1.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h2.aemeasurable]
  rfl
lemma z130_ {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α -> ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hf.pow_const (1 / 2 : ℝ)) (hg.pow_const (1 / 2 : ℝ))
  have h1 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := λ a => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp_rw [h1] at h
  exact h
lemma z30_ {H0 H1 H2 : ℝ -> ℝ -> ℝ≥0∞}
    (h0 : Measurable (Function.uncurry H0))
    (h1 : Measurable (Function.uncurry H1))
    (h2 : Measurable (Function.uncurry H2)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
      H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
    (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
  have hm0_c : ∀ b : ℝ, Measurable (λ c : ℝ => H0 b c) := λ b =>
    h0.comp (measurable_const.prodMk measurable_id)
  have hm1_c : ∀ a : ℝ, Measurable (λ c : ℝ => H1 a c) := λ a =>
    h1.comp (measurable_const.prodMk measurable_id)
  have hm0_b : Measurable (λ b : ℝ => ∫⁻ c : ℝ, H0 b c) :=
    h0.lintegral_prod_right'
  have hm1_a : Measurable (λ a : ℝ => ∫⁻ c : ℝ, H1 a c) :=
    h1.lintegral_prod_right'
  have hm2_b : ∀ a : ℝ, Measurable (λ b : ℝ => H2 a b) := λ a =>
    h2.comp (measurable_const.prodMk measurable_id)
  have hm2_a : Measurable (λ a : ℝ => ∫⁻ b : ℝ, H2 a b) :=
    h2.lintegral_prod_right'
  have hstep1 : ∀ a b : ℝ,
      (∫⁻ c : ℝ, H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := λ a b => by
    have hprod_m : Measurable (λ c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) :=
      ((hm0_c b).pow_const _).mul ((hm1_c a).pow_const _)
    have hrw : (λ c : ℝ => H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) =
        λ c => H2 a b ^ (1 / 2 : ℝ) * (H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ)) := by
      funext c; ring
    rw [hrw, lintegral_const_mul _ hprod_m, mul_assoc]
    exact mul_le_mul' le_rfl (z130_ (hm0_c b).aemeasurable (hm1_c a).aemeasurable)
  have hstep2 : ∀ a : ℝ,
      (∫⁻ b : ℝ, ∫⁻ c : ℝ,
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ)) ≤
      (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
        (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := λ a => by
    have hprod_m : Measurable (λ b : ℝ => H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
      ((hm2_b a).pow_const _).mul (hm0_b.pow_const _)
    calc (∫⁻ b : ℝ, ∫⁻ c : ℝ,
            H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
        ≤ ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
            (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) := lintegral_mono (hstep1 a)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ∫⁻ b : ℝ, H2 a b ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by
          rw [← lintegral_const_mul _ hprod_m]
          refine lintegral_congr λ b => by ring
      _ ≤ (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            ((∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
              (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (z130_ (hm2_b a).aemeasurable hm0_b.aemeasurable)
      _ = (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
            (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := by ring
  have hprod_m3 : Measurable (λ a : ℝ => (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
    (hm1_a.pow_const _).mul (hm2_a.pow_const _)
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ))
      ≤ ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) *
          (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) := lintegral_mono hstep2
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ∫⁻ a : ℝ, (∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hprod_m3]
        refine lintegral_congr λ a => by ring
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          ((∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
            (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (z130_ hm1_a.aemeasurable hm2_a.aemeasurable)
    _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) := by ring
lemma z17_ (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ENNReal.ofReal (‖f x‖ ^ 4) ≤
      ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
  have hcd : ContDiff ℝ ∞ (f : R3 -> ℂ) := f.smooth ⊤
  have hline : ∀ s : ℝ, HasDerivAt (λ r : ℝ => x + r • e3 j) (e3 j) s := λ s => by
    simpa using (hasDerivAt_id s).smul_const (e3 j) |>.const_add x
  have hderiv_pow4 : ∀ s : ℝ,
      HasDerivAt (λ r : ℝ => ‖f (x + r • e3 j)‖ ^ 4)
        (4 * ‖f (x + s • e3 j)‖ ^ 2 *
          (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := λ s => by
    have hf_d : HasDerivAt (λ r : ℝ => f (x + r • e3 j)) (pdc j f (x + s • e3 j)) s :=
      (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hre : HasDerivAt (λ r : ℝ => (f (x + r • e3 j)).re) (pdc j f (x + s • e3 j)).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have him : HasDerivAt (λ r : ℝ => (f (x + r • e3 j)).im) (pdc j f (x + s • e3 j)).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf_d
    have hnsq : HasDerivAt (λ r : ℝ => ‖f (x + r • e3 j)‖ ^ 2)
        (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re) s := by
      have h1 : HasDerivAt (λ r : ℝ => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2)
          ((2 : ℕ) * (f (x + s • e3 j)).re ^ (2 - 1) * (pdc j f (x + s • e3 j)).re +
           (2 : ℕ) * (f (x + s • e3 j)).im ^ (2 - 1) * (pdc j f (x + s • e3 j)).im) s :=
        (hre.pow 2).add (him.pow 2)
      have hfun : (λ r : ℝ => ‖f (x + r • e3 j)‖ ^ 2) =
          λ r => (f (x + r • e3 j)).re ^ 2 + (f (x + r • e3 j)).im ^ 2 := by
        ext r; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hfun]
      convert h1 using 1
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h4 : HasDerivAt (λ r : ℝ => (‖f (x + r • e3 j)‖ ^ 2) ^ 2)
        ((2 : ℕ) * (‖f (x + s • e3 j)‖ ^ 2) ^ (2 - 1) *
          (2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re)) s :=
      hnsq.pow 2
    have hfun4 : (λ r : ℝ => ‖f (x + r • e3 j)‖ ^ 4) =
        λ r => (‖f (x + r • e3 j)‖ ^ 2) ^ 2 := by
      ext r; ring
    rw [hfun4]
    convert h4 using 1
    norm_num; ring
  have hbound_R : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
    intro R hR
    let g' : ℝ -> ℝ := λ s =>
      4 * ‖f (x + s • e3 j)‖ ^ 2 * (starRingEnd ℂ (f (x + s • e3 j)) * pdc j f (x + s • e3 j)).re
    have hg'_cont : Continuous g' := by
      have hcl : Continuous (λ s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfc : Continuous (λ s : ℝ => f (x + s • e3 j)) := f.continuous.comp hcl
      have hdfc : Continuous (λ s : ℝ => pdc j f (x + s • e3 j)) :=
        ((z14_ hcd (e3 j)).continuous).comp hcl
      exact (continuous_const.mul (hfc.norm.pow 2)).mul
        (Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp hfc).mul hdfc))
    have hftc : ∫ s in (-R)..0, g' s = ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (λ s _ => hderiv_pow4 s) (hg'_cont.intervalIntegrable (-R) 0)
      simpa only [zero_smul, add_zero] using h
    have hpw : ∀ s : ℝ, g' s ≤ 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := λ s => by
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
    have hmaj_cont : Continuous (λ s : ℝ => 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
      have hcl : Continuous (λ s : ℝ => x + s • e3 j) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((f.continuous.comp hcl).norm.pow 3)).mul
        (((z14_ hcd (e3 j)).continuous.comp hcl).norm)
    have hle_real : ‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4 ≤
        ∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖ := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hg'_cont.intervalIntegrable (-R) 0) (hmaj_cont.intervalIntegrable (-R) 0)
        (λ s _ => hpw s)
    calc ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-R) • e3 j)‖ ^ 4)
        ≤ ENNReal.ofReal (∫ s in (-R)..0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (∫ s in Ioc (-R) 0, 4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫⁻ s in Ioc (-R) 0, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          ofReal_integral_eq_lintegral_ofReal
            (hmaj_cont.integrableOn_Ioc)
            (Eventually.of_forall λ _ => by positivity)
      _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (4 * ‖f (x + s • e3 j)‖ ^ 3 * ‖pdc j f (x + s • e3 j)‖) :=
          setLIntegral_le_lintegral _ _
  have hlim_zero : Tendsto (λ n : ℕ => ‖f (x + (-(n : ℝ)) • e3 j)‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := f.decay' 1 0
    have hbound : ∀ n : ℕ, ‖x‖ + 1 ≤ (n : ℝ) →
        ‖f (x + (-(n : ℝ)) • e3 j)‖ ≤ C / ((n : ℝ) - ‖x‖) := λ n hn => by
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
    have hdiv0 : Tendsto (λ n : ℕ => C / ((n : ℝ) - ‖x‖)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖ + 1))] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n (by linarith [Nat.le_ceil (‖x‖ + 1), Nat.cast_le (α := ℝ).mpr hn])
  have hsub_lim : Tendsto (λ n : ℕ => ENNReal.ofReal (‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4))
      atTop (𝓝 (ENNReal.ofReal (‖f x‖ ^ 4))) := by
    have h4 : Tendsto (λ n : ℕ => ‖f x‖ ^ 4 - ‖f (x + (-(n : ℝ)) • e3 j)‖ ^ 4) atTop (𝓝 (‖f x‖ ^ 4)) := by
      simpa using tendsto_const_nhds.sub (hlim_zero.pow 4)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h4
  exact le_of_tendsto hsub_lim (Eventually.of_forall λ (n : ℕ) => hbound_R (n : ℝ) (Nat.cast_nonneg n))
lemma z38_ (f : SchwartzMap R3 ℂ) :
    (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 0 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 1 f x‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc 2 f x‖)) ^ (1 / 2 : ℝ) := by
  have hcd : ContDiff ℝ ∞ (f : R3 -> ℂ) := f.smooth ⊤
  let G : Fin 3 -> R3 -> ℝ≥0∞ := λ j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hG_meas : ∀ j : Fin 3, Measurable (G j) := λ j =>
    ENNReal.continuous_ofReal.measurable.comp
      (((continuous_const.mul (f.continuous.norm.pow 3)).mul
        ((z14_ hcd (e3 j)).continuous.norm)).measurable)
  let H0 : ℝ -> ℝ -> ℝ≥0∞ := λ b c => ∫⁻ a : ℝ, G 0 (mkR3 a b c)
  let H1 : ℝ -> ℝ -> ℝ≥0∞ := λ a c => ∫⁻ b : ℝ, G 1 (mkR3 a b c)
  let H2 : ℝ -> ℝ -> ℝ≥0∞ := λ a b => ∫⁻ c : ℝ, G 2 (mkR3 a b c)
  have hmk_meas : Measurable (λ p : ℝ × (ℝ × ℝ) => mkR3 p.1 p.2.1 p.2.2) :=
    z136_.symm.measurable
  have hH0_meas : Measurable (Function.uncurry H0) := by
    have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.2 p.1.1 p.1.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH1_meas : Measurable (Function.uncurry H1) := by
    have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 1 (mkR3 p.1.1 p.2 p.1.2)) :=
      (hG_meas 1).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hm.lintegral_prod_right'
  have hH2_meas : Measurable (Function.uncurry H2) := by
    have hm : Measurable (λ p : (ℝ × ℝ) × ℝ => G 2 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 2).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hpt_bound : ∀ a b c : ℝ,
      ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6) ≤
        H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) := λ a b c => by
    have h0 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H0 b c := by
      have h := z17_ f 0 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H0, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 0 = mkR3 (a + s) b c := λ s =>
        (z137_ a b c s).1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (λ r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 r b c)‖ ^ 3 * ‖pdc 0 f (mkR3 r b c)‖)) a
    have h1 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H1 a c := by
      have h := z17_ f 1 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H1, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 1 = mkR3 a (b + s) c := λ s =>
        (z137_ a b c s).2.1.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (λ r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a r c)‖ ^ 3 * ‖pdc 1 f (mkR3 a r c)‖)) b
    have h2 : ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 4) ≤ H2 a b := by
      have h := z17_ f 2 (mkR3 a b c)
      refine h.trans (le_of_eq ?_)
      dsimp only [H2, G]
      have hrw : ∀ s : ℝ, mkR3 a b c + s • e3 2 = mkR3 a b (c + s) := λ s =>
        (z137_ a b c s).2.2.symm
      simp_rw [hrw]
      exact MeasureTheory.lintegral_add_left_eq_self (λ r : ℝ => ENNReal.ofReal (4 * ‖f (mkR3 a b r)‖ ^ 3 * ‖pdc 2 f (mkR3 a b r)‖)) c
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
    rw [z43_ (G 0) (hG_meas 0)]
    have hm0 : Measurable (λ p : (ℝ × ℝ) × ℝ => G 0 (mkR3 p.1.1 p.1.2 p.2)) :=
      (hG_meas 0).comp (hmk_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm1 : AEMeasurable (Function.uncurry λ a b : ℝ => ∫⁻ c : ℝ, G 0 (mkR3 a b c))
        (volume.prod volume) := hm0.lintegral_prod_right'.aemeasurable
    rw [lintegral_lintegral_swap hm1]
    refine lintegral_congr λ b => ?_
    have hm2 : AEMeasurable (Function.uncurry λ a c : ℝ => G 0 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 0).comp (hmk_meas.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH1_tot : (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) = ∫⁻ x : R3, G 1 x := by
    rw [z43_ (G 1) (hG_meas 1)]
    refine lintegral_congr λ a => ?_
    have hm2 : AEMeasurable (Function.uncurry λ b c : ℝ => G 1 (mkR3 a b c))
        (volume.prod volume) :=
      ((hG_meas 1).comp (hmk_meas.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).aemeasurable
    exact (lintegral_lintegral_swap hm2).symm
  have hH2_tot : (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) = ∫⁻ x : R3, G 2 x := by
    rw [z43_ (G 2) (hG_meas 2)]
  have hf6_m : Measurable (λ x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable
  rw [z43_ (λ x : R3 => ENNReal.ofReal (‖f x‖ ^ 6)) hf6_m]
  calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (‖f (mkR3 a b c)‖ ^ 6))
      ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
          H0 b c ^ (1 / 2 : ℝ) * H1 a c ^ (1 / 2 : ℝ) * H2 a b ^ (1 / 2 : ℝ) :=
        lintegral_mono λ a => lintegral_mono λ b => lintegral_mono λ c => hpt_bound a b c
    _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, H0 b c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ c : ℝ, H1 a c) ^ (1 / 2 : ℝ) *
        (∫⁻ a : ℝ, ∫⁻ b : ℝ, H2 a b) ^ (1 / 2 : ℝ) :=
        z30_ hH0_meas hH1_meas hH2_meas
    _ = _ := by rw [hH0_tot, hH1_tot, hH2_tot]
lemma z95_ (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖f x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖pdc j f x‖ ^ 2) ^ 3 := by
  have hcd : ContDiff ℝ ∞ (f : R3 -> ℂ) := f.smooth ⊤
  let G : Fin 3 -> R3 -> ℝ≥0∞ := λ j x => ENNReal.ofReal (4 * ‖f x‖ ^ 3 * ‖pdc j f x‖)
  have hlw : (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ≤
      (∫⁻ x : R3, G 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, G 2 x) ^ (1 / 2 : ℝ) := z38_ f
  have hGj_le : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ≤
        ENNReal.ofReal 4 *
          (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6)) ^ (1 / 2 : ℝ) *
          (∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2)) ^ (1 / 2 : ℝ) := λ j => by
    have hrw : ∀ x : R3, G j x =
        ENNReal.ofReal 4 *
          (ENNReal.ofReal (‖f x‖ ^ 6) ^ (1 / 2 : ℝ) * ENNReal.ofReal (‖pdc j f x‖ ^ 2) ^ (1 / 2 : ℝ)) := λ x => by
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
    exact mul_le_mul' le_rfl (z130_
      (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.pow 6).measurable).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        ((z14_ hcd (e3 j)).continuous.norm.pow 2).measurable).aemeasurable)
  have hf6_int : Integrable (λ x : R3 => ‖f x‖ ^ 6) volume := z37_ f 6 (by norm_num)
  have hdu2_int : ∀ j : Fin 3, Integrable (λ x : R3 => ‖pdc j f x‖ ^ 2) volume := λ j =>
    z37_ (schwartzPdc j f) 2 (by norm_num)
  set I6 : ℝ := ∫ x : R3, ‖f x‖ ^ 6
  set D : Fin 3 -> ℝ := λ j => ∫ x : R3, ‖pdc j f x‖ ^ 2
  have hI6_nn : 0 ≤ I6 := integral_nonneg λ _ => by positivity
  have hD_nn : ∀ j : Fin 3, 0 ≤ D j := λ j => integral_nonneg λ _ => by positivity
  have hI6_eq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 6) = ENNReal.ofReal I6 :=
    (ofReal_integral_eq_lintegral_ofReal hf6_int (Eventually.of_forall λ _ => by positivity)).symm
  have hD_eq : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖pdc j f x‖ ^ 2) = ENNReal.ofReal (D j) := λ j =>
    (ofReal_integral_eq_lintegral_ofReal (hdu2_int j) (Eventually.of_forall λ _ => by positivity)).symm
  have hGj_real : ∀ j : Fin 3,
      (∫⁻ x : R3, G j x) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (2 * I6 ^ (1 / 4 : ℝ) * D j ^ (1 / 4 : ℝ)) := λ j => by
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
      have h4_eq : ∀ y : ℝ, 0 ≤ y -> (y ^ (1 / 4 : ℝ)) ^ 4 = y := λ y hy => by
        rw [← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hy]; norm_num
      calc I6 = (I6 ^ (1 / 4 : ℝ)) ^ 4 := (h4_eq I6 hI6_nn).symm
        _ ≤ (8 * (D 0 ^ (1 / 4 : ℝ) * D 1 ^ (1 / 4 : ℝ) * D 2 ^ (1 / 4 : ℝ))) ^ 4 := hpow4
        _ = 4096 * ((D 0 ^ (1 / 4 : ℝ)) ^ 4 * (D 1 ^ (1 / 4 : ℝ)) ^ 4 * (D 2 ^ (1 / 4 : ℝ)) ^ 4) := by ring
        _ = 4096 * (D 0 * D 1 * D 2) := by
            rw [h4_eq (D 0) (hD_nn 0), h4_eq (D 1) (hD_nn 1), h4_eq (D 2) (hD_nn 2)]
  set S : ℝ := ∑ j : Fin 3, D j
  have hS_ge : ∀ j : Fin 3, D j ≤ S := λ j =>
    Finset.single_le_sum (λ i _ => hD_nn i) (Finset.mem_univ j)
  have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg λ i _ => hD_nn i
    calc D 0 * D 1 * D 2 ≤ S * S * S :=
          mul_le_mul (mul_le_mul (hS_ge 0) (hS_ge 1) (hD_nn 1) hS_nn) (hS_ge 2) (hD_nn 2) (by positivity)
      _ = S ^ 3 := by ring
  exact hI6_le_prod.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))
lemma z44_ {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 (volume : Measure R3)) :
    ∫ x : R3, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
  have hint : Integrable (λ x : R3 => ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlint : ∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2) = ENNReal.ofReal (∫ x : R3, ‖g x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall λ _ => by positivity)).symm
  have hel : eLpNorm g 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖g x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    congr 1
    refine lintegral_congr λ x => ?_
    rw [ENNReal.toReal_ofNat, ← ofReal_norm_eq_enorm (g x),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  have hnorm : ‖g‖ = (∫ x : R3, ‖g x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, hel, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]
  norm_num
lemma z105_ {l : ℝ} (s : NLSCritical.LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l) (j : Fin 3) :
    ∫ x : R3, ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2 ≤ ‖v t₁ - v t₂‖ ^ 2 := by
  obtain ⟨f₁, hf₁⟩ := s.schwartz t₁ ht₁
  obtain ⟨f₂, hf₂⟩ := s.schwartz t₂ ht₂
  have hint_lhs : Integrable (λ x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) volume := by
    have heq : (λ x : R3 => pdc j (s.u t₁) x - pdc j (s.u t₂) x) =
        λ x => (schwartzPdc j (f₁ - f₂)) x := by
      ext x
      have hsub : (λ y : R3 => (f₁ - f₂) y) = λ y => s.u t₁ y - s.u t₂ y := by
        ext y; change f₁ y - f₂ y = s.u t₁ y - s.u t₂ y; rw [hf₁, hf₂]
      change pdc j (s.u t₁) x - pdc j (s.u t₂) x = fderiv ℝ (λ y => (f₁ - f₂) y) x (e3 j)
      rw [hsub]
      have hd1 := (z76_ s ht₁).differentiable (by simp) x
      have hd2 := (z76_ s ht₂).differentiable (by simp) x
      rw [fderiv_fun_sub hd1 hd2]; rfl
    have heq2 : (λ x : R3 => ‖pdc j (s.u t₁) x - pdc j (s.u t₂) x‖ ^ 2) =
        λ x => ‖(schwartzPdc j (f₁ - f₂)) x‖ ^ 2 := by
      ext x; rw [congrFun heq x]
    rw [heq2]
    exact z37_ (schwartzPdc j (f₁ - f₂)) 2 (by norm_num)
  have hint_rhs : Integrable (λ x : R3 => ‖(v t₁ - v t₂) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v t₁ - v t₂))).mp
      (Lp.memLp (v t₁ - v t₂))
  rw [← z44_ (v t₁ - v t₂)]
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
lemma z62_ : ContDiff ℝ ∞ (λ ξ : R3 => ‖ξ‖ ^ 2) := by
  have h : (λ ξ : R3 => ‖ξ‖ ^ 2) = λ ξ => inner ℝ ξ ξ := by
    ext ξ; exact (real_inner_self_eq_norm_sq ξ).symm
  rw [h]
  exact contDiff_id.inner ℝ contDiff_id
lemma contDiff_φBump : ContDiff ℝ ∞ φBump := by
  unfold φBump
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub z62_).div_const 3)
lemma hasCompactSupport_φBump : HasCompactSupport φBump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hξ (φBump_eq_zero hlt.le)
lemma contDiff_φBump_scaled (c : ℝ) : ContDiff ℝ ∞ (λ ξ : R3 => φBump (c • ξ)) :=
  contDiff_φBump.comp (contDiff_const_smul c)
lemma hasCompactSupport_φBump_scaled {c : ℝ} (hc : c ≠ 0) :
    HasCompactSupport (λ ξ : R3 => φBump (c • ξ)) := by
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
noncomputable def z81_ {f : R3 -> ℂ} (hcs : HasCompactSupport f)
    (hcd : ContDiff ℝ ∞ f) : SchwartzMap R3 ℂ :=
  hcs.toSchwartzMap hcd
noncomputable def φSchwartz : SchwartzMap R3 ℂ :=
  z81_
    (hasCompactSupport_φBump.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp contDiff_φBump)
lemma φSchwartz_apply (ξ : R3) : (φSchwartz : R3 -> ℂ) ξ = (φBump ξ : ℂ) := rfl
noncomputable def φScaledS (M : ℝ) (hM : 0 < M) : SchwartzMap R3 ℂ :=
  z81_
    ((hasCompactSupport_φBump_scaled (inv_ne_zero hM.ne')).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (contDiff_φBump_scaled M⁻¹))
lemma φScaledS_apply (M : ℝ) (hM : 0 < M) (ξ : R3) :
    (φScaledS M hM : R3 -> ℂ) ξ = (φBump (M⁻¹ • ξ) : ℂ) := rfl
noncomputable def ψSchwartz : SchwartzMap R3 ℂ :=
  φSchwartz - φScaledS (1 / 2) (by positivity)
lemma ψSchwartz_apply (ξ : R3) : (ψSchwartz : R3 -> ℂ) ξ = (ψBump ξ : ℂ) := by
  simp only [ψSchwartz, SchwartzMap.sub_apply, φSchwartz_apply, φScaledS_apply,
    one_div, inv_inv, ψBump, Complex.ofReal_sub]
noncomputable def ψScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
  φScaledS ((2 : ℝ) ^ k) (by positivity) - φScaledS ((2 : ℝ) ^ (k - 1)) (by positivity)
lemma ψScaledS_apply (k : ℤ) (ξ : R3) :
    (ψScaledS k : R3 -> ℂ) ξ =
      ((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) := by
  simp only [ψScaledS, SchwartzMap.sub_apply, φScaledS_apply, Complex.ofReal_sub]
lemma ψScaledS_eq_comp (k : ℤ) (ξ : R3) :
    (ψScaledS k : R3 -> ℂ) ξ = (ψSchwartz : R3 -> ℂ) (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  rw [ψScaledS_apply, ψSchwartz_apply, ψBump]
  congr 2
  rw [smul_smul]
  congr 1
  have h1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [h1]; field_simp
noncomputable def ψFatSchwartz : SchwartzMap R3 ℂ :=
  φScaledS 2 (by positivity) - φScaledS (1 / 4) (by positivity)
lemma ψFatSchwartz_apply (ξ : R3) : (ψFatSchwartz : R3 -> ℂ) ξ = (ψFatBump ξ : ℂ) := by
  simp only [ψFatSchwartz, SchwartzMap.sub_apply, φScaledS_apply,
    one_div, inv_inv, ψFatBump, Complex.ofReal_sub]
noncomputable def ψFatScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
  φScaledS ((2 : ℝ) ^ (k + 1)) (by positivity) - φScaledS ((2 : ℝ) ^ (k - 2)) (by positivity)
lemma ψFatScaledS_eq_comp (k : ℤ) (ξ : R3) :
    (ψFatScaledS k : R3 -> ℂ) ξ = (ψFatSchwartz : R3 -> ℂ) (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  simp only [ψFatScaledS, SchwartzMap.sub_apply, φScaledS_apply, ψFatSchwartz_apply, ψFatBump,
    Complex.ofReal_sub]
  congr 2
  · rw [smul_smul]; congr 1
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; field_simp
  · rw [smul_smul]; congr 1
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show ((2 : ℝ) ^ (2 : ℤ)) = 4 by norm_num]; field_simp
lemma ψFatScaledS_mul_ψScaledS (k : ℤ) (ξ : R3) :
    (ψFatScaledS k : R3 -> ℂ) ξ * (ψScaledS k : R3 -> ℂ) ξ = (ψScaledS k : R3 -> ℂ) ξ := by
  rw [ψFatScaledS_eq_comp, ψScaledS_eq_comp, ψFatSchwartz_apply, ψSchwartz_apply,
    ← Complex.ofReal_mul, ψFatBump_mul_ψBump]
noncomputable def z138_ (j : Fin 3) (ξ : R3) : ℂ :=
  if ‖ξ‖ ≤ 1 / 8 then 0
  else (-Complex.I * (ξ j : ℂ) / (2 * Real.pi * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * (ψFatBump ξ : ℂ)
lemma z25_ (j : Fin 3) {ξ : R3} (h : ‖ξ‖ ≤ 1 / 4) :
    z138_ j ξ = 0 := by
  unfold z138_
  split_ifs with h8
  · rfl
  · rw [ψFatBump_eq_zero_of_le h, Complex.ofReal_zero, mul_zero]
lemma z26_ (j : Fin 3) {ξ : R3} (h : 4 ≤ ‖ξ‖) :
    z138_ j ξ = 0 := by
  unfold z138_
  split_ifs with h8
  · rfl
  · rw [ψFatBump_eq_zero_of_ge h, Complex.ofReal_zero, mul_zero]
lemma z55_ (j : Fin 3) : ContDiff ℝ ∞ (z138_ j) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ‖ξ‖ < 1 / 4
  · have hopen : IsOpen {η : R3 | ‖η‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const
    have hev : z138_ j =ᶠ[𝓝 ξ] (λ _ => (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds h] with η hη
      exact z25_ j hη.le
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · push_neg at h
    have hopen : IsOpen {η : R3 | 1 / 8 < ‖η‖} := isOpen_lt continuous_const continuous_norm
    have hξ8 : (1 / 8 : ℝ) < ‖ξ‖ := by linarith
    have hev : z138_ j =ᶠ[𝓝 ξ]
        (λ η : R3 => (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η : ℝ) : ℂ))) := by
      filter_upwards [hopen.mem_nhds hξ8] with η hη
      unfold z138_
      rw [if_neg (not_le.mpr hη)]
      push_cast; ring
    have hden_ne : (2 * Real.pi * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hcoord : ContDiff ℝ ∞ (λ η : R3 => η j) := (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff
    have hden : ContDiff ℝ ∞ (λ η : R3 => 2 * Real.pi * ‖η‖ ^ 2) :=
      contDiff_const.mul z62_
    have hfat : ContDiff ℝ ∞ ψFatBump :=
      (contDiff_φBump_scaled (2 : ℝ)⁻¹).sub (contDiff_φBump_scaled 4)
    have hreal : ContDiffAt ℝ ∞ (λ η : R3 => η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η) ξ :=
      (hcoord.contDiffAt.div hden.contDiffAt hden_ne).mul hfat.contDiffAt
    have hcd : ContDiffAt ℝ ∞
        (λ η : R3 => (-Complex.I : ℂ) * (((η j / (2 * Real.pi * ‖η‖ ^ 2) * ψFatBump η : ℝ) : ℂ))) ξ :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hreal)
    exact hcd.congr_of_eventuallyEq hev
lemma z10_ (j : Fin 3) : HasCompactSupport (z138_ j) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 4) ?_
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push_neg at hlt
  exact hξ (z26_ j hlt.le)
noncomputable def invDerivS (j : Fin 3) : SchwartzMap R3 ℂ :=
  z81_ (z10_ j) (z55_ j)
lemma z82_ (ξ : R3) :
    ∑ j : Fin 3, (invDerivS j : R3 -> ℂ) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
      (ψFatBump ξ : ℂ) := by
  by_cases h : ‖ξ‖ ≤ 1 / 4
  · rw [ψFatBump_eq_zero_of_le h, Complex.ofReal_zero]
    exact Finset.sum_eq_zero λ j _ => by
      change z138_ j ξ * _ = 0
      rw [z25_ j h, zero_mul]
  · push_neg at h
    have h8 : ¬ ‖ξ‖ ≤ 1 / 8 := by linarith
    have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ‖ξ‖ ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast this.ne'
    have hterm : ∀ j : Fin 3,
        (invDerivS j : R3 -> ℂ) ξ * (2 * Real.pi * Complex.I * (ξ j : ℂ)) =
          (((ξ j) ^ 2 : ℝ) : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (ψFatBump ξ : ℂ) := λ j => by
      change z138_ j ξ * _ = _
      unfold z138_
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
      refine Finset.sum_congr rfl λ j _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_sq, div_self hnorm_ne, one_mul]
noncomputable def schwartzPdc (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.evalCLM ℝ R3 ℂ (e3 j) (SchwartzMap.fderivCLM ℝ R3 ℂ f)
lemma z83_ (j : Fin 3) (f : SchwartzMap R3 ℂ) (x : R3) :
    (schwartzPdc j f : R3 -> ℂ) x = fderiv ℝ (f : R3 -> ℂ) x (e3 j) := rfl
lemma z63_ (j : Fin 3) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier ((schwartzPdc j f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (f : R3 -> ℂ) ξ := by
  have hline : LineDeriv.lineDerivOp (e3 j) f = schwartzPdc j f := rfl
  have h := congr_arg (λ g : SchwartzMap R3 ℂ => g ξ) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j))
  rw [hline] at h
  have h1 : (fourier (schwartzPdc j f) : SchwartzMap R3 ℂ) ξ =
      fourier ((schwartzPdc j f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ :=
    congrFun (SchwartzMap.fourier_coe (schwartzPdc j f)) ξ
  have h2 : (inner ℝ ξ (e3 j) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
  have htemp : Function.HasTemperateGrowth (λ y : R3 => inner ℝ y (e3 j)) :=
    ((innerSL ℝ).flip (e3 j)).hasTemperateGrowth
  rw [← h1, h]
  simp only [SchwartzMap.smul_apply, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe f) ξ, Complex.real_smul]
  ring
noncomputable def multOp (m f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  fourierInv (SchwartzMap.smulLeftCLM ℂ (m : R3 -> ℂ) (fourier f))
lemma z146_ (m f : SchwartzMap R3 ℂ) (x : R3) :
    (multOp m f : R3 -> ℂ) x = fourierInv (λ ξ : R3 => m ξ * fourier (f : R3 -> ℂ) ξ) x := by
  unfold multOp
  rw [congrFun (SchwartzMap.fourierInv_coe _) x]
  refine congr_arg (λ h : R3 -> ℂ => fourierInv h x) (funext λ ξ => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
    congrFun (SchwartzMap.fourier_coe f) ξ]
lemma z112_ (m f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (multOp m f : R3 -> ℂ) ξ = m ξ * fourier (f : R3 -> ℂ) ξ := by
  unfold multOp
  set g : SchwartzMap R3 ℂ := SchwartzMap.smulLeftCLM ℂ (m : R3 -> ℂ) (fourier f)
  have h1 : fourier ((fourierInv g : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ = g ξ := by
    rw [← congrFun (SchwartzMap.fourier_coe (fourierInv g)) ξ]
    exact congr_arg (λ h : SchwartzMap R3 ℂ => h ξ) (FourierTransform.fourier_fourierInv_eq g)
  rw [h1]
  change (SchwartzMap.smulLeftCLM ℂ (m : R3 -> ℂ) (fourier f)) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth, smul_eq_mul,
    congrFun (SchwartzMap.fourier_coe f) ξ]
lemma z77_ (j : Fin 3) (m f : SchwartzMap R3 ℂ) :
    schwartzPdc j (multOp m f) = multOp m (schwartzPdc j f) := by
  refine SchwartzMap.ext λ x => ?_
  have hF : ∀ ξ : R3, fourier ((schwartzPdc j (multOp m f) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
      fourier ((multOp m (schwartzPdc j f) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
    rw [z63_, z112_, z112_, z63_]
    ring
  have hL : (fourierInv (fourier (schwartzPdc j (multOp m f))) : SchwartzMap R3 ℂ) x =
      (schwartzPdc j (multOp m f)) x :=
    congr_arg (λ h : SchwartzMap R3 ℂ => h x) (FourierTransform.fourierInv_fourier_eq _)
  have hR : (fourierInv (fourier (multOp m (schwartzPdc j f))) : SchwartzMap R3 ℂ) x =
      (multOp m (schwartzPdc j f)) x :=
    congr_arg (λ h : SchwartzMap R3 ℂ => h x) (FourierTransform.fourierInv_fourier_eq _)
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext hF)
lemma z113_ (m f : SchwartzMap R3 ℂ) (x : R3) :
    (multOp m f : R3 -> ℂ) x = ∫ y : R3, fourierInv (m : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y := by
  rw [z146_]
  simp only [Real.fourierInv_eq, Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  have h1 : ∀ ξ : R3,
      (Real.fourierChar (inner ℝ ξ x) : ℂ) * (m ξ * ∫ y : R3, (Real.fourierChar (-inner ℝ y ξ) : ℂ) * f y) =
      ∫ y : R3, ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y := λ ξ => by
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
  have hint_prod : Integrable (Function.uncurry λ ξ y : R3 =>
      ((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y) (volume.prod volume) := by
    have hmaj : Integrable (Function.uncurry λ ξ y : R3 => ‖m ξ‖ * ‖f y‖) (volume.prod volume) :=
      m.integrable.norm.mul_prod f.integrable.norm
    refine hmaj.mono' ?_ (ae_of_all _ λ ⟨ξ, y⟩ => ?_)
    · have hcont : Continuous (λ p : R3 × R3 =>
          ((Real.fourierChar (inner ℝ p.1 (x - p.2)) : ℂ) * m p.1) * f p.2) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · change ‖((Real.fourierChar (inner ℝ ξ (x - y)) : ℂ) * m ξ) * f y‖ ≤ ‖m ξ‖ * ‖f y‖
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
  rw [integral_integral_swap hint_prod]
  congr 1; ext y
  rw [integral_mul_const]
lemma z56_ (m : SchwartzMap R3 ℂ) {M : ℝ} (hM : 0 < M) (z : R3) :
    fourierInv (λ ξ : R3 => (m : R3 -> ℂ) (M⁻¹ • ξ)) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (m : R3 -> ℂ) (M • z) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hsub : (∫ ξ : R3, (Real.fourierChar (inner ℝ ξ z) : ℂ) * m (M⁻¹ • ξ)) =
      (M ^ 3 : ℝ) • ∫ η : R3, (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η := by
    have hch := Measure.integral_comp_smul volume
      (λ η : R3 => (Real.fourierChar (inner ℝ η (M • z)) : ℂ) * m η) M⁻¹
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
lemma z27_ {K : R3 -> ℂ} {M p : ℝ} (hM : 0 < M) :
    ∫ z : R3, ‖((M ^ 3 : ℝ) : ℂ) * K (M • z)‖ ^ p =
      M ^ (3 * p - 3) * ∫ w : R3, ‖K w‖ ^ p := by
  have hch : ∫ z : R3, ‖K (M • z)‖ ^ p = (M ^ 3)⁻¹ * ∫ w : R3, ‖K w‖ ^ p := by
    have h := Measure.integral_comp_smul volume (λ w : R3 => ‖K w‖ ^ p) M
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at h
    have habs : |(M ^ 3)⁻¹| = (M ^ 3)⁻¹ := abs_of_pos (by positivity)
    simpa only [habs] using h
  have hfun : (λ z : R3 => ‖((M ^ 3 : ℝ) : ℂ) * K (M • z)‖ ^ p) =
      λ z : R3 => (M ^ 3) ^ p * ‖K (M • z)‖ ^ p := by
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
lemma z64_ {K g : R3 -> ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hK : Measurable K) (hg : Measurable g) :
    ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p ≤
      (∫⁻ z : R3, K z) ^ p * ∫⁻ y : R3, (g y) ^ p := by
  have hp0 : 0 < p := by linarith
  have hK_shift : ∀ x : R3, ∫⁻ y : R3, K (x - y) = ∫⁻ z : R3, K z := λ x =>
    lintegral_sub_left_eq_self K x
  have hpt : ∀ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p ≤
      (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, K (x - y) * (g y) ^ p := λ x => by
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
      have hKx : AEMeasurable (λ y : R3 => K (x - y)) volume :=
        (hK.comp (measurable_const.sub measurable_id)).aemeasurable
      have h1 : (∫⁻ y : R3, K (x - y) * g y) =
          ∫⁻ y : R3, (K (x - y) ^ (1 / p) * g y) * (K (x - y) ^ (1 / q)) := by
        refine lintegral_congr λ y => ?_
        have hq0 : 0 ≤ 1 / q := by have := hconj.symm.pos; positivity
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (x := K (x - y)) (1 / p) (1 / q) (by positivity) hq0]
        simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
      rw [h1]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        ((hKx.pow_const (1 / p)).mul hg.aemeasurable) (hKx.pow_const (1 / q))
      simp only [Pi.mul_apply] at hhold
      have hA : (∫⁻ y : R3, (K (x - y) ^ (1 / p) * g y) ^ p) = ∫⁻ y : R3, K (x - y) * (g y) ^ p := by
        refine lintegral_congr λ y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
      have hB : (∫⁻ y : R3, (K (x - y) ^ (1 / q)) ^ q) = ∫⁻ z : R3, K z := by
        rw [← hK_shift x]
        refine lintegral_congr λ y => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
      rw [hA, hB] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
      have hp1' : 1 / p * p = 1 := by field_simp [hp0.ne']
      have hqp : 1 / q * p = p - 1 := by dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
      rw [hp1', ENNReal.rpow_one, hqp, mul_comm] at hpow
      exact hpow
  have hmeas_prod : Measurable (λ r : R3 × R3 => K (r.1 - r.2) * (g r.2) ^ p) :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const p)
  calc ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ p
      ≤ ∫⁻ x : R3, (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, K (x - y) * (g y) ^ p :=
        lintegral_mono hpt
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ x : R3, ∫⁻ y : R3, K (x - y) * (g y) ^ p :=
        lintegral_const_mul _ (hmeas_prod.lintegral_prod_right')
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, ∫⁻ x : R3, K (x - y) * (g y) ^ p := by
        congr 1; exact lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = (∫⁻ z : R3, K z) ^ (p - 1) * ∫⁻ y : R3, (∫⁻ z : R3, K z) * (g y) ^ p := by
        congr 1; refine lintegral_congr λ y => ?_
        have hm : Measurable (λ x : R3 => K (x - y)) := hK.comp (measurable_id.sub_const y)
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
lemma z139_ {K g : R3 -> ℂ} {p : ℝ} (hp : 1 ≤ p)
    (hK : Integrable K volume) (hKm : Measurable K)
    (hg : Integrable (λ y => ‖g y‖ ^ p) volume) (hgm : Measurable g)
    (hconv_m : AEStronglyMeasurable (λ x : R3 => ∫ y : R3, K (x - y) * g y) volume) :
    Integrable (λ x : R3 => ‖∫ y : R3, K (x - y) * g y‖ ^ p) volume ∧
    ∫ x : R3, ‖∫ y : R3, K (x - y) * g y‖ ^ p ≤
      (∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 := z64_ hp hKm.enorm hgm.enorm
  have hK_eq : ∫⁻ z : R3, ‖K z‖ₑ = ENNReal.ofReal (∫ z : R3, ‖K z‖) := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hK]
  have hg_eq : ∫⁻ y : R3, ‖g y‖ₑ ^ p = ENNReal.ofReal (∫ y : R3, ‖g y‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ y => ?_
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hle_lin : ∫⁻ x : R3, ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p ≤
      ENNReal.ofReal ((∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p) := by
    calc ∫⁻ x : R3, ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p
        ≤ ∫⁻ x : R3, (∫⁻ y : R3, ‖K (x - y)‖ₑ * ‖g y‖ₑ) ^ p := by
          refine lintegral_mono λ x => ENNReal.rpow_le_rpow ?_ hp0.le
          refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
          refine lintegral_congr λ y => enorm_mul _ _
      _ ≤ (∫⁻ z : R3, ‖K z‖ₑ) ^ p * ∫⁻ y : R3, ‖g y‖ₑ ^ p := h1
      _ = ENNReal.ofReal ((∫ z : R3, ‖K z‖) ^ p * ∫ y : R3, ‖g y‖ ^ p) := by
          rw [hK_eq, hg_eq, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => norm_nonneg _) hp0.le]
  have hint : Integrable (λ x : R3 => ‖∫ y : R3, K (x - y) * g y‖ ^ p) volume := by
    refine ⟨(hconv_m.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (λ x : R3 => ‖‖∫ y : R3, K (x - y) * g y‖ ^ p‖ₑ) =
        λ x : R3 => ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p := by
      ext x
      rw [Real.enorm_eq_ofReal (by positivity), ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hEq]
    exact lt_of_le_of_lt hle_lin ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ λ _ => by positivity)]
  have hEq : (λ x : R3 => ENNReal.ofReal (‖∫ y : R3, K (x - y) * g y‖ ^ p)) =
      λ x : R3 => ‖∫ y : R3, K (x - y) * g y‖ₑ ^ p := by
    ext x
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hEq]
  exact hle_lin
lemma z45_ {K g : R3 -> ℝ≥0∞} {p q r : ℝ}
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
    have h1 := ENNReal.rpow_le_rpow (z64_ hp hK hg) (by positivity : 0 ≤ 1 / p)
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
    have hK_shift : ∀ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r = ∫⁻ z : R3, (K z) ^ r := λ x =>
      lintegral_sub_left_eq_self (λ z => (K z) ^ r) x
    have hpt : ∀ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q ≤
        (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
        (∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) *
        (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q)) := λ x => by
      have hKx : AEMeasurable (λ y : R3 => K (x - y)) volume :=
        (hK.comp (measurable_const.sub measurable_id)).aemeasurable
      have hsplit : ∀ y : R3, K (x - y) * g y =
          (K (x - y) ^ (r / q) * g y ^ (p / q)) *
          (K (x - y) ^ (r * (1 - 1 / p)) * g y ^ (p * (1 / p - 1 / q))) := λ y => by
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
        refine lintegral_congr λ y => ?_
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
            refine lintegral_congr λ y => ?_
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
            refine lintegral_congr λ y => ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          rw [hB0]
          have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_ab
            (hKx.pow_const (r * (1 - 1 / p) * q')) (hg.aemeasurable.pow_const (p * (1 / p - 1 / q) * q'))
          have hB1 : ∫⁻ y : R3, (K (x - y) ^ (r * (1 - 1 / p) * q')) ^ α = ∫⁻ z : R3, (K z) ^ r := by
            rw [← hK_shift x]
            refine lintegral_congr λ y => ?_
            rw [← ENNReal.rpow_mul]
            congr 1; dsimp only [α]; field_simp [hq'_pos.ne', h1p_pos.ne']
          have hB2 : ∫⁻ y : R3, (g y ^ (p * (1 / p - 1 / q) * q')) ^ β = ∫⁻ y : R3, (g y) ^ p := by
            refine lintegral_congr λ y => ?_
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
    have hmeas_prod : Measurable (λ w : R3 × R3 => (K (w.1 - w.2)) ^ r * (g w.2) ^ p) :=
      ((hK.comp (measurable_fst.sub measurable_snd)).pow_const r).mul ((hg.comp measurable_snd).pow_const p)
    have hint_q : ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q ≤
        (∫⁻ z : R3, (K z) ^ r) ^ (q / r) * (∫⁻ y : R3, (g y) ^ p) ^ (q / p) := by
      have hswap : ∫⁻ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p =
          (∫⁻ z : R3, (K z) ^ r) * ∫⁻ y : R3, (g y) ^ p := by
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
        have hinner : ∀ y : R3, ∫⁻ x : R3, (K (x - y)) ^ r * (g y) ^ p =
            (∫⁻ z : R3, (K z) ^ r) * (g y) ^ p := λ y => by
          have hm : Measurable (λ x : R3 => (K (x - y)) ^ r) :=
            (hK.comp (measurable_id.sub_const y)).pow_const r
          rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self (λ z => (K z) ^ r) y]
        simp_rw [hinner]
        exact lintegral_const_mul _ (hg.pow_const p)
      calc ∫⁻ x : R3, (∫⁻ y : R3, K (x - y) * g y) ^ q
          ≤ ∫⁻ x : R3, (∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
              ((∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
            lintegral_mono λ x => by rw [← mul_assoc]; exact hpt x
        _ = (∫⁻ x : R3, ∫⁻ y : R3, (K (x - y)) ^ r * (g y) ^ p) *
              ((∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p)) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) :=
            lintegral_mul_const _ hmeas_prod.lintegral_prod_right'
        _ = ((∫⁻ z : R3, (K z) ^ r) * (∫⁻ z : R3, (K z) ^ r) ^ (q * (1 - 1 / p))) *
              ((∫⁻ y : R3, (g y) ^ p) * (∫⁻ y : R3, (g y) ^ p) ^ (q * (1 / p - 1 / q))) := by
            rw [hswap]; ring
        _ = (∫⁻ z : R3, (K z) ^ r) ^ (q / r) * (∫⁻ y : R3, (g y) ^ p) ^ (q / p) := by
            have hmul : ∀ a : ℝ≥0∞, ∀ s : ℝ, 0 ≤ s -> a * a ^ s = a ^ (1 + s) := λ a s hs => by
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
noncomputable def P_leS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  multOp (φScaledS M hM) f
noncomputable def P_gtS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  f - P_leS M hM f
noncomputable def P_dyS (k : ℤ) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  multOp (ψScaledS k) f
lemma P_leS_coe (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 -> ℂ) x =
      fourierInv (λ ξ : R3 => ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ) x :=
  z146_ (φScaledS M hM) f x
lemma z117_ (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_leS M hM f : R3 -> ℂ) ξ = ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ :=
  z112_ (φScaledS M hM) f ξ
lemma fourier_P_gtS (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_gtS M hM f : R3 -> ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ := by
  have hsub : (fourier (P_gtS M hM f) : SchwartzMap R3 ℂ) ξ =
      (fourier f : SchwartzMap R3 ℂ) ξ - (fourier (P_leS M hM f) : SchwartzMap R3 ℂ) ξ := by
    change (SchwartzMap.fourierTransformCLM ℂ (f - P_leS M hM f)) ξ = _
    rw [map_sub]; rfl
  rw [← congrFun (SchwartzMap.fourier_coe (P_gtS M hM f)) ξ, hsub,
    congrFun (SchwartzMap.fourier_coe f) ξ, congrFun (SchwartzMap.fourier_coe (P_leS M hM f)) ξ,
    z117_]
  push_cast; ring
lemma z118_ (k : ℤ) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_dyS k f : R3 -> ℂ) ξ =
      ((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) *
        fourier (f : R3 -> ℂ) ξ := by
  rw [P_dyS, z112_, ψScaledS_apply]
lemma z84_ (k : ℤ) (f : SchwartzMap R3 ℂ) :
    P_dyS k f = multOp (ψFatScaledS k) (P_dyS k f) := by
  refine SchwartzMap.ext λ x => ?_
  have h1 : (multOp (ψFatScaledS k) (P_dyS k f) : R3 -> ℂ) x =
      fourierInv (λ ξ : R3 => (ψFatScaledS k : R3 -> ℂ) ξ * fourier (P_dyS k f : R3 -> ℂ) ξ) x :=
    z146_ _ _ x
  rw [h1, P_dyS, z146_]
  refine congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext λ ξ => ?_)
  rw [z112_, ← mul_assoc, ψFatScaledS_mul_ψScaledS]
lemma z46_ {m n : ℤ} (hmn : m ≤ n) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 -> ℂ) x -
    (P_leS ((2 : ℝ) ^ m) (by positivity) f : R3 -> ℂ) x =
    ∑ k ∈ Finset.Ioc m n, (P_dyS k f : R3 -> ℂ) x := by
  have hsum : P_leS ((2 : ℝ) ^ n) (by positivity) f - P_leS ((2 : ℝ) ^ m) (by positivity) f =
      ∑ k ∈ Finset.Ioc m n, P_dyS k f := by
    have htele : φScaledS ((2 : ℝ) ^ n) (by positivity) - φScaledS ((2 : ℝ) ^ m) (by positivity) =
        ∑ k ∈ Finset.Ioc m n, ψScaledS k := by
      refine SchwartzMap.ext λ ξ => ?_
      change (φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ) - (φBump (((2 : ℝ) ^ m)⁻¹ • ξ) : ℂ) =
        (∑ k ∈ Finset.Ioc m n, ψScaledS k : SchwartzMap R3 ℂ) ξ
      rw [SchwartzMap.sum_apply]
      have hterm : ∀ k : ℤ, (ψScaledS k : R3 -> ℂ) ξ =
          (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ) - (φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℂ) := λ k => by
        rw [ψScaledS_apply]; push_cast; rfl
      simp_rw [hterm]
      have htele_int : ∀ (g : ℤ -> ℂ) (d : ℕ),
          ∑ k ∈ Finset.Ioc m (m + (d : ℤ)), (g k - g (k - 1)) = g (m + (d : ℤ)) - g m := λ g d => by
        induction d with
        | zero => simp
        | succ d ih =>
          have hset : Finset.Ioc m (m + ((d + 1 : ℕ) : ℤ)) =
              insert (m + (d : ℤ) + 1) (Finset.Ioc m (m + (d : ℤ))) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
          have hcast : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
          rw [hcast, add_sub_cancel_right]; ring
      have hd := htele_int (λ k : ℤ => (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) : ℂ)) (n - m).toNat
      have hnm : m + ((n - m).toNat : ℤ) = n := by omega
      rw [hnm] at hd; exact hd.symm
    have hlin : ∀ S : Finset ℤ, (∑ k ∈ S, P_dyS k f) = multOp (∑ k ∈ S, ψScaledS k) f := λ S => by
      induction S using Finset.cons_induction with
      | empty =>
        refine SchwartzMap.ext λ y => ?_
        simp [z146_, Real.fourierInv_eq]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        refine SchwartzMap.ext λ y => ?_
        change (P_dyS a f : R3 -> ℂ) y + (multOp (∑ k ∈ s, ψScaledS k) f : R3 -> ℂ) y =
          (multOp (ψScaledS a + ∑ k ∈ s, ψScaledS k) f : R3 -> ℂ) y
        rw [P_dyS, z146_, z146_, z146_]
        simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.add_apply]
        have hint : ∀ m : SchwartzMap R3 ℂ,
            Integrable (λ ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) * (m ξ * fourier (f : R3 -> ℂ) ξ)) volume := λ m => by
          obtain ⟨C, hC⟩ := m.decay' 0 0
          refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ ξ => ?_)
          · rw [← SchwartzMap.fourier_coe f]
            exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
              (m.continuous.mul (fourier f).continuous)).aestronglyMeasurable
          · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
            have hm0 : ‖m ξ‖ ≤ C := by change ‖m.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
            exact mul_le_mul_of_nonneg_right (hm0.trans (le_max_left _ _)) (norm_nonneg _)
        rw [← integral_add (hint _) (hint _)]
        congr 1; ext ξ; ring
    rw [hlin, ← htele]
    refine SchwartzMap.ext λ y => ?_
    change (P_leS ((2 : ℝ) ^ n) _ f : R3 -> ℂ) y - (P_leS ((2 : ℝ) ^ m) _ f : R3 -> ℂ) y = _
    rw [P_leS, P_leS, z146_, z146_, z146_]
    simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, SchwartzMap.sub_apply]
    have hint : ∀ g : SchwartzMap R3 ℂ,
        Integrable (λ ξ : R3 => (Real.fourierChar (inner ℝ ξ y) : ℂ) * (g ξ * fourier (f : R3 -> ℂ) ξ)) volume := λ g => by
      obtain ⟨C, hC⟩ := g.decay' 0 0
      refine ((fourier f).integrable.norm.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ ξ => ?_)
      · rw [← SchwartzMap.fourier_coe f]
        exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
          (g.continuous.mul (fourier f).continuous)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, ← congrFun (SchwartzMap.fourier_coe f) ξ]
        have hg0 : ‖g ξ‖ ≤ C := by change ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
        exact mul_le_mul_of_nonneg_right (hg0.trans (le_max_left _ _)) (norm_nonneg _)
    rw [← integral_sub (hint _) (hint _)]
    congr 1; ext ξ; ring
  have hx := congr_arg (λ g : SchwartzMap R3 ℂ => g x) hsum
  simpa only [SchwartzMap.sub_apply, SchwartzMap.sum_apply] using hx
lemma z39_ (f : SchwartzMap R3 ℂ) (x : R3) :
    Tendsto (λ m : ℕ => (P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 -> ℂ) x) atTop (nhds 0) := by
  have hnorm : ∀ m : ℕ, ‖(P_leS ((2 : ℝ) ^ (-(m : ℤ))) (by positivity) f : R3 -> ℂ) x‖ ≤
      ∫ ξ : R3, (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 -> ℂ) ξ‖ else 0) := λ m => by
    rw [P_leS_coe]
    simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint1 : Integrable (λ ξ : R3 => ‖(Real.fourierChar (inner ℝ ξ x) : ℂ) *
        (((φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ)‖) volume := by
      refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ λ ξ => ?_)
      · rw [← SchwartzMap.fourier_coe f]
        have hc : Continuous (λ ξ : R3 => ((φBump (((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • ξ) : ℝ) : ℂ)) :=
          Complex.ofRealCLM.continuous.comp (contDiff_φBump_scaled _).continuous
        exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
          (hc.mul (fourier f).continuous)).norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (φBump_nonneg _), ← congrFun (SchwartzMap.fourier_coe f) ξ]
        exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
    have hint2 : Integrable (λ ξ : R3 =>
        if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 -> ℂ) ξ‖ else 0) volume := by
      refine ((fourier f).integrable.norm).mono' ?_ (ae_of_all _ λ ξ => ?_)
      · exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
          (measurableSet_le continuous_norm.measurable
            (measurable_const (a := 2 * (2 : ℝ) ^ (-(m : ℤ)))))).congr
          (ae_of_all _ λ ξ => by
            rw [Set.indicator_apply, congrFun (SchwartzMap.fourier_coe f) ξ]
            change (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 -> ℂ) ξ‖ else 0) = _
            rfl)
      · rw [← congrFun (SchwartzMap.fourier_coe f) ξ]
        split_ifs <;> simp [norm_nonneg]
    refine integral_mono hint1 hint2 λ ξ => ?_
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
  have htend : Tendsto (λ m : ℕ =>
      ∫ ξ : R3, if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 -> ℂ) ξ‖ else 0) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _ : R3, (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_integral_of_dominated_convergence (λ ξ => ‖(fourier f : SchwartzMap R3 ℂ) ξ‖) ?_
      (fourier f).integrable.norm ?_ ?_
    · intro m
      exact ((fourier f).continuous.norm.aestronglyMeasurable.indicator
        (measurableSet_le continuous_norm.measurable
          (measurable_const (a := 2 * (2 : ℝ) ^ (-(m : ℤ)))))).congr
        (ae_of_all _ λ ξ => by
          rw [Set.indicator_apply, congrFun (SchwartzMap.fourier_coe f) ξ]
          change (if ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) then ‖fourier (f : R3 -> ℂ) ξ‖ else 0) = _
          rfl)
    · intro m
      exact ae_of_all _ λ ξ => by
        rw [congrFun (SchwartzMap.fourier_coe f) ξ]
        split_ifs <;> simp [norm_nonneg]
    · have hae : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae] with ξ hξ
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have h2tend : Tendsto (λ m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) atTop (nhds 0) := by
        have h1 : (λ m : ℕ => 2 * (2 : ℝ) ^ (-(m : ℤ))) = λ m : ℕ => 2 * ((1 / 2 : ℝ) ^ m) := by
          ext m; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [h1]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
      have hev : ∀ᶠ m : ℕ in atTop, ¬ ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        filter_upwards [h2tend.eventually (gt_mem_nhds hξpos)] with m hm
        exact not_le.mpr hm
      exact tendsto_const_nhds.congr' (hev.mono λ m hm => (if_neg hm).symm)
  exact squeeze_zero_norm hnorm htend
lemma z119_ (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := by
  simpa [SchwartzMap.fourier_coe] using (SchwartzMap.integral_norm_sq_fourier f).symm
lemma z65_ (f : SchwartzMap R3 ℂ) :
    Integrable (λ ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) volume := by
  set g : SchwartzMap R3 ℂ := fourier f
  have hfg : ∀ ξ : R3, fourier (f : R3 -> ℂ) ξ = g ξ := λ ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  simp_rw [hfg]
  obtain ⟨C, hC⟩ := g.decay' 2 0
  refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (ae_of_all _ λ ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ max C 0 := by
    have h0 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ C := by
      change ‖ξ‖ ^ 2 * ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ
    exact h0.trans (le_max_left _ _)
  calc ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖g ξ‖) * ‖g ξ‖ := by ring
    _ ≤ max C 0 * ‖g ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
lemma z31_ (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := by
  have hint_norm2 := z65_ f
  have hint_j : ∀ j : Fin 3, Integrable (λ ξ : R3 => (ξ j) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) volume := λ j => by
    refine hint_norm2.mono' ?_ (ae_of_all _ λ ξ => ?_)
    · rw [← SchwartzMap.fourier_coe f]
      exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier f).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) volume := λ j => by
    have hm := (schwartzPdc j f).memLp 2 volume
    simpa [z83_, Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := λ j => by
    change ∫ x : R3, ‖(schwartzPdc j f : R3 -> ℂ) x‖ ^ 2 = _
    rw [z119_ (schwartzPdc j f)]
    have hfun : (λ ξ : R3 => ‖fourier (schwartzPdc j f : R3 -> ℂ) ξ‖ ^ 2) =
        λ ξ : R3 => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) := by
      ext ξ
      rw [z63_, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ λ j _ => hdj_int j]
  simp_rw [hterm]
  rw [← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ λ j _ => hint_j j]
  congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl λ j _ => by rw [Real.norm_eq_abs, sq_abs]
lemma z11_ (f : SchwartzMap R3 ℂ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ p) volume := by
  have hp0 : 0 < p := by linarith
  have hm : MemLp (f : R3 -> ℂ) (ENNReal.ofReal p) volume := f.memLp (ENNReal.ofReal p) volume
  have h1 := hm.integrable_norm_rpow (by positivity) (by simp)
  simpa only [ENNReal.toReal_ofReal hp0.le] using h1
noncomputable def C_Kφ : ℝ := ∫ z : R3, ‖fourierInv (φSchwartz : R3 -> ℂ) z‖
noncomputable def C_Kψ : ℝ := ∫ z : R3, ‖fourierInv (ψSchwartz : R3 -> ℂ) z‖
noncomputable def C_Kfat (r : ℝ) : ℝ := (∫ z : R3, ‖fourierInv (ψFatSchwartz : R3 -> ℂ) z‖ ^ r) ^ (1 / r)
noncomputable def C_Kinv : ℝ := ∑ j : Fin 3, ∫ z : R3, ‖fourierInv (invDerivS j : R3 -> ℂ) z‖
lemma C_Kφ_nonneg : 0 ≤ C_Kφ := integral_nonneg λ _ => norm_nonneg _
lemma C_Kψ_nonneg : 0 ≤ C_Kψ := integral_nonneg λ _ => norm_nonneg _
lemma z120_ (r : ℝ) : 0 ≤ C_Kfat r := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
lemma z121_ : 0 ≤ C_Kinv := Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => norm_nonneg _
lemma z85_ {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(P_leS M hM f : R3 -> ℂ) x‖ ^ p ≤ C_Kφ ^ p * ∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ p := by
  have hconv : ∀ x : R3, (P_leS M hM f : R3 -> ℂ) x =
      ∫ y : R3, fourierInv (φScaledS M hM : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y :=
    z113_ (φScaledS M hM) f
  simp_rw [hconv]
  have hKi : Integrable (fourierInv (φScaledS M hM : R3 -> ℂ)) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).integrable
  have hKm : Measurable (fourierInv (φScaledS M hM : R3 -> ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
  have hcm : AEStronglyMeasurable (λ x : R3 => ∫ y : R3, fourierInv (φScaledS M hM : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y) volume := by
    simp_rw [← hconv]; exact (P_leS M hM f).continuous.aestronglyMeasurable
  have hy := (z139_ hp hKi hKm (z11_ f hp) f.continuous.measurable hcm).2
  have hKnorm : ∫ z : R3, ‖fourierInv (φScaledS M hM : R3 -> ℂ) z‖ = C_Kφ := by
    have hscale : ∀ z : R3, fourierInv (φScaledS M hM : R3 -> ℂ) z =
        ((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 -> ℂ) (M • z) := λ z =>
      z56_ φSchwartz hM z
    simp_rw [hscale]
    have h1 := z27_ (K := fourierInv (φSchwartz : R3 -> ℂ)) (p := 1) hM
    simpa [C_Kφ] using h1
  rwa [hKnorm] at hy
lemma z32_ {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hhr : 1 / r = 1 + 1 / q - 1 / p) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ q) ^ (1 / q) ≤
      C_Kfat r * ((2 : ℝ) ^ k) ^ (3 / p - 3 / q) * (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) := by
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
  have hrep : ∀ x : R3, (P_dyS k f : R3 -> ℂ) x =
      ∫ y : R3, fourierInv (ψFatScaledS k : R3 -> ℂ) (x - y) * (P_dyS k f : R3 -> ℂ) y := λ x => by
    conv_lhs => rw [z84_ k f]
    exact z113_ (ψFatScaledS k) (P_dyS k f) x
  have hKm : Measurable (fourierInv (ψFatScaledS k : R3 -> ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψFatScaledS k)).continuous.measurable
  have hY := z45_ hp hpq hhr hKm.enorm (P_dyS k f).continuous.measurable.enorm
  have hscale : ∀ z : R3, fourierInv (ψFatScaledS k : R3 -> ℂ) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (ψFatSchwartz : R3 -> ℂ) (M • z) := λ z => by
    have hfun : (ψFatScaledS k : R3 -> ℂ) = λ ξ : R3 => (ψFatSchwartz : R3 -> ℂ) (M⁻¹ • ξ) :=
      funext (ψFatScaledS_eq_comp k)
    rw [hfun]
    exact z56_ ψFatSchwartz hM z
  have hKr_int : Integrable (λ z : R3 => ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ ^ r) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact z11_ (fourierInv (ψFatScaledS k)) hr1
  have hKr_val : (∫ z : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ ^ r) ^ (1 / r) =
      C_Kfat r * M ^ (3 / p - 3 / q) := by
    simp_rw [hscale]
    rw [z27_ hM, Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul hM.le, mul_comm]
    congr 2
    have hexp : (3 * r - 3) * (1 / r) = 3 * (1 - 1 / r) := by field_simp [hr0.ne']
    rw [hexp, hhr]; ring
  have h_eq_lin : ∀ (g : SchwartzMap R3 ℂ) (s : ℝ), 1 ≤ s →
      (∫⁻ x : R3, ‖(g : R3 -> ℂ) x‖ₑ ^ s) ^ (1 / s) =
        ENNReal.ofReal ((∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ s) ^ (1 / s)) := λ g s hs => by
    have hs0 : 0 < s := by linarith
    have hint := z11_ g hs
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
  have h_eq_K : (∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ₑ ^ r) ^ (1 / r) =
      ENNReal.ofReal (C_Kfat r * M ^ (3 / p - 3 / q)) := by
    rw [← hKr_val, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hKr_int (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  have hCnn : 0 ≤ C_Kfat r * M ^ (3 / p - 3 / q) := mul_nonneg (z120_ r) (by positivity)
  have hfnn : 0 ≤ (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCnn hfnn)]
  rw [ENNReal.ofReal_mul hCnn, ← h_eq_lin (P_dyS k f) q (hp.trans hpq),
    ← h_eq_lin (P_dyS k f) p hp, ← h_eq_K]
  refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans hY
  refine lintegral_mono λ x => ENNReal.rpow_le_rpow ?_ hq0.le
  rw [hrep x]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  refine lintegral_congr λ y => enorm_mul _ _
lemma z18_ {p : ℝ} (hp : 1 < p) (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 -> ℂ) x‖ ≤
      C_Kfat (p / (p - 1)) * ((2 : ℝ) ^ k) ^ (3 / p) * (∫ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩; dsimp only [q]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]; ring
  have hq0 : 0 < q := hconj.symm.pos
  have hq1 : 1 ≤ q := hconj.symm.lt.le
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hrep : (P_dyS k f : R3 -> ℂ) x =
      ∫ y : R3, fourierInv (ψFatScaledS k : R3 -> ℂ) (x - y) * (P_dyS k f : R3 -> ℂ) y := by
    conv_lhs => rw [z84_ k f]
    exact z113_ (ψFatScaledS k) (P_dyS k f) x
  rw [hrep]
  have hscale : ∀ z : R3, fourierInv (ψFatScaledS k : R3 -> ℂ) z =
      ((M ^ 3 : ℝ) : ℂ) * fourierInv (ψFatSchwartz : R3 -> ℂ) (M • z) := λ z => by
    have hfun : (ψFatScaledS k : R3 -> ℂ) = λ ξ : R3 => (ψFatSchwartz : R3 -> ℂ) (M⁻¹ • ξ) :=
      funext (ψFatScaledS_eq_comp k)
    rw [hfun]; exact z56_ ψFatSchwartz hM z
  have hKm : Measurable (fourierInv (ψFatScaledS k : R3 -> ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψFatScaledS k)).continuous.measurable
  have hKq_int : Integrable (λ z : R3 => ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ ^ q) volume := by
    rw [← SchwartzMap.fourierInv_coe]; exact z11_ (fourierInv (ψFatScaledS k)) hq1
  have hKq_val : (∫ z : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ ^ q) ^ (1 / q) =
      C_Kfat q * M ^ (3 / p) := by
    simp_rw [hscale]
    rw [z27_ hM, Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul hM.le, mul_comm]
    congr 2
    have hexp : (3 * q - 3) * (1 / q) = 3 * (1 - 1 / q) := by field_simp [hq0.ne']
    have h1q : 1 - 1 / q = 1 / p := by
      have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith
    rw [hexp, h1q]; ring
  have hCnn : 0 ≤ C_Kfat q * M ^ (3 / p) := mul_nonneg (z120_ q) (by positivity)
  have hfnn : 0 ≤ (∫ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCnn hfnn)]
  rw [ofReal_norm, ENNReal.ofReal_mul hCnn]
  have hKxm : Measurable (λ y : R3 => ‖fourierInv (ψFatScaledS k : R3 -> ℂ) (x - y)‖ₑ) :=
    (hKm.comp (measurable_const.sub measurable_id)).enorm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
    hKxm.aemeasurable (P_dyS k f).continuous.measurable.enorm.aemeasurable
  have hshift : ∫⁻ y : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) (x - y)‖ₑ ^ q =
      ∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ₑ ^ q :=
    lintegral_sub_left_eq_self (λ z => ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ₑ ^ q) x
  rw [hshift] at hH
  have hlin_K : (∫⁻ z : R3, ‖fourierInv (ψFatScaledS k : R3 -> ℂ) z‖ₑ ^ q) ^ (1 / q) =
      ENNReal.ofReal (C_Kfat q * M ^ (3 / p)) := by
    rw [← hKq_val, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hKq_int (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  have hlin_f : (∫⁻ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ₑ ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∫ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ ^ p) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (z11_ (P_dyS k f) hp.le)
      (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ y => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [← hlin_K, ← hlin_f]
  refine ((enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr λ y => enorm_mul _ _)).trans hH
lemma z12_ {p : ℝ} (hp : 1 ≤ p) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) ≤
      C_Kinv * ((2 : ℝ) ^ k)⁻¹ *
        ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  let invSc (j : Fin 3) : SchwartzMap R3 ℂ :=
    z81_
      ((z10_ j).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero hM.ne')))
      ((z55_ j).comp (contDiff_const_smul M⁻¹))
  have hinv_eq : ∀ x : R3, (P_dyS k f : R3 -> ℂ) x =
      ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x := λ x => by
    have hsumF : ∀ ξ : R3,
        fourier (P_dyS k f : R3 -> ℂ) ξ =
        ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (invSc j : R3 -> ℂ) ξ * fourier (schwartzPdc j (P_dyS k f) : R3 -> ℂ) ξ := λ ξ => by
      have h1 : fourier (P_dyS k f : R3 -> ℂ) ξ = (ψFatScaledS k : R3 -> ℂ) ξ * fourier (P_dyS k f : R3 -> ℂ) ξ := by
        rw [P_dyS, z112_, ← mul_assoc, ψFatScaledS_mul_ψScaledS]
      rw [h1, ψFatScaledS_eq_comp, ψFatSchwartz_apply, ← z82_ (M⁻¹ • ξ), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl λ j _ => ?_
      rw [z63_]
      have hcoord : (M⁻¹ • ξ) j = M⁻¹ * ξ j := rfl
      change (z138_ j (M⁻¹ • ξ) * (2 * Real.pi * Complex.I * ((M⁻¹ • ξ) j : ℂ))) * fourier (P_dyS k f : R3 -> ℂ) ξ =
        ((M⁻¹ : ℝ) : ℂ) * (z138_ j (M⁻¹ • ξ) * ((2 * Real.pi * Complex.I * (ξ j : ℂ)) * fourier (P_dyS k f : R3 -> ℂ) ξ))
      rw [hcoord]; push_cast; ring
    have hS : P_dyS k f = ((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) := by
      refine SchwartzMap.ext λ y => ?_
      have hF : ∀ ξ : R3, fourier (P_dyS k f : R3 -> ℂ) ξ =
          fourier ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
        rw [hsumF ξ]
        have hlin : (fourier (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))) : SchwartzMap R3 ℂ) ξ =
            ((M⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (fourier (multOp (invSc j) (schwartzPdc j (P_dyS k f))) : SchwartzMap R3 ℂ) ξ := by
          change (SchwartzMap.fourierTransformCLM ℂ (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)))) ξ = _
          rw [map_smul, map_sum, SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul]; rfl
        rw [← congrFun (SchwartzMap.fourier_coe _) ξ, hlin]
        congr 1; refine Finset.sum_congr rfl λ j _ => ?_
        rw [congrFun (SchwartzMap.fourier_coe _) ξ, z112_]
      have hfi1 : Integrable (fourier (P_dyS k f : R3 -> ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier (P_dyS k f)).integrable
      have hfi2 : Integrable (fourier ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]
        exact (FourierTransform.fourier (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)))).integrable
      have hL := congrFun ((P_dyS k f).continuous.fourierInv_fourier_eq (P_dyS k f).integrable hfi1) y
      have hR := congrFun ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))).continuous.fourierInv_fourier_eq
        (((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f))).integrable hfi2) y
      change (P_dyS k f : R3 -> ℂ) y = ((((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, multOp (invSc j) (schwartzPdc j (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ) y
      rw [← hL, ← hR]
      exact congr_arg (λ g : R3 -> ℂ => fourierInv g y) (funext hF)
    have hx := congr_arg (λ g : SchwartzMap R3 ℂ => g x) hS
    simpa only [SchwartzMap.smul_apply, SchwartzMap.sum_apply, smul_eq_mul] using hx
  have hterm : ∀ j : Fin 3,
      (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x‖ ^ p) ^ (1 / p) ≤
        (∫ z : R3, ‖fourierInv (invDerivS j : R3 -> ℂ) z‖) *
          (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := λ j => by
    have hconv : ∀ x : R3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x =
        ∫ y : R3, fourierInv (invSc j : R3 -> ℂ) (x - y) * (schwartzPdc j (P_dyS k f) : R3 -> ℂ) y :=
      z113_ (invSc j) (schwartzPdc j (P_dyS k f))
    have hKi : Integrable (fourierInv (invSc j : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invSc j)).integrable
    have hKm : Measurable (fourierInv (invSc j : R3 -> ℂ)) := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invSc j)).continuous.measurable
    have hcm : AEStronglyMeasurable (λ x : R3 => ∫ y : R3, fourierInv (invSc j : R3 -> ℂ) (x - y) * (schwartzPdc j (P_dyS k f) : R3 -> ℂ) y) volume := by
      simp_rw [← hconv]; exact (multOp (invSc j) (schwartzPdc j (P_dyS k f))).continuous.aestronglyMeasurable
    have hy := (z139_ hp hKi hKm (z11_ (schwartzPdc j (P_dyS k f)) hp)
      (schwartzPdc j (P_dyS k f)).continuous.measurable hcm).2
    have hKnorm : ∫ z : R3, ‖fourierInv (invSc j : R3 -> ℂ) z‖ = ∫ z : R3, ‖fourierInv (invDerivS j : R3 -> ℂ) z‖ := by
      have hsc : ∀ z : R3, fourierInv (invSc j : R3 -> ℂ) z =
          ((M ^ 3 : ℝ) : ℂ) * fourierInv (invDerivS j : R3 -> ℂ) (M • z) := λ z =>
        z56_ (invDerivS j) hM z
      simp_rw [hsc]
      simpa using z27_ (K := fourierInv (invDerivS j : R3 -> ℂ)) (p := 1) hM
    rw [hKnorm] at hy
    simp_rw [← hconv] at hy
    have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hy (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul (integral_nonneg λ _ => norm_nonneg _), mul_one_div_cancel hp0.ne',
      Real.rpow_one] at hpow
    simpa only [z83_] using hpow
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hnorm_toLp : ∀ g : SchwartzMap R3 ℂ,
      ‖g.toLp (ENNReal.ofReal p) volume‖ = (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ p) ^ (1 / p) := λ g => by
    rw [Lp.norm_def, eLpNorm_congr_ae (g.coeFn_toLp (ENNReal.ofReal p) volume),
      eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp)]
    simp only [ENNReal.toReal_ofReal hp0.le]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg λ _ => by positivity)]
    congr 2
    rw [ofReal_integral_eq_lintegral_ofReal (z11_ g hp) (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hsum_Lp : (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) ≤
      M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x‖ ^ p) ^ (1 / p) := by
    rw [← hnorm_toLp (P_dyS k f)]
    have heq : (P_dyS k f).toLp (ENNReal.ofReal p) volume =
        ((M⁻¹ : ℝ) : ℂ) • ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume := by
      apply Lp.ext
      have h1 := (P_dyS k f).coeFn_toLp (ENNReal.ofReal p) volume
      have h2 := Lp.coeFn_smul ((M⁻¹ : ℝ) : ℂ) (∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
      have h3 : (↑(∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume) : R3 -> ℂ) =ᵐ[volume]
          λ x => ∑ j : Fin 3, (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x := by
        simp only [Fin.sum_univ_three]
        have ha1 := Lp.coeFn_add
          ((multOp (invSc 0) (schwartzPdc 0 (P_dyS k f))).toLp (ENNReal.ofReal p) volume +
           (multOp (invSc 1) (schwartzPdc 1 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
          ((multOp (invSc 2) (schwartzPdc 2 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
        have ha2 := Lp.coeFn_add
          ((multOp (invSc 0) (schwartzPdc 0 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
          ((multOp (invSc 1) (schwartzPdc 1 (P_dyS k f))).toLp (ENNReal.ofReal p) volume)
        have h4 : ∀ j : Fin 3, ((multOp (invSc j) (schwartzPdc j (P_dyS k f))).toLp (ENNReal.ofReal p) volume : R3 -> ℂ) =ᵐ[volume]
            (multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) :=
          λ j => (multOp (invSc j) (schwartzPdc j (P_dyS k f))).coeFn_toLp (ENNReal.ofReal p) volume
        filter_upwards [ha1, ha2, h4 0, h4 1, h4 2] with x hxa1 hxa2 h0 h1' h2'
        simp only [Pi.add_apply] at hxa1 hxa2
        rw [hxa1, hxa2, h0, h1', h2']
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, hx3, hinv_eq x, smul_eq_mul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM.le)
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl λ j _ => hnorm_toLp _
  refine hsum_Lp.trans ?_
  calc M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖(multOp (invSc j) (schwartzPdc j (P_dyS k f)) : R3 -> ℂ) x‖ ^ p) ^ (1 / p)
      ≤ M⁻¹ * ∑ j : Fin 3, (∫ z : R3, ‖fourierInv (invDerivS j : R3 -> ℂ) z‖) *
          (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ p) ^ (1 / p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum λ j _ => hterm j) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ∑ j : Fin 3, C_Kinv * (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum λ j _ => ?_) (inv_nonneg.mpr hM.le)
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _)
        exact Finset.single_le_sum (f := λ i : Fin 3 => ∫ z : R3, ‖fourierInv (invDerivS i : R3 -> ℂ) z‖)
          (λ i _ => integral_nonneg λ _ => norm_nonneg _) (Finset.mem_univ j)
    _ = C_Kinv * M⁻¹ * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ p) ^ (1 / p) := by
        rw [← Finset.mul_sum]; ring
lemma z86_ (S : Finset ℤ) {α : ℝ} (hα : 0 < α) (a b : ℤ -> ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k) (hb : ∀ m ∈ S, 0 ≤ b m) :
    ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m ≤
      (2 / (1 - (2 : ℝ) ^ (-α))) *
        (∑ k ∈ S, (a k) ^ 2) ^ (1 / 2 : ℝ) * (∑ m ∈ S, (b m) ^ 2) ^ (1 / 2 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  have hrow : ∀ k : ℤ, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 2 / (1 - r) := λ k => by
    have hsplit : ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
        (∑ m ∈ S.filter (λ m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) +
        (∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) :=
      (Finset.sum_filter_add_sum_filter_not S (λ m => k ≤ m) _).symm
    rw [hsplit]
    have hge : ∑ m ∈ S.filter (λ m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 1 / (1 - r) := by
      let f : ℤ -> ℕ := λ m => (m - k).toNat
      have hinj : Set.InjOn f (S.filter (λ m => k ≤ m) : Set ℤ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1 : ((m₁ - k).toNat : ℤ) = m₁ - k := Int.toNat_of_nonneg (by linarith)
        have h2 : ((m₂ - k).toNat : ℤ) = m₂ - k := Int.toNat_of_nonneg (by linarith)
        dsimp only [f] at heq
        omega
      have hsum_eq : ∑ m ∈ S.filter (λ m => k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
          ∑ n ∈ (S.filter (λ m => k ≤ m)).image f, r ^ n := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl λ m hm => ?_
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
      set T := (S.filter (λ m => k ≤ m)).image f
      set N := T.sup id + 1
      have hsub : T ⊆ Finset.range N := λ n hn => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ => by positivity
        _ = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
    have hlt : ∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) ≤ 1 / (1 - r) := by
      let f : ℤ -> ℕ := λ m => (k - m).toNat
      have hinj : Set.InjOn f (S.filter (λ m => ¬ k ≤ m) : Set ℤ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1 : ((k - m₁).toNat : ℤ) = k - m₁ := Int.toNat_of_nonneg (by linarith)
        have h2 : ((k - m₂).toNat : ℤ) = k - m₂ := Int.toNat_of_nonneg (by linarith)
        dsimp only [f] at heq
        omega
      have hsum_eq : ∑ m ∈ S.filter (λ m => ¬ k ≤ m), (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) =
          ∑ n ∈ (S.filter (λ m => ¬ k ≤ m)).image f, r ^ n := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl λ m hm => ?_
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
      set T := (S.filter (λ m => ¬ k ≤ m)).image f
      set N := T.sup id + 1
      have hsub : T ⊆ Finset.range N := λ n hn => by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
      calc ∑ n ∈ T, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ => by positivity
        _ = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr_lt1.ne]; field_simp [h1mr.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
    have h2r : 1 / (1 - r) + 1 / (1 - r) = 2 / (1 - r) := by ring
    linarith
  set A := (∑ k ∈ S, (a k) ^ 2) ^ (1 / 2 : ℝ)
  set B := (∑ m ∈ S, (b m) ^ 2) ^ (1 / 2 : ℝ)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (Finset.sum_nonneg λ _ _ => sq_nonneg _) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg λ _ _ => sq_nonneg _) _
  by_cases hAzero : A = 0
  · have ha0 : ∀ k ∈ S, a k = 0 := λ k hk => by
      have hsq : ∑ i ∈ S, (a i) ^ 2 = 0 := by
        have h1 : A ^ 2 = ∑ i ∈ S, (a i) ^ 2 := by
          dsimp only [A]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _)]
          norm_num
        rw [← h1, hAzero]; norm_num
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (λ i _ => sq_nonneg (a i))).mp hsq k hk
      exact sq_eq_zero_iff.mp hk0
    have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m = 0 :=
      Finset.sum_eq_zero λ k hk => Finset.sum_eq_zero λ m _ => by rw [ha0 k hk, mul_zero, zero_mul]
    rw [hL0, hAzero]; simp
  · by_cases hBzero : B = 0
    · have hb0 : ∀ m ∈ S, b m = 0 := λ m hm => by
        have hsq : ∑ i ∈ S, (b i) ^ 2 = 0 := by
          have h1 : B ^ 2 = ∑ i ∈ S, (b i) ^ 2 := by
            dsimp only [B]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _)]
            norm_num
          rw [← h1, hBzero]; norm_num
        have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (λ i _ => sq_nonneg (b i))).mp hsq m hm
        exact sq_eq_zero_iff.mp hm0
      have hL0 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m = 0 :=
        Finset.sum_eq_zero λ k _ => Finset.sum_eq_zero λ m hm => by rw [hb0 m hm, mul_zero]
      rw [hL0, hBzero]; simp
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAzero)
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBzero)
      have hpt : ∀ k ∈ S, ∀ m ∈ S,
          (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m ≤
          (1 / 2) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) := λ k _ m _ => by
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
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _)]
          norm_num
        calc ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)
            = ∑ k ∈ S, (∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|))) * ((B / A) * (a k) ^ 2) := by
              refine Finset.sum_congr rfl λ k _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ k ∈ S, (2 / (1 - r)) * ((B / A) * (a k) ^ 2) :=
              Finset.sum_le_sum λ k _ => mul_le_mul_of_nonneg_right (hrow k) (by positivity)
          _ = (2 / (1 - r)) * (B / A) * ∑ k ∈ S, (a k) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl λ k _ => by ring
          _ = (2 / (1 - r)) * (A * B) := by rw [hA2]; field_simp [hApos.ne']
      have hsum2 : ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2) ≤
          (2 / (1 - r)) * (A * B) := by
        have hB2 : ∑ m ∈ S, (b m) ^ 2 = B ^ 2 := by
          dsimp only [B]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _)]
          norm_num
        rw [Finset.sum_comm]
        have hsymm : ∀ m k : ℤ, |(k - m : ℝ)| = |(m - k : ℝ)| := λ m k => by rw [abs_sub_comm]
        simp_rw [hsymm]
        calc ∑ m ∈ S, ∑ k ∈ S, (2 : ℝ) ^ (-(α * |(m - k : ℝ)|)) * ((A / B) * (b m) ^ 2)
            = ∑ m ∈ S, (∑ k ∈ S, (2 : ℝ) ^ (-(α * |(m - k : ℝ)|))) * ((A / B) * (b m) ^ 2) := by
              refine Finset.sum_congr rfl λ m _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ m ∈ S, (2 / (1 - r)) * ((A / B) * (b m) ^ 2) :=
              Finset.sum_le_sum λ m _ => mul_le_mul_of_nonneg_right (hrow m) (by positivity)
          _ = (2 / (1 - r)) * (A / B) * ∑ m ∈ S, (b m) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl λ m _ => by ring
          _ = (2 / (1 - r)) * (A * B) := by rw [hB2]; field_simp [hBpos.ne']
      calc ∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * a k * b m
          ≤ ∑ k ∈ S, ∑ m ∈ S, (1 / 2) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) *
              ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) :=
            Finset.sum_le_sum λ k hk => Finset.sum_le_sum λ m hm => hpt k hk m hm
        _ = (1 / 2) * ((∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)) +
              (∑ k ∈ S, ∑ m ∈ S, (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2))) := by
            have h1 : ∀ k m : ℤ, (1 / 2 : ℝ) * (2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) *
                ((B / A) * (a k) ^ 2 + (A / B) * (b m) ^ 2) =
                (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((B / A) * (a k) ^ 2)) +
                (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(α * |(k - m : ℝ)|)) * ((A / B) * (b m) ^ 2)) := λ k m => by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ (1 / 2) * ((2 / (1 - r)) * (A * B) + (2 / (1 - r)) * (A * B)) := by linarith [hsum1, hsum2]
        _ = (2 / (1 - r)) * A * B := by ring
lemma z5_ (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 -> ℂ) x‖ ≤
      (C_Kfat 2 * C_Kinv * Real.sqrt 3) * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) *
        (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 := z18_ (p := 2) (by norm_num) k f x
  have h2 := z12_ (p := 2) (by norm_num) k f
  have hdiv : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [hdiv] at h1
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hsum : ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt 3 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (λ _ : Fin 3 => (1 : ℝ))
      (λ j : Fin 3 => (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    have h1s : ∑ _j : Fin 3, (1 : ℝ) ^ 2 = 3 := by norm_num
    have h2s : ∑ j : Fin 3, ((∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2 := by
      refine Finset.sum_congr rfl λ j _ => ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]
      norm_num
    rw [h1s, h2s] at hcs
    simpa [Real.sqrt_eq_rpow] using hcs
  have hMexp : M ^ (3 / 2 : ℝ) * M⁻¹ = M ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; congr 1; norm_num
  calc ‖(P_dyS k f : R3 -> ℂ) x‖
      ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (∫ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h1
    _ ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (z120_ 2) (by positivity))
    _ ≤ C_Kfat 2 * M ^ (3 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          (Real.sqrt 3 * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (mul_nonneg z121_ (by positivity)))
          (mul_nonneg (z120_ 2) (by positivity))
    _ = (C_Kfat 2 * C_Kinv * Real.sqrt 3) * (M ^ (3 / 2 : ℝ) * M⁻¹) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
    _ = (C_Kfat 2 * C_Kinv * Real.sqrt 3) * M ^ (1 / 2 : ℝ) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by rw [hMexp]
lemma z6_ (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    ‖(P_dyS k f : R3 -> ℂ) x‖ ≤
      (C_Kfat (6 / 5) * C_Kinv) * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) *
        ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by
  have h1 := z18_ (p := 6) (by norm_num) k f x
  have h2 := z12_ (p := 6) (by norm_num) k f
  have hdiv : (6 : ℝ) / (6 - 1) = 6 / 5 := by norm_num
  have h36 : (3 : ℝ) / 6 = 1 / 2 := by norm_num
  rw [hdiv, h36] at h1
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hMexp : M ^ (1 / 2 : ℝ) * M⁻¹ = M ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; congr 1; norm_num
  have h6eq : ∀ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ (6 : ℝ)) =
      ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 6 := λ j => by
    congr 1; ext y; exact Real.rpow_natCast _ 6
  simp_rw [h6eq] at h2
  calc ‖(P_dyS k f : R3 -> ℂ) x‖
      ≤ C_Kfat (6 / 5) * M ^ (1 / 2 : ℝ) * (∫ y : R3, ‖(P_dyS k f : R3 -> ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := h1
    _ ≤ C_Kfat (6 / 5) * M ^ (1 / 2 : ℝ) * (C_Kinv * M⁻¹ *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (z120_ _) (by positivity))
    _ = (C_Kfat (6 / 5) * C_Kinv) * (M ^ (1 / 2 : ℝ) * M⁻¹) *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by ring
    _ = (C_Kfat (6 / 5) * C_Kinv) * M ^ (-1 / 2 : ℝ) *
          ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by rw [hMexp]
lemma z66_ {k n : ℤ} (hkn : k ≤ n) (f : SchwartzMap R3 ℂ) :
    (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) ≤
      ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 -> ℂ) y (e3 j)‖ ^ 2 := by
  have hint_L : ∀ j : Fin 3, Integrable (λ y : R3 => ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) y (e3 j)‖ ^ 2) volume := λ j => by
    simpa [z83_, Real.rpow_two] using
      ((schwartzPdc j (P_dyS k f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_R : ∀ j : Fin 3, Integrable (λ y : R3 => ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) f : R3 -> ℂ) y (e3 j)‖ ^ 2) volume := λ j => by
    simpa [z83_, Real.rpow_two] using
      ((schwartzPdc j (P_leS ((2 : ℝ) ^ n) (by positivity) f)).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  rw [← integral_finsetSum Finset.univ λ j _ => hint_L j,
    ← integral_finsetSum Finset.univ λ j _ => hint_R j,
    z31_, z31_]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (z65_ _) (z65_ _) λ ξ => ?_
  rw [z118_, z117_, norm_mul, norm_mul, mul_pow, mul_pow]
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
noncomputable def C_inf2 : ℝ := C_Kfat 2 * C_Kinv * Real.sqrt 3
noncomputable def C_inf6 : ℝ := C_Kfat (6 / 5) * C_Kinv
lemma z122_ : 0 ≤ C_inf2 :=
  mul_nonneg (mul_nonneg (z120_ 2) z121_) (Real.sqrt_nonneg 3)
lemma z123_ : 0 ≤ C_inf6 :=
  mul_nonneg (z120_ (6 / 5)) z121_
lemma z47_ (S : Finset ℤ) (c : ℤ -> ℝ) (hc : ∀ k ∈ S, 0 ≤ c k) :
    (∑ k ∈ S, c k) ^ 4 ≤
      12 * ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j) ^ 2 * c k₃ * c k₄ := by
  let I : ℤ -> ℤ -> ℤ -> ℤ -> ℝ := λ a b d e => if (a ≤ d ∧ b ≤ d ∧ d ≤ e) then 1 else 0
  let Q : ℝ := ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (∑ j ∈ S.filter (· ≤ k₃), c j) ^ 2 * c k₃ * c k₄
  have hQ_eq : ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) = Q := by
    have h1 : ∀ d e : ℤ, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
        (if d ≤ e then 1 else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) := λ d e => by
      by_cases hde : d ≤ e
      · rw [if_pos hde, one_mul]
        have hinner : ∀ a : ℤ, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
            (if a ≤ d then 1 else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) := λ a => by
          by_cases had : a ≤ d
          · rw [if_pos had, one_mul]
            have hrew : ∀ b ∈ S, I a b d e * (c a * c b * c d * c e) =
                if b ≤ d then c a * c b * c d * c e else 0 := λ b _ => by
              dsimp only [I]
              by_cases hbd : b ≤ d
              · rw [if_pos ⟨had, hbd, hde⟩, if_pos hbd, one_mul]
              · rw [if_neg (λ h => hbd h.2.1), if_neg hbd, zero_mul]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            have hfac : ∀ j ∈ S.filter (· ≤ d), c a * c j * c d * c e = (c a * c d * c e) * c j := λ j _ => by ring
            rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]; ring
          · rw [if_neg had, zero_mul]
            refine Finset.sum_eq_zero λ b _ => ?_
            dsimp only [I]; rw [if_neg (λ h => had h.1), zero_mul]
        simp_rw [hinner]
        have hrew2 : ∀ a ∈ S, (if a ≤ d then (1 : ℝ) else 0) * (c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e) =
            if a ≤ d then c a * (∑ j ∈ S.filter (· ≤ d), c j) * c d * c e else 0 := λ a _ => by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew2, ← Finset.sum_filter]
        have hfac2 : ∀ j ∈ S.filter (· ≤ d), c j * (∑ i ∈ S.filter (· ≤ d), c i) * c d * c e =
            ((∑ i ∈ S.filter (· ≤ d), c i) * c d * c e) * c j := λ j _ => by ring
        rw [Finset.sum_congr rfl hfac2, ← Finset.mul_sum]; ring
      · rw [if_neg hde, zero_mul]
        refine Finset.sum_eq_zero λ a _ => Finset.sum_eq_zero λ b _ => ?_
        dsimp only [I]; rw [if_neg (λ h => hde h.2.2), zero_mul]
    have hswap1 : ∀ a : ℤ, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e) =
        ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := λ a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl λ d _ => Finset.sum_comm
    have hswap2 : ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) =
        ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl λ d _ => Finset.sum_comm
    calc ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, I a b d e * (c a * c b * c d * c e)
        = ∑ a ∈ S, ∑ d ∈ S, ∑ e ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) :=
            Finset.sum_congr rfl λ a _ => hswap1 a
      _ = ∑ d ∈ S, ∑ e ∈ S, ∑ a ∈ S, ∑ b ∈ S, I a b d e * (c a * c b * c d * c e) := hswap2
      _ = ∑ d ∈ S, ∑ e ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) :=
            Finset.sum_congr rfl λ d _ => Finset.sum_congr rfl λ e _ => h1 d e
      _ = ∑ e ∈ S, ∑ d ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) :=
            Finset.sum_comm
      _ = Q := by
            dsimp only [Q]
            refine Finset.sum_congr rfl λ e _ => ?_
            have hrew : ∀ d ∈ S, (if d ≤ e then (1 : ℝ) else 0) * ((∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e) =
                if d ≤ e then (∑ j ∈ S.filter (· ≤ d), c j) ^ 2 * c d * c e else 0 := λ d _ => by
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
  have h12 : ∀ x₀ x₁ x₂ x₃ : ℤ,
      (1 : ℝ) ≤ I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
                I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
                I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
                I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃ := λ x₀ x₁ x₂ x₃ => by
    have hnn : ∀ a b d e, (0 : ℝ) ≤ I a b d e := λ a b d e => by dsimp only [I]; split_ifs <;> norm_num
    have hone : ∀ a b d e, a ≤ d -> b ≤ d -> d ≤ e -> I a b d e = 1 := λ a b d e h1 h2 h3 => by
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
    have h4 : ∀ a : ℝ, a ^ 4 = a * (a * (a * a)) := λ a => by ring
    rw [h4]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl λ _ _ => Finset.sum_congr rfl λ _ _ =>
      Finset.sum_congr rfl λ _ _ => Finset.sum_congr rfl λ _ _ => by ring
  rw [hexpand]
  have hterm_le : ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, c x₀ * c x₁ * c x₂ * c x₃ ≤
      ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        (I x₂ x₃ x₁ x₀ + I x₁ x₃ x₂ x₀ + I x₁ x₂ x₃ x₀ +
         I x₂ x₃ x₀ x₁ + I x₀ x₃ x₂ x₁ + I x₀ x₂ x₃ x₁ +
         I x₁ x₃ x₀ x₂ + I x₀ x₃ x₁ x₂ + I x₀ x₁ x₃ x₂ +
         I x₁ x₂ x₀ x₃ + I x₀ x₂ x₁ x₃ + I x₀ x₁ x₂ x₃) * (c x₀ * c x₁ * c x₂ * c x₃) := by
    refine Finset.sum_le_sum λ x₀ h₀ => Finset.sum_le_sum λ x₁ h₁ =>
      Finset.sum_le_sum λ x₂ h₂ => Finset.sum_le_sum λ x₃ h₃ => ?_
    have hcp : 0 ≤ c x₀ * c x₁ * c x₂ * c x₃ :=
      mul_nonneg (mul_nonneg (mul_nonneg (hc x₀ h₀) (hc x₁ h₁)) (hc x₂ h₂)) (hc x₃ h₃)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (h12 x₀ x₁ x₂ x₃) hcp
  have hQ_prod : ∀ σ : Equiv.Perm (Fin 4),
      ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
          (c x₀ * c x₁ * c x₂ * c x₃) = Q := λ σ => by
    let P : Finset (Fin 4 -> ℤ) := Fintype.piFinset λ _ => S
    have htoPi : ∀ F : (Fin 4 -> ℤ) -> ℝ,
        ∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, F ![x₀, x₁, x₂, x₃] = ∑ v ∈ P, F v := λ F => by
      let e : (((ℤ × ℤ) × ℤ) × ℤ) ≃ (Fin 4 -> ℤ) :=
        { toFun := λ p => ![p.1.1.1, p.1.1.2, p.1.2, p.2]
          invFun := λ v => (((v 0, v 1), v 2), v 3)
          left_inv := λ ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := λ v => by ext i; fin_cases i <;> rfl }
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      have hcard : ∀ p : ((ℤ × ℤ) × ℤ) × ℤ, p ∈ ((S ×ˢ S) ×ˢ S) ×ˢ S ↔ e p ∈ P := λ ⟨⟨⟨a, b⟩, d⟩, f⟩ => by
        simp only [Finset.mem_product, P, Fintype.mem_piFinset, e]
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, hd⟩, hf⟩ i
          fin_cases i <;> assumption
        · intro h
          exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
      refine Finset.sum_nbij e (λ p hp => (hcard p).mp hp)
        (λ _ _ _ _ h => e.injective h)
        (λ v hv => ⟨e.symm v, (hcard _).mpr (by rw [e.apply_symm_apply]; exact hv), e.apply_symm_apply v⟩)
        (λ _ _ => rfl)
    have hprod_perm : ∀ v : Fin 4 -> ℤ, c (v 0) * c (v 1) * c (v 2) * c (v 3) =
        c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) := λ v => by
      have h1 : c (v 0) * c (v 1) * c (v 2) * c (v 3) = ∏ i : Fin 4, c (v i) := by
        simp [Fin.prod_univ_four, mul_assoc]
      have h2 : c (v (σ 0)) * c (v (σ 1)) * c (v (σ 2)) * c (v (σ 3)) = ∏ i : Fin 4, c (v (σ i)) := by
        simp [Fin.prod_univ_four, mul_assoc]
      rw [h1, h2]
      exact (Equiv.prod_comp σ λ i => c (v i)).symm
    have hrew_L : (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] (σ 0)) (![x₀, x₁, x₂, x₃] (σ 1)) (![x₀, x₁, x₂, x₃] (σ 2)) (![x₀, x₁, x₂, x₃] (σ 3)) *
          (c x₀ * c x₁ * c x₂ * c x₃)) =
        ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) :=
      htoPi (λ v => I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))
    rw [hrew_L]
    have hbij : ∑ v ∈ P, I (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) =
        ∑ v ∈ P, I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)) := by
      refine Finset.sum_nbij (λ v i => v (σ i))
        (λ v hv => Fintype.mem_piFinset.mpr λ i => Fintype.mem_piFinset.mp hv (σ i))
        (λ u _ v _ huv => funext λ i => by
          have := congrFun huv (σ.symm i); simpa using this)
        (λ w hw => ⟨λ i => w (σ.symm i),
          Fintype.mem_piFinset.mpr λ i => Fintype.mem_piFinset.mp hw (σ.symm i),
          funext λ i => by simp⟩)
        (λ v _ => by rw [hprod_perm v])
    rw [hbij, ← htoPi (λ v => I (v 0) (v 1) (v 2) (v 3) * (c (v 0) * c (v 1) * c (v 2) * c (v 3)))]
    exact hQ_eq
  refine hterm_le.trans_eq ?_
  simp only [add_mul, Finset.sum_add_distrib]
  have hP : ∀ (i₀ i₁ i₂ i₃ : Fin 4),
      ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) = Finset.univ →
      (∑ x₀ ∈ S, ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S,
        I (![x₀, x₁, x₂, x₃] i₀) (![x₀, x₁, x₂, x₃] i₁) (![x₀, x₁, x₂, x₃] i₂) (![x₀, x₁, x₂, x₃] i₃) *
          (c x₀ * c x₁ * c x₂ * c x₃)) = Q := λ i₀ i₁ i₂ i₃ hsurj => by
    let f : Fin 4 -> Fin 4 := ![i₀, i₁, i₂, i₃]
    have hsur : Function.Surjective f := λ y => by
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
lemma z50_ (m k₃ : ℤ) :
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
    have hgeom : ∀ d : ℕ, ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r ≤ 4 := λ d => by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range d, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r :=
          Finset.sum_nonneg λ _ _ => by positivity
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
    have hbij : ∑ j ∈ Finset.Ioc m k₃, (2 : ℝ) ^ ((j : ℝ) / 2) =
        (2 : ℝ) ^ ((k₃ : ℝ) / 2) * ∑ r ∈ Finset.range (k₃ - m).toNat, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (λ j => (k₃ - j).toNat)
        (λ j hj => by simp only [Finset.mem_Ioc] at hj; simp only [Finset.mem_range]; omega)
        (λ a ha b hb hab => by simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp only at hab; omega)
        (λ r hr => ⟨k₃ - (r : ℤ), by simp only [Finset.mem_coe, Finset.mem_range] at hr; simp only [Finset.mem_coe, Finset.mem_Ioc]; omega,
          by simp only [Finset.mem_coe, Finset.mem_range] at hr; dsimp only; omega⟩)
        (λ j hj => by
          simp only [Finset.mem_Ioc] at hj
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hcast : (((k₃ - j).toNat : ℕ) : ℝ) = (k₃ : ℝ) - (j : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ k₃ - j))
          rw [hcast]; ring)
    rw [hbij, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgeom _) (by positivity)
noncomputable def C_4infty : ℝ :=
  12 * (24 * C_inf2) ^ 2 * (3 * C_inf6 ^ 2) * (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))
lemma z106_ : 0 ≤ C_4infty := by
  unfold C_4infty
  have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (by rw [← Real.sqrt_eq_rpow]; exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))
  have h2 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := sub_pos.mpr h1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (div_nonneg (by norm_num) h2.le)
lemma z57_ {a b : ℝ} (hab : a ≤ b) (n : ℤ) (u : ℝ -> SchwartzMap R3 ℂ)
    {η A2 : ℝ} (hη : 0 ≤ η) (hA2 : 0 ≤ A2)
    (hgrad : ∀ t ∈ Icc a b, ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ η ^ 2)
    (hcont : ∀ k ≤ n, ∀ j : Fin 3,
      ContinuousOn (λ t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) (Icc a b))
    (hLTS : ∀ m : ℤ, m ≤ n →
      ∑ k ∈ Finset.Ioc m n, ∑ j : Fin 3,
        ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ A2) :
    ∫⁻ t in Icc a b, (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ) ^ (4 : ℝ) ≤
      ENNReal.ofReal (C_4infty * η ^ 2 * A2) := by
  let g : ℤ -> ℝ -> ℝ := λ k t =>
    ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)
  let c : ℤ -> ℝ -> ℝ := λ k t =>
    min (C_inf2 * (2 : ℝ) ^ ((k : ℝ) / 2) * (6 * η)) (C_inf6 * (2 : ℝ) ^ (-(k : ℝ) / 2) * g k t)
  have hg_nn : ∀ k t, 0 ≤ g k t := λ k t =>
    Finset.sum_nonneg λ _ _ => Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  have hc_nn : ∀ k t, 0 ≤ c k t := λ k t =>
    le_min (mul_nonneg (mul_nonneg z122_ (by positivity)) (by positivity))
      (mul_nonneg (mul_nonneg z123_ (by positivity)) (hg_nn k t))
  have hc_cont : ∀ k ≤ n, ContinuousOn (c k) (Icc a b) := λ k hkn =>
    (continuous_fst.min continuous_snd).comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.mul (continuousOn_finsetSum _ λ j _ => hcont k hkn j)))
  have hPdy_le_c : ∀ t ∈ Icc a b, ∀ k ≤ n, ∀ x : R3, ‖(P_dyS k (u t) : R3 -> ℂ) x‖ ≤ c k t := λ t ht k hkn x => by
    have h2p : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have h2m : ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    refine le_min ?_ ?_
    · have hb2 := z5_ k (u t) x
      rw [h2p] at hb2
      refine hb2.trans ?_
      change C_inf2 * (2 : ℝ) ^ ((k : ℝ) / 2) *
          (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ _
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg z122_ (by positivity))
      have hsum3 : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) y (e3 j)‖ ^ 2 ≤ (6 * η) ^ 2 := by
        have h1 : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) y (e3 j)‖ ^ 2 ≤
            ∑ _j : Fin 3, η ^ 2 := (z66_ hkn (u t)).trans (Finset.sum_le_sum λ j _ => hgrad t ht j)
        have h2 : ∑ _j : Fin 3, η ^ 2 = 3 * η ^ 2 := by simp
        nlinarith [sq_nonneg η]
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => by positivity) hsum3 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (6 * η) 2, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow; exact hpow
    · have hb6 := z6_ k (u t) x
      rw [h2m] at hb6; exact hb6
  let F : ℕ -> ℝ -> ℝ≥0∞ := λ N t =>
    ENNReal.ofReal ((∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ^ 4)
  have hF_mono : Monotone F := λ N₁ N₂ hN t => by
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg λ k _ => hc_nn k t) ?_ 4)
    refine Finset.sum_le_sum_of_subset_of_nonneg (λ k hk => ?_) (λ k _ _ => hc_nn k t)
    simp only [Finset.mem_Ioc] at hk ⊢; omega
  have hF_aem : ∀ N : ℕ, AEMeasurable (F N) (volume.restrict (Icc a b)) := λ N => by
    have hcsum : ContinuousOn (λ t : ℝ => (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ^ 4) (Icc a b) :=
      (continuousOn_finsetSum _ λ k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
    exact (ENNReal.continuous_ofReal.comp_continuousOn hcsum).aemeasurable measurableSet_Icc
  have hpt : ∀ t ∈ Icc a b,
      (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ) ^ (4 : ℝ) ≤ ⨆ N : ℕ, F N t := λ t ht => by
    have hsup : (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ) ≤
        ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) := by
      refine iSup_le λ x => ?_
      have htend := z39_ (u t) x
      have htend_shift : Filter.Tendsto (λ N : ℕ => (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x)
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at htend ⊢
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := htend ε hε
        refine ⟨(N₀ + n.natAbs + 1), λ N hN => ?_⟩
        have hm : ∃ M : ℕ, n - (N : ℤ) = -(M : ℤ) ∧ N₀ ≤ M :=
          ⟨(N - n).toNat, by omega, by omega⟩
        obtain ⟨M, hMeq, hMge⟩ := hm
        have h1 := hN₀ M hMge
        simpa only [← hMeq] using h1
      have hle_N : ∀ N : ℕ, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x -
          (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ ≤
          ∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t := λ N => by
        rw [z46_ (by omega : n - (N : ℤ) ≤ n) (u t) x]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum λ k hk => hPdy_le_c t ht k (Finset.mem_Ioc.mp hk).2 x)
      have hle_e : ∀ N : ℕ, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ ≤
          ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ₑ +
          ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t) := λ N => by
        have htri : ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ ≤
            ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ₑ +
            ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x -
              (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ₑ := by
          have heq : (P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x =
              (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x +
              ((P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x -
                (P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x) := by ring
          conv_lhs => rw [heq]
          exact enorm_add_le _ _
        refine htri.trans (add_le_add le_rfl ?_)
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hle_N N)).trans
          (le_iSup (λ M : ℕ => ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) N)
      have htend_e1 : Filter.Tendsto (λ N : ℕ => ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ₑ)
          Filter.atTop (nhds 0) := by
        simpa only [enorm_zero] using htend_shift.enorm
      have htend_e : Filter.Tendsto (λ N : ℕ => ‖(P_leS ((2 : ℝ) ^ (n - (N : ℤ))) (by positivity) (u t) : R3 -> ℂ) x‖ₑ +
          ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t))
          Filter.atTop (nhds (0 + ⨆ M : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t))) :=
        htend_e1.add tendsto_const_nhds
      have hlim := ge_of_tendsto htend_e (Filter.Eventually.of_forall hle_e)
      simpa only [zero_add] using hlim
    have hpow := ENNReal.rpow_le_rpow hsup (by norm_num : (0 : ℝ) ≤ 4)
    refine hpow.trans ?_
    have hmono_rpow : Monotone (λ y : ℝ≥0∞ => y ^ (4 : ℝ)) := λ _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
    have hiSup_pow : (⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) =
        ⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) := by
      refine le_antisymm ?_ (iSup_le λ N => hmono_rpow (le_iSup (λ M : ℕ => ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) N))
      have hle4 : ⨆ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t) ≤
          (⨆ N : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        refine iSup_le λ N => ?_
        have h1 : (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (N : ℤ)) n, c k t)) ^ (4 : ℝ) ≤
            ⨆ M : ℕ, (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) ^ (4 : ℝ) :=
          le_iSup (λ M : ℕ => (ENNReal.ofReal (∑ k ∈ Finset.Ioc (n - (M : ℤ)) n, c k t)) ^ (4 : ℝ)) N
        have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
        exact h2
      have h3 := ENNReal.rpow_le_rpow hle4 (by norm_num : (0 : ℝ) ≤ 4)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * (4 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h3
      exact h3
    rw [hiSup_pow]
    refine iSup_mono λ N => le_of_eq ?_
    dsimp only [F]
    rw [ENNReal.ofReal_pow (Finset.sum_nonneg λ k _ => hc_nn k t),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  calc ∫⁻ t in Icc a b, (⨆ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) (u t) : R3 -> ℂ) x‖ₑ) ^ (4 : ℝ)
      ≤ ∫⁻ t in Icc a b, ⨆ N : ℕ, F N t :=
        setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ λ t ht => hpt t ht)
    _ = ⨆ N : ℕ, ∫⁻ t in Icc a b, F N t :=
        lintegral_iSup' hF_aem (ae_of_all _ λ t N₁ N₂ hN => hF_mono hN t)
    _ ≤ ENNReal.ofReal (C_4infty * η ^ 2 * A2) := by
        refine iSup_le λ N => ?_
        set m : ℤ := n - (N : ℤ)
        set S : Finset ℤ := Finset.Ioc m n
        have hcont_F : ContinuousOn (λ t : ℝ => (∑ k ∈ S, c k t) ^ 4) (Icc a b) :=
          (continuousOn_finsetSum S λ k hk => hc_cont k (Finset.mem_Ioc.mp hk).2).pow 4
        have hint_F : IntegrableOn (λ t : ℝ => (∑ k ∈ S, c k t) ^ 4) (Icc a b) volume :=
          hcont_F.integrableOn_Icc
        rw [← ofReal_integral_eq_lintegral_ofReal hint_F (ae_of_all _ λ t => by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt_12 : ∀ t ∈ Icc a b, (∑ k ∈ S, c k t) ^ 4 ≤
            12 * (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
              ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t) := λ t _ => by
          refine (z47_ S (λ k => c k t) λ k _ => hc_nn k t).trans ?_
          have hinner : ∀ k₄ ∈ S, ∀ k₃ ∈ S.filter (· ≤ k₄),
              (∑ j ∈ S.filter (· ≤ k₃), c j t) ^ 2 * c k₃ t * c k₄ t ≤
                (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
                  ((2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t)) := λ k₄ _ k₃ _ => by
            have hsum_j : ∑ j ∈ S.filter (· ≤ k₃), c j t ≤ (24 * C_inf2 * η) * (2 : ℝ) ^ ((k₃ : ℝ) / 2) := by
              have hsub : S.filter (· ≤ k₃) ⊆ Finset.Ioc m k₃ := λ j hj => by
                simp only [Finset.mem_filter, Finset.mem_Ioc, S] at hj ⊢; omega
              calc ∑ j ∈ S.filter (· ≤ k₃), c j t
                  ≤ ∑ j ∈ S.filter (· ≤ k₃), C_inf2 * (2 : ℝ) ^ ((j : ℝ) / 2) * (6 * η) :=
                    Finset.sum_le_sum λ j _ => min_le_left _ _
                _ ≤ ∑ j ∈ Finset.Ioc m k₃, C_inf2 * (2 : ℝ) ^ ((j : ℝ) / 2) * (6 * η) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub λ _ _ _ =>
                      mul_nonneg (mul_nonneg z122_ (by positivity)) (by positivity)
                _ = (6 * C_inf2 * η) * ∑ j ∈ Finset.Ioc m k₃, (2 : ℝ) ^ ((j : ℝ) / 2) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl λ j _ => by ring
                _ ≤ (6 * C_inf2 * η) * (4 * (2 : ℝ) ^ ((k₃ : ℝ) / 2)) :=
                    mul_le_mul_of_nonneg_left (z50_ m k₃) (mul_nonneg (mul_nonneg (by norm_num) z122_) hη)
                _ = (24 * C_inf2 * η) * (2 : ℝ) ^ ((k₃ : ℝ) / 2) := by ring
            have hsq : (∑ j ∈ S.filter (· ≤ k₃), c j t) ^ 2 ≤ (24 * C_inf2 * η) ^ 2 * (2 : ℝ) ^ (k₃ : ℝ) := by
              have h1 := pow_le_pow_left₀ (Finset.sum_nonneg λ _ _ => hc_nn _ _) hsum_j 2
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
                (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg z123_ (by positivity)) (hg_nn k₃ t)))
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
          have hsum_le := Finset.sum_le_sum λ k₄ hk₄ => Finset.sum_le_sum λ k₃ hk₃ => hinner k₄ hk₄ k₃ hk₃
          simp_rw [← Finset.mul_sum] at hsum_le
          have h12 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 12)
          linarith
        have hint_gg : ∀ k₃ ∈ S, ∀ k₄ ∈ S, IntegrableOn (λ t : ℝ => g k₃ t * g k₄ t) (Icc a b) volume := λ k₃ hk₃ k₄ hk₄ =>
          ((continuousOn_finsetSum _ λ j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).mul
           (continuousOn_finsetSum _ λ j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j)).integrableOn_Icc
        have hint_RHS : IntegrableOn (λ t : ℝ => 12 * (24 * C_inf2 * η) ^ 2 * C_inf6 ^ 2 *
            ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t)) (Icc a b) volume :=
          (integrable_finsetSum S λ k₄ hk₄ =>
            integrable_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
              (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _).const_mul _
        have hint_mono := setIntegral_mono_on hint_F hint_RHS measurableSet_Icc hpt_12
        rw [integral_const_mul, integral_finsetSum S λ k₄ hk₄ =>
          integrable_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
            (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _] at hint_mono
        have hsum_swap : ∑ k₄ ∈ S, ∫ t in Icc a b, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (g k₃ t * g k₄ t) =
            ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t := by
          refine Finset.sum_congr rfl λ k₄ hk₄ => ?_
          rw [integral_finsetSum (S.filter (· ≤ k₄)) λ k₃ hk₃ =>
            (hint_gg k₃ (Finset.mem_filter.mp hk₃).1 k₄ hk₄).const_mul _]
          refine Finset.sum_congr rfl λ k₃ _ => integral_const_mul _ _
        rw [hsum_swap] at hint_mono
        let an : ℤ -> ℝ := λ k => (∫ t in Icc a b, (g k t) ^ 2) ^ (1 / 2 : ℝ)
        have han_nn : ∀ k, 0 ≤ an k := λ k => Real.rpow_nonneg (integral_nonneg λ _ => sq_nonneg _) _
        have hcs : ∀ k₃ ∈ S, ∀ k₄ ∈ S, ∫ t in Icc a b, g k₃ t * g k₄ t ≤ an k₃ * an k₄ := λ k₃ hk₃ k₄ hk₄ => by
          have h2_3 : IntegrableOn (λ t : ℝ => (g k₃ t) ^ 2) (Icc a b) volume :=
            ((continuousOn_finsetSum _ λ j _ => hcont k₃ (Finset.mem_Ioc.mp hk₃).2 j).pow 2).integrableOn_Icc
          have h2_4 : IntegrableOn (λ t : ℝ => (g k₄ t) ^ 2) (Icc a b) volume :=
            ((continuousOn_finsetSum _ λ j _ => hcont k₄ (Finset.mem_Ioc.mp hk₄).2 j).pow 2).integrableOn_Icc
          by_cases h3z : an k₃ = 0
          · have hI3 : ∫ t in Icc a b, (g k₃ t) ^ 2 = 0 := by
              have hsq : an k₃ ^ 2 = ∫ t in Icc a b, (g k₃ t) ^ 2 := by
                dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]; norm_num
              rw [← hsq, h3z]; norm_num
            have hae := (integral_eq_zero_iff_of_nonneg (λ _ => sq_nonneg _) h2_3).mp hI3
            have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
              refine integral_eq_zero_of_ae ?_
              filter_upwards [hae] with t ht
              have : g k₃ t = 0 := eq_zero_of_pow_eq_zero ht
              simp [this]
            rw [hzero, h3z, zero_mul]
          · by_cases h4z : an k₄ = 0
            · have hI4 : ∫ t in Icc a b, (g k₄ t) ^ 2 = 0 := by
                have hsq : an k₄ ^ 2 = ∫ t in Icc a b, (g k₄ t) ^ 2 := by
                  dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]; norm_num
                rw [← hsq, h4z]; norm_num
              have hae := (integral_eq_zero_iff_of_nonneg (λ _ => sq_nonneg _) h2_4).mp hI4
              have hzero : ∫ t in Icc a b, g k₃ t * g k₄ t = 0 := by
                refine integral_eq_zero_of_ae ?_
                filter_upwards [hae] with t ht
                have : g k₄ t = 0 := eq_zero_of_pow_eq_zero ht
                simp [this]
              rw [hzero, h4z, mul_zero]
            · have h3p : 0 < an k₃ := lt_of_le_of_ne (han_nn k₃) (Ne.symm h3z)
              have h4p : 0 < an k₄ := lt_of_le_of_ne (han_nn k₄) (Ne.symm h4z)
              have hpt_amgm : ∀ t ∈ Icc a b, g k₃ t * g k₄ t ≤
                  (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 + (1 / 2) * (an k₃ / an k₄) * (g k₄ t) ^ 2 := λ t _ => by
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
              have hint_amgm : IntegrableOn (λ t : ℝ => (1 / 2) * (an k₄ / an k₃) * (g k₃ t) ^ 2 +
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
                      dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]; norm_num
                    have hI4 : ∫ t in Icc a b, (g k₄ t) ^ 2 = an k₄ ^ 2 := by
                      dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]; norm_num
                    rw [hI3, hI4]; field_simp [h3p.ne', h4p.ne']; ring
        have hschur : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) ≤
            (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * ∑ k ∈ S, (an k) ^ 2 := by
          have hle_schur := z86_ S (α := 1 / 2) (by norm_num) an an (λ k _ => han_nn k) (λ k _ => han_nn k)
          have hsq_half : (∑ k ∈ S, (an k) ^ 2) ^ (1 / 2 : ℝ) * (∑ k ∈ S, (an k) ^ 2) ^ (1 / 2 : ℝ) =
              ∑ k ∈ S, (an k) ^ 2 := by
            by_cases hz : ∑ k ∈ S, (an k) ^ 2 = 0
            · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
            · have hpos : 0 < ∑ k ∈ S, (an k) ^ 2 :=
                lt_of_le_of_ne (Finset.sum_nonneg λ _ _ => sq_nonneg _) (Ne.symm hz)
              rw [← Real.rpow_add hpos]; norm_num
          rw [mul_assoc, hsq_half] at hle_schur
          have hrew : ∀ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) ≤
              ∑ k₃ ∈ S, (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ := λ k₄ _ => by
            calc ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄)
                = ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ := by
                  refine Finset.sum_congr rfl λ k₃ hk₃ => ?_
                  have hle : (k₃ : ℝ) ≤ (k₄ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk₃).2
                  rw [abs_of_nonpos (sub_nonpos.mpr hle), mul_assoc]
                  congr 2; push_cast; ring
              _ ≤ ∑ k₃ ∈ S, (2 : ℝ) ^ (-(1 / 2 * |(k₃ - k₄ : ℝ)|)) * an k₃ * an k₄ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    λ _ _ _ => mul_nonneg (mul_nonneg (by positivity) (han_nn _)) (han_nn _)
          exact ((Finset.sum_le_sum hrew).trans_eq Finset.sum_comm).trans hle_schur
        have han_sum_le : ∑ k ∈ S, (an k) ^ 2 ≤ 3 * A2 := by
          have hk_bound : ∀ k ∈ S, (an k) ^ 2 ≤
              3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := λ k hk => by
            have hsq : (an k) ^ 2 = ∫ t in Icc a b, (g k t) ^ 2 := by
              dsimp only [an]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _)]; norm_num
            rw [hsq]
            have hpt3 : ∀ t ∈ Icc a b, (g k t) ^ 2 ≤
                3 * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := λ t _ => by
              dsimp only [g]
              simp only [Fin.sum_univ_three]
              have hsq6 : ∀ j : Fin 3,
                  ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 =
                    (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := λ j => by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]; norm_num
              rw [← hsq6 0, ← hsq6 1, ← hsq6 2]
              nlinarith [sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 1)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ)),
                sq_nonneg ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 2)‖ ^ 6) ^ (1 / 6 : ℝ) -
                  (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 0)‖ ^ 6) ^ (1 / 6 : ℝ))]
            have hint_j : ∀ j : Fin 3, IntegrableOn (λ t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)) (Icc a b) volume := λ j => by
              have hcont2 := (hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2
              have heq : (λ t : ℝ => ((∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2) =
                  λ t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                ext t; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]; norm_num
              rw [← heq]; exact hcont2.integrableOn_Icc
            have hint_g2 : IntegrableOn (λ t : ℝ => (g k t) ^ 2) (Icc a b) volume :=
              ((continuousOn_finsetSum _ λ j _ => hcont k (Finset.mem_Ioc.mp hk).2 j).pow 2).integrableOn_Icc
            calc ∫ t in Icc a b, (g k t) ^ 2
                ≤ ∫ t in Icc a b, 3 * ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
                  setIntegral_mono_on hint_g2 ((integrable_finsetSum Finset.univ λ j _ => hint_j j).const_mul 3) measurableSet_Icc hpt3
              _ = 3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                  rw [integral_const_mul, integral_finsetSum Finset.univ λ j _ => hint_j j]
          calc ∑ k ∈ S, (an k) ^ 2
              ≤ ∑ k ∈ S, 3 * ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
                Finset.sum_le_sum hk_bound
            _ = 3 * ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (P_dyS k (u t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ 3 * A2 := mul_le_mul_of_nonneg_left (hLTS m (by omega)) (by norm_num)
        have hstep1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
            (2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) * (3 * A2) := by
          have h1 : ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * ∫ t in Icc a b, g k₃ t * g k₄ t ≤
              ∑ k₄ ∈ S, ∑ k₃ ∈ S.filter (· ≤ k₄), (2 : ℝ) ^ (((k₃ - k₄ : ℤ) : ℝ) / 2) * (an k₃ * an k₄) :=
            Finset.sum_le_sum λ k₄ hk₄ => Finset.sum_le_sum λ k₃ hk₃ =>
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
noncomputable def C_B26 : ℝ := C_Kfat (3 / 2)
lemma z131_ : 0 ≤ C_B26 := z120_ (3 / 2)
lemma z67_ (k : ℤ) (j : Fin 3) (f g : SchwartzMap R3 ℂ) :
    |(∫ x : R3, ‖fderiv ℝ (P_dyS k f : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) -
     (∫ x : R3, ‖fderiv ℝ (P_dyS k g : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)| ≤
      C_B26 * (2 : ℝ) ^ k * (∫ x : R3, ‖fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hnorm6 : ∀ h : SchwartzMap R3 ℂ,
      (∫ x : R3, ‖(h : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) = (eLpNorm (h : R3 -> ℂ) 6 volume).toReal := λ h => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg λ _ => by positivity)]
    congr 2
    have hint : Integrable (λ x : R3 => ‖(h : R3 -> ℂ) x‖ ^ 6) volume := by
      simpa [Real.rpow_ofNat] using z11_ h (p := 6) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ x => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hsub_sch : schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) = P_dyS k (schwartzPdc j (f - g)) := by
    unfold P_dyS
    rw [z77_, z77_]
    refine SchwartzMap.ext λ x => ?_
    change (multOp (ψScaledS k) (schwartzPdc j f) : R3 -> ℂ) x - (multOp (ψScaledS k) (schwartzPdc j g) : R3 -> ℂ) x =
      (multOp (ψScaledS k) (schwartzPdc j (f - g)) : R3 -> ℂ) x
    have hlin : schwartzPdc j (f - g) = schwartzPdc j f - schwartzPdc j g := by
      refine SchwartzMap.ext λ y => ?_
      change fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 -> ℂ) y (e3 j) =
        fderiv ℝ (f : R3 -> ℂ) y (e3 j) - fderiv ℝ (g : R3 -> ℂ) y (e3 j)
      have hf := (f.smooth 2).differentiable (by norm_num) y
      have hg := (g.smooth 2).differentiable (by norm_num) y
      have heq : ((f - g : SchwartzMap R3 ℂ) : R3 -> ℂ) = (f : R3 -> ℂ) - (g : R3 -> ℂ) := rfl
      rw [heq, fderiv_sub hf hg]; rfl
    rw [hlin, z113_, z113_, z113_]
    have hKi : Integrable (fourierInv (ψScaledS k : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).integrable
    have hint_c : ∀ h : SchwartzMap R3 ℂ, Integrable (λ y : R3 => fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * (h : R3 -> ℂ) y) volume := λ h => by
      obtain ⟨C, hC⟩ := h.decay' 0 0
      have hmaj : Integrable (λ y : R3 => ‖fourierInv (ψScaledS k : R3 -> ℂ) (x - y)‖) volume :=
        (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hKi.norm
      refine (hmaj.const_mul (max C 0)).mono' ?_ (ae_of_all _ λ y => ?_)
      · have hc1 : Continuous (fourierInv (ψScaledS k : R3 -> ℂ)) := by
          rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).continuous
        exact ((hc1.comp (continuous_const.sub continuous_id)).mul h.continuous).aestronglyMeasurable
      · rw [norm_mul, mul_comm]
        have hb : ‖(h : R3 -> ℂ) y‖ ≤ max C 0 :=
          (by change ‖h.toFun y‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC y : ‖(h : R3 -> ℂ) y‖ ≤ C).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    have hrew : (λ y : R3 => fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * ((schwartzPdc j f - schwartzPdc j g : SchwartzMap R3 ℂ) : R3 -> ℂ) y) =
        λ y : R3 => fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * (schwartzPdc j f : R3 -> ℂ) y -
          fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * (schwartzPdc j g : R3 -> ℂ) y := by
      ext y; change _ * ((schwartzPdc j f : R3 -> ℂ) y - (schwartzPdc j g : R3 -> ℂ) y) = _; ring
    rw [hrew, integral_sub (hint_c _) (hint_c _)]
  have htri : |(∫ x : R3, ‖(schwartzPdc j (P_dyS k f) : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) -
      (∫ x : R3, ‖(schwartzPdc j (P_dyS k g) : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)| ≤
      (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) := by
    rw [hnorm6, hnorm6, hnorm6, abs_sub_le_iff]
    have hstep : ∀ u v : SchwartzMap R3 ℂ,
        (eLpNorm (u : R3 -> ℂ) 6 volume).toReal - (eLpNorm (v : R3 -> ℂ) 6 volume).toReal ≤
          (eLpNorm ((u - v : SchwartzMap R3 ℂ) : R3 -> ℂ) 6 volume).toReal := λ u v => by
      have h1 : eLpNorm (u : R3 -> ℂ) 6 volume ≤ eLpNorm (v : R3 -> ℂ) 6 volume + eLpNorm ((u - v : SchwartzMap R3 ℂ) : R3 -> ℂ) 6 volume := by
        have heq : (u : R3 -> ℂ) = (v : R3 -> ℂ) + ((u - v : SchwartzMap R3 ℂ) : R3 -> ℂ) := by
          ext x; change (u : R3 -> ℂ) x = (v : R3 -> ℂ) x + ((u : R3 -> ℂ) x - (v : R3 -> ℂ) x); ring
        conv_lhs => rw [heq]
        exact eLpNorm_add_le (v.memLp 6 volume).aestronglyMeasurable ((u - v).memLp 6 volume).aestronglyMeasurable (by norm_num)
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(v.memLp 6 volume).eLpNorm_ne_top, ((u - v).memLp 6 volume).eLpNorm_ne_top⟩) h1
      rw [ENNReal.toReal_add (v.memLp 6 volume).eLpNorm_ne_top ((u - v).memLp 6 volume).eLpNorm_ne_top] at hto
      linarith
    constructor
    · rw [← hsub_sch]; exact hstep _ _
    · have hneg : eLpNorm ((schwartzPdc j (P_dyS k g) - schwartzPdc j (P_dyS k f) : SchwartzMap R3 ℂ) : R3 -> ℂ) 6 volume =
          eLpNorm ((schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) : SchwartzMap R3 ℂ) : R3 -> ℂ) 6 volume := by
        have heq : ((schwartzPdc j (P_dyS k g) - schwartzPdc j (P_dyS k f) : SchwartzMap R3 ℂ) : R3 -> ℂ) =
            -(((schwartzPdc j (P_dyS k f) - schwartzPdc j (P_dyS k g) : SchwartzMap R3 ℂ) : R3 -> ℂ)) := by
          ext x; change (schwartzPdc j (P_dyS k g) : R3 -> ℂ) x - (schwartzPdc j (P_dyS k f) : R3 -> ℂ) x =
            -((schwartzPdc j (P_dyS k f) : R3 -> ℂ) x - (schwartzPdc j (P_dyS k g) : R3 -> ℂ) x); ring
        rw [heq, eLpNorm_neg]
      rw [← hsub_sch, ← hneg]; exact hstep _ _
  refine htri.trans ?_
  have hb := z32_ (p := 2) (q := 6) (r := 3 / 2) (by norm_num) (by norm_num) (by norm_num) k (schwartzPdc j (f - g))
  have h3 : (3 : ℝ) / 2 - 3 / 6 = 1 := by norm_num
  rw [h3, Real.rpow_one] at hb
  have hrew6 : (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 -> ℂ) x‖ ^ (6 : ℝ)) =
      ∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 -> ℂ) x‖ ^ 6 := by
    congr 1; ext x; exact Real.rpow_natCast _ 6
  have hL2_le : (∫ x : R3, ‖(P_dyS k (schwartzPdc j (f - g)) : R3 -> ℂ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∫ x : R3, ‖fderiv ℝ ((f - g : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) ?_ (by positivity)
    have h2eq : ∀ h : SchwartzMap R3 ℂ, ∫ x : R3, ‖(h : R3 -> ℂ) x‖ ^ (2 : ℝ) = ∫ x : R3, ‖(h : R3 -> ℂ) x‖ ^ 2 := λ h => by
      congr 1; ext x; exact Real.rpow_natCast _ 2
    rw [h2eq, z119_]
    change _ ≤ ∫ x : R3, ‖(schwartzPdc j (f - g) : R3 -> ℂ) x‖ ^ 2
    rw [z119_ (schwartzPdc j (f - g))]
    have hint_L : Integrable (λ ξ : R3 => ‖fourier (P_dyS k (schwartzPdc j (f - g)) : R3 -> ℂ) ξ‖ ^ 2) volume := by
      have := ((fourier (P_dyS k (schwartzPdc j (f - g)))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
    have hint_R : Integrable (λ ξ : R3 => ‖fourier (schwartzPdc j (f - g) : R3 -> ℂ) ξ‖ ^ 2) volume := by
      have := ((fourier (schwartzPdc j (f - g))).memLp 2 volume).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [SchwartzMap.fourier_coe, Real.rpow_two] using this
    refine integral_mono hint_L hint_R λ ξ => ?_
    rw [P_dyS, z112_, ψScaledS_eq_comp, ψSchwartz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ψBump_nonneg _), mul_pow]
    have hle1 : ψBump (((2 : ℝ) ^ k)⁻¹ • ξ) ^ 2 ≤ 1 := by
      have h0 := ψBump_nonneg (((2 : ℝ) ^ k)⁻¹ • ξ)
      have h1 := ψBump_le_one (((2 : ℝ) ^ k)⁻¹ • ξ)
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hle1
  rw [hrew6] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hL2_le (mul_nonneg z131_ (by positivity)))
end OMA.LPToolkit
namespace OMA.FLIMWeight
open MeasureTheory Set Filter Topology Real Complex Function Metric
open scoped ENNReal NNReal BigOperators ContDiff
open OMA.LPToolkit
noncomputable def pd (j : Fin 3) (f : R3 -> ℝ) (x : R3) : ℝ := fderiv ℝ f x (e3 j)
noncomputable def rEps (ε : ℝ) (z : R3) : ℝ := Real.sqrt (‖z‖ ^ 2 + ε ^ 2)
noncomputable def arKernel (J τ : ℝ) : ℝ :=
  Real.smoothTransition τ * Real.smoothTransition (J - τ)
noncomputable def ar (J Rm r : ℝ) : ℝ :=
  if r ≤ Rm then 1
  else (J - 1)⁻¹ * ∫ τ in Icc (Real.log (r / Rm)) J, arKernel J τ
noncomputable def arSmooth (J Rm r : ℝ) : ℝ :=
  (J - 1)⁻¹ * ∫ τ in (Real.log (r / Rm))..J, arKernel J τ
noncomputable def arDeriv (J Rm r : ℝ) : ℝ :=
  -(J - 1)⁻¹ * arKernel J (Real.log (r / Rm)) / r
noncomputable def ga (J Rm : ℝ) (x : R3) : R3 :=
  (ar J Rm ‖x‖ / ‖x‖) • x
noncomputable def gaEps (J Rm ε : ℝ) (z : R3) : R3 :=
  (ar J Rm (rEps ε z) / rEps ε z) • z
lemma z87_ (J : ℝ) : ContDiff ℝ ∞ (arKernel J) :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
lemma z107_ (J τ : ℝ) : 0 ≤ arKernel J τ :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma z108_ (J τ : ℝ) : arKernel J τ ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg τ
  have h2 := Real.smoothTransition.le_one τ
  have h3 := Real.smoothTransition.nonneg (J - τ)
  have h4 := Real.smoothTransition.le_one (J - τ)
  unfold arKernel; nlinarith
lemma z19_ {J τ : ℝ} (h : τ ≤ 0) : arKernel J τ = 0 := by
  unfold arKernel; rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
lemma z48_ {J τ : ℝ} (h : J ≤ τ) : arKernel J τ = 0 := by
  unfold arKernel; rw [Real.smoothTransition.zero_of_nonpos (show J - τ ≤ 0 by linarith), mul_zero]
lemma z51_ (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  by_cases h0 : x ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h0,
      Real.smoothTransition.one_of_one_le (by linarith), zero_add]
  · by_cases h1 : 1 ≤ x
    · rw [Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    · push Not at h0 h1
      have h1x : 0 < 1 - x := by linarith
      unfold Real.smoothTransition
      have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
        (add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1x)).ne'
      rw [show 1 - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
      field_simp [hden]
lemma z0_ :
    ∫ τ in Icc (0 : ℝ) 1, Real.smoothTransition τ = 1 / 2 := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hc2 : Continuous (λ τ : ℝ => Real.smoothTransition (1 - τ)) :=
    hc.comp (continuous_const.sub continuous_id)
  have h1 : ∫ τ in Icc (0 : ℝ) 1, Real.smoothTransition τ = ∫ τ in (0 : ℝ)..1, Real.smoothTransition τ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h2 : ∫ τ in (0 : ℝ)..1, Real.smoothTransition (1 - τ) = ∫ τ in (0 : ℝ)..1, Real.smoothTransition τ := by
    simpa [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (λ x => Real.smoothTransition x) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  have h3 : (∫ τ in (0 : ℝ)..1, Real.smoothTransition τ) + (∫ τ in (0 : ℝ)..1, Real.smoothTransition (1 - τ)) = 1 := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)]
    have heq : (λ τ => Real.smoothTransition τ + Real.smoothTransition (1 - τ)) = λ _ => (1 : ℝ) :=
      funext z51_
    rw [heq]; simp
  rw [h1]; linarith
lemma z33_ {J : ℝ} (hJ : 2 ≤ J) :
    ∫ τ in (0 : ℝ)..J, arKernel J τ = J - 1 := by
  have hc : Continuous (arKernel J) := (z87_ J).continuous
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 J)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 1 (J - 1)) (hc.intervalIntegrable (μ := volume) (J - 1) J)
  rw [← hs1, ← hs2]
  have hI1 : ∫ τ in (0 : ℝ)..1, arKernel J τ = 1 / 2 := by
    have heq : EqOn (arKernel J) Real.smoothTransition (uIcc 0 1) := λ τ hτ => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
      unfold arKernel; rw [Real.smoothTransition.one_of_one_le (x := J - τ) (by linarith [hτ.2]), mul_one]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_of_le (by norm_num),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, z0_]
  have hI2 : ∫ τ in (1 : ℝ)..(J - 1), arKernel J τ = J - 2 := by
    have heq : EqOn (arKernel J) (λ _ => (1 : ℝ)) (uIcc 1 (J - 1)) := λ τ hτ => by
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ J - 1)] at hτ
      unfold arKernel
      rw [Real.smoothTransition.one_of_one_le hτ.1, Real.smoothTransition.one_of_one_le (by linarith [hτ.2]), mul_one]
    rw [intervalIntegral.integral_congr heq]; simp; ring
  have hI3 : ∫ τ in (J - 1)..J, arKernel J τ = 1 / 2 := by
    have heq : EqOn (arKernel J) (λ τ => Real.smoothTransition (J - τ)) (uIcc (J - 1) J) := λ τ hτ => by
      rw [Set.uIcc_of_le (by linarith : J - 1 ≤ J)] at hτ
      unfold arKernel; rw [Real.smoothTransition.one_of_one_le (by linarith [hτ.1]), one_mul]
    rw [intervalIntegral.integral_congr heq]
    have hch := intervalIntegral.integral_comp_sub_left (λ x => Real.smoothTransition x) J (a := J - 1) (b := J)
    have hsub1 : J - (J - 1) = (1 : ℝ) := by ring
    have hsub2 : J - J = (0 : ℝ) := by ring
    rw [hsub1, hsub2] at hch
    rw [hch, intervalIntegral.integral_of_le (by norm_num),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, z0_]
  rw [hI1, hI2, hI3]; ring
lemma z114_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : 0 < r) :
    ar J Rm r = arSmooth J Rm r := by
  have hc : Continuous (arKernel J) := (z87_ J).continuous
  unfold ar arSmooth
  split_ifs with hle
  · have hlog : Real.log (r / Rm) ≤ 0 := Real.log_nonpos (div_nonneg hr.le hRm.le) ((div_le_one hRm).mpr hle)
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (Real.log (r / Rm)) 0) (hc.intervalIntegrable (μ := volume) 0 J)
    have hz : ∫ τ in (Real.log (r / Rm))..(0 : ℝ), arKernel J τ = 0 := by
      have heq : EqOn (arKernel J) (λ _ => (0 : ℝ)) (uIcc (Real.log (r / Rm)) 0) := λ τ hτ => by
        rw [Set.uIcc_of_le hlog] at hτ; exact z19_ hτ.2
      rw [intervalIntegral.integral_congr heq]; simp
    rw [← hsp, hz, zero_add, z33_ hJ, inv_mul_cancel₀ (by linarith)]
  · push_neg at hle
    by_cases hJle : Real.log (r / Rm) ≤ J
    · rw [intervalIntegral.integral_of_le hJle, MeasureTheory.integral_Icc_eq_integral_Ioc]
    · push_neg at hJle
      rw [Set.Icc_eq_empty (not_le.mpr hJle), setIntegral_empty, mul_zero]
      have hz : ∫ τ in J..(Real.log (r / Rm)), arKernel J τ = 0 := by
        have heq : EqOn (arKernel J) (λ _ => (0 : ℝ)) (uIcc J (Real.log (r / Rm))) := λ τ hτ => by
          rw [Set.uIcc_of_le hJle.le] at hτ; exact z48_ hτ.1
        rw [intervalIntegral.integral_congr heq]; simp
      rw [intervalIntegral.integral_symm, hz, neg_zero, mul_zero]
lemma ar_nonneg {J Rm : ℝ} (hJ : 2 ≤ J) (r : ℝ) : 0 ≤ ar J Rm r := by
  unfold ar
  split_ifs
  · norm_num
  · exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (setIntegral_nonneg measurableSet_Icc λ τ _ => z107_ J τ)
lemma ar_le_one {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (r : ℝ) : ar J Rm r ≤ 1 := by
  unfold ar
  split_ifs with hr
  · exact le_rfl
  · push_neg at hr
    have hlog : 0 ≤ Real.log (r / Rm) := Real.log_nonneg ((one_le_div hRm).mpr hr.le)
    have hsub : Icc (Real.log (r / Rm)) J ⊆ Icc 0 J := Icc_subset_Icc_left hlog
    have hc : Continuous (arKernel J) := (z87_ J).continuous
    have hmono : ∫ τ in Icc (Real.log (r / Rm)) J, arKernel J τ ≤ ∫ τ in Icc (0 : ℝ) J, arKernel J τ :=
      setIntegral_mono_set hc.integrableOn_Icc (Eventually.of_forall λ _ => z107_ J _) hsub.eventuallyLE
    have hfull : ∫ τ in Icc (0 : ℝ) J, arKernel J τ = J - 1 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        z33_ hJ]
    rw [hfull] at hmono
    have hJ1 : 0 < J - 1 := by linarith
    calc (J - 1)⁻¹ * ∫ τ in Icc (Real.log (r / Rm)) J, arKernel J τ
        ≤ (J - 1)⁻¹ * (J - 1) := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hJ1.le)
      _ = 1 := inv_mul_cancel₀ hJ1.ne'
lemma z96_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : Real.exp J * Rm ≤ r) :
    ar J Rm r = 0 := by
  have hgt : Rm < r := by
    have he : 1 < Real.exp J := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith
  unfold ar; rw [if_neg (not_le.mpr hgt)]
  have hlog : J ≤ Real.log (r / Rm) := by
    rw [Real.le_log_iff_exp_le (div_pos (hRm.trans hgt) hRm), le_div_iff₀ hRm]
    exact hr
  rcases hlog.eq_or_lt with heq | hlt
  · rw [← heq, Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure, mul_zero]
  · rw [Set.Icc_eq_empty (not_le.mpr hlt), setIntegral_empty, mul_zero]
lemma z124_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hr : 0 < r) :
    HasDerivAt (ar J Rm) (arDeriv J Rm r) r := by
  have heq : ar J Rm =ᶠ[𝓝 r] arSmooth J Rm := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact z114_ hJ hRm hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlog_d : HasDerivAt (λ s : ℝ => Real.log (s / Rm)) (r⁻¹) r := by
    have h1 : HasDerivAt (λ s : ℝ => s / Rm) (1 / Rm) r := (hasDerivAt_id r).div_const Rm
    have h2 := h1.log (div_pos hr hRm).ne'
    convert h2 using 1
    field_simp [hRm.ne', hr.ne']
  have hint_d : HasDerivAt (λ u : ℝ => ∫ τ in u..J, arKernel J τ) (-arKernel J (Real.log (r / Rm))) (Real.log (r / Rm)) := by
    have hrev : (λ u : ℝ => ∫ τ in u..J, arKernel J τ) = λ u => -(∫ τ in J..u, arKernel J τ) :=
      funext λ u => intervalIntegral.integral_symm J u
    rw [hrev]
    exact (intervalIntegral.integral_hasDerivAt_right
      ((z87_ J).continuous.intervalIntegrable J (Real.log (r / Rm)))
      ((z87_ J).continuous.stronglyMeasurableAtFilter volume (𝓝 _))
      (z87_ J).continuous.continuousAt).neg
  have hcomp := (hint_d.comp r hlog_d).const_mul (J - 1)⁻¹
  have heq_d : (J - 1)⁻¹ * (-arKernel J (Real.log (r / Rm)) * r⁻¹) = arDeriv J Rm r := by
    unfold arDeriv; ring
  rwa [heq_d] at hcomp
lemma z115_ {J Rm r : ℝ} (hJ : 2 ≤ J) (hr : 0 < r) :
    |arDeriv J Rm r| ≤ (J - 1)⁻¹ / r := by
  unfold arDeriv
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith)),
    abs_of_nonneg (z107_ J _), abs_of_pos hr]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith)) (z108_ J _)) hr.le
lemma rEps_pos {ε : ℝ} (hε : 0 < ε) (z : R3) : 0 < rEps ε z :=
  Real.sqrt_pos.mpr (by positivity)
lemma z132_ (ε : ℝ) (z : R3) : ‖z‖ ≤ rEps ε z := by
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
lemma z140_ {ε : ℝ} (hε : 0 ≤ ε) (z : R3) : ε ≤ rEps ε z := by
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
    _ ≤ Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z‖])
lemma z88_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (z : R3) :
    ‖gaEps J Rm ε z‖ ≤ 1 := by
  unfold gaEps
  have hr : 0 < rEps ε z := rEps_pos hε z
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ar_nonneg hJ _) hr.le), div_mul_eq_mul_div]
  rw [div_le_one hr]
  calc ar J Rm (rEps ε z) * ‖z‖ ≤ 1 * rEps ε z :=
        mul_le_mul (ar_le_one hJ hRm _) (z132_ ε z) (norm_nonneg z) zero_le_one
    _ = rEps ε z := one_mul _
lemma z68_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) {z : R3}
    (hz : Real.exp J * Rm ≤ ‖z‖) : gaEps J Rm ε z = 0 := by
  unfold gaEps
  rw [z96_ hJ hRm (hz.trans (z132_ ε z)), zero_div, zero_smul]
lemma z89_ {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (z : R3) : |z.ofLp j| ≤ rEps ε z := by
  have h1 : |z.ofLp j| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z j; rwa [Real.norm_eq_abs] at this
  exact h1.trans (z132_ ε z)
lemma z125_ {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rEps ε) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt λ z => ne_of_gt (by positivity)
lemma pd_coord (j k : Fin 3) (z : R3) :
    pd k (λ y : R3 => y.ofLp j) z = if j = k then (1 : ℝ) else 0 := by
  have hclm : HasFDerivAt (λ y : R3 => y.ofLp j) (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).hasFDerivAt
  change fderiv ℝ (λ y : R3 => y.ofLp j) z (e3 k) = _
  rw [hclm.fderiv]
  change (e3 k).ofLp j = if j = k then (1 : ℝ) else 0
  simp [e3, PiLp.single_apply]
lemma pd_rEps {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (z : R3) :
    pd j (rEps ε) z = z.ofLp j / rEps ε z := by
  have hnorm_inner : (λ y : R3 => ‖y‖ ^ 2 + ε ^ 2) =
      (λ t => inner ℝ (id t) (id t)) + λ _ => ε ^ 2 := by
    ext y; simp [real_inner_self_eq_norm_sq]
  have hsq_d : HasFDerivAt (λ y : R3 => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ z) z := by
    have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).add (hasFDerivAt_const (ε ^ 2) z)
    have hdiff : DifferentiableAt ℝ (λ y : R3 => ‖y‖ ^ 2 + ε ^ 2) z := by
      rw [hnorm_inner]; exact h1.differentiableAt
    have hfder : fderiv ℝ (λ y : R3 => ‖y‖ ^ 2 + ε ^ 2) z = 2 • innerSL ℝ z := by
      rw [hnorm_inner, h1.fderiv]; ext v
      simp [two_smul, innerSL_apply_apply, real_inner_comm]
    exact hfder ▸ hdiff.hasFDerivAt
  have hsqrt_d : HasFDerivAt (rEps ε)
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2 + ε ^ 2))) • (2 • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt (ne_of_gt (by positivity : 0 < ‖z‖ ^ 2 + ε ^ 2))).comp_hasFDerivAt z hsq_d
  change fderiv ℝ (rEps ε) z (e3 j) = _
  rw [hsqrt_d.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hinner : inner ℝ z (e3 j) = z.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [e3, dotProduct, star_trivial, EuclideanSpace.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hinner]; unfold rEps
  have hr : 0 < Real.sqrt (‖z‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp; ring
lemma z90_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) :
    ContDiffOn ℝ 1 (ar J Rm) (Ioi 0) := by
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (ar J Rm) (arDeriv J Rm r) r :=
    λ r hr => z124_ hJ hRm hr
  have hcont : ContinuousOn (arDeriv J Rm) (Ioi 0) := by
    unfold arDeriv
    have hlog : ContinuousOn (λ r : ℝ => Real.log (r / Rm)) (Ioi 0) :=
      (continuousOn_id.div_const Rm).log λ r hr => (div_pos hr hRm).ne'
    exact (continuousOn_const.mul ((z87_ J).continuous.comp_continuousOn hlog)).div
      continuousOn_id λ r hr => ne_of_gt hr
  refine contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0) |>.mpr ?_
  refine ⟨λ r hr => (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
  refine hcont.congr λ r hr => ?_
  exact (hd r hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 r hr)
lemma z58_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (k : Fin 3) :
    ContDiff ℝ 1 (λ z : R3 => (gaEps J Rm ε z).ofLp k) := by
  have heq : (λ z : R3 => (gaEps J Rm ε z).ofLp k) =
      λ z => (ar J Rm (rEps ε z) / rEps ε z) * z.ofLp k := by
    ext z; rfl
  rw [heq]
  have hr_cd : ContDiff ℝ 1 (rEps ε) := (z125_ hε).of_le (by simp)
  have har_cd : ContDiff ℝ 1 (λ z : R3 => ar J Rm (rEps ε z)) :=
    (z90_ hJ hRm).comp_contDiff hr_cd (λ z => rEps_pos hε z)
  exact (har_cd.div hr_cd λ z => (rEps_pos hε z).ne').mul
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
lemma z116_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (j k : Fin 3) (z : R3) :
    pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z =
      ar J Rm (rEps ε z) * ((if k = j then (1 : ℝ) else 0) / rEps ε z -
        z.ofLp k * z.ofLp j / rEps ε z ^ 3) +
      arDeriv J Rm (rEps ε z) * (z.ofLp k * z.ofLp j / rEps ε z ^ 2) := by
  have hr_pos : 0 < rEps ε z := rEps_pos hε z
  have hr_d : DifferentiableAt ℝ (rEps ε) z := ((z125_ hε).differentiable (by simp)) z
  have har_d : DifferentiableAt ℝ (λ y : R3 => ar J Rm (rEps ε y)) z :=
    (z124_ hJ hRm hr_pos).differentiableAt.comp z hr_d
  have hinv := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt z hr_d.hasFDerivAt
  have hdiv := har_d.hasFDerivAt.mul hinv
  have hz_d : DifferentiableAt ℝ (λ y : R3 => y.ofLp k) z :=
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).differentiableAt
  have heq : (λ y : R3 => (gaEps J Rm ε y).ofLp k) =
      λ y => (ar J Rm (rEps ε y) * (rEps ε y)⁻¹) * y.ofLp k := by
    ext y; simp [gaEps, div_eq_mul_inv]
  rw [heq]
  have hmul := hdiv.mul hz_d.hasFDerivAt
  have har_fd : fderiv ℝ (λ y : R3 => ar J Rm (rEps ε y)) z (e3 j) =
      arDeriv J Rm (rEps ε z) * (z.ofLp j / rEps ε z) := by
    have hcomp := (z124_ hJ hRm hr_pos).comp_hasFDerivAt z hr_d.hasFDerivAt
    change fderiv ℝ (ar J Rm ∘ rEps ε) z (e3 j) = _
    rw [hcomp.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    change arDeriv J Rm (rEps ε z) * pd j (rEps ε) z = _
    rw [pd_rEps hε j z]
  change fderiv ℝ ((λ y : R3 => ar J Rm (rEps ε y)) * ((λ y => y⁻¹) ∘ rEps ε) * λ y => y.ofLp k) z (e3 j) = _
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
  change (ar J Rm (rEps ε z) * (rEps ε z)⁻¹) * pd j (λ y : R3 => y.ofLp k) z +
    z.ofLp k * (ar J Rm (rEps ε z) * (-(rEps ε z ^ 2)⁻¹ * pd j (rEps ε) z) +
      (rEps ε z)⁻¹ * fderiv ℝ (λ y : R3 => ar J Rm (rEps ε y)) z (e3 j)) = _
  rw [pd_coord k j z, har_fd, pd_rEps hε j z]
  field_simp [hr_pos.ne']; ring
lemma z52_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (j k : Fin 3) (z : R3) :
    |pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z| ≤ 3 / rEps ε z := by
  rw [z116_ hJ hRm hε j k z]
  have hr : 0 < rEps ε z := rEps_pos hε z
  have har0 : 0 ≤ ar J Rm (rEps ε z) := ar_nonneg hJ _
  have har1 : ar J Rm (rEps ε z) ≤ 1 := ar_le_one hJ hRm _
  have hzk : |z.ofLp k| ≤ rEps ε z := z89_ hε k z
  have hzj : |z.ofLp j| ≤ rEps ε z := z89_ hε j z
  have hprod : |z.ofLp k * z.ofLp j| ≤ rEps ε z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hzk hzj (abs_nonneg _) hr.le
  have h1 : |ar J Rm (rEps ε z) * ((if k = j then (1 : ℝ) else 0) / rEps ε z -
      z.ofLp k * z.ofLp j / rEps ε z ^ 3)| ≤ 2 / rEps ε z := by
    rw [abs_mul, abs_of_nonneg har0]
    have hbr : |(if k = j then (1 : ℝ) else 0) / rEps ε z - z.ofLp k * z.ofLp j / rEps ε z ^ 3| ≤ 2 / rEps ε z := by
      refine (abs_sub _ _).trans ?_
      have ha : |(if k = j then (1 : ℝ) else 0) / rEps ε z| ≤ 1 / rEps ε z := by
        split_ifs <;> simp [abs_of_pos hr, hr.le]
      have hb : |z.ofLp k * z.ofLp j / rEps ε z ^ 3| ≤ 1 / rEps ε z := by
        rw [abs_div, abs_of_pos (pow_pos hr 3)]
        rw [div_le_div_iff₀ (pow_pos hr 3) hr]
        nlinarith [hprod]
      have h2eq : 1 / rEps ε z + 1 / rEps ε z = 2 / rEps ε z := by ring
      linarith
    calc ar J Rm (rEps ε z) * _ ≤ 1 * (2 / rEps ε z) := mul_le_mul har1 hbr (abs_nonneg _) zero_le_one
      _ = 2 / rEps ε z := one_mul _
  have h2 : |arDeriv J Rm (rEps ε z) * (z.ofLp k * z.ofLp j / rEps ε z ^ 2)| ≤ 1 / rEps ε z := by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hr 2)]
    have hq : |z.ofLp k * z.ofLp j| / rEps ε z ^ 2 ≤ 1 := (div_le_one (pow_pos hr 2)).mpr hprod
    have hd : |arDeriv J Rm (rEps ε z)| ≤ 1 / rEps ε z :=
      (z115_ hJ hr).trans (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) hr.le)
    calc |arDeriv J Rm (rEps ε z)| * (|z.ofLp k * z.ofLp j| / rEps ε z ^ 2)
        ≤ (1 / rEps ε z) * 1 := mul_le_mul hd hq (div_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity)
      _ = 1 / rEps ε z := mul_one _
  calc |ar J Rm (rEps ε z) * _ + arDeriv J Rm (rEps ε z) * _|
      ≤ _ + _ := abs_add_le _ _
    _ ≤ 2 / rEps ε z + 1 / rEps ε z := add_le_add h1 h2
    _ = 3 / rEps ε z := by ring
lemma z69_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (k : Fin 3) {z : R3} (hz : z ≠ 0) :
    Tendsto (λ n : ℕ => (gaEps J Rm ((n : ℝ) + 1)⁻¹ z).ofLp k) atTop (𝓝 ((ga J Rm z).ofLp k)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : Tendsto (λ n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_lim : Tendsto (λ n : ℕ => rEps ((n : ℝ) + 1)⁻¹ z) atTop (𝓝 ‖z‖) := by
    have hsq : Tendsto (λ n : ℕ => ‖z‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (h1.pow 2)
    simpa only [Function.comp_def, rEps, Real.sqrt_sq (norm_nonneg z), zero_pow two_ne_zero, add_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have har_c : ContinuousAt (ar J Rm) ‖z‖ :=
    (z90_ hJ hRm).continuousOn.continuousAt (isOpen_Ioi.mem_nhds hzn)
  have hdiv : Tendsto (λ n : ℕ => ar J Rm (rEps ((n : ℝ) + 1)⁻¹ z) / rEps ((n : ℝ) + 1)⁻¹ z)
      atTop (𝓝 (ar J Rm ‖z‖ / ‖z‖)) :=
    (har_c.tendsto.comp hr_lim).div hr_lim hzn.ne'
  simpa [gaEps, ga] using hdiv.mul_const (z.ofLp k)
lemma z40_ {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : R3) r)).toReal ≤ (2 * r) ^ 3 := by
  have hsub : Metric.closedBall (0 : R3) r ⊆
      (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _ : Fin 3 => Icc (-r) r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨x.ofLp, ?_, rfl⟩
    intro i _
    have hi : |x.ofLp i| ≤ r := by
      have := PiLp.norm_apply_le x i; rw [Real.norm_eq_abs] at this; exact this.trans hx
    exact abs_le.mp hi
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hvol_box : volume ((MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _ : Fin 3 => Icc (-r) r)) =
      ENNReal.ofReal ((2 * r) ^ 3) := by
    have himg : (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)) '' (Set.univ.pi λ _ : Fin 3 => Icc (-r) r) =
        (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm ⁻¹' (Set.univ.pi λ _ : Fin 3 => Icc (-r) r) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    rw [himg, hmp.measure_preimage (MeasurableSet.univ_pi λ _ => measurableSet_Icc).nullMeasurableSet]
    change Measure.pi (λ _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi λ _ : Fin 3 => Icc (-r) r) = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hle : volume (Metric.closedBall (0 : R3) r) ≤ ENNReal.ofReal ((2 * r) ^ 3) :=
    (measure_mono hsub).trans_eq hvol_box
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (by positivity))
lemma z2_ {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∫ z in Metric.closedBall (0 : R3) R, (1 / rEps ε z) ^ 2 ≤ 64 * R := by
  have hcont : Continuous (λ z : R3 => (1 / rEps ε z) ^ 2) :=
    (continuous_const.div (z125_ hε).continuous λ z => (rEps_pos hε z).ne').pow 2
  have hint : IntegrableOn (λ z : R3 => (1 / rEps ε z) ^ 2) (Metric.closedBall (0 : R3) R) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hle_sum : ∫⁻ z in Metric.closedBall (0 : R3) R, ENNReal.ofReal ((1 / rEps ε z) ^ 2) ≤
      ENNReal.ofReal (64 * R) := by
    let A : ℕ -> Set R3 := λ m => {z : R3 | R / 2 ^ (m + 1) < ‖z‖ ∧ ‖z‖ ≤ R / 2 ^ m}
    have hAm : ∀ m, MeasurableSet (A m) := λ m =>
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hcov : Metric.closedBall (0 : R3) R \ {(0 : R3)} ⊆ ⋃ m : ℕ, A m := by
      intro z ⟨hzb, hz0⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hzb
      have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (by simpa using hz0)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, R / 2 ^ (m + 1) < ‖z‖ ∧ ‖z‖ ≤ R / 2 ^ m := by
        have hex : ∃ m : ℕ, R / 2 ^ (m + 1) < ‖z‖ := by
          obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖z‖)
          refine ⟨m, ?_⟩
          have h2m : (m : ℝ) < 2 ^ (m + 1) := by
            have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
            have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
            linarith [show (0 : ℝ) < 2 ^ m by positivity]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (m + 1))]
          have hdiv := (div_lt_iff₀ hzp).mp hm
          nlinarith
        classical
        let m := Nat.find hex
        have hm1 : R / 2 ^ (m + 1) < ‖z‖ := Nat.find_spec hex
        have hm2 : ‖z‖ ≤ R / 2 ^ m := by
          rcases hm_eq : m with _ | k
          · simpa using hzb
          · have hlt : k < Nat.find hex := by change k < m; omega
            have hnot := Nat.find_min hex hlt
            push Not at hnot; exact hnot
        exact ⟨m, hm1, hm2⟩
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    have hzero : volume ({(0 : R3)} : Set R3) = 0 := measure_singleton (0 : R3)
    have hdiff_eq : ∫⁻ z in Metric.closedBall (0 : R3) R, ENNReal.ofReal ((1 / rEps ε z) ^ 2) =
        ∫⁻ z in Metric.closedBall (0 : R3) R \ {(0 : R3)}, ENNReal.ofReal ((1 / rEps ε z) ^ 2) := by
      refine (setLIntegral_congr ?_).symm
      exact MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero)
    rw [hdiff_eq]
    calc ∫⁻ z in Metric.closedBall (0 : R3) R \ {(0 : R3)}, ENNReal.ofReal ((1 / rEps ε z) ^ 2)
        ≤ ∫⁻ z in ⋃ m : ℕ, A m, ENNReal.ofReal ((1 / rEps ε z) ^ 2) := lintegral_mono_set hcov
      _ ≤ ∑' m : ℕ, ∫⁻ z in A m, ENNReal.ofReal ((1 / rEps ε z) ^ 2) := lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (32 * R * (1 / 2 : ℝ) ^ m) := by
          refine ENNReal.tsum_le_tsum λ m => ?_
          have hpt : ∀ z ∈ A m, ENNReal.ofReal ((1 / rEps ε z) ^ 2) ≤
              ENNReal.ofReal ((2 ^ (m + 1) / R) ^ 2) := λ z hz => by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : R / 2 ^ (m + 1) ≤ rEps ε z := hz.1.le.trans (z132_ ε z)
            have h2 : 1 / rEps ε z ≤ 2 ^ (m + 1) / R := by
              rw [one_div, ← inv_div]
              exact inv_anti₀ (by positivity) h1
            exact pow_le_pow_left₀ (div_nonneg zero_le_one (rEps_pos hε z).le) h2 2
          calc ∫⁻ z in A m, ENNReal.ofReal ((1 / rEps ε z) ^ 2)
              ≤ ∫⁻ _z in A m, ENNReal.ofReal ((2 ^ (m + 1) / R) ^ 2) :=
                setLIntegral_mono' (hAm m) hpt
            _ = ENNReal.ofReal ((2 ^ (m + 1) / R) ^ 2) * volume (A m) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal ((2 ^ (m + 1) / R) ^ 2) * volume (Metric.closedBall (0 : R3) (R / 2 ^ m)) :=
                mul_le_mul' le_rfl (measure_mono λ z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
            _ ≤ ENNReal.ofReal ((2 ^ (m + 1) / R) ^ 2) * ENNReal.ofReal ((2 * (R / 2 ^ m)) ^ 3) := by
                refine mul_le_mul' le_rfl ?_
                have hfin : volume (Metric.closedBall (0 : R3) (R / 2 ^ m)) ≠ ⊤ :=
                  measure_closedBall_lt_top.ne
                rw [← ENNReal.ofReal_toReal hfin]
                exact ENNReal.ofReal_le_ofReal (z40_ (by positivity))
            _ = ENNReal.ofReal (32 * R * (1 / 2 : ℝ) ^ m) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [one_div, inv_pow]; field_simp; ring
      _ = ENNReal.ofReal (64 * R) := by
          have hsum : Summable (λ m : ℕ => 32 * R * (1 / 2 : ℝ) ^ m) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (λ m => by positivity) hsum,
            tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall λ _ => sq_nonneg _)] at hle_sum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_sum
lemma z13_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (j k : Fin 3) :
    ∫ z : R3, (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2 ≤ 576 * (Real.exp J * Rm) := by
  set R : ℝ := Real.exp J * Rm
  have hR : 0 < R := by positivity
  have hcont : Continuous (λ z : R3 => (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2) := by
    have hcd := z58_ hJ hRm hε k
    have hfd : Continuous (λ z : R3 => fderiv ℝ (λ y : R3 => (gaEps J Rm ε y).ofLp k) z (e3 j)) :=
      (hcd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact hfd.pow 2
  have hzero_out : ∀ z : R3, R < ‖z‖ -> pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z = 0 := by
    intro z hz
    have hev : (λ y : R3 => (gaEps J Rm ε y).ofLp k) =ᶠ[𝓝 z] λ _ => (0 : ℝ) := by
      have hop : IsOpen {y : R3 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hop.mem_nhds hz] with y hy
      rw [z68_ hJ hRm hy.le]; rfl
    change fderiv ℝ _ z (e3 j) = 0
    rw [hev.fderiv_eq]; simp
  have hsupp : HasCompactSupport (λ z : R3 => (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R) ?_
    intro z hz; rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt; exact hz (by rw [hzero_out z hgt]; norm_num)
  have hint_all : Integrable (λ z : R3 => (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2) volume :=
    hcont.integrable_of_hasCompactSupport hsupp
  have heq_set : ∫ z : R3, (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2 =
      ∫ z in Metric.closedBall (0 : R3) R, (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    rw [hzero_out z hz]; norm_num
  rw [heq_set]
  have hrhs_int : IntegrableOn (λ z : R3 => 9 * (1 / rEps ε z) ^ 2) (Metric.closedBall (0 : R3) R) volume :=
    (((continuous_const.div (z125_ hε).continuous λ z => (rEps_pos hε z).ne').pow 2).const_mul 9).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  calc ∫ z in Metric.closedBall (0 : R3) R, (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2
      ≤ ∫ z in Metric.closedBall (0 : R3) R, 9 * (1 / rEps ε z) ^ 2 := by
        refine setIntegral_mono_on hint_all.integrableOn hrhs_int measurableSet_closedBall λ z _ => ?_
        have habs := z52_ hJ hRm hε j k z
        have hsq : (pd j (λ y : R3 => (gaEps J Rm ε y).ofLp k) z) ^ 2 ≤ (3 / rEps ε z) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have heq9 : (3 / rEps ε z) ^ 2 = 9 * (1 / rEps ε z) ^ 2 := by ring
        linarith
    _ = 9 * ∫ z in Metric.closedBall (0 : R3) R, (1 / rEps ε z) ^ 2 := integral_const_mul _ _
    _ ≤ 9 * (64 * R) := mul_le_mul_of_nonneg_left (z2_ hR hε) (by norm_num)
    _ = 576 * R := by ring
end OMA.FLIMWeight
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma z53_ {l : ℝ} (s : LocalSchwartzSolution l)
    {v : C(ℝ, R3 →₂[volume] (R3 →L[ℝ] ℂ))}
    (hv : ∀ t ∈ Icc (-l) l, ∀ᵐ x, fderiv ℝ (s.u t) x = v t x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-l) l) (ht₂ : t₂ ∈ Icc (-l) l)
    {f₁ f₂ : SchwartzMap R3 ℂ} (hf₁ : s.u t₁ = (f₁ : R3 -> ℂ)) (hf₂ : s.u t₂ = (f₂ : R3 -> ℂ)) (j : Fin 3) :
    ∫ x : R3, ‖fderiv ℝ ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ dist (v t₁) (v t₂) ^ 2 := by
  have h1 := OMA.Energy3D.z105_ s hv ht₁ ht₂ j
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) h1
  congr 1; ext x
  have heq : ((f₁ - f₂ : SchwartzMap R3 ℂ) : R3 -> ℂ) = (f₁ : R3 -> ℂ) - (f₂ : R3 -> ℂ) := rfl
  rw [heq, fderiv_sub ((f₁.smooth 2).differentiable (by norm_num) x) ((f₂.smooth 2).differentiable (by norm_num) x)]
  simp only [ContinuousLinearMap.sub_apply, OMA.Energy3D.pdc, hf₁, hf₂]; rfl
lemma z109_ {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_leS M hM f : R3 -> ℂ) x + (P_gtS M hM f : R3 -> ℂ) x = (f : R3 -> ℂ) x := by
  unfold P_gtS
  change (P_leS M hM f : R3 -> ℂ) x + ((f : R3 -> ℂ) x - (P_leS M hM f : R3 -> ℂ) x) = (f : R3 -> ℂ) x
  ring
lemma z70_ {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_gtS M hM f : R3 -> ℂ) x =
      fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ) x := by
  unfold P_gtS
  change (f : R3 -> ℂ) x - (P_leS M hM f : R3 -> ℂ) x = _
  have hf_inv : (f : R3 -> ℂ) x = fourierInv (fourier (f : R3 -> ℂ)) x := by
    have hfi : Integrable (fourier (f : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    exact (congrFun (f.continuous.fourierInv_fourier_eq f.integrable hfi) x).symm
  rw [hf_inv, P_leS, z146_]
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  have hint1 : Integrable (λ ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * fourier (f : R3 -> ℂ) ξ) volume := by
    have hfi : Integrable (fourier (f : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    refine hfi.norm.mono' ?_ (ae_of_all _ λ ξ => ?_)
    · have hc : Continuous (fourier (f : R3 -> ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul hc).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul]
  have hint2 : Integrable (λ ξ : R3 => (Real.fourierChar (inner ℝ ξ x) : ℂ) * ((φScaledS M hM : R3 -> ℂ) ξ * fourier (f : R3 -> ℂ) ξ)) volume := by
    have hfi : Integrable (fourier (f : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable
    refine hfi.norm.mono' ?_ (ae_of_all _ λ ξ => ?_)
    · have hc : Continuous (fourier (f : R3 -> ℂ)) := by
        rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
      exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (continuous_id.inner continuous_const)).mul
        ((φScaledS M hM).continuous.mul hc)).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, φScaledS_apply, Complex.norm_real,
        Real.norm_of_nonneg (φBump_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (φBump_le_one _)
  rw [← integral_sub hint1 hint2]
  congr 1; ext ξ
  rw [φScaledS_apply]; unfold φBump; push_cast; ring
lemma z71_ (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_dyS k f : R3 -> ℂ) x =
      fourierInv (λ ξ : R3 =>
        ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
          Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (f : R3 -> ℂ) ξ) x := by
  rw [P_dyS, z146_]
  refine congr_arg (λ g : R3 -> ℂ => fourierInv g x) ?_
  ext ξ; rw [ψScaledS_apply]; unfold φBump; rfl
lemma z20_ {a b : ℝ} {F : ℝ -> R3 -> ℂ}
    (hF4 : ∀ t ∈ Icc a b, MemLp (F t) 4 volume)
    (htend : ∀ t₀ ∈ Icc a b, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Icc a b, |t - t₀| < δ →
      (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) < ε) :
    ContinuousOn (λ t : ℝ => ∫ x : R3, ‖F t x‖ ^ 4) (Icc a b) := by
  have hnorm4 : ∀ t ∈ Icc a b, (∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ) = (eLpNorm (F t) 4 volume).toReal := λ t ht => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg λ _ => by positivity)]
    congr 2
    have hint : Integrable (λ x : R3 => ‖F t x‖ ^ 4) volume := by
      simpa [Real.rpow_ofNat] using (hF4 t ht).integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ λ _ => by positivity)]
    refine lintegral_congr λ x => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hcont_r : ContinuousOn (λ t : ℝ => (∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ)) (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hclose⟩ := htend t₀ ht₀ ε hε
    refine ⟨δ, hδ, λ t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have htri : |(∫ x : R3, ‖F t x‖ ^ 4) ^ (1 / 4 : ℝ) - (∫ x : R3, ‖F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ)| ≤
        (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) := by
      have hsub_mem : MemLp (F t - F t₀) 4 volume := (hF4 t ht).sub (hF4 t₀ ht₀)
      have hsub_eq : (∫ x : R3, ‖F t x - F t₀ x‖ ^ 4) ^ (1 / 4 : ℝ) = (eLpNorm (F t - F t₀) 4 volume).toReal := by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_ofReal (integral_nonneg λ _ => by positivity)]
        congr 2
        have hint : Integrable (λ x : R3 => ‖F t x - F t₀ x‖ ^ 4) volume := by
          simpa [Real.rpow_ofNat, Pi.sub_apply] using hsub_mem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ λ _ => by positivity)]
        refine lintegral_congr λ x => by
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
  refine hpow4.congr λ t _ => ?_
  dsimp only [Pi.pow_apply]; symm
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]; norm_num
lemma z141_ {h : R3 -> ℂ} (hm : AEStronglyMeasurable h volume)
    (h2 : Integrable (λ x : R3 => ‖h x‖ ^ 2) volume)
    (h6 : Integrable (λ x : R3 => ‖h x‖ ^ 6) volume) :
    ∫ x : R3, ‖h x‖ ^ 4 ≤ (∫ x : R3, ‖h x‖ ^ 2) ^ (1 / 2 : ℝ) * (∫ x : R3, ‖h x‖ ^ 6) ^ (1 / 2 : ℝ) := by
  have h4_int : Integrable (λ x : R3 => ‖h x‖ ^ 4) volume := by
    refine ((h2.add h6).const_mul (1 / 2)).mono' (hm.norm.pow 4) (ae_of_all _ λ x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖h x‖ - ‖h x‖ ^ 3)]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _)
    (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _))]
  rw [ofReal_integral_eq_lintegral_ofReal h4_int (ae_of_all _ λ _ => by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity),
    ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ λ _ => by positivity),
    ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ λ _ => by positivity)]
  have h2c : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2c (hm.enorm) (hm.enorm.pow_const (3 : ℝ))
  have hL : ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 4) = ∫⁻ x : R3, ‖h x‖ₑ * ‖h x‖ₑ ^ (3 : ℝ) := by
    refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast _ 4,
      show ((4 : ℕ) : ℝ) = 4 by norm_num]
    conv_rhs => lhs; rw [← ENNReal.rpow_one ‖h x‖ₑ]
    rw [← ENNReal.rpow_add_of_nonneg (x := ‖h x‖ₑ) 1 3 (by norm_num) (by norm_num)]; norm_num
  have hR1 : ∫⁻ x : R3, ‖h x‖ₑ ^ (2 : ℝ) = ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 2) := by
    refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hR2 : ∫⁻ x : R3, (‖h x‖ₑ ^ (3 : ℝ)) ^ (2 : ℝ) = ∫⁻ x : R3, ENNReal.ofReal (‖h x‖ ^ 6) := by
    refine lintegral_congr λ x => ?_
    rw [← ENNReal.rpow_mul, show (3 : ℝ) * 2 = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [Pi.mul_apply] at hH
  rw [hL, ← hR1, ← hR2]
  exact hH
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma z1_ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α -> ℝ} (hf0 : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0)]
  · rw [integral_undef hf, ENNReal.ofReal_zero]; exact bot_le
lemma z15_ (g : SchwartzMap R3 ℂ) :
    fourierInv (fourier g : SchwartzMap R3 ℂ) = g :=
  FourierTransform.fourierInv_fourier_eq g
lemma z49_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (k : Fin 3) (z : R3) : |(gaEps J Rm ε z).ofLp k| ≤ 1 := by
  have h1 : |(gaEps J Rm ε z).ofLp k| ≤ ‖gaEps J Rm ε z‖ := by
    have := PiLp.norm_apply_le (gaEps J Rm ε z) k; rwa [Real.norm_eq_abs] at this
  exact h1.trans (z88_ hJ hRm hε z)
lemma z4_ {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α -> ℝ) :
    ENNReal.ofReal |∫ a, f a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |f a| ∂μ := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (z1_ λ _ => abs_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
lemma z3_ {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α -> E) :
    ENNReal.ofReal ‖∫ a, f a ∂μ‖ ≤ ∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ :=
  (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)).trans
    (z1_ λ _ => norm_nonneg _)
lemma z59_ (f g : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier ((f - g : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ = fourier (f : R3 -> ℂ) ξ - fourier (g : R3 -> ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ (f - g)) ξ = _
  rw [map_sub, SchwartzMap.sub_apply]; rfl
lemma fourier_P_gtS {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (ξ : R3) :
    fourier (P_gtS M hM f : R3 -> ℂ) ξ = ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ := by
  unfold P_gtS; rw [z59_, z117_]; push_cast; ring
lemma z142_φBump_loc : Continuous φBump :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_norm.pow 2)).div_const 3)
lemma P_leS_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_leS M hM (f + g) = P_leS M hM f + P_leS M hM g := by
  refine SchwartzMap.ext λ x => ?_
  have hF : ∀ ξ : R3, fourier (P_leS M hM (f + g) : R3 -> ℂ) ξ =
      fourier ((P_leS M hM f + P_leS M hM g : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
    have hadd : ∀ a b : SchwartzMap R3 ℂ,
        fourier ((a + b : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ = fourier (a : R3 -> ℂ) ξ + fourier (b : R3 -> ℂ) ξ := λ a b => by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
      change (SchwartzMap.fourierTransformCLM ℂ (a + b)) ξ = _
      rw [map_add, SchwartzMap.add_apply]; rfl
    rw [z117_, hadd f g, hadd (P_leS M hM f) (P_leS M hM g), z117_, z117_]; ring
  have hL := congr_arg (λ h : SchwartzMap R3 ℂ => h x) (z15_ (P_leS M hM (f + g)))
  have hR := congr_arg (λ h : SchwartzMap R3 ℂ => h x) (z15_ (P_leS M hM f + P_leS M hM g))
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (λ h : R3 -> ℂ => fourierInv h x) (funext hF)
lemma P_gtS_add {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_gtS M hM (f + g) = P_gtS M hM f + P_gtS M hM g := by
  unfold P_gtS; rw [P_leS_add]; abel
lemma P_gtS_sub {M : ℝ} (hM : 0 < M) (f g : SchwartzMap R3 ℂ) :
    P_gtS M hM (f - g) = P_gtS M hM f - P_gtS M hM g := by
  have h := P_gtS_add hM (f - g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm
noncomputable def z143_ (f g : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.smulLeftCLM ℂ (f : R3 -> ℂ) g
lemma z91_ (f g : SchwartzMap R3 ℂ) (x : R3) :
    (z143_ f g : R3 -> ℂ) x = (f : R3 -> ℂ) x * (g : R3 -> ℂ) x := by
  change SchwartzMap.smulLeftCLM ℂ (f : R3 -> ℂ) g x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth, smul_eq_mul]
noncomputable def z133_ (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ where
  toFun x := starRingEnd ℂ ((f : R3 -> ℂ) x)
  smooth' := Complex.conjCLE.contDiff.comp f.smooth'
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    refine ⟨C, λ x => ?_⟩
    have hf_cd : ContDiffAt ℝ n (f : R3 -> ℂ) x :=
      f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : iteratedFDeriv ℝ n (λ y => starRingEnd ℂ ((f : R3 -> ℂ) y)) x =
        Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 -> ℂ) x) :=
      Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hf_cd (by simp)
    rw [h2]
    have h3 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 -> ℂ) x)‖ ≤
        ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n (f : R3 -> ℂ) x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    have h4 : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one λ z => by simp
    have h5 : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f : R3 -> ℂ) x)‖ ≤
        ‖iteratedFDeriv ℝ n (f : R3 -> ℂ) x‖ := h3.trans (mul_le_of_le_one_left (norm_nonneg _) h4)
    exact (mul_le_mul_of_nonneg_left h5 (pow_nonneg (norm_nonneg x) k)).trans (hC x)
noncomputable def z110_ (us : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  let sq := z143_ us (z133_ us)
  z143_ (z143_ sq sq) us
lemma z54_ (us : SchwartzMap R3 ℂ) (x : R3) :
    (z110_ us : R3 -> ℂ) x = ((‖(us : R3 -> ℂ) x‖ ^ 4 : ℝ) : ℂ) * (us : R3 -> ℂ) x := by
  dsimp only [z110_]
  rw [z91_, z91_, z91_]
  change (((us : R3 -> ℂ) x * starRingEnd ℂ ((us : R3 -> ℂ) x)) *
    ((us : R3 -> ℂ) x * starRingEnd ℂ ((us : R3 -> ℂ) x))) * (us : R3 -> ℂ) x = _
  have hmc : (us : R3 -> ℂ) x * starRingEnd ℂ ((us : R3 -> ℂ) x) = ((‖(us : R3 -> ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmc, ← Complex.ofReal_mul]
  congr 2; ring
lemma z72_ (a b : ℂ) :
    ‖((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b‖ ≤
      5 * (‖a‖ ^ 4 + ‖b‖ ^ 4) * ‖a - b‖ := by
  have hdecomp : ((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 4 : ℝ) : ℂ) * (a - b) + (((‖a‖ ^ 4 - ‖b‖ ^ 4 : ℝ) : ℂ)) * b := by
    push_cast; ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hfac : |‖a‖ ^ 4 - ‖b‖ ^ 4| = |‖a‖ - ‖b‖| * (‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) := by
    have h1 : ‖a‖ ^ 4 - ‖b‖ ^ 4 = (‖a‖ - ‖b‖) * (‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) := by ring
    rw [h1, abs_mul, abs_of_nonneg (a := ‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3)
      (by have := norm_nonneg a; have := norm_nonneg b; positivity)]
  have hdiff : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h4 : (‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) * ‖b‖ ≤ 4 * (‖a‖ ^ 4 + ‖b‖ ^ 4) := by
    have ha := norm_nonneg a; have hb := norm_nonneg b
    have h1 : ‖a‖ ^ 3 * ‖b‖ ≤ ‖a‖ ^ 4 + ‖b‖ ^ 4 := by
      rcases le_total ‖a‖ ‖b‖ with h | h
      · have : ‖a‖ ^ 3 ≤ ‖b‖ ^ 3 := pow_le_pow_left₀ ha h 3
        nlinarith [pow_nonneg ha 4]
      · nlinarith [pow_nonneg hb 4, pow_nonneg ha 3]
    have h2 : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ ‖a‖ ^ 4 + ‖b‖ ^ 4 := by nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2)]
    have h3 : ‖a‖ * ‖b‖ ^ 3 ≤ ‖a‖ ^ 4 + ‖b‖ ^ 4 := by
      rcases le_total ‖a‖ ‖b‖ with h | h
      · nlinarith [pow_nonneg ha 4, pow_nonneg hb 3]
      · have : ‖b‖ ^ 3 ≤ ‖a‖ ^ 3 := pow_le_pow_left₀ hb h 3
        nlinarith [pow_nonneg hb 4]
    nlinarith [pow_nonneg ha 4]
  rw [hfac, mul_assoc]
  have h2 : |‖a‖ - ‖b‖| * ((‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3) * ‖b‖) ≤
      ‖a - b‖ * (4 * (‖a‖ ^ 4 + ‖b‖ ^ 4)) :=
    mul_le_mul hdiff h4 (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (a - b), pow_nonneg (norm_nonneg b) 4]
lemma z73_ (a b : ℂ) :
    ‖((‖a + b‖ ^ 4 : ℝ) : ℂ) * (a + b) - ((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b‖ ≤
      86 * (‖a‖ ^ 4 * ‖b‖ + ‖a‖ * ‖b‖ ^ 4) := by
  have ha := norm_nonneg a; have hb := norm_nonneg b
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · have hsum : ‖a + b‖ ≤ 2 * ‖b‖ := (norm_add_le a b).trans (by linarith)
    have h1 := z72_ (a + b) b
    rw [add_sub_cancel_right] at h1
    have hsub : ((‖a + b‖ ^ 4 : ℝ) : ℂ) * (a + b) - ((‖a‖ ^ 4 : ℝ) : ℂ) * a - ((‖b‖ ^ 4 : ℝ) : ℂ) * b =
        (((‖a + b‖ ^ 4 : ℝ) : ℂ) * (a + b) - ((‖b‖ ^ 4 : ℝ) : ℂ) * b) - ((‖a‖ ^ 4 : ℝ) : ℂ) * a := by ring
    rw [hsub]
    refine (norm_sub_le _ _).trans ?_
    have ha5 : ‖((‖a‖ ^ 4 : ℝ) : ℂ) * a‖ ≤ ‖a‖ * ‖b‖ ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h4 : ‖a‖ ^ 4 ≤ ‖b‖ ^ 4 := pow_le_pow_left₀ ha hab 4
      nlinarith
    have h4 : ‖a + b‖ ^ 4 ≤ 16 * ‖b‖ ^ 4 := by
      calc ‖a + b‖ ^ 4 ≤ (2 * ‖b‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hsum 4
        _ = 16 * ‖b‖ ^ 4 := by ring
    have h1' : 5 * (‖a + b‖ ^ 4 + ‖b‖ ^ 4) * ‖a‖ ≤ 85 * (‖a‖ * ‖b‖ ^ 4) := by nlinarith
    nlinarith [mul_nonneg (pow_nonneg ha 4) hb]
  · have hsum : ‖a + b‖ ≤ 2 * ‖a‖ := (norm_add_le a b).trans (by linarith)
    have h1 := z72_ (a + b) a
    rw [add_sub_cancel_left] at h1
    refine (norm_sub_le _ _).trans ?_
    have hb5 : ‖((‖b‖ ^ 4 : ℝ) : ℂ) * b‖ ≤ ‖a‖ ^ 4 * ‖b‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h4 : ‖b‖ ^ 4 ≤ ‖a‖ ^ 4 := pow_le_pow_left₀ hb hba 4
      nlinarith
    have h4 : ‖a + b‖ ^ 4 ≤ 16 * ‖a‖ ^ 4 := by
      calc ‖a + b‖ ^ 4 ≤ (2 * ‖a‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hsum 4
        _ = 16 * ‖a‖ ^ 4 := by ring
    have h1' : 5 * (‖a + b‖ ^ 4 + ‖a‖ ^ 4) * ‖b‖ ≤ 85 * (‖a‖ ^ 4 * ‖b‖) := by nlinarith
    nlinarith [mul_nonneg ha (pow_nonneg hb 4)]
lemma z74_ (f : SchwartzMap R3 ℂ) (j : Fin 3) (x : R3) :
    ‖fderiv ℝ (z110_ f : R3 -> ℂ) x (e3 j)‖ ≤
      5 * ‖(f : R3 -> ℂ) x‖ ^ 4 * ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ := by
  have hf_d : DifferentiableAt ℝ (f : R3 -> ℂ) x := (f.smooth 2).differentiable (by norm_num) x
  have hfc_d : DifferentiableAt ℝ (λ y => starRingEnd ℂ ((f : R3 -> ℂ) y)) x :=
    Complex.conjCLE.differentiableAt.comp x hf_d
  have hsq_d : DifferentiableAt ℝ (λ y => (f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) x :=
    hf_d.mul hfc_d
  have h4_d : DifferentiableAt ℝ (λ y => ((f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) ^ 2) x :=
    hsq_d.pow 2
  have heq : (z110_ f : R3 -> ℂ) =
      λ y => ((f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) ^ 2 * (f : R3 -> ℂ) y := by
    ext y; rw [z54_]
    have hmc : (f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y) = ((‖(f : R3 -> ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmc, ← Complex.ofReal_pow]; congr 2; ring
  rw [heq]
  have hfd_c : fderiv ℝ (λ y => starRingEnd ℂ ((f : R3 -> ℂ) y)) x (e3 j) =
      starRingEnd ℂ (fderiv ℝ (f : R3 -> ℂ) x (e3 j)) := by
    have hcomp := (Complex.conjCLE.hasFDerivAt.comp x hf_d.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.conjCLE ∘ (f : R3 -> ℂ)) x (e3 j) = _
    rw [hcomp]; rfl
  have hfd_sq : fderiv ℝ (λ y => (f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) x (e3 j) =
      (f : R3 -> ℂ) x * starRingEnd ℂ (fderiv ℝ (f : R3 -> ℂ) x (e3 j)) +
      starRingEnd ℂ ((f : R3 -> ℂ) x) * fderiv ℝ (f : R3 -> ℂ) x (e3 j) := by
    have hmul := (hf_d.hasFDerivAt.mul hfc_d.hasFDerivAt).fderiv
    change fderiv ℝ ((f : R3 -> ℂ) * λ y => starRingEnd ℂ ((f : R3 -> ℂ) y)) x (e3 j) = _
    rw [hmul]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hfd_c]
  have hfd_4 : fderiv ℝ (λ y => ((f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) ^ 2) x (e3 j) =
      2 * ((f : R3 -> ℂ) x * starRingEnd ℂ ((f : R3 -> ℂ) x)) *
        fderiv ℝ (λ y => (f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) x (e3 j) := by
    have hpow := (hasDerivAt_pow 2 ((f : R3 -> ℂ) x * starRingEnd ℂ ((f : R3 -> ℂ) x))).comp_hasFDerivAt x hsq_d.hasFDerivAt
    change fderiv ℝ ((λ z : ℂ => z ^ 2) ∘ λ y => (f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) x (e3 j) = _
    rw [hpow.fderiv]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat, pow_one]; ring
  have hfd_5 := (h4_d.hasFDerivAt.mul hf_d.hasFDerivAt).fderiv
  change ‖fderiv ℝ ((λ y => ((f : R3 -> ℂ) y * starRingEnd ℂ ((f : R3 -> ℂ) y)) ^ 2) * (f : R3 -> ℂ)) x (e3 j)‖ ≤ _
  rw [hfd_5]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hfd_4, hfd_sq]
  refine (norm_add_le _ _).trans ?_
  have hn1 : ‖((f : R3 -> ℂ) x * starRingEnd ℂ ((f : R3 -> ℂ) x)) ^ 2 * fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ =
      ‖(f : R3 -> ℂ) x‖ ^ 4 * ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_conj]; ring
  have hn2 : ‖(f : R3 -> ℂ) x * (2 * ((f : R3 -> ℂ) x * starRingEnd ℂ ((f : R3 -> ℂ) x)) *
      ((f : R3 -> ℂ) x * starRingEnd ℂ (fderiv ℝ (f : R3 -> ℂ) x (e3 j)) +
       starRingEnd ℂ ((f : R3 -> ℂ) x) * fderiv ℝ (f : R3 -> ℂ) x (e3 j)))‖ ≤
      4 * ‖(f : R3 -> ℂ) x‖ ^ 4 * ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hbr : ‖(f : R3 -> ℂ) x * starRingEnd ℂ (fderiv ℝ (f : R3 -> ℂ) x (e3 j)) +
        starRingEnd ℂ ((f : R3 -> ℂ) x) * fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ≤
        2 * ‖(f : R3 -> ℂ) x‖ * ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; linarith
    have hle := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ ‖(f : R3 -> ℂ) x‖ * (2 * (‖(f : R3 -> ℂ) x‖ * ‖(f : R3 -> ℂ) x‖)))
    linarith
  linarith
lemma z144_ {M p : ℝ} (hM : 0 < M) (hp : 1 ≤ p) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_gtS M hM f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) ≤
      (1 + C_Kφ) * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h2 : ∀ g : SchwartzMap R3 ℂ, (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ p) ^ (1 / p) =
      (eLpNorm (g : R3 -> ℂ) (ENNReal.ofReal p) volume).toReal := λ g => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
    have hli : ∫⁻ x : R3, ‖(g : R3 -> ℂ) x‖ₑ ^ p = ENNReal.ofReal (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (z11_ g hp) (Eventually.of_forall λ _ => by positivity)]
      refine lintegral_congr λ x => by
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hli, ENNReal.toReal_ofReal (integral_nonneg λ _ => by positivity)]
  have h1 := h2 (P_gtS M hM f)
  have htri : eLpNorm (P_gtS M hM f : R3 -> ℂ) (ENNReal.ofReal p) volume ≤
      eLpNorm (f : R3 -> ℂ) (ENNReal.ofReal p) volume + eLpNorm (P_leS M hM f : R3 -> ℂ) (ENNReal.ofReal p) volume := by
    have heq : (P_gtS M hM f : R3 -> ℂ) = (f : R3 -> ℂ) + (-(P_leS M hM f : R3 -> ℂ)) := by
      ext x; simp [P_gtS, sub_eq_add_neg]
    rw [heq]
    have hadd := eLpNorm_add_le (μ := volume) (f.continuous.aestronglyMeasurable) ((P_leS M hM f).continuous.neg.aestronglyMeasurable)
      (ENNReal.one_le_ofReal.mpr hp)
    rwa [eLpNorm_neg] at hadd
  have hfin : ∀ g : SchwartzMap R3 ℂ, eLpNorm (g : R3 -> ℂ) (ENNReal.ofReal p) volume ≠ ⊤ := λ g => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hli : ∫⁻ x : R3, ‖(g : R3 -> ℂ) x‖ₑ ^ p = ENNReal.ofReal (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (z11_ g hp) (Eventually.of_forall λ _ => by positivity)]
      refine lintegral_congr λ x => by
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hli]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hf_fin := hfin f
  have hle_fin := hfin (P_leS M hM f)
  have htr_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin, hle_fin⟩) htri
  rw [ENNReal.toReal_add hf_fin hle_fin, ← h1, ← h2 f, ← h2 (P_leS M hM f)] at htr_r
  have hb := z85_ hM hp f
  have hb_r : (∫ x : R3, ‖(P_leS M hM f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) ≤
      C_Kφ * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ p) ^ (1 / p) := by
    have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hb (by positivity : 0 ≤ 1 / p)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by have := C_Kφ_nonneg; positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul C_Kφ_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  linarith
lemma z97_ {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_gtS M hM f : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 * π * M)⁻¹ * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : ∫ x : R3, ‖(P_gtS M hM f : R3 -> ℂ) x‖ ^ 2 ≤
      (2 * π * M)⁻¹ ^ 2 * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2 := by
    rw [z119_ (P_gtS M hM f)]
    have hkin := z31_ f
    have hint_j : ∀ j : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) volume := λ j => by
      simpa [z83_] using ((schwartzPdc j f).memLp 2 volume).norm.integrable_sq
    rw [integral_finset_sum Finset.univ λ j _ => hint_j j] at hkin
    have hle : ∫ ξ : R3, ‖fourier (P_gtS M hM f : R3 -> ℂ) ξ‖ ^ 2 ≤
        M⁻¹ ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      have hiL : Integrable (λ ξ : R3 => ‖fourier (P_gtS M hM f : R3 -> ℂ) ξ‖ ^ 2) volume := by
        have := ((fourier (P_gtS M hM f)).memLp 2 volume).norm.integrable_sq
        simpa [SchwartzMap.fourier_coe] using this
      refine integral_mono hiL ((z65_ f).const_mul (M⁻¹ ^ 2)) λ ξ => ?_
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
        calc (1 - φBump (M⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2
            ≤ 1 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h01 (sq_nonneg _)
          _ ≤ (M⁻¹ ^ 2 * ‖ξ‖ ^ 2) * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
          _ = M⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) := by ring
    refine hle.trans_eq ?_
    have hpi : 4 * π ^ 2 ≠ 0 := by positivity
    have hkin' : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2 =
        (4 * π ^ 2)⁻¹ * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2 := by
      field_simp [hpi]; linarith
    rw [hkin']; field_simp [Real.pi_pos.ne', hM.ne']; ring
  have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
noncomputable def C_Kφ_q (q : ℝ) : ℝ :=
  (∫ z : R3, ‖fourierInv (φSchwartz : R3 -> ℂ) z‖ ^ q) ^ (1 / q)
lemma C_Kφ_q_nonneg (q : ℝ) : 0 ≤ C_Kφ_q q :=
  Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
lemma z28_ {M q : ℝ} (hM : 0 < M) (hq : 1 ≤ q) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(P_leS M hM f : R3 -> ℂ) x‖ ^ q) ^ (1 / q) ≤
      C_Kφ_q q * M ^ (3 * (1 - 1 / q)) * (∫ x : R3, ‖(f : R3 -> ℂ) x‖) := by
  have hq0 : 0 < q := by linarith
  set K : R3 -> ℂ := fourierInv (φScaledS M hM : R3 -> ℂ)
  have hK_eq : ∀ z : R3, K z = (M ^ 3 : ℂ) * fourierInv (φSchwartz : R3 -> ℂ) (M • z) := λ z => by
    have hsc : (φScaledS M hM : R3 -> ℂ) = λ ξ => (φSchwartz : R3 -> ℂ) (M⁻¹ • ξ) := by
      ext ξ; rw [φScaledS_apply, φSchwartz_apply]
    dsimp only [K]; rw [hsc]
    simpa [inv_inv] using z56_ φSchwartz hM z
  have hK_int_q : (∫ z : R3, ‖K z‖ ^ q) ^ (1 / q) = C_Kφ_q q * M ^ (3 * (1 - 1 / q)) := by
    have hnorm : (λ z : R3 => ‖K z‖ ^ q) = λ z => ‖((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 -> ℂ) (M • z)‖ ^ q := by
      ext z; rw [hK_eq z]; norm_cast
    rw [hnorm, z27_ (K := fourierInv (φSchwartz : R3 -> ℂ)) hM,
      Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity), mul_comm]
    change C_Kφ_q q * _ = _
    congr 1
    rw [← Real.rpow_mul hM.le]
    congr 1; field_simp [hq0.ne']
  have hKm : Measurable K := by
    dsimp only [K]; rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.measurable
  have hK_int : Integrable (λ z : R3 => ‖K z‖ ^ q) volume := by
    have h1 := z11_ (fourierInv (φScaledS M hM)) hq
    simpa [K, SchwartzMap.fourierInv_coe] using h1
  have hy := z45_ (K := λ z => ENNReal.ofReal ‖K z‖)
    (g := λ x => ENNReal.ofReal ‖(f : R3 -> ℂ) x‖) (p := 1) (q := q) (r := q)
    le_rfl hq (by ring)
    (ENNReal.continuous_ofReal.measurable.comp hKm.norm)
    (ENNReal.continuous_ofReal.measurable.comp f.continuous.norm.measurable)
  have hpt : ∀ x : R3, ENNReal.ofReal (‖(P_leS M hM f : R3 -> ℂ) x‖ ^ q) ≤
      (∫⁻ y : R3, ENNReal.ofReal ‖K (x - y)‖ * ENNReal.ofReal ‖(f : R3 -> ℂ) y‖) ^ q := λ x => by
    have hconv : (P_leS M hM f : R3 -> ℂ) x = ∫ y : R3, K (x - y) * (f : R3 -> ℂ) y := z113_ (φScaledS M hM) f x
    rw [hconv, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    calc ENNReal.ofReal ‖∫ y : R3, K (x - y) * (f : R3 -> ℂ) y‖
        ≤ ∫⁻ y : R3, ENNReal.ofReal ‖K (x - y) * (f : R3 -> ℂ) y‖ := z3_ _
      _ = ∫⁻ y : R3, ENNReal.ofReal ‖K (x - y)‖ * ENNReal.ofReal ‖(f : R3 -> ℂ) y‖ :=
          lintegral_congr λ y => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  have hLHS : ENNReal.ofReal ((∫ x : R3, ‖(P_leS M hM f : R3 -> ℂ) x‖ ^ q) ^ (1 / q)) ≤
      ENNReal.ofReal ((∫ z : R3, ‖K z‖ ^ q) ^ (1 / q) * ∫ x : R3, ‖(f : R3 -> ℂ) x‖) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity),
      ofReal_integral_eq_lintegral_ofReal (z11_ (P_leS M hM f) hq)
        (Eventually.of_forall λ _ => by positivity)]
    refine (ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)).trans (hy.trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall λ _ => by positivity),
      ofReal_integral_eq_lintegral_ofReal f.integrable.norm (Eventually.of_forall λ _ => norm_nonneg _)]
    congr 1
    · congr 1; refine lintegral_congr λ z => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le
    · rw [div_one, ENNReal.rpow_one]; refine lintegral_congr λ x => by rw [ENNReal.rpow_one]
  rw [hK_int_q] at hLHS
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (C_Kφ_q_nonneg q) (by positivity))
    (integral_nonneg λ _ => norm_nonneg _))).mp hLHS
lemma z98_ (f : SchwartzMap R3 ℂ) :
    ∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 5 ≤
      (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6) ^ (1 / 2 : ℝ) := by
  have h4 : Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ 4) volume := by
    simpa [Real.rpow_ofNat] using z11_ f (p := 4) (by norm_num)
  have h5 : Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ 5) volume := by
    simpa [Real.rpow_ofNat] using z11_ f (p := 5) (by norm_num)
  have h6 : Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ 6) volume := by
    simpa [Real.rpow_ofNat] using z11_ f (p := 6) (by norm_num)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.measurable.pow_const 2)).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp (f.continuous.norm.measurable.pow_const 3)).aemeasurable
  have hL : ∫⁻ x : R3, ENNReal.ofReal (‖(f : R3 -> ℂ) x‖ ^ 2) * ENNReal.ofReal (‖(f : R3 -> ℂ) x‖ ^ 3) =
      ENNReal.ofReal (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 5) := by
    rw [ofReal_integral_eq_lintegral_ofReal h5 (Eventually.of_forall λ _ => by positivity)]
    refine lintegral_congr λ x => by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hR1 : (∫⁻ x : R3, ENNReal.ofReal (‖(f : R3 -> ℂ) x‖ ^ 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]; congr 1; ring
  have hR2 : (∫⁻ x : R3, ENNReal.ofReal (‖(f : R3 -> ℂ) x‖ ^ 3) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h6 (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]; congr 1; ring
  simp only [Pi.mul_apply, Function.comp_apply] at hcs
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hcs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcs
lemma z78_ (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, (‖(f : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
      (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ) := by
  have h4 : Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ 4) volume := by
    simpa [Real.rpow_ofNat] using z11_ f (p := 4) (by norm_num)
  have h6 : Integrable (λ x : R3 => ‖(f : R3 -> ℂ) x‖ ^ 6) volume := by
    simpa [Real.rpow_ofNat] using z11_ f (p := 6) (by norm_num)
  have h245 : Integrable (λ x : R3 => (‖(f : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) volume := by
    have heq : (λ x : R3 => (‖(f : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) = λ x => ‖(f : R3 -> ℂ) x‖ ^ (24 / 5 : ℝ) := by
      ext x; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; congr 1; norm_num
    rw [heq]; exact z11_ f (p := 24 / 5) (by norm_num)
  have hpq : (5 / 3 : ℝ).HolderConjugate (5 / 2) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (ENNReal.continuous_ofReal.measurable.comp ((f.continuous.norm.measurable.pow_const 4).pow_const (3 / 5 : ℝ))).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp ((f.continuous.norm.measurable.pow_const 6).pow_const (2 / 5 : ℝ))).aemeasurable
  have hL : ∫⁻ x : R3, ENNReal.ofReal ((‖(f : R3 -> ℂ) x‖ ^ 4) ^ (3 / 5 : ℝ)) *
        ENNReal.ofReal ((‖(f : R3 -> ℂ) x‖ ^ 6) ^ (2 / 5 : ℝ)) =
      ENNReal.ofReal (∫ x : R3, (‖(f : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal h245 (Eventually.of_forall λ _ => by positivity)]
    refine lintegral_congr λ x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 6,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    by_cases hx : ‖(f : R3 -> ℂ) x‖ = 0
    · rw [hx, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))]; congr 1; norm_num
  have hR1 : (∫⁻ x : R3, ENNReal.ofReal ((‖(f : R3 -> ℂ) x‖ ^ 4) ^ (3 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ^ (1 / (5 / 3 : ℝ)) =
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (3 / 5 : ℝ)) := by
    rw [show (1 : ℝ) / (5 / 3 : ℝ) = 3 / 5 by norm_num,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h4 (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (by positivity), show (3 / 5 : ℝ) * (5 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hR2 : (∫⁻ x : R3, ENNReal.ofReal ((‖(f : R3 -> ℂ) x‖ ^ 6) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ)) ^ (1 / (5 / 2 : ℝ)) =
      ENNReal.ofReal ((∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6) ^ (2 / 5 : ℝ)) := by
    rw [show (1 : ℝ) / (5 / 2 : ℝ) = 2 / 5 by norm_num,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h6 (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (by positivity), show (2 / 5 : ℝ) * (5 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  simp only [Pi.mul_apply, Function.comp_apply] at hh
  rw [hL, hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hh
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hreal (by norm_num : (0 : ℝ) ≤ 5 / 6)
  refine hpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
    ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]
  congr 1 <;> (congr 1; norm_num)
lemma z60_ {n k : ℤ} (hk : n + 2 ≤ k) (f : SchwartzMap R3 ℂ) :
    P_dyS k (P_gtS ((2 : ℝ) ^ n) (by positivity) f) = P_dyS k f := by
  refine SchwartzMap.ext λ x => ?_
  have hF : ∀ ξ : R3, fourier (P_dyS k (P_gtS ((2 : ℝ) ^ n) (by positivity) f) : R3 -> ℂ) ξ =
      fourier (P_dyS k f : R3 -> ℂ) ξ := λ ξ => by
    rw [P_dyS, P_dyS, z112_, z112_, fourier_P_gtS (by positivity) f ξ,
      ψScaledS_eq_comp, ψSchwartz_apply]
    by_cases h0 : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ≤ 1 / 2
    · rw [ψBump_eq_zero_of_le h0]; simp
    · push Not at h0
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hξ_ge : 2 * (2 : ℝ) ^ n ≤ ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2k_pos.le), lt_inv_mul_iff₀ h2k_pos] at h0
        have hpow : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hk
        have h2n2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
        linarith
      have hphi : φBump (((2 : ℝ) ^ n)⁻¹ • ξ) = 0 := by
        refine φBump_eq_zero ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2n_pos.le), le_inv_mul_iff₀ h2n_pos]
        linarith
      rw [hphi]; simp
  have hL := congr_arg (λ h : SchwartzMap R3 ℂ => h x) (z15_ (P_dyS k (P_gtS ((2 : ℝ) ^ n) (by positivity) f)))
  have hR := congr_arg (λ h : SchwartzMap R3 ℂ => h x) (z15_ (P_dyS k f))
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext hF)
noncomputable def invScS (j : Fin 3) (k : ℤ) : SchwartzMap R3 ℂ :=
  z81_
    ((z10_ j).comp_homeomorph
      (Homeomorph.smulOfNeZero ((2 : ℝ) ^ k)⁻¹ (inv_ne_zero (by positivity))))
    ((z55_ j).comp (contDiff_const_smul ((2 : ℝ) ^ k)⁻¹))
noncomputable def z147_ (j : Fin 3) (k : ℤ) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) • multOp (invScS j k) f
lemma z29_ (k : ℤ) (f : SchwartzMap R3 ℂ) (x : R3) :
    (P_dyS k f : R3 -> ℂ) x = ∑ j : Fin 3, (schwartzPdc j (z147_ j k (P_dyS k f)) : R3 -> ℂ) x := by
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hF : ∀ ξ : R3, fourier (P_dyS k f : R3 -> ℂ) ξ =
      fourier ((∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
    have h1 : fourier (P_dyS k f : R3 -> ℂ) ξ = (ψFatScaledS k : R3 -> ℂ) ξ * fourier (P_dyS k f : R3 -> ℂ) ξ := by
      rw [P_dyS, z112_, ← mul_assoc, ψFatScaledS_mul_ψScaledS]
    have hlin : fourier ((∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
        ∑ j : Fin 3, fourier (schwartzPdc j (z147_ j k (P_dyS k f)) : R3 -> ℂ) ξ := by
      rw [← congrFun (SchwartzMap.fourier_coe _) ξ]
      change (SchwartzMap.fourierTransformCLM ℂ (∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)))) ξ = _
      rw [map_sum, SchwartzMap.sum_apply]
      refine Finset.sum_congr rfl λ j _ => ?_
      change (fourier (schwartzPdc j (z147_ j k (P_dyS k f)))) ξ = _
      rw [congrFun (SchwartzMap.fourier_coe _) ξ]
    rw [hlin, h1, ψFatScaledS_eq_comp, ψFatSchwartz_apply, ← z82_ (M⁻¹ • ξ), Finset.sum_mul]
    refine Finset.sum_congr rfl λ j _ => ?_
    rw [z63_]
    have hsm : fourier (z147_ j k (P_dyS k f) : R3 -> ℂ) ξ =
        ((M⁻¹ : ℝ) : ℂ) * ((invScS j k : R3 -> ℂ) ξ * fourier (P_dyS k f : R3 -> ℂ) ξ) := by
      unfold z147_
      rw [← congrFun (SchwartzMap.fourier_coe _) ξ]
      change (SchwartzMap.fourierTransformCLM ℂ (((M⁻¹ : ℝ) : ℂ) • multOp (invScS j k) (P_dyS k f))) ξ = _
      rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
      congr 1; change (fourier (multOp (invScS j k) (P_dyS k f))) ξ = _
      rw [congrFun (SchwartzMap.fourier_coe _) ξ, z112_]
    rw [hsm]
    have hcoord : (M⁻¹ • ξ) j = M⁻¹ * ξ j := rfl
    change (z138_ j (M⁻¹ • ξ) * (2 * Real.pi * Complex.I * ((M⁻¹ • ξ) j : ℂ))) * fourier (P_dyS k f : R3 -> ℂ) ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) * (((M⁻¹ : ℝ) : ℂ) * (z138_ j (M⁻¹ • ξ) * fourier (P_dyS k f : R3 -> ℂ) ξ))
    rw [hcoord]; push_cast; ring
  have hfi1 : Integrable (fourier (P_dyS k f : R3 -> ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier (P_dyS k f)).integrable
  have hfi2 : Integrable (fourier ((∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (FourierTransform.fourier (∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)))).integrable
  have hL := congrFun ((P_dyS k f).continuous.fourierInv_fourier_eq (P_dyS k f).integrable hfi1) x
  have hR := congrFun ((∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f))).continuous.fourierInv_fourier_eq
    (∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f))).integrable hfi2) x
  have hsum_val : ((∑ j : Fin 3, schwartzPdc j (z147_ j k (P_dyS k f)) : SchwartzMap R3 ℂ) : R3 -> ℂ) x =
      ∑ j : Fin 3, (schwartzPdc j (z147_ j k (P_dyS k f)) : R3 -> ℂ) x := by
    simp [SchwartzMap.sum_apply]
  rw [← hsum_val, ← hL, ← hR]
  exact congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext hF)
lemma z99_ (j : Fin 3) (k : ℤ) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(z147_ j k (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      C_Kinv * C_Kψ * ((2 : ℝ) ^ k)⁻¹ * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
  set M : ℝ := (2 : ℝ) ^ k
  have hM : 0 < M := by positivity
  have hsm : (∫ x : R3, ‖(z147_ j k (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) =
      M⁻¹ * (∫ x : R3, ‖(multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have heq : (λ x : R3 => ‖(z147_ j k (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) =
        λ x => M⁻¹ ^ 4 * ‖(multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) x‖ ^ 4 := by
      ext x; unfold z147_
      rw [SchwartzMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
    rw [heq, integral_const_mul, Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_natCast M⁻¹ 4, ← Real.rpow_mul (inv_nonneg.mpr hM.le),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hsm]
  have hstep1 : (∫ x : R3, ‖(multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      C_Kinv * (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have hK_eq : ∀ z : R3, fourierInv (invScS j k : R3 -> ℂ) z = (M ^ 3 : ℂ) * fourierInv (invDerivS j : R3 -> ℂ) (M • z) := λ z => by
      have hsc : (invScS j k : R3 -> ℂ) = λ ξ => (invDerivS j : R3 -> ℂ) (M⁻¹ • ξ) := rfl
      rw [hsc]; simpa [inv_inv] using z56_ (invDerivS j) hM z
    have hK_L1 : ∫ z : R3, ‖fourierInv (invScS j k : R3 -> ℂ) z‖ = ∫ z : R3, ‖fourierInv (invDerivS j : R3 -> ℂ) z‖ := by
      have hn : (λ z : R3 => ‖fourierInv (invScS j k : R3 -> ℂ) z‖) =
          λ z => ‖((M ^ 3 : ℝ) : ℂ) * fourierInv (invDerivS j : R3 -> ℂ) (M • z)‖ ^ (1 : ℝ) := by
        ext z; rw [hK_eq z, Real.rpow_one]; norm_cast
      rw [hn, z27_ (K := fourierInv (invDerivS j : R3 -> ℂ)) hM]
      simp only [show (3 : ℝ) * 1 - 3 = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_one]
    have hKi : Integrable (fourierInv (invScS j k : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invScS j k)).integrable
    have h4eq : ∀ g : SchwartzMap R3 ℂ, ∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 4 = ∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ (4 : ℝ) :=
      λ g => by congr 1; ext x; exact (Real.rpow_natCast _ 4).symm
    have hy := z139_ (K := fourierInv (invScS j k : R3 -> ℂ)) (g := (P_dyS k f : R3 -> ℂ)) (p := 4) (by norm_num)
      hKi (by rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (invScS j k)).continuous.measurable)
      (z11_ (P_dyS k f) (by norm_num)) (P_dyS k f).continuous.measurable
      (by
        have heq : (λ x : R3 => ∫ y : R3, fourierInv (invScS j k : R3 -> ℂ) (x - y) * (P_dyS k f : R3 -> ℂ) y) =
            (multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) := funext λ x => (z113_ _ _ x).symm
        rw [heq]; exact (multOp (invScS j k) (P_dyS k f)).continuous.aestronglyMeasurable)
    have hconv_eq : (λ x : R3 => ‖∫ y : R3, fourierInv (invScS j k : R3 -> ℂ) (x - y) * (P_dyS k f : R3 -> ℂ) y‖ ^ (4 : ℝ)) =
        λ x => ‖(multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) x‖ ^ 4 := by
      ext x; rw [← z113_]; exact Real.rpow_natCast _ 4
    have hhy := hy.2
    rw [hconv_eq, ← h4eq, hK_L1] at hhy
    have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hhy (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul (integral_nonneg λ _ => norm_nonneg _),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _))
    exact Finset.single_le_sum (f := λ i : Fin 3 => ∫ z : R3, ‖fourierInv (invDerivS i : R3 -> ℂ) z‖)
      (λ _ _ => integral_nonneg λ _ => norm_nonneg _) (Finset.mem_univ j)
  have hstep2 : (∫ x : R3, ‖(P_dyS k f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      C_Kψ * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have hK_eq : ∀ z : R3, fourierInv (ψScaledS k : R3 -> ℂ) z = (M ^ 3 : ℂ) * fourierInv (ψSchwartz : R3 -> ℂ) (M • z) := λ z => by
      have hsc : (ψScaledS k : R3 -> ℂ) = λ ξ => (ψSchwartz : R3 -> ℂ) (M⁻¹ • ξ) := funext λ ξ => ψScaledS_eq_comp k ξ
      rw [hsc]; simpa [inv_inv] using z56_ ψSchwartz hM z
    have hK_L1 : ∫ z : R3, ‖fourierInv (ψScaledS k : R3 -> ℂ) z‖ = C_Kψ := by
      have hn : (λ z : R3 => ‖fourierInv (ψScaledS k : R3 -> ℂ) z‖) =
          λ z => ‖((M ^ 3 : ℝ) : ℂ) * fourierInv (ψSchwartz : R3 -> ℂ) (M • z)‖ ^ (1 : ℝ) := by
        ext z; rw [hK_eq z, Real.rpow_one]; norm_cast
      rw [hn, z27_ (K := fourierInv (ψSchwartz : R3 -> ℂ)) hM]
      simp only [show (3 : ℝ) * 1 - 3 = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_one]; rfl
    have hKi : Integrable (fourierInv (ψScaledS k : R3 -> ℂ)) volume := by
      rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).integrable
    have h4eq : ∀ g : SchwartzMap R3 ℂ, ∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 4 = ∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ (4 : ℝ) :=
      λ g => by congr 1; ext x; exact (Real.rpow_natCast _ 4).symm
    have hy := z139_ (K := fourierInv (ψScaledS k : R3 -> ℂ)) (g := (f : R3 -> ℂ)) (p := 4) (by norm_num)
      hKi (by rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (ψScaledS k)).continuous.measurable)
      (z11_ f (by norm_num)) f.continuous.measurable
      (by
        have heq : (λ x : R3 => ∫ y : R3, fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y) =
            (P_dyS k f : R3 -> ℂ) := funext λ x => (z113_ _ _ x).symm
        rw [heq]; exact (P_dyS k f).continuous.aestronglyMeasurable)
    have hconv_eq : (λ x : R3 => ‖∫ y : R3, fourierInv (ψScaledS k : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y‖ ^ (4 : ℝ)) =
        λ x => ‖(P_dyS k f : R3 -> ℂ) x‖ ^ 4 := by
      ext x; rw [← z113_]; exact Real.rpow_natCast _ 4
    have hhy := hy.2
    rw [hconv_eq, ← h4eq, hK_L1] at hhy
    have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hhy (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by have := C_Kψ_nonneg; positivity) (integral_nonneg λ _ => by positivity),
      ← Real.rpow_mul C_Kψ_nonneg, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  calc M⁻¹ * (∫ x : R3, ‖(multOp (invScS j k) (P_dyS k f) : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
      ≤ M⁻¹ * (C_Kinv * (C_Kψ * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 z121_)) (inv_nonneg.mpr hM.le)
    _ = C_Kinv * C_Kψ * M⁻¹ * (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by ring
lemma z41_ (j : Fin 3) (g : R3 -> ℝ) (hg : ContDiff ℝ 1 g)
    (hg_bd : ∃ B : ℝ, ∀ y : R3, |g y| ≤ B ∧ |pd j g y| ≤ B)
    (f : SchwartzMap R3 ℂ) :
    ∫ y : R3, (g y : ℂ) * (schwartzPdc j f : R3 -> ℂ) y =
      - ∫ y : R3, (pd j g y : ℂ) * (f : R3 -> ℂ) y := by
  obtain ⟨B, hB⟩ := hg_bd
  have hB0 : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0).1
  have hgf_int : Integrable (λ y : R3 => (g y : ℂ) * (schwartzPdc j f : R3 -> ℂ) y) volume :=
    ((schwartzPdc j f).integrable.norm.const_mul B).mono'
      ((Complex.continuous_ofReal.comp hg.continuous).mul (schwartzPdc j f).continuous).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB y).1 (norm_nonneg _))
  have hdgf_int : Integrable (λ y : R3 => (pd j g y : ℂ) * (f : R3 -> ℂ) y) volume := by
    have hdg_c : Continuous (pd j g) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (f.integrable.norm.const_mul B).mono'
      ((Complex.continuous_ofReal.comp hdg_c).mul f.continuous).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB y).2 (norm_nonneg _))
  have hfg_int : Integrable (λ y : R3 => (g y : ℂ) * (f : R3 -> ℂ) y) volume :=
    (f.integrable.norm.const_mul B).mono'
      ((Complex.continuous_ofReal.comp hg.continuous).mul f.continuous).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB y).1 (norm_nonneg _))
  let eL : R3 ≃ᵐ ℝ × (Fin 2 -> ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 -> ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (λ _ : Fin 3 => ℝ) j)
  have heL_mp : MeasurePreserving eL (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (λ _ : Fin 3 => ℝ) j)
  have h1d_eq : ∀ (a : ℝ) (v : Fin 2 -> ℝ), eL.symm (a, v) = eL.symm (0, v) + a • e3 j := λ a v => by
    ext i
    change (Fin.insertNth (α := λ _ : Fin 3 => ℝ) j a v) i =
      (Fin.insertNth (α := λ _ : Fin 3 => ℝ) j (0 : ℝ) v) i + a * (e3 j).ofLp i
    by_cases hij : i = j
    · subst hij; simp [e3, PiLp.single_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e3, PiLp.single_apply, Fin.succAbove_ne, Fin.insertNth_apply_succAbove]
  have hderiv_axis : ∀ (v : Fin 2 -> ℝ) (a : ℝ),
      HasDerivAt (λ s : ℝ => (g (eL.symm (s, v)) : ℂ)) (pd j g (eL.symm (a, v)) : ℂ) a ∧
      HasDerivAt (λ s : ℝ => (f : R3 -> ℂ) (eL.symm (s, v))) ((schwartzPdc j f : R3 -> ℂ) (eL.symm (a, v))) a := λ v a => by
    have hline : HasDerivAt (λ s : ℝ => eL.symm (s, v)) (e3 j) a := by
      have hrew : (λ s : ℝ => eL.symm (s, v)) = λ s => eL.symm (0, v) + s • e3 j := funext λ s => h1d_eq s v
      rw [hrew]
      have h1 : HasDerivAt (λ s : ℝ => eL.symm (0, v) + s • e3 j) (0 + (1 : ℝ) • e3 j) a :=
        (hasDerivAt_const a (eL.symm (0, v))).add ((hasDerivAt_id a).smul_const (e3 j))
      rwa [zero_add, one_smul] at h1
    constructor
    · have hg_d : HasFDerivAt g (fderiv ℝ g (eL.symm (a, v))) (eL.symm (a, v)) :=
        (hg.differentiable (by norm_num) (eL.symm (a, v))).hasFDerivAt
      exact (hg_d.comp_hasDerivAt a hline).ofReal_comp
    · have hf_d : HasFDerivAt (f : R3 -> ℂ) (fderiv ℝ (f : R3 -> ℂ) (eL.symm (a, v))) (eL.symm (a, v)) :=
        ((f.smooth 2).differentiable (by norm_num) (eL.symm (a, v))).hasFDerivAt
      exact hf_d.comp_hasDerivAt a hline
  have hL_ch := heL_mp.symm.integral_comp' (g := λ y : R3 => (g y : ℂ) * (schwartzPdc j f : R3 -> ℂ) y)
  have hR_ch := heL_mp.symm.integral_comp' (g := λ y : R3 => (pd j g y : ℂ) * (f : R3 -> ℂ) y)
  rw [← hL_ch, ← hR_ch]
  have h1_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hgf_int
  have h2_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hdgf_int
  have h3_prod := heL_mp.symm.integrable_comp_emb eL.symm.measurableEmbedding |>.mpr hfg_int
  dsimp only [Function.comp_def] at h1_prod h2_prod h3_prod
  rw [integral_prod_symm _ h1_prod, integral_prod_symm _ h2_prod, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1_prod.prod_left_ae, h2_prod.prod_left_ae, h3_prod.prod_left_ae] with v hv1 hv2 hv3
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (λ a _ => (hderiv_axis v a).1) (λ a _ => (hderiv_axis v a).2) hv1 hv2 hv3
  exact hibp
lemma z16_ (j : Fin 3) (g : R3 -> ℝ) (hg : ContDiff ℝ 1 g)
    (Cg Cdg : ℝ) (hCg : ∀ y : R3, |g y| ≤ Cg) (hCdg : ∀ y : R3, |pd j g y| ≤ Cdg)
    (a b : SchwartzMap R3 ℂ) :
    ∫ y : R3, (g y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j b : R3 -> ℂ) y) =
      - ∫ y : R3, ((pd j g y : ℂ) * (a : R3 -> ℂ) y + (g y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) * (b : R3 -> ℂ) y := by
  have hB : ∃ B : ℝ, ∀ y : R3, |g y| ≤ B ∧ |pd j g y| ≤ B :=
    ⟨max Cg Cdg, λ y => ⟨(hCg y).trans (le_max_left _ _), (hCdg y).trans (le_max_right _ _)⟩⟩
  have hibp := z41_ j g hg hB (z143_ a b)
  have hprod_d : ∀ y : R3, (schwartzPdc j (z143_ a b) : R3 -> ℂ) y =
      (schwartzPdc j a : R3 -> ℂ) y * (b : R3 -> ℂ) y + (a : R3 -> ℂ) y * (schwartzPdc j b : R3 -> ℂ) y := λ y => by
    have hfun : (z143_ a b : R3 -> ℂ) = (a : R3 -> ℂ) * (b : R3 -> ℂ) := funext (z91_ a b)
    change fderiv ℝ (z143_ a b : R3 -> ℂ) y (e3 j) = _
    rw [hfun]
    have ha_d : DifferentiableAt ℝ (a : R3 -> ℂ) y := (a.smooth 2).differentiable (by norm_num) y
    have hb_d : DifferentiableAt ℝ (b : R3 -> ℂ) y := (b.smooth 2).differentiable (by norm_num) y
    rw [(ha_d.hasFDerivAt.mul hb_d.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [z83_, z83_]; ring
  have hB0 : 0 ≤ max Cg Cdg := (abs_nonneg (g 0)).trans ((hCg 0).trans (le_max_left _ _))
  have hint_ab : ∀ p q : SchwartzMap R3 ℂ, Integrable (λ y : R3 => (g y : ℂ) * ((p : R3 -> ℂ) y * (q : R3 -> ℂ) y)) volume := λ p q => by
    have hpq : Integrable (λ y : R3 => ‖(p : R3 -> ℂ) y‖ * ‖(q : R3 -> ℂ) y‖) volume :=
      ((p.memLp 2 volume).norm.integrable_sq.add (q.memLp 2 volume).norm.integrable_sq).mono'
        (p.continuous.norm.mul q.continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(p : R3 -> ℂ) y‖ - ‖(q : R3 -> ℂ) y‖)])
    refine (hpq.const_mul (max Cg Cdg)).mono'
      ((Complex.continuous_ofReal.comp hg.continuous).mul (p.continuous.mul q.continuous)).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hCg y).trans (le_max_left _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hint_dg : Integrable (λ y : R3 => (pd j g y : ℂ) * ((a : R3 -> ℂ) y * (b : R3 -> ℂ) y)) volume := by
    have hdg_c : Continuous (pd j g) := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hab : Integrable (λ y : R3 => ‖(a : R3 -> ℂ) y‖ * ‖(b : R3 -> ℂ) y‖) volume :=
      ((a.memLp 2 volume).norm.integrable_sq.add (b.memLp 2 volume).norm.integrable_sq).mono'
        (a.continuous.norm.mul b.continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(a : R3 -> ℂ) y‖ - ‖(b : R3 -> ℂ) y‖)])
    refine (hab.const_mul (max Cg Cdg)).mono'
      ((Complex.continuous_ofReal.comp hdg_c).mul (a.continuous.mul b.continuous)).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hCdg y).trans (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hL : ∫ y : R3, (g y : ℂ) * (schwartzPdc j (z143_ a b) : R3 -> ℂ) y =
      (∫ y : R3, (g y : ℂ) * ((schwartzPdc j a : R3 -> ℂ) y * (b : R3 -> ℂ) y)) +
      (∫ y : R3, (g y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j b : R3 -> ℂ) y)) := by
    rw [← integral_add (hint_ab (schwartzPdc j a) b) (hint_ab a (schwartzPdc j b))]
    refine integral_congr_ae (Eventually.of_forall λ y => by dsimp only; rw [hprod_d y]; ring)
  have hR : ∫ y : R3, ((pd j g y : ℂ) * (a : R3 -> ℂ) y + (g y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) * (b : R3 -> ℂ) y =
      (∫ y : R3, (pd j g y : ℂ) * ((a : R3 -> ℂ) y * (b : R3 -> ℂ) y)) +
      (∫ y : R3, (g y : ℂ) * ((schwartzPdc j a : R3 -> ℂ) y * (b : R3 -> ℂ) y)) := by
    rw [← integral_add hint_dg (hint_ab (schwartzPdc j a) b)]
    refine integral_congr_ae (Eventually.of_forall λ y => by ring)
  simp_rw [z91_] at hibp
  rw [hL] at hibp
  rw [hR]
  linear_combination hibp
lemma z92_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (y : R3) :
    |∑ k : Fin 3, ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      (∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hint_k : ∀ k : Fin 3, Integrable (λ x : R3 => (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) volume := λ k => by
    have hprod_i : Integrable (λ x : R3 => ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖) volume := by
      have h1 := ((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq
      have h2 := (uh.memLp 2 volume).norm.integrable_sq
      refine (h1.add h2).mono' ((schwartzPdc k uh).continuous.norm.mul uh.continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(schwartzPdc k uh : R3 -> ℂ) x‖ - ‖(uh : R3 -> ℂ) x‖)]
    refine hprod_i.mono' ?_ (Eventually.of_forall λ x => ?_)
    · exact (((z58_ hJ hRm hε k).continuous.comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hga : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := by
        have h1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ ‖gaEps J Rm ε (x - y)‖ := by
          have := PiLp.norm_apply_le (gaEps J Rm ε (x - y)) k; rwa [Real.norm_eq_abs] at this
        exact h1.trans (z88_ hJ hRm hε _)
      have him : |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
          ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖ := by
        calc |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|
            ≤ ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)‖ := Complex.abs_im_le_norm _
          _ = ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖ := by rw [norm_mul, Complex.norm_conj]; rfl
      calc |(gaEps J Rm ε (x - y)).ofLp k| * _ ≤ 1 * _ := mul_le_mul hga him (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  rw [← integral_finset_sum Finset.univ λ k _ => hint_k k]
  have hpt : ∀ x : R3, |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      (∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) * ‖(uh : R3 -> ℂ) x‖ := λ x => by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (λ k : Fin 3 => |(gaEps J Rm ε (x - y)).ofLp k|)
      (λ k : Fin 3 => ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖)
    have h1 : |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
        (∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| * ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖) * ‖(uh : R3 -> ℂ) x‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|
          ≤ ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)‖ := Complex.abs_im_le_norm _
        _ = ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ * ‖(uh : R3 -> ℂ) x‖ := by rw [norm_mul, Complex.norm_conj]
    have hga_sq : ∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| ^ 2 ≤ 1 := by
      have heq : ∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| ^ 2 = ‖gaEps J Rm ε (x - y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl λ k _ => by rw [Real.norm_eq_abs]
      rw [heq]
      have hle1 := z88_ hJ hRm hε (x - y)
      nlinarith [norm_nonneg (gaEps J Rm ε (x - y))]
    have hsq1 : Real.sqrt (∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hga_sq
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.sqrt_eq_rpow]
    exact hcs.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsq1)
  have hRHS_m : Measurable (λ x : R3 => (∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum Finset.univ λ k _ => (schwartzPdc k uh).continuous.norm.measurable.pow_const 2).pow_const _
  have hcs_x := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (ENNReal.continuous_ofReal.measurable.comp hRHS_m).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
  have hL : ENNReal.ofReal |∫ x : R3, ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      ∫⁻ x : R3, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ := by
    calc ENNReal.ofReal |_|
        ≤ ∫⁻ x : R3, ENNReal.ofReal |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
            (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| :=
          z4_ _
      _ ≤ ∫⁻ x : R3, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) * ‖(uh : R3 -> ℂ) x‖) :=
          lintegral_mono λ x => ENNReal.ofReal_le_ofReal (hpt x)
      _ = _ := lintegral_congr λ x => ENNReal.ofReal_mul (by positivity)
  have hR1 : (∫⁻ x : R3, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    have hi_k : ∀ k : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) volume := λ k => by
      simpa [z83_] using ((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) (by norm_num),
      ← integral_finset_sum Finset.univ λ k _ => hi_k k,
      ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum Finset.univ λ k _ => hi_k k)
        (Eventually.of_forall λ _ => Finset.sum_nonneg λ _ _ => sq_nonneg _)]
    congr 1; refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  have hR2 : (∫⁻ x : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (uh.memLp 2 volume).norm.integrable_sq (Eventually.of_forall λ _ => sq_nonneg _)]
    congr 1; refine lintegral_congr λ x => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simp only [Pi.mul_apply, Function.comp_apply] at hcs_x
  have hfin := hL.trans hcs_x
  rw [hR1, hR2, ← ENNReal.ofReal_mul (by positivity)] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
lemma z93_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (y : R3) :
    |∑ k : Fin 3, ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      (2 * (Real.exp J * Rm)) ^ (3 / 4 : ℝ) *
        (∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
  set R : ℝ := Real.exp J * Rm
  have hR : 0 < R := by positivity
  have hint_k : ∀ k : Fin 3, Integrable (λ x : R3 => (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) volume := λ k => by
    have hprod_i : Integrable (λ x : R3 => ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖) volume := by
      refine (((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq.add (uh.memLp 2 volume).norm.integrable_sq).mono'
        ((schwartzPdc k uh).continuous.norm.mul uh.continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ x => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(schwartzPdc k uh : R3 -> ℂ) x‖ - ‖(uh : R3 -> ℂ) x‖)])
    refine hprod_i.mono'
      (((z58_ hJ hRm hε k).continuous.comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous)))).aestronglyMeasurable
      (Eventually.of_forall λ x => by
        rw [Real.norm_eq_abs, abs_mul]
        have hga : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := by
          have h1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ ‖gaEps J Rm ε (x - y)‖ := by
            have := PiLp.norm_apply_le (gaEps J Rm ε (x - y)) k; rwa [Real.norm_eq_abs] at this
          exact h1.trans (z88_ hJ hRm hε _)
        have him : |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
            ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖ :=
          (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]; rfl)
        exact (mul_le_mul hga him (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [← integral_finset_sum Finset.univ λ k _ => hint_k k]
  have hzero_out : ∀ x ∉ Metric.closedBall y R,
      ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im = 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    refine Finset.sum_eq_zero λ k _ => ?_
    rw [z68_ hJ hRm hx.le]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hpt : ∀ x : R3, |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      (∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) * ‖(uh : R3 -> ℂ) x‖ := λ x => by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (λ k : Fin 3 => |(gaEps J Rm ε (x - y)).ofLp k|)
      (λ k : Fin 3 => ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖)
    have h1 : |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
        (∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| * ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖) * ‖(uh : R3 -> ℂ) x‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have hsq1 : Real.sqrt (∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have heq : ∑ k : Fin 3, |(gaEps J Rm ε (x - y)).ofLp k| ^ 2 = ‖gaEps J Rm ε (x - y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl λ k _ => by rw [Real.norm_eq_abs]
      rw [heq]; have hle1 := z88_ hJ hRm hε (x - y); nlinarith [norm_nonneg (gaEps J Rm ε (x - y))]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.sqrt_eq_rpow]; exact hcs.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsq1)
  have hRHS_m : Measurable (λ x : R3 => (∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum Finset.univ λ k _ => (schwartzPdc k uh).continuous.norm.measurable.pow_const 2).pow_const _
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs_x := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.closedBall y R)) h22
    (ENNReal.continuous_ofReal.measurable.comp hRHS_m).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
  have hL : ENNReal.ofReal |∫ x in Metric.closedBall y R, ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ := by
    calc ENNReal.ofReal |_|
        ≤ ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal |∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k *
            (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| :=
          z4_ _
      _ ≤ ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) * ‖(uh : R3 -> ℂ) x‖) :=
          lintegral_mono λ x => ENNReal.ofReal_le_ofReal (hpt x)
      _ = _ := lintegral_congr λ x => ENNReal.ofReal_mul (by positivity)
  have hR1 : (∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ((∑ k : Fin 3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)) := by
    refine (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)).trans_eq ?_
    have hi_k : ∀ k : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) volume := λ k => by
      simpa [z83_] using ((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) (by norm_num),
      ← integral_finset_sum Finset.univ λ k _ => hi_k k,
      ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum Finset.univ λ k _ => hi_k k)
        (Eventually.of_forall λ _ => Finset.sum_nonneg λ _ _ => sq_nonneg _)]
    congr 1; refine lintegral_congr λ x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => sq_nonneg _),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  have hR2 : (∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 * R) ^ (3 / 4 : ℝ) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)) := by
    have hcs2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.closedBall y R)) h22
      (aemeasurable_const : AEMeasurable (λ _ : R3 => (1 : ℝ≥0∞)) _)
      (ENNReal.continuous_ofReal.measurable.comp (uh.continuous.norm.measurable.pow_const 2)).aemeasurable
    simp only [Pi.mul_apply, Function.comp_apply] at hcs2
    have hvol_eq : volume (Metric.closedBall y R) = volume (Metric.closedBall (0 : R3) R) := by
      have h1 : Metric.closedBall y R = (λ z : R3 => z + (-y)) ⁻¹' Metric.closedBall (0 : R3) R := by
        ext x; simp only [Metric.mem_closedBall, Set.mem_preimage, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
      rw [h1, measure_preimage_add_right]
    have hvol_le : volume (Metric.closedBall y R) ≤ ENNReal.ofReal ((2 * R) ^ 3) := by
      rw [hvol_eq, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (z40_ hR.le)
    have h4i : Integrable (λ x : R3 => ‖(uh : R3 -> ℂ) x‖ ^ 4) volume := by
      simpa [Real.rpow_ofNat] using z11_ uh (p := 4) (by norm_num)
    have h2_le : ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * R) ^ 3) ^ (1 / 2 : ℝ) * ENNReal.ofReal (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) := by
      have heq_1 : ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal ‖(uh : R3 -> ℂ) x‖ ^ (2 : ℝ) =
          ∫⁻ x in Metric.closedBall y R, (1 : ℝ≥0∞) * ENNReal.ofReal (‖(uh : R3 -> ℂ) x‖ ^ 2) :=
        lintegral_congr λ x => by rw [one_mul, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [heq_1]
      refine hcs2.trans (mul_le_mul' ?_ ?_)
      · simp only [ENNReal.one_rpow, setLIntegral_const, one_mul]
        exact ENNReal.rpow_le_rpow hvol_le (by norm_num)
      · refine ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans_eq ?_) (by norm_num)
        rw [ofReal_integral_eq_lintegral_ofReal h4i (Eventually.of_forall λ _ => by positivity)]
        refine lintegral_congr λ x => by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]; congr 1; ring
    refine (ENNReal.rpow_le_rpow h2_le (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (2 * R) 3, ← Real.rpow_mul (by positivity)]
    congr 2; congr 1; norm_num
  simp only [Pi.mul_apply, Function.comp_apply] at hcs_x
  have hfin := (hL.trans hcs_x).trans (mul_le_mul' hR1 hR2)
  rw [← ENNReal.ofReal_mul (by positivity)] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  linarith
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
noncomputable def C_gφ43 : ℝ :=
  ∑ j : Fin 3, (∫ z : R3, ‖(schwartzPdc j (fourierInv φSchwartz) : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
lemma C_gφ43_nonneg : 0 ≤ C_gφ43 :=
  Finset.sum_nonneg λ _ _ => Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
lemma z7_ {M : ℝ} (hM : 0 < M) (j : Fin 3) (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(schwartzPdc j (P_leS M hM f) : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      C_gφ43 * M ^ (7 / 4 : ℝ) * (∫ x : R3, ‖(f : R3 -> ℂ) x‖) := by
  set K1 : SchwartzMap R3 ℂ := schwartzPdc j (fourierInv φSchwartz)
  set KM : SchwartzMap R3 ℂ := schwartzPdc j (fourierInv (φScaledS M hM))
  have hKM_scale : ∀ z : R3, (KM : R3 -> ℂ) z = (M ^ 4 : ℂ) * (K1 : R3 -> ℂ) (M • z) := λ z => by
    have hbase : (fourierInv (φScaledS M hM) : R3 -> ℂ) =
        λ w : R3 => (M ^ 3 : ℂ) * (fourierInv φSchwartz : R3 -> ℂ) (M • w) := by
      ext w
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
      have hsc : (φScaledS M hM : R3 -> ℂ) = λ ξ => (φSchwartz : R3 -> ℂ) (M⁻¹ • ξ) := by
        ext ξ; rw [φScaledS_apply, φSchwartz_apply]
      rw [hsc]
      simpa [inv_inv] using z56_ φSchwartz hM w
    have hfd1 : HasFDerivAt (λ w : R3 => (fourierInv φSchwartz : R3 -> ℂ) (M • w))
        ((fderiv ℝ (fourierInv φSchwartz : R3 -> ℂ) (M • z)).comp (M • ContinuousLinearMap.id ℝ R3)) z := by
      have hg : DifferentiableAt ℝ (fourierInv φSchwartz : R3 -> ℂ) (M • z) :=
        ((fourierInv φSchwartz).smooth 1).differentiable (by simp) (M • z)
      have hl : HasFDerivAt (λ w : R3 => M • w) (M • ContinuousLinearMap.id ℝ R3) z :=
        (M • ContinuousLinearMap.id ℝ R3).hasFDerivAt
      exact hg.hasFDerivAt.comp z hl
    have hfd2 : HasFDerivAt (λ w : R3 => (M ^ 3 : ℂ) * (fourierInv φSchwartz : R3 -> ℂ) (M • w))
        ((M ^ 3 : ℂ) • ((fderiv ℝ (fourierInv φSchwartz : R3 -> ℂ) (M • z)).comp (M • ContinuousLinearMap.id ℝ R3))) z :=
      hfd1.const_mul (M ^ 3 : ℂ)
    change fderiv ℝ (fourierInv (φScaledS M hM) : R3 -> ℂ) z (e3 j) = _
    rw [hbase, hfd2.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, Complex.real_smul]
    change (M ^ 3 : ℂ) * ((M : ℂ) * (K1 : R3 -> ℂ) (M • z)) = _
    ring
  have hconv : ∀ x : R3, (schwartzPdc j (P_leS M hM f) : R3 -> ℂ) x =
      ∫ y : R3, (KM : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y := λ x => by
    have heq : schwartzPdc j (P_leS M hM f) = multOp (fourier KM) f := by
      refine SchwartzMap.ext λ w => ?_
      have hF : ∀ ξ : R3, fourier ((schwartzPdc j (P_leS M hM f) : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
          fourier ((multOp (fourier KM) f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
        rw [z63_, z117_, z112_]
        have hFKM : (fourier KM : R3 -> ℂ) ξ = ((2 * π * ξ j : ℝ) : ℂ) * Complex.I * ((φBump (M⁻¹ • ξ) : ℝ) : ℂ) := by
          rw [SchwartzMap.fourier_coe, z63_, ← SchwartzMap.fourier_coe,
            FourierTransform.fourier_fourierInv_eq, φScaledS_apply]; push_cast; ring
        rw [hFKM]; push_cast; ring
      have hL : (fourierInv (fourier (schwartzPdc j (P_leS M hM f))) : SchwartzMap R3 ℂ) w =
          (schwartzPdc j (P_leS M hM f)) w :=
        congr_arg (λ h : SchwartzMap R3 ℂ => h w) (z15_ _)
      have hR : (fourierInv (fourier (multOp (fourier KM) f)) : SchwartzMap R3 ℂ) w =
          (multOp (fourier KM) f) w :=
        congr_arg (λ h : SchwartzMap R3 ℂ => h w) (z15_ _)
      rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) w, congrFun (SchwartzMap.fourierInv_coe _) w,
        SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      exact congr_arg (λ g : R3 -> ℂ => fourierInv g w) (funext hF)
    rw [heq, z113_ (fourier KM) f x]
    refine integral_congr_ae (Eventually.of_forall λ y => ?_)
    have hinv : fourierInv ((fourier KM : SchwartzMap R3 ℂ) : R3 -> ℂ) (x - y) = (KM : R3 -> ℂ) (x - y) := by
      have h1 := congr_arg (λ h : SchwartzMap R3 ℂ => h (x - y)) (z15_ KM)
      rwa [congrFun (SchwartzMap.fourierInv_coe _) (x - y)] at h1
    dsimp only; rw [hinv]
  have hKM_norm : (∫ z : R3, ‖(KM : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      (∫ z : R3, ‖(K1 : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * M ^ (7 / 4 : ℝ) := by
    have hpt : (λ z : R3 => ‖(KM : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) =
        λ z => M ^ (4 / 3 : ℝ) * ‖((M ^ 3 : ℝ) : ℂ) * (K1 : R3 -> ℂ) (M • z)‖ ^ (4 / 3 : ℝ) := by
      ext z
      rw [hKM_scale z, norm_mul, norm_mul, Complex.norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hM.le, Real.norm_of_nonneg (by positivity : 0 ≤ M ^ 3),
        Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _),
        ← mul_assoc, ← Real.mul_rpow hM.le (by positivity)]
      congr 2; ring
    rw [hpt, integral_const_mul, z27_ (K := (K1 : R3 -> ℂ)) hM,
      ← mul_assoc, Real.mul_rpow (by positivity) (integral_nonneg λ _ => by positivity), mul_comm]
    congr 1
    rw [show M ^ (4 / 3 : ℝ) * M ^ (3 * (4 / 3 : ℝ) - 3) = M ^ (7 / 3 : ℝ) by
        rw [← Real.rpow_add hM]; congr 1; norm_num,
      ← Real.rpow_mul hM.le]
    congr 1; norm_num
  have hy := z45_ (K := λ z => ENNReal.ofReal ‖(KM : R3 -> ℂ) z‖)
    (g := λ x => ENNReal.ofReal ‖(f : R3 -> ℂ) x‖) (p := 1) (q := 4 / 3) (r := 4 / 3)
    le_rfl (by norm_num) (by norm_num)
    (ENNReal.continuous_ofReal.measurable.comp KM.continuous.norm.measurable)
    (ENNReal.continuous_ofReal.measurable.comp f.continuous.norm.measurable)
  have hpt_le : ∀ x : R3, ENNReal.ofReal (‖(schwartzPdc j (P_leS M hM f) : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ≤
      (∫⁻ y : R3, ENNReal.ofReal ‖(KM : R3 -> ℂ) (x - y)‖ * ENNReal.ofReal ‖(f : R3 -> ℂ) y‖) ^ (4 / 3 : ℝ) := λ x => by
    rw [hconv x, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ENNReal.ofReal ‖∫ y : R3, (KM : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y‖
        ≤ ∫⁻ y : R3, ENNReal.ofReal ‖(KM : R3 -> ℂ) (x - y) * (f : R3 -> ℂ) y‖ :=
          z3_ _
      _ = ∫⁻ y : R3, ENNReal.ofReal ‖(KM : R3 -> ℂ) (x - y)‖ * ENNReal.ofReal ‖(f : R3 -> ℂ) y‖ :=
          lintegral_congr λ y => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  have hLHS : ENNReal.ofReal ((∫ x : R3, ‖(schwartzPdc j (P_leS M hM f) : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ≤
      ENNReal.ofReal ((∫ z : R3, ‖(KM : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * ∫ x : R3, ‖(f : R3 -> ℂ) x‖) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (z11_ (schwartzPdc j (P_leS M hM f)) (by norm_num))
        (Eventually.of_forall λ _ => by positivity)]
    have h34 : (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 := by norm_num
    rw [← h34]
    refine (ENNReal.rpow_le_rpow (lintegral_mono hpt_le) (by norm_num)).trans (hy.trans_eq ?_)
    rw [h34, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (z11_ KM (by norm_num))
        (Eventually.of_forall λ _ => by positivity),
      ofReal_integral_eq_lintegral_ofReal f.integrable.norm (Eventually.of_forall λ _ => norm_nonneg _)]
    congr 1
    · congr 1; refine lintegral_congr λ z => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
    · rw [div_one, ENNReal.rpow_one]; refine lintegral_congr λ x => by rw [ENNReal.rpow_one]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hLHS
  rw [hKM_norm] at hreal
  have hK1_le : (∫ z : R3, ‖(K1 : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ C_gφ43 :=
    Finset.single_le_sum (f := λ i : Fin 3 => (∫ z : R3, ‖(schwartzPdc i (fourierInv φSchwartz) : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ))
      (λ _ _ => Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) (Finset.mem_univ j)
  calc (∫ x : R3, ‖(schwartzPdc j (P_leS M hM f) : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
      ≤ (∫ z : R3, ‖(K1 : R3 -> ℂ) z‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * M ^ (7 / 4 : ℝ) * ∫ x : R3, ‖(f : R3 -> ℂ) x‖ := hreal
    _ ≤ C_gφ43 * M ^ (7 / 4 : ℝ) * ∫ x : R3, ‖(f : R3 -> ℂ) x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le (by positivity))
          (integral_nonneg λ _ => norm_nonneg _)
noncomputable def xFactor (J Rm ε : ℝ) (uh : SchwartzMap R3 ℂ) (y : R3) : ℝ :=
  ∑ k : Fin 3, ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
    (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im
lemma z79_ (uh : SchwartzMap R3 ℂ) (k : Fin 3) :
    Integrable (λ x : R3 => (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) volume := by
  have h1 := ((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq
  have h2 := (uh.memLp 2 volume).norm.integrable_sq
  refine (h1.add h2).mono'
    (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))).aestronglyMeasurable
    (Eventually.of_forall λ x => ?_)
  rw [Real.norm_eq_abs]
  have him : |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      ‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖ :=
    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]; rfl)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖(schwartzPdc k uh : R3 -> ℂ) x‖ - ‖(uh : R3 -> ℂ) x‖)]
lemma z21_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (k : Fin 3) (z : R3) :
    ‖fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) z‖ ≤ 9 / ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ v => ?_
  have hv_exp : v = ∑ j : Fin 3, v.ofLp j • e3 j := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      e3, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv_exp]
  rw [map_sum]
  calc ‖∑ j : Fin 3, fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) z (v.ofLp j • e3 j)‖
      ≤ ∑ j : Fin 3, ‖fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) z (v.ofLp j • e3 j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 3, |v.ofLp j| * |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z| := by
        refine Finset.sum_congr rfl λ j _ => ?_
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; rfl
    _ ≤ ∑ _j : Fin 3, ‖v‖ * (3 / ε) := by
        refine Finset.sum_le_sum λ j _ => mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · have := PiLp.norm_apply_le v j; rwa [Real.norm_eq_abs] at this
        · exact (z52_ hJ hRm hε j k z).trans
            (div_le_div_of_nonneg_left (by norm_num) hε (z140_ hε.le z))
    _ = 9 / ε * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
lemma z34_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (k : Fin 3) (y₀ : R3) :
    HasFDerivAt (λ y : R3 => ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im)
      (∫ x : R3, (-(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) •
        fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y₀)) y₀ := by
  let h : R3 -> ℝ := λ x => (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im
  have hh_int : Integrable h volume := z79_ uh k
  let F : R3 -> R3 -> ℝ := λ y x => (gaEps J Rm ε (x - y)).ofLp k * h x
  let F' : R3 -> R3 -> (R3 →L[ℝ] ℝ) := λ y x => (-(h x)) • fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)
  have hga_cd := z58_ hJ hRm hε k
  have hga_fd_cont : Continuous (fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k)) :=
    hga_cd.continuous_fderiv (by norm_num)
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) volume :=
    Eventually.of_forall λ y => ((hga_cd.continuous.comp (continuous_id.sub continuous_const)).mul
      (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous)))).aestronglyMeasurable
  have hF_int : Integrable (F y₀) volume := by
    refine hh_int.norm.mono' ?_ (Eventually.of_forall λ x => ?_)
    · exact ((hga_cd.continuous.comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous)))).aestronglyMeasurable
    · simp only [F, norm_mul, Real.norm_eq_abs]
      have h1 : |(gaEps J Rm ε (x - y₀)).ofLp k| ≤ 1 := by
        have ha : |(gaEps J Rm ε (x - y₀)).ofLp k| ≤ ‖gaEps J Rm ε (x - y₀)‖ := by
          have := PiLp.norm_apply_le (gaEps J Rm ε (x - y₀)) k; rwa [Real.norm_eq_abs] at this
        exact ha.trans (z88_ hJ hRm hε _)
      exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hF'_meas : AEStronglyMeasurable (F' y₀) volume := by
    exact ((Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))).neg.smul
      (hga_fd_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ y ∈ Metric.ball y₀ 1, ‖F' y x‖ ≤ (9 / ε) * ‖h x‖ :=
    Eventually.of_forall λ x y _ => by
      simp only [F', norm_smul, norm_neg, Real.norm_eq_abs]
      calc |h x| * ‖fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)‖
          ≤ |h x| * (9 / ε) := mul_le_mul_of_nonneg_left (z21_ hJ hRm hε k _) (abs_nonneg _)
        _ = (9 / ε) * ‖h x‖ := by rw [Real.norm_eq_abs, mul_comm]
  have hbound_int : Integrable (λ x : R3 => (9 / ε) * ‖h x‖) volume := hh_int.norm.const_mul (9 / ε)
  have hdiff : ∀ᵐ x ∂volume, ∀ y ∈ Metric.ball y₀ 1, HasFDerivAt (λ y' => F y' x) (F' y x) y :=
    Eventually.of_forall λ x y _ => by
      have hsub : HasFDerivAt (λ y' : R3 => x - y') (-(ContinuousLinearMap.id ℝ R3)) y := by
        have h1 : HasFDerivAt (λ y' : R3 => x - y') (0 - ContinuousLinearMap.id ℝ R3) y :=
          (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
        rwa [zero_sub] at h1
      have hcomp := (hga_cd.differentiable (by norm_num) (x - y)).hasFDerivAt.comp y hsub
      have hmul := hcomp.const_mul (h x)
      have hF_eq : (λ y' : R3 => F y' x) = λ y' => h x * (gaEps J Rm ε (x - y')).ofLp k :=
        funext λ y' => mul_comm _ _
      have hfd_eq : h x • ((fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)).comp (-(ContinuousLinearMap.id ℝ R3))) = F' y x := by
        ext v
        dsimp only [F']
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, mul_neg, neg_mul]
      rw [hF_eq, ← hfd_eq]
      exact hmul
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff
lemma z100_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) : ContDiff ℝ 1 (xFactor J Rm ε uh) := by
  have hfd_eq : ∀ k : Fin 3, fderiv ℝ (λ y : R3 => ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) =
      λ y => ∫ x : R3, (-(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) •
        fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) := λ k => by
    ext y v
    rw [(z34_ hJ hRm hε uh k y).fderiv]
  have hterm_cd : ∀ k : Fin 3, ContDiff ℝ 1 (λ y : R3 => ∫ x : R3, (gaEps J Rm ε (x - y)).ofLp k *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) := λ k => by
    rw [contDiff_one_iff_fderiv]
    refine ⟨λ y => (z34_ hJ hRm hε uh k y).differentiableAt, ?_⟩
    rw [hfd_eq k]
    let h : R3 -> ℝ := λ x => (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im
    have hga_fd_cont : Continuous (fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k)) :=
      (z58_ hJ hRm hε k).continuous_fderiv (by norm_num)
    refine continuous_of_dominated
      (bound := λ x : R3 => (9 / ε) * ‖h x‖) ?_ ?_ ((z79_ uh k).norm.const_mul (9 / ε)) ?_
    · intro y
      exact ((Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))).neg.smul
        (hga_fd_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · intro y; refine Eventually.of_forall λ x => ?_
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      calc |h x| * ‖fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)‖
          ≤ |h x| * (9 / ε) := mul_le_mul_of_nonneg_left (z21_ hJ hRm hε k _) (abs_nonneg _)
        _ = (9 / ε) * ‖h x‖ := by rw [Real.norm_eq_abs, mul_comm]
    · refine Eventually.of_forall λ x => ?_
      exact (continuous_const (y := -(h x))).smul (hga_fd_cont.comp (continuous_const.sub continuous_id))
  exact ContDiff.sum λ k _ => hterm_cd k
lemma z148_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (j : Fin 3) (y : R3) :
    pd j (xFactor J Rm ε uh) y =
      -∑ k : Fin 3, ∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im := by
  have hsum : HasFDerivAt (xFactor J Rm ε uh)
      (∑ k : Fin 3, ∫ x : R3, (-(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im) •
        fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)) y :=
    HasFDerivAt.fun_sum λ k _ => z34_ hJ hRm hε uh k y
  change fderiv ℝ (xFactor J Rm ε uh) y (e3 j) = _
  rw [hsum.fderiv, ContinuousLinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl λ k _ => ?_
  let h : R3 -> ℝ := λ x => (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im
  have hga_fd_cont : Continuous (fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k)) :=
    (z58_ hJ hRm hε k).continuous_fderiv (by norm_num)
  have hint_clm : Integrable (λ x : R3 => (-(h x)) • fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)) volume := by
    refine ((z79_ uh k).norm.const_mul (9 / ε)).mono' ?_ (Eventually.of_forall λ x => ?_)
    · exact ((Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))).neg.smul
        (hga_fd_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (z21_ hJ hRm hε k _) (abs_nonneg _)
  have heval : (∫ x : R3, (-(h x)) • fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)) (e3 j) =
      ∫ x : R3, ((-(h x)) • fderiv ℝ (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)) (e3 j) :=
    ContinuousLinearMap.integral_apply hint_clm (e3 j)
  rw [heval, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall λ x => ?_)
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, pd]
  ring
lemma z94_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (j : Fin 3) (y : R3) :
    |pd j (xFactor J Rm ε uh) y| ≤
      (3 / ε) * ∑ k : Fin 3, ∫ x : R3, |(fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| := by
  rw [z148_ hJ hRm hε uh j y, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)
  rw [← integral_const_mul]
  have habs_int : |∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| ≤
      ∫ x : R3, |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (λ x : R3 => pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
        (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im)
  refine habs_int.trans ?_
  have hint_l : Integrable (λ x : R3 => |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
      (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|) volume := by
    have hpd_c : Continuous (λ z : R3 => pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) :=
      ((z58_ hJ hRm hε k).continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine ((z79_ uh k).norm.const_mul (3 / ε)).mono'
      (((hpd_c.comp (continuous_id.sub continuous_const)).mul
        (Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous)))).abs).aestronglyMeasurable
      (Eventually.of_forall λ x => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((z52_ hJ hRm hε j k _).trans
      (div_le_div_of_nonneg_left (by norm_num) hε (z140_ hε.le _))) (abs_nonneg _)
  refine integral_mono hint_l ((z79_ uh k).abs.const_mul (3 / ε)) λ x => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((z52_ hJ hRm hε j k _).trans
    (div_le_div_of_nonneg_left (by norm_num) hε (z140_ hε.le _))) (abs_nonneg _)
lemma z101_ {J Rm ε : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (uh : SchwartzMap R3 ℂ) (j : Fin 3) :
    (∫⁻ y : R3, ENNReal.ofReal (|pd j (xFactor J Rm ε uh) y| ^ 4)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (72 * (Real.exp J * Rm) ^ (1 / 2 : ℝ) *
        (∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)) := by
  set R : ℝ := Real.exp J * Rm
  have hR : 0 < R := by positivity
  set G : ℝ := (∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) ^ (1 / 2 : ℝ)
  set U4 : ℝ := (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
  have hG_nn : 0 ≤ G := Real.rpow_nonneg (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) _
  have hU4_nn : 0 ≤ U4 := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  let Ik : Fin 3 -> R3 -> ℝ≥0∞ := λ k y =>
    ∫⁻ x : R3, ENNReal.ofReal |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y)| *
      ENNReal.ofReal (‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖)
  have hpt : ∀ y : R3, ENNReal.ofReal |pd j (xFactor J Rm ε uh) y| ≤ ∑ k : Fin 3, Ik k y := λ y => by
    rw [z148_ hJ hRm hε uh j y, abs_neg]
    calc ENNReal.ofReal |∑ k : Fin 3, ∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
            (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|
        ≤ ENNReal.ofReal (∑ k : Fin 3, |∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
            (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ k : Fin 3, ENNReal.ofReal |∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
            (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| :=
          ENNReal.ofReal_sum_of_nonneg λ _ _ => abs_nonneg _
      _ ≤ ∑ k : Fin 3, Ik k y := by
          refine Finset.sum_le_sum λ k _ => ?_
          calc ENNReal.ofReal |∫ x : R3, pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
                  (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im|
              ≤ ∫⁻ x : R3, ENNReal.ofReal |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (x - y) *
                  (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im| :=
                z4_ _
            _ ≤ Ik k y := by
                refine lintegral_mono λ x => ?_
                rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
                refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
                exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]; rfl)
  have hIk_bd : ∀ k : Fin 3, (∫⁻ y : R3, (Ik k y) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (24 * R ^ (1 / 2 : ℝ) * G * U4) := λ k => by
    let Kk : R3 -> ℝ≥0∞ := λ z => ENNReal.ofReal |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (-z)|
    let hk : R3 -> ℝ≥0∞ := λ x => ENNReal.ofReal (‖(schwartzPdc k uh : R3 -> ℂ) x‖ * ‖(uh : R3 -> ℂ) x‖)
    have hpd_c : Continuous (λ z : R3 => pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) :=
      ((z58_ hJ hRm hε k).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hKk_m : Measurable Kk :=
      ENNReal.continuous_ofReal.measurable.comp ((hpd_c.comp continuous_neg).abs.measurable)
    have hhk_m : Measurable hk :=
      ENNReal.continuous_ofReal.measurable.comp ((schwartzPdc k uh).continuous.norm.mul uh.continuous.norm).measurable
    have hy := z45_ (K := Kk) (g := hk) (p := 4 / 3) (q := 4) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) hKk_m hhk_m
    have hIk_eq : ∀ y : R3, Ik k y = ∫⁻ x : R3, Kk (y - x) * hk x := λ y =>
      lintegral_congr λ x => by simp only [Kk, hk, neg_sub]
    simp_rw [hIk_eq]
    have hK2 : (∫⁻ z : R3, (Kk z) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (24 * R ^ (1 / 2 : ℝ)) := by
      have hneg_eq : ∫⁻ z : R3, (Kk z) ^ (2 : ℝ) =
          ∫⁻ z : R3, ENNReal.ofReal ((pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) ^ 2) := by
        have hch := (Measure.measurePreserving_neg (volume : Measure R3)).lintegral_comp_emb
          (MeasurableEquiv.neg R3).measurableEmbedding
          (λ z : R3 => ENNReal.ofReal ((pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) ^ 2))
        rw [← hch]; refine lintegral_congr λ z => ?_
        dsimp only [Kk, MeasurableEquiv.neg_apply]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      rw [hneg_eq]
      have hint_pd : Integrable (λ z : R3 => (pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) ^ 2) volume := by
        have hsupp : HasCompactSupport (λ z : R3 => (pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) ^ 2) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R) ?_
          intro z hz; rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          have hev : (λ w : R3 => (gaEps J Rm ε w).ofLp k) =ᶠ[𝓝 z] λ _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
            rw [z68_ hJ hRm hw.le]; rfl
          exact hz (by change (fderiv ℝ _ z (e3 j)) ^ 2 = 0; rw [hev.fderiv_eq]; simp)
        exact (hpd_c.pow 2).integrable_of_hasCompactSupport hsupp
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pd (Eventually.of_forall λ _ => sq_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (∫ z : R3, (pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) ^ 2) ^ (1 / 2 : ℝ)
          ≤ (576 * R) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _)
            (z13_ hJ hRm hε j k) (by norm_num)
        _ = 24 * R ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hR.le, show (576 : ℝ) = 24 ^ 2 by norm_num,
              ← Real.rpow_natCast 24 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hh43 : (∫⁻ x : R3, (hk x) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤ ENNReal.ofReal (G * U4) := by
      have h32_3 : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h32_3
        (ENNReal.continuous_ofReal.measurable.comp ((schwartzPdc k uh).continuous.norm.measurable.pow_const (4 / 3 : ℝ))).aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp (uh.continuous.norm.measurable.pow_const (4 / 3 : ℝ))).aemeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      have hrew : ∫⁻ x : R3, (hk x) ^ (4 / 3 : ℝ) =
          ∫⁻ x : R3, ENNReal.ofReal (‖(schwartzPdc k uh : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) *
            ENNReal.ofReal (‖(uh : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) := by
        refine lintegral_congr λ x => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
      rw [hrew, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]
      refine (ENNReal.rpow_le_rpow hho (by norm_num)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 : ℝ) / (3 / 2 : ℝ) * (3 / 4 : ℝ) = 1 / 2 by norm_num,
        show (1 : ℝ) / 3 * (3 / 4 : ℝ) = 1 / 4 by norm_num,
        ENNReal.ofReal_mul hG_nn]
      refine mul_le_mul' ?_ ?_
      · have h1 : ∫⁻ x : R3, ENNReal.ofReal (‖(schwartzPdc k uh : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
            ENNReal.ofReal (∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) := by
          have hi_k : Integrable (λ x : R3 => ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 k)‖ ^ 2) volume := by
            simpa [z83_] using ((schwartzPdc k uh).memLp 2 volume).norm.integrable_sq
          rw [ofReal_integral_eq_lintegral_ofReal hi_k (Eventually.of_forall λ _ => sq_nonneg _)]
          refine lintegral_congr λ x => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_mul (norm_nonneg _), show (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]; rfl
        rw [h1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _)
          (Finset.single_le_sum (f := λ i : Fin 3 => ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 i)‖ ^ 2)
            (λ _ _ => integral_nonneg λ _ => sq_nonneg _) (Finset.mem_univ k)) (by norm_num))
      · have h2 : ∫⁻ x : R3, ENNReal.ofReal (‖(uh : R3 -> ℂ) x‖ ^ (4 / 3 : ℝ)) ^ (3 : ℝ) =
            ENNReal.ofReal (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
          have h4i : Integrable (λ x : R3 => ‖(uh : R3 -> ℂ) x‖ ^ 4) volume := by
            simpa [Real.rpow_ofNat] using z11_ uh (p := 4) (by norm_num)
          rw [ofReal_integral_eq_lintegral_ofReal h4i (Eventually.of_forall λ _ => by positivity)]
          refine lintegral_congr λ x => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_mul (norm_nonneg _), show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h2, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]
    refine hy.trans ((mul_le_mul' hK2 hh43).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsum4 : ∀ a : Fin 3 -> ℝ≥0∞, (∑ k : Fin 3, a k) ^ (4 : ℝ) ≤ 27 * ∑ k : Fin 3, (a k) ^ (4 : ℝ) := λ a => by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, ENNReal.rpow_natCast]
    simp_rw [ENNReal.rpow_natCast]
    have h27 : ∀ x y z : ℝ≥0∞, (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := λ x y z => by
      by_cases hx : x = ⊤; · subst hx; simp
      by_cases hy : y = ⊤; · subst hy; simp
      by_cases hz : z = ⊤; · subst hz; simp
      lift x to ℝ≥0 using hx; lift y to ℝ≥0 using hy; lift z to ℝ≥0 using hz
      have hreal : ((x : ℝ) + y + z) ^ 4 ≤ 27 * ((x : ℝ) ^ 4 + (y : ℝ) ^ 4 + (z : ℝ) ^ 4) := by
        have h1 : ((x : ℝ) + y + z) ^ 2 ≤ 3 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) := by
          nlinarith [sq_nonneg ((x : ℝ) - y), sq_nonneg ((y : ℝ) - z), sq_nonneg ((z : ℝ) - x)]
        have h2 : ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2 ≤ 3 * ((x : ℝ) ^ 4 + (y : ℝ) ^ 4 + (z : ℝ) ^ 4) := by
          nlinarith [sq_nonneg ((x : ℝ) ^ 2 - (y : ℝ) ^ 2), sq_nonneg ((y : ℝ) ^ 2 - (z : ℝ) ^ 2),
            sq_nonneg ((z : ℝ) ^ 2 - (x : ℝ) ^ 2)]
        have hnn : 0 ≤ (x : ℝ) + y + z := by positivity
        nlinarith [sq_nonneg ((x : ℝ) + y + z), sq_nonneg ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2)]
      exact_mod_cast hreal
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact h27 (a 0) (a 1) (a 2)
  have hL : ∫⁻ y : R3, ENNReal.ofReal (|pd j (xFactor J Rm ε uh) y| ^ 4) ≤
      27 * ∑ k : Fin 3, ∫⁻ y : R3, (Ik k y) ^ (4 : ℝ) := by
    calc ∫⁻ y : R3, ENNReal.ofReal (|pd j (xFactor J Rm ε uh) y| ^ 4)
        ≤ ∫⁻ y : R3, (∑ k : Fin 3, Ik k y) ^ (4 : ℝ) := by
          refine lintegral_mono λ y => ?_
          rw [← Real.rpow_natCast _ 4, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
          exact ENNReal.rpow_le_rpow (hpt y) (by norm_num)
      _ ≤ ∫⁻ y : R3, 27 * ∑ k : Fin 3, (Ik k y) ^ (4 : ℝ) := lintegral_mono λ y => hsum4 (λ k => Ik k y)
      _ = 27 * ∫⁻ y : R3, ∑ k : Fin 3, (Ik k y) ^ (4 : ℝ) := lintegral_const_mul' 27 _ (by simp)
      _ = 27 * ∑ k : Fin 3, ∫⁻ y : R3, (Ik k y) ^ (4 : ℝ) := by
          congr 1
          refine lintegral_finset_sum Finset.univ λ k _ => ?_
          have hpd_c : Continuous (λ z : R3 => pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) z) :=
            ((z58_ hJ hRm hε k).continuous_fderiv (by norm_num)).clm_apply continuous_const
          have hm : Measurable (λ p : R3 × R3 =>
              ENNReal.ofReal |pd j (λ w : R3 => (gaEps J Rm ε w).ofLp k) (p.2 - p.1)| *
              ENNReal.ofReal (‖(schwartzPdc k uh : R3 -> ℂ) p.2‖ * ‖(uh : R3 -> ℂ) p.2‖)) :=
            (ENNReal.continuous_ofReal.measurable.comp ((hpd_c.comp (continuous_snd.sub continuous_fst)).abs.measurable)).mul
              (ENNReal.continuous_ofReal.measurable.comp (((schwartzPdc k uh).continuous.norm.mul uh.continuous.norm).comp continuous_snd).measurable)
          exact (hm.lintegral_prod_right').pow_const (4 : ℝ)
  have hsum_le : ∑ k : Fin 3, ∫⁻ y : R3, (Ik k y) ^ (4 : ℝ) ≤
      3 * ENNReal.ofReal (24 * R ^ (1 / 2 : ℝ) * G * U4) ^ (4 : ℝ) := by
    calc ∑ k : Fin 3, ∫⁻ y : R3, (Ik k y) ^ (4 : ℝ)
        ≤ ∑ _k : Fin 3, ENNReal.ofReal (24 * R ^ (1 / 2 : ℝ) * G * U4) ^ (4 : ℝ) := by
          refine Finset.sum_le_sum λ k _ => ?_
          have h4 := ENNReal.rpow_le_rpow (hIk_bd k) (by norm_num : (0 : ℝ) ≤ 4)
          rwa [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one] at h4
      _ = 3 * ENNReal.ofReal (24 * R ^ (1 / 2 : ℝ) * G * U4) ^ (4 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine (ENNReal.rpow_le_rpow (hL.trans (mul_le_mul' le_rfl hsum_le)) (by norm_num)).trans_eq ?_
  rw [← mul_assoc, show (27 : ℝ≥0∞) * 3 = ENNReal.ofReal (3 ^ 4) by norm_num,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num),
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring
lemma z102_ {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) :
    ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_gtS M hM f : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤
      ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2 := by
  refine Finset.sum_le_sum λ j _ => ?_
  change ∫ x : R3, ‖(schwartzPdc j (P_gtS M hM f) : R3 -> ℂ) x‖ ^ 2 ≤
    ∫ x : R3, ‖(schwartzPdc j f : R3 -> ℂ) x‖ ^ 2
  rw [z119_, z119_]
  have hi1 : Integrable (λ ξ : R3 => ‖fourier (schwartzPdc j (P_gtS M hM f) : R3 -> ℂ) ξ‖ ^ 2) volume := by
    simpa [SchwartzMap.fourier_coe] using ((fourier (schwartzPdc j (P_gtS M hM f))).memLp 2 volume).norm.integrable_sq
  have hi2 : Integrable (λ ξ : R3 => ‖fourier (schwartzPdc j f : R3 -> ℂ) ξ‖ ^ 2) volume := by
    simpa [SchwartzMap.fourier_coe] using ((fourier (schwartzPdc j f)).memLp 2 volume).norm.integrable_sq
  refine integral_mono hi1 hi2 λ ξ => ?_
  have hF : fourier (schwartzPdc j (P_gtS M hM f) : R3 -> ℂ) ξ =
      ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (schwartzPdc j f : R3 -> ℂ) ξ := by
    rw [z63_, z63_, fourier_P_gtS hM f ξ]; ring
  rw [hF, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _))]
  have hle1 : (1 - φBump (M⁻¹ • ξ)) ^ 2 ≤ 1 := by
    have h0 := φBump_nonneg (M⁻¹ • ξ); have h1 := φBump_le_one (M⁻¹ • ξ); nlinarith
  exact mul_le_of_le_one_left (sq_nonneg _) hle1
lemma z61_ {n : ℤ} {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (f : SchwartzMap R3 ℂ) :
    P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) f =
      P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (P_gtS ((2 : ℝ) ^ n) (by positivity) f) := by
  refine SchwartzMap.ext λ x => ?_
  have hF : ∀ ξ : R3, fourier (P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) f : R3 -> ℂ) ξ =
      fourier (P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (P_gtS ((2 : ℝ) ^ n) (by positivity) f) : R3 -> ℂ) ξ := λ ξ => by
    rw [fourier_P_gtS, fourier_P_gtS, fourier_P_gtS, ← mul_assoc]
    congr 1; norm_cast
    by_cases hsmall : ‖((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ‖ ≤ 1
    · rw [φBump_eq_one hsmall]; ring
    · push Not at hsmall
      have hbig : 2 ≤ ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hsmall ⊢
        have hpow : (2 : ℝ) ^ (n + (k₀ : ℤ)) = (2 : ℝ) ^ n * (2 : ℝ) ^ (k₀ : ℤ) := by
          rw [zpow_add₀ (by norm_num)]
        have hk4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k₀ : ℤ) := by
          rw [zpow_natCast]
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) hk₀
        rw [hpow, mul_inv] at hsmall
        have h1 : (2 : ℝ) ^ (k₀ : ℤ) < ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ := by
          have := mul_lt_mul_of_pos_right hsmall (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k₀ : ℤ))
          field_simp at this ⊢; linarith
        linarith
      rw [φBump_eq_zero hbig]; ring
  have hL := congr_arg (λ h : SchwartzMap R3 ℂ => h x)
    (z15_ (P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) f))
  have hR := congr_arg (λ h : SchwartzMap R3 ℂ => h x)
    (z15_ (P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (P_gtS ((2 : ℝ) ^ n) (by positivity) f)))
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext hF)
lemma z103_ (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) (f : SchwartzMap R3 ℂ) :
    ∑ k ∈ Finset.Ioc m₁ m₂, P_dyS k f =
      P_leS ((2 : ℝ) ^ m₂) (by positivity) f - P_leS ((2 : ℝ) ^ m₁) (by positivity) f := by
  refine SchwartzMap.ext λ x => ?_
  have hF : ∀ ξ : R3, fourier ((∑ k ∈ Finset.Ioc m₁ m₂, P_dyS k f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
      fourier ((P_leS ((2 : ℝ) ^ m₂) (by positivity) f - P_leS ((2 : ℝ) ^ m₁) (by positivity) f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ := λ ξ => by
    have hL_f : fourier ((∑ k ∈ Finset.Ioc m₁ m₂, P_dyS k f : SchwartzMap R3 ℂ) : R3 -> ℂ) ξ =
        ∑ k ∈ Finset.Ioc m₁ m₂, fourier (P_dyS k f : R3 -> ℂ) ξ := by
      rw [← congrFun (SchwartzMap.fourier_coe _) ξ]
      change (SchwartzMap.fourierTransformCLM ℂ (∑ k ∈ Finset.Ioc m₁ m₂, P_dyS k f)) ξ = _
      rw [map_sum, SchwartzMap.sum_apply]
      refine Finset.sum_congr rfl λ k _ => ?_
      change (fourier (P_dyS k f)) ξ = _; rw [congrFun (SchwartzMap.fourier_coe _) ξ]
    rw [hL_f, z59_, z117_, z117_]
    simp_rw [P_dyS, z112_, ψScaledS_apply]
    rw [← Finset.sum_mul]
    have hcast : ∑ k ∈ Finset.Ioc m₁ m₂, (((φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ)) =
        (((∑ k ∈ Finset.Ioc m₁ m₂, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    have htel : ∑ k ∈ Finset.Ioc m₁ m₂, (φBump (((2 : ℝ) ^ k)⁻¹ • ξ) - φBump (((2 : ℝ) ^ (k - 1))⁻¹ • ξ)) =
        φBump (((2 : ℝ) ^ m₂)⁻¹ • ξ) - φBump (((2 : ℝ) ^ m₁)⁻¹ • ξ) := by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, m₂ = m₁ + (d : ℤ) := ⟨(m₂ - m₁).toNat, by omega⟩
      clear hm hL_f hcast
      induction d with
      | zero => simp
      | succ d ih =>
        have hIoc : Finset.Ioc m₁ (m₁ + ((d + 1 : ℕ) : ℤ)) =
            insert (m₁ + ((d + 1 : ℕ) : ℤ)) (Finset.Ioc m₁ (m₁ + (d : ℤ))) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
        have hsub1 : m₁ + ((d + 1 : ℕ) : ℤ) - 1 = m₁ + (d : ℤ) := by omega
        rw [hsub1]; ring
    rw [htel]; push_cast; ring
  have hL := congr_arg (λ h : SchwartzMap R3 ℂ => h x)
    (z15_ (∑ k ∈ Finset.Ioc m₁ m₂, P_dyS k f : SchwartzMap R3 ℂ))
  have hR := congr_arg (λ h : SchwartzMap R3 ℂ => h x)
    (z15_ (P_leS ((2 : ℝ) ^ m₂) (by positivity) f - P_leS ((2 : ℝ) ^ m₁) (by positivity) f : SchwartzMap R3 ℂ))
  rw [← hL, ← hR, congrFun (SchwartzMap.fourierInv_coe _) x, congrFun (SchwartzMap.fourierInv_coe _) x,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact congr_arg (λ g : R3 -> ℂ => fourierInv g x) (funext hF)
lemma z104_ (n : ℤ) (k₀ : ℕ) (f : SchwartzMap R3 ℂ) :
    ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ ((∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k f : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤
      (4 * Real.pi * (2 : ℝ) ^ k₀) ^ 2 * ((2 : ℝ) ^ n) ^ 2 *
        ∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) f : R3 -> ℂ) x‖ ^ 2 := by
  set umid := ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k f
  set uh := P_gtS ((2 : ℝ) ^ n) (by positivity) f
  have hsum_eq : umid = P_leS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) f - P_leS ((2 : ℝ) ^ n) (by positivity) f :=
    z103_ n (n + k₀) (by omega) f
  have hkin := z31_ umid
  have hint_j : ∀ j : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (umid : R3 -> ℂ) x (e3 j)‖ ^ 2) volume := λ j => by
    simpa [z83_] using ((schwartzPdc j umid).memLp 2 volume).norm.integrable_sq
  rw [← integral_finset_sum Finset.univ λ j _ => hint_j j, hkin, z119_ uh]
  have hF_mid : ∀ ξ : R3, fourier (umid : R3 -> ℂ) ξ =
      ((φBump (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ) - φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ := λ ξ => by
    rw [hsum_eq, z59_, z117_, z117_]; push_cast; ring
  have hF_uh : ∀ ξ : R3, fourier (uh : R3 -> ℂ) ξ =
      ((1 - φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ := λ ξ =>
    fourier_P_gtS (by positivity) f ξ
  have hi_L : Integrable (λ ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (umid : R3 -> ℂ) ξ‖ ^ 2) volume := by
    have h1 : ∀ j : Fin 3, Integrable (λ ξ : R3 => ‖fourier (schwartzPdc j umid : R3 -> ℂ) ξ‖ ^ 2) volume := λ j => by
      simpa [SchwartzMap.fourier_coe] using ((fourier (schwartzPdc j umid)).memLp 2 volume).norm.integrable_sq
    refine ((integrable_finset_sum Finset.univ λ j _ => h1 j).const_mul (1 / (4 * Real.pi ^ 2))).congr
      (Eventually.of_forall λ ξ => ?_)
    have hsq_n : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hterm : ∀ j : Fin 3, ‖fourier (schwartzPdc j umid : R3 -> ℂ) ξ‖ ^ 2 =
        (4 * Real.pi ^ 2 * ‖fourier (umid : R3 -> ℂ) ξ‖ ^ 2) * (ξ j) ^ 2 := λ j => by
      rw [z63_, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    dsimp only; simp_rw [hterm, ← Finset.mul_sum, hsq_n]
    field_simp [Real.pi_pos.ne']
  have hi_R : Integrable (λ ξ : R3 => ‖fourier (uh : R3 -> ℂ) ξ‖ ^ 2) volume := by
    simpa [SchwartzMap.fourier_coe] using ((fourier uh).memLp 2 volume).norm.integrable_sq
  rw [show (4 * Real.pi * (2 : ℝ) ^ k₀) ^ 2 * ((2 : ℝ) ^ n) ^ 2 * ∫ ξ : R3, ‖fourier (uh : R3 -> ℂ) ξ‖ ^ 2 =
      (4 * Real.pi ^ 2) * ((2 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) ^ 2 * ∫ ξ : R3, ‖fourier (uh : R3 -> ℂ) ξ‖ ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
  rw [← integral_const_mul]
  refine integral_mono hi_L (hi_R.const_mul _) λ ξ => ?_
  rw [hF_mid ξ, hF_uh ξ, norm_mul, norm_mul,
    mul_pow (‖((φBump (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ) - φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ)‖),
    mul_pow (‖((1 - φBump (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ)‖),
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases hbig : 2 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n ≤ ‖ξ‖
  · have h2hi : 2 ≤ ‖((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_add₀ (by norm_num), zpow_natCast,
        le_inv_mul_iff₀ (by positivity)]; linarith
    have h2lo : 2 ≤ ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    rw [φBump_eq_zero h2hi, φBump_eq_zero h2lo]; simp only [sub_self, zero_pow two_ne_zero, zero_mul, mul_zero]; positivity
  · push Not at hbig
    have hmon : φBump (((2 : ℝ) ^ n)⁻¹ • ξ) ≤ φBump (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ) := by
      unfold φBump
      refine Real.smoothTransition.monotone ?_
      have hnorm : ‖((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ‖ ≤ ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact inv_anti₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have hsq : ‖((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ‖ ^ 2 ≤ ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith
    have hdiff_le : (φBump (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ) - φBump (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 ≤
        (1 - φBump (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 := by
      have h1 := φBump_le_one (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hξ_sq : ‖ξ‖ ^ 2 ≤ (2 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbig.le 2
    calc ‖ξ‖ ^ 2 * ((φBump (((2 : ℝ) ^ (n + (k₀ : ℤ)))⁻¹ • ξ) - φBump (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2)
        ≤ (2 * (2 : ℝ) ^ k₀ * (2 : ℝ) ^ n) ^ 2 * ((1 - φBump (((2 : ℝ) ^ n)⁻¹ • ξ)) ^ 2 * ‖fourier (f : R3 -> ℂ) ξ‖ ^ 2) :=
          mul_le_mul hξ_sq (mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg _)) (by positivity) (by positivity)
lemma z42_ (f : SchwartzMap R3 ℂ) :
    Tendsto (λ N : ℕ => ∫ ξ : R3, (1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)) * ‖fourier (f : R3 -> ℂ) ξ‖)
      atTop (𝓝 0) := by
  have hfi : Integrable (λ ξ : R3 => ‖fourier (f : R3 -> ℂ) ξ‖) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (fourier f).integrable.norm
  have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (λ ξ => ‖fourier (f : R3 -> ℂ) ξ‖) ?_ hfi ?_ ?_
  · intro N
    have hc : Continuous (fourier (f : R3 -> ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (fourier f).continuous
    have hsc : Continuous (λ ξ : R3 => ((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) := continuous_const_smul (((2 : ℝ) ^ (N : ℤ))⁻¹)
    exact ((continuous_const.sub (z142_φBump_loc.comp hsc)).mul hc.norm).aestronglyMeasurable
  · intro N; refine Eventually.of_forall λ ξ => ?_
    have h0' : 0 ≤ 1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) := sub_nonneg.mpr (φBump_le_one _)
    have h1' : 1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) ≤ 1 := by linarith [φBump_nonneg (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)]
    rw [Real.norm_of_nonneg (mul_nonneg h0' (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) h1'
  · refine Eventually.of_forall λ ξ => ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖ξ‖
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hle1 : ‖((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one, zpow_natCast]
      have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [φBump_eq_one hle1, sub_self, zero_mul]
lemma z9_ {M : ℝ} (hM : 0 < M) (f : SchwartzMap R3 ℂ) (y : R3) :
    ‖(P_gtS M hM f : R3 -> ℂ) y‖ ≤ ∫ ξ : R3, (1 - φBump (M⁻¹ • ξ)) * ‖fourier (f : R3 -> ℂ) ξ‖ := by
  have heq : (P_gtS M hM f : R3 -> ℂ) y =
      fourierInv (λ ξ : R3 => ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ) y := by
    have hF : fourier (P_gtS M hM f : R3 -> ℂ) = λ ξ => ((1 - φBump (M⁻¹ • ξ) : ℝ) : ℂ) * fourier (f : R3 -> ℂ) ξ :=
      funext λ ξ => fourier_P_gtS hM f ξ
    have hinv := congr_arg (λ h : SchwartzMap R3 ℂ => h y) (z15_ (P_gtS M hM f))
    rw [← hinv, congrFun (SchwartzMap.fourierInv_coe _) y, SchwartzMap.fourier_coe, hF]
  rw [heq, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall λ ξ => ?_))
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (φBump_le_one _))]
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
noncomputable abbrev C_inv4 : ℝ := C_Kinv * C_Kψ
lemma z126_ : 0 ≤ C_inv4 := mul_nonneg z121_ C_Kψ_nonneg
lemma z35_ (j : Fin 3) (f : SchwartzMap R3 ℂ) (y : R3) :
    (schwartzPdc j (z133_ f) : R3 -> ℂ) y = starRingEnd ℂ ((schwartzPdc j f : R3 -> ℂ) y) := by
  change fderiv ℝ (λ w : R3 => starRingEnd ℂ ((f : R3 -> ℂ) w)) y (e3 j) =
    starRingEnd ℂ (fderiv ℝ (f : R3 -> ℂ) y (e3 j))
  have hf_d : DifferentiableAt ℝ (f : R3 -> ℂ) y := (f.smooth 1).differentiable (by simp) y
  have hcomp : HasFDerivAt (λ w : R3 => Complex.conjCLE ((f : R3 -> ℂ) w))
      ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ (f : R3 -> ℂ) y)) y :=
    Complex.conjCLE.hasFDerivAt.comp y hf_d.hasFDerivAt
  change fderiv ℝ (λ w : R3 => Complex.conjCLE ((f : R3 -> ℂ) w)) y (e3 j) = _
  rw [hcomp.fderiv]; rfl
lemma z80_ (f : SchwartzMap R3 ℂ) :
    (∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      4 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have h1 : ∫ x : R3, ‖(f : R3 -> ℂ) x‖ ^ 6 ≤ 4096 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ 3 := OMA.Energy3D.z95_ f
  have hpow := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  refine hpow.trans_eq ?_
  have hGnn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f : R3 -> ℂ) x (e3 j)‖ ^ 2 :=
    Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _
  rw [Real.mul_rpow (by norm_num) (pow_nonneg hGnn 3),
    show (4096 : ℝ) = 4 ^ 6 by norm_num, ← Real.rpow_natCast 4 6, ← Real.rpow_mul (by norm_num),
    show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast _ 3, ← Real.rpow_mul hGnn, show ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 / 2 by norm_num]
lemma z134_ {J Rm ε E M η U_inf : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hM : 0 < M) (hη : 0 < η) (hU : 0 ≤ U_inf)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E)
    (hsmall : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM u : R3 -> ℂ) x (e3 j)‖ ^ 2) +
      M ^ 2 * (∫ x : R3, ‖(P_gtS M hM u : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2)
    (hUl_inf : ∀ x : R3, ‖(P_leS M hM u : R3 -> ℂ) x‖ ≤ U_inf) :
    let uh := P_gtS M hM u
    let ul := P_leS M hM u
    |∫ y : R3, ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        xFactor J Rm ε uh y| ≤
      (5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * M ^ (-3 : ℤ) * U_inf ^ 4 := by
  intro uh ul
  have hgrad_uh : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ hM u).trans hgrad_u) (by norm_num)
  have huh_L2 : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ η * M⁻¹ := by
    have h1 : M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ul : R3 -> ℂ) x (e3 j)‖ ^ 2 :=
        Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _
      linarith
    have h2 : ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ (η * M⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have h3 := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  have hul_grad : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ul : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ η := by
    have h1 : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ul : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 := by
        exact mul_nonneg (sq_nonneg _) (integral_nonneg λ _ => sq_nonneg _)
      linarith
    have h2 := Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hη.le,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
  have hF_bd : ∀ y : R3, |xFactor J Rm ε uh y| ≤ (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) := λ y =>
    (z92_ hJ hRm hε uh y).trans (mul_le_mul hgrad_uh huh_L2 (by positivity) (by positivity))
  have hP_L2 : (∫ y : R3, ‖(P_gtS M hM (z110_ ul) : R3 -> ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (5 / (2 * Real.pi)) * M⁻¹ * U_inf ^ 4 * η := by
    have h1 := z97_ hM (z110_ ul)
    have hgrad_q : (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (z110_ ul : R3 -> ℂ) y (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        5 * U_inf ^ 4 * η := by
      have hsq : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (z110_ ul : R3 -> ℂ) y (e3 j)‖ ^ 2 ≤
          (5 * U_inf ^ 4) ^ 2 * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (ul : R3 -> ℂ) y (e3 j)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum λ j _ => ?_
        rw [← integral_const_mul]
        have hiL : Integrable (λ y : R3 => ‖fderiv ℝ (z110_ ul : R3 -> ℂ) y (e3 j)‖ ^ 2) volume := by
          simpa [z83_] using ((schwartzPdc j (z110_ ul)).memLp 2 volume).norm.integrable_sq
        have hiR : Integrable (λ y : R3 => ‖fderiv ℝ (ul : R3 -> ℂ) y (e3 j)‖ ^ 2) volume := by
          simpa [z83_] using ((schwartzPdc j ul).memLp 2 volume).norm.integrable_sq
        refine integral_mono hiL (hiR.const_mul _) λ y => ?_
        have hpt := z74_ ul j y
        have hle : ‖fderiv ℝ (z110_ ul : R3 -> ℂ) y (e3 j)‖ ≤
            (5 * U_inf ^ 4) * ‖fderiv ℝ (ul : R3 -> ℂ) y (e3 j)‖ := by
          calc ‖fderiv ℝ (z110_ ul : R3 -> ℂ) y (e3 j)‖
              ≤ 5 * ‖(ul : R3 -> ℂ) y‖ ^ 4 * ‖fderiv ℝ (ul : R3 -> ℂ) y (e3 j)‖ := hpt
            _ ≤ 5 * U_inf ^ 4 * ‖fderiv ℝ (ul : R3 -> ℂ) y (e3 j)‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hUl_inf y) 4) (by norm_num)
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hpow := Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_left hul_grad (by positivity))
    calc (∫ y : R3, ‖(P_gtS M hM (z110_ ul) : R3 -> ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (2 * Real.pi * M)⁻¹ * (5 * U_inf ^ 4 * η) := h1.trans (mul_le_mul_of_nonneg_left hgrad_q (by positivity))
      _ = (5 / (2 * Real.pi)) * M⁻¹ * U_inf ^ 4 * η := by field_simp [Real.pi_pos.ne', hM.ne']
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22
    (ENNReal.continuous_ofReal.measurable.comp (P_gtS M hM (z110_ ul)).continuous.norm.measurable).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
  have hL : ENNReal.ofReal |∫ y : R3, ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        xFactor J Rm ε uh y| ≤
      ENNReal.ofReal ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) *
        ∫⁻ y : R3, ENNReal.ofReal ‖(P_gtS M hM (z110_ ul) : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ := by
    calc ENNReal.ofReal |_|
        ≤ ∫⁻ y : R3, ENNReal.ofReal |_| := z4_ _
      _ ≤ ∫⁻ y : R3, ENNReal.ofReal ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) *
            (ENNReal.ofReal ‖(P_gtS M hM (z110_ ul) : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
          refine lintegral_mono λ y => ?_
          rw [abs_mul, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm _ (|xFactor J Rm ε uh y|)]
          refine mul_le_mul (hF_bd y) ?_ (abs_nonneg _) (by positivity)
          exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hR_eq : ∀ g : SchwartzMap R3 ℂ,
      (∫⁻ y : R3, ENNReal.ofReal ‖(g : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((∫ y : R3, ‖(g : R3 -> ℂ) y‖ ^ 2) ^ (1 / 2 : ℝ)) := λ g => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (g.memLp 2 volume).norm.integrable_sq (Eventually.of_forall λ _ => sq_nonneg _)]
    congr 1; refine lintegral_congr λ y => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simp only [Pi.mul_apply, Function.comp_apply] at hcs
  have hfin := hL.trans (mul_le_mul' le_rfl hcs)
  rw [hR_eq, hR_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hfin
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  have hM3 : M⁻¹ * M⁻¹ * M⁻¹ = M ^ (-3 : ℤ) := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]; field_simp [hM.ne']
  calc |∫ y : R3, _|
      ≤ (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) *
          (((5 / (2 * Real.pi)) * M⁻¹ * U_inf ^ 4 * η) * (η * M⁻¹)) :=
        hreal.trans (mul_le_mul_of_nonneg_left (mul_le_mul hP_L2 huh_L2 (by positivity) (by positivity)) (by positivity))
    _ = (5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * (M⁻¹ * M⁻¹ * M⁻¹) * U_inf ^ 4 := by ring
    _ = _ := by rw [hM3]
lemma z135_ {J Rm ε E M η U_inf : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hM : 0 < M) (hRm_eq : Real.exp J * Rm = M⁻¹) (hη : 0 < η) (hU : 0 ≤ U_inf)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E)
    (hsmall : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM u : R3 -> ℂ) x (e3 j)‖ ^ 2) +
      M ^ 2 * (∫ x : R3, ‖(P_gtS M hM u : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2)
    (hUl_inf : ∀ x : R3, ‖(P_leS M hM u : R3 -> ℂ) x‖ ≤ U_inf) :
    let uh := P_gtS M hM u
    let ul := P_leS M hM u
    let Fmix := z110_ u - z110_ uh - z110_ ul
    |∫ y : R3, ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        xFactor J Rm ε uh y| ≤
      86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * M ^ (-3 : ℤ) * U_inf ^ 4 +
      86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 *
        ((1 / 4) * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * U_inf ^ 4 +
         (3 / 4) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
  intro uh ul Fmix
  have hgrad_uh : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ hM u).trans hgrad_u) (by norm_num)
  have huh_L6 : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) :=
    (z80_ uh).trans (mul_le_mul_of_nonneg_left hgrad_uh (by norm_num))
  have huh_L2 : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ η * M⁻¹ := by
    have h1 : M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ul : R3 -> ℂ) x (e3 j)‖ ^ 2 :=
        Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _
      linarith
    have h2 : ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ (η * M⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have h3 := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  set U4 : ℝ := (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
  have hU4_nn : 0 ≤ U4 := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  have hFmix_pt : ∀ z : R3, ‖(Fmix : R3 -> ℂ) z‖ ≤
      86 * (U_inf * ‖(uh : R3 -> ℂ) z‖ ^ 4 + U_inf ^ 4 * ‖(uh : R3 -> ℂ) z‖) := λ z => by
    have hu_sum : (u : R3 -> ℂ) z = (uh : R3 -> ℂ) z + (ul : R3 -> ℂ) z := by
      dsimp only [uh, ul, P_gtS]; simp [sub_add_cancel]
    have hval : (Fmix : R3 -> ℂ) z =
        (((‖(uh : R3 -> ℂ) z + (ul : R3 -> ℂ) z‖ ^ 4 : ℝ) : ℂ) * ((uh : R3 -> ℂ) z + (ul : R3 -> ℂ) z)) -
        (((‖(uh : R3 -> ℂ) z‖ ^ 4 : ℝ) : ℂ) * (uh : R3 -> ℂ) z) -
        (((‖(ul : R3 -> ℂ) z‖ ^ 4 : ℝ) : ℂ) * (ul : R3 -> ℂ) z) := by
      dsimp only [Fmix]; rw [SchwartzMap.sub_apply, SchwartzMap.sub_apply,
        z54_, z54_, z54_, hu_sum]
    rw [hval]
    refine (z73_ ((uh : R3 -> ℂ) z) ((ul : R3 -> ℂ) z)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · rw [mul_comm U_inf]; exact mul_le_mul_of_nonneg_left (hUl_inf z) (by positivity)
    · rw [mul_comm (U_inf ^ 4)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hUl_inf z) 4) (norm_nonneg _)
  set KM : R3 -> ℂ := fourierInv (φScaledS M hM : R3 -> ℂ)
  have hKM_m : Measurable (λ z : R3 => ENNReal.ofReal ‖KM z‖) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    dsimp only [KM]; rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).continuous.norm.measurable
  have hKM_L1 : ∫⁻ z : R3, ENNReal.ofReal ‖KM z‖ = ENNReal.ofReal C_Kφ := by
    have hK_eq : ∀ z : R3, KM z = (M ^ 3 : ℂ) * fourierInv (φSchwartz : R3 -> ℂ) (M • z) := λ z => by
      have hsc : (φScaledS M hM : R3 -> ℂ) = λ ξ => (φSchwartz : R3 -> ℂ) (M⁻¹ • ξ) := by
        ext ξ; rw [φScaledS_apply, φSchwartz_apply]
      dsimp only [KM]; rw [hsc]; simpa [inv_inv] using z56_ φSchwartz hM z
    have hi : Integrable (λ z : R3 => ‖KM z‖) volume := by
      dsimp only [KM]; rw [← SchwartzMap.fourierInv_coe]; exact (fourierInv (φScaledS M hM)).integrable.norm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall λ _ => norm_nonneg _)]
    congr 1
    have hnorm : (λ z : R3 => ‖KM z‖) = λ z => ‖((M ^ 3 : ℝ) : ℂ) * fourierInv (φSchwartz : R3 -> ℂ) (M • z)‖ ^ (1 : ℝ) := by
      ext z; rw [hK_eq z, Real.rpow_one]; norm_cast
    rw [hnorm, z27_ (K := fourierInv (φSchwartz : R3 -> ℂ)) hM]
    simp only [show (3 : ℝ) * 1 - 3 = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_one]; rfl
  let g1 : R3 -> ℝ≥0∞ := λ z => ENNReal.ofReal (U_inf * ‖(uh : R3 -> ℂ) z‖ ^ 4)
  let g2 : R3 -> ℝ≥0∞ := λ z => ENNReal.ofReal (U_inf ^ 4 * ‖(uh : R3 -> ℂ) z‖)
  let G1 : R3 -> ℝ≥0∞ := λ y => g1 y + ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z
  let G2 : R3 -> ℝ≥0∞ := λ y => g2 y + ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z
  have hg1_m : Measurable g1 :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul (uh.continuous.norm.pow 4)).measurable
  have hg2_m : Measurable g2 :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul uh.continuous.norm).measurable
  have hPgt_pt : ∀ y : R3, ENNReal.ofReal ‖(P_gtS M hM Fmix : R3 -> ℂ) y‖ ≤
      ENNReal.ofReal 86 * G1 y + ENNReal.ofReal 86 * G2 y := λ y => by
    have hsplit : (P_gtS M hM Fmix : R3 -> ℂ) y = (Fmix : R3 -> ℂ) y - (P_leS M hM Fmix : R3 -> ℂ) y := rfl
    have htri : ENNReal.ofReal ‖(P_gtS M hM Fmix : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal ‖(Fmix : R3 -> ℂ) y‖ + ENNReal.ofReal ‖(P_leS M hM Fmix : R3 -> ℂ) y‖ := by
      rw [hsplit, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    have hF_le : ∀ z : R3, ENNReal.ofReal ‖(Fmix : R3 -> ℂ) z‖ ≤ ENNReal.ofReal 86 * g1 z + ENNReal.ofReal 86 * g2 z := λ z => by
      rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hFmix_pt z)
    have hPle_le : ENNReal.ofReal ‖(P_leS M hM Fmix : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal 86 * (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z) +
        ENNReal.ofReal 86 * (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z) := by
      have hconv : (P_leS M hM Fmix : R3 -> ℂ) y = ∫ z : R3, KM (y - z) * (Fmix : R3 -> ℂ) z :=
        z113_ (φScaledS M hM) Fmix y
      calc ENNReal.ofReal ‖(P_leS M hM Fmix : R3 -> ℂ) y‖
          ≤ ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z) * (Fmix : R3 -> ℂ) z‖ := by
            rw [hconv]; exact z3_ _
        _ = ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * ENNReal.ofReal ‖(Fmix : R3 -> ℂ) z‖ :=
            lintegral_congr λ z => by rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ ∫⁻ z : R3, (ENNReal.ofReal 86 * (ENNReal.ofReal ‖KM (y - z)‖ * g1 z) +
              ENNReal.ofReal 86 * (ENNReal.ofReal ‖KM (y - z)‖ * g2 z)) := by
            refine lintegral_mono λ z => ?_
            have h1 := mul_le_mul' (le_refl (ENNReal.ofReal ‖KM (y - z)‖)) (hF_le z)
            refine h1.trans_eq ?_; ring
        _ = _ := by
            rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact (hKM_m.comp (measurable_const.sub measurable_id)).mul hg1_m |>.const_mul _
    calc ENNReal.ofReal ‖(P_gtS M hM Fmix : R3 -> ℂ) y‖
        ≤ (ENNReal.ofReal 86 * g1 y + ENNReal.ofReal 86 * g2 y) +
          (ENNReal.ofReal 86 * (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z) +
           ENNReal.ofReal 86 * (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z)) := htri.trans (add_le_add (hF_le y) hPle_le)
      _ = ENNReal.ofReal 86 * G1 y + ENNReal.ofReal 86 * G2 y := by dsimp only [G1, G2]; ring
  have hI_split : ENNReal.ofReal |∫ y : R3, ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        xFactor J Rm ε uh y| ≤
      ENNReal.ofReal (86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) *
        (∫⁻ y : R3, G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) +
      ENNReal.ofReal (86 * (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
        (∫⁻ y : R3, G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
    have hF2 : ∀ y : R3, ENNReal.ofReal |xFactor J Rm ε uh y| ≤ ENNReal.ofReal ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) :=
      λ y => ENNReal.ofReal_le_ofReal ((z92_ hJ hRm hε uh y).trans
        (mul_le_mul hgrad_uh huh_L2 (by positivity) (by positivity)))
    have hF4 : ∀ y : R3, ENNReal.ofReal |xFactor J Rm ε uh y| ≤
        ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) := λ y => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := z93_ hJ hRm hε uh y
      rw [hRm_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_uh (by positivity)) hU4_nn)
    have hG1_m : Measurable G1 := by
      refine hg1_m.add ?_
      have hm : Measurable (λ p : R3 × R3 => ENNReal.ofReal ‖KM (p.1 - p.2)‖ * g1 p.2) :=
        (hKM_m.comp (continuous_fst.sub continuous_snd).measurable).mul (hg1_m.comp measurable_snd)
      exact hm.lintegral_prod_right'
    have hG2_m : Measurable G2 := by
      refine hg2_m.add ?_
      have hm : Measurable (λ p : R3 × R3 => ENNReal.ofReal ‖KM (p.1 - p.2)‖ * g2 p.2) :=
        (hKM_m.comp (continuous_fst.sub continuous_snd).measurable).mul (hg2_m.comp measurable_snd)
      exact hm.lintegral_prod_right'
    calc ENNReal.ofReal |_|
        ≤ ∫⁻ y : R3, ENNReal.ofReal |_| := z4_ _
      _ ≤ ∫⁻ y : R3, (ENNReal.ofReal (86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) * (G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) +
            ENNReal.ofReal (86 * (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) * (G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖)) := by
          refine lintegral_mono λ y => ?_
          have him : ENNReal.ofReal |((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
                xFactor J Rm ε uh y| ≤
              ENNReal.ofReal ‖(P_gtS M hM Fmix : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ *
                ENNReal.ofReal |xFactor J Rm ε uh y| := by
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
          refine him.trans ?_
          have h1 : ENNReal.ofReal ‖(P_gtS M hM Fmix : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ * ENNReal.ofReal |xFactor J Rm ε uh y| ≤
              (ENNReal.ofReal 86 * G1 y + ENNReal.ofReal 86 * G2 y) * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ * ENNReal.ofReal |xFactor J Rm ε uh y| :=
            mul_le_mul' (mul_le_mul' (hPgt_pt y) le_rfl) le_rfl
          refine h1.trans ?_
          rw [add_mul, add_mul, add_comm]
          refine add_le_add ?_ ?_
          · calc ENNReal.ofReal 86 * G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ * ENNReal.ofReal |xFactor J Rm ε uh y|
                ≤ ENNReal.ofReal 86 * G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ *
                    ENNReal.ofReal ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) :=
                  mul_le_mul' le_rfl (hF2 y)
              _ = ENNReal.ofReal (86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) * (G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
                  rw [show 86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) = 86 * ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) by ring,
                    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 86)]; ring
          · calc ENNReal.ofReal 86 * G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ * ENNReal.ofReal |xFactor J Rm ε uh y|
                ≤ ENNReal.ofReal 86 * G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ *
                    ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) :=
                  mul_le_mul' le_rfl (hF4 y)
              _ = ENNReal.ofReal (86 * (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) * (G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
                  rw [show 86 * (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4 =
                      86 * ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) by ring,
                    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 86)]; ring
      _ = _ := by
          have hlm : Measurable (λ y : R3 => ENNReal.ofReal (86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹)) * (G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖)) :=
            (hG2_m.mul (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable)).const_mul _
          rw [lintegral_add_left hlm,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hT2a : ∫⁻ y : R3, G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤
      ENNReal.ofReal ((1 + C_Kφ) * U_inf ^ 4 * (η * M⁻¹) ^ 2) := by
    have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hconv_m : Measurable (λ y : R3 => ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z) :=
      ((hKM_m.comp (continuous_fst.sub continuous_snd).measurable).mul (hg2_m.comp measurable_snd)).lintegral_prod_right'
    have hsplit : ∫⁻ y : R3, G2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ =
        (∫⁻ y : R3, g2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) +
        (∫⁻ y : R3, (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z) * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
      simp_rw [G2, add_mul]
      exact lintegral_add_left (hg2_m.mul (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable)) _
    rw [hsplit]
    have hg2_L2 : (∫⁻ y : R3, (g2 y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (U_inf ^ 4 * (η * M⁻¹)) := by
      have heq' : ∫⁻ y : R3, (g2 y) ^ (2 : ℝ) = ENNReal.ofReal (U_inf ^ 8) * ENNReal.ofReal (∫ y : R3, ‖(uh : R3 -> ℂ) y‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (uh.memLp 2 volume).norm.integrable_sq (Eventually.of_forall λ _ => sq_nonneg _),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr λ y => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
          show (U_inf ^ 4) ^ 2 = U_inf ^ 8 by ring, ENNReal.ofReal_mul (by positivity)]
      rw [heq', ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (U_inf ^ 8) ^ (1 / 2 : ℝ) = U_inf ^ 4 by
        rw [← Real.rpow_natCast U_inf 8, ← Real.rpow_mul hU]; norm_num]
      exact mul_le_mul_of_nonneg_left huh_L2 (by positivity)
    have huh_L2e : (∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (η * M⁻¹) := by
      have heq : ∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (2 : ℝ) = ENNReal.ofReal (∫ y : R3, ‖(uh : R3 -> ℂ) y‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (uh.memLp 2 volume).norm.integrable_sq (Eventually.of_forall λ _ => sq_nonneg _)]
        refine lintegral_congr λ y => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num)]; exact ENNReal.ofReal_le_ofReal huh_L2
    have hA : ∫⁻ y : R3, g2 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤ ENNReal.ofReal (U_inf ^ 4 * (η * M⁻¹) ^ 2) := by
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22 hg2_m.aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine hho.trans ((mul_le_mul' hg2_L2 huh_L2e).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hB : ∫⁻ y : R3, (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g2 z) * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal (C_Kφ * U_inf ^ 4 * (η * M⁻¹) ^ 2) := by
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22 hconv_m.aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
      have hy := z45_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := g2)
        (p := 2) (q := 2) (r := 1) (by norm_num) le_rfl (by norm_num) hKM_m hg2_m
      simp only [ENNReal.rpow_one, div_one] at hy
      rw [hKM_L1] at hy
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine hho.trans ((mul_le_mul' (hy.trans (mul_le_mul' le_rfl hg2_L2)) huh_L2e).trans_eq ?_)
      rw [← ENNReal.ofReal_mul C_Kφ_nonneg, ← ENNReal.ofReal_mul (by have := C_Kφ_nonneg; positivity)]; congr 1; ring
    refine (add_le_add hA hB).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by have := C_Kφ_nonneg; positivity)]; congr 1; ring
  have hT2b : ∫⁻ y : R3, G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤
      ENNReal.ofReal ((1 + C_Kφ) * U_inf * U4 ^ 2 * (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 3) := by
    have h65_6 : (6 / 5 : ℝ).HolderConjugate 6 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hconv_m : Measurable (λ y : R3 => ∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z) :=
      ((hKM_m.comp (continuous_fst.sub continuous_snd).measurable).mul (hg1_m.comp measurable_snd)).lintegral_prod_right'
    have hsplit : ∫⁻ y : R3, G1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ =
        (∫⁻ y : R3, g1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) +
        (∫⁻ y : R3, (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z) * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
      simp_rw [G1, add_mul]
      exact lintegral_add_left (hg1_m.mul (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable)) _
    rw [hsplit]
    have hg1_L65 : (∫⁻ y : R3, (g1 y) ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) ≤
        ENNReal.ofReal (U_inf * U4 ^ 2 * (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 2) := by
      have hi245 : Integrable (λ y : R3 => ‖(uh : R3 -> ℂ) y‖ ^ (24 / 5 : ℝ)) volume :=
        z11_ uh (p := 24 / 5) (by norm_num)
      have heq : ∫⁻ y : R3, (g1 y) ^ (6 / 5 : ℝ) =
          ENNReal.ofReal (U_inf ^ (6 / 5 : ℝ)) * ENNReal.ofReal (∫ y : R3, ‖(uh : R3 -> ℂ) y‖ ^ (24 / 5 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi245 (Eventually.of_forall λ _ => by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr λ y => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.mul_rpow hU (by positivity), ← Real.rpow_natCast ‖(uh : R3 -> ℂ) y‖ 4,
          ← Real.rpow_mul (norm_nonneg _), show ((4 : ℕ) : ℝ) * (6 / 5 : ℝ) = 24 / 5 by norm_num,
          ENNReal.ofReal_mul (by positivity)]
      rw [heq, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_mul hU, show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hU
      have h245 := z78_ uh
      have hU4sq : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) = U4 ^ 2 := by
        dsimp only [U4]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]
        congr 1; norm_num
      have hU6sq : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huh_L6 2
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num] at h1
      rw [hU4sq] at h245
      have heq245 : (λ x : R3 => ‖(uh : R3 -> ℂ) x‖ ^ (24 / 5 : ℝ)) = λ x => (‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ) := by
        ext x; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [heq245]
      exact h245.trans (mul_le_mul_of_nonneg_left hU6sq (sq_nonneg _))
    have huh_L6e : (∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
        ENNReal.ofReal (4 * (3 * E) ^ (1 / 2 : ℝ)) := by
      have hi6 : Integrable (λ y : R3 => ‖(uh : R3 -> ℂ) y‖ ^ 6) volume := by
        simpa [Real.rpow_ofNat] using z11_ uh (p := 6) (by norm_num)
      have heq : ∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (6 : ℝ) = ENNReal.ofReal (∫ y : R3, ‖(uh : R3 -> ℂ) y‖ ^ 6) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi6 (Eventually.of_forall λ _ => by positivity)]
        refine lintegral_congr λ y => by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal huh_L6
    have hA : ∫⁻ y : R3, g1 y * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal (U_inf * U4 ^ 2 * (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 3) := by
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h65_6 hg1_m.aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine hho.trans ((mul_le_mul' hg1_L65 huh_L6e).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hB : ∫⁻ y : R3, (∫⁻ z : R3, ENNReal.ofReal ‖KM (y - z)‖ * g1 z) * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal (C_Kφ * U_inf * U4 ^ 2 * (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 3) := by
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h65_6 hconv_m.aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
      have hy := z45_ (K := λ z => ENNReal.ofReal ‖KM z‖) (g := g1)
        (p := 6 / 5) (q := 6 / 5) (r := 1) (by norm_num) le_rfl (by norm_num) hKM_m hg1_m
      simp only [ENNReal.rpow_one, div_one] at hy
      rw [hKM_L1] at hy
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine hho.trans ((mul_le_mul' (hy.trans (mul_le_mul' le_rfl hg1_L65)) huh_L6e).trans_eq ?_)
      rw [← ENNReal.ofReal_mul C_Kφ_nonneg, ← ENNReal.ofReal_mul (by have := C_Kφ_nonneg; positivity)]; congr 1; ring
    refine (add_le_add hA hB).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by have := C_Kφ_nonneg; positivity)]; congr 1; ring
  have hcomb := hI_split.trans (add_le_add (mul_le_mul' le_rfl hT2a) (mul_le_mul' le_rfl hT2b))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by have := C_Kφ_nonneg; positivity) (by have := C_Kφ_nonneg; positivity)] at hcomb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := C_Kφ_nonneg; positivity)).mp hcomb
  refine hreal.trans (add_le_add ?_ ?_)
  · have hM3 : M⁻¹ * (M⁻¹) ^ 2 = M ^ (-3 : ℤ) := by
      rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]; field_simp [hM.ne']
    rw [show 86 * (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) * ((1 + C_Kφ) * U_inf ^ 4 * (η * M⁻¹) ^ 2) =
        86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * (M⁻¹ * (M⁻¹) ^ 2) * U_inf ^ 4 by ring, hM3]
  ·
    have hamgm : (M⁻¹) ^ (3 / 4 : ℝ) * U_inf * U4 ^ 3 ≤
        (1 / 4) * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * U_inf ^ 4 +
        (3 / 4) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
      set A : ℝ := η ^ (-3 / 8 : ℝ) * (M⁻¹) ^ (3 / 4 : ℝ) * U_inf
      set B : ℝ := η ^ (3 / 8 : ℝ) * U4 ^ 3
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hyoung := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (pow_nonneg hA_nn 4) (Real.rpow_nonneg hB_nn (4 / 3 : ℝ)) (by norm_num)
      have hL_eq : (A ^ 4) ^ (1 / 4 : ℝ) * (B ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = (M⁻¹) ^ (3 / 4 : ℝ) * U_inf * U4 ^ 3 := by
        rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_nn, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_mul hB_nn, show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
        dsimp only [A, B]
        rw [show η ^ (-3 / 8 : ℝ) * (M⁻¹) ^ (3 / 4 : ℝ) * U_inf * (η ^ (3 / 8 : ℝ) * U4 ^ 3) =
            (η ^ (-3 / 8 : ℝ) * η ^ (3 / 8 : ℝ)) * ((M⁻¹) ^ (3 / 4 : ℝ) * U_inf * U4 ^ 3) by ring,
          ← Real.rpow_add hη, show (-3 / 8 : ℝ) + 3 / 8 = 0 by norm_num, Real.rpow_zero, one_mul]
      have hA4 : A ^ 4 = η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * U_inf ^ 4 := by
        dsimp only [A]; rw [mul_pow, mul_pow]
        have h1 : (η ^ (-3 / 8 : ℝ)) ^ 4 = η ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hη.le]; congr 1; norm_num
        have h2 : ((M⁻¹) ^ (3 / 4 : ℝ)) ^ 4 = M ^ (-3 : ℤ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (inv_nonneg.mpr hM.le),
            show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            inv_pow, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
        rw [h1, h2]
      have hB43 : B ^ (4 / 3 : ℝ) = η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
        dsimp only [B]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le,
          show (3 / 8 : ℝ) * (4 / 3 : ℝ) = 1 / 2 by norm_num,
          ← Real.rpow_natCast U4 3, ← Real.rpow_mul hU4_nn,
          show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = 4 by norm_num]
        dsimp only [U4]
        rw [← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
      rw [hL_eq, hA4, hB43] at hyoung
      linarith
    have hconst : 86 * (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4 *
        ((1 + C_Kφ) * U_inf * U4 ^ 2 * (4 * (3 * E) ^ (1 / 2 : ℝ)) ^ 3) =
        86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * ((M⁻¹) ^ (3 / 4 : ℝ) * U_inf * U4 ^ 3) := by
      rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hM.le), mul_pow]
      have hE2 : (3 * E) ^ (1 / 2 : ℝ) * ((3 * E) ^ (1 / 2 : ℝ)) ^ 3 = (3 * E) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        norm_num
      have h64 : (4 : ℝ) ^ 3 = 64 := by norm_num
      rw [h64]; calc _ = 86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 *
            ((3 * E) ^ (1 / 2 : ℝ) * ((3 * E) ^ (1 / 2 : ℝ)) ^ 3) * ((M⁻¹) ^ (3 / 4 : ℝ) * U_inf * U4 ^ 3) := by ring
        _ = _ := by rw [hE2]
    rw [hconst]
    exact mul_le_mul_of_nonneg_left hamgm (by have := C_Kφ_nonneg; positivity)
lemma z127_ {J Rm ε E η : ℝ} {n : ℤ} {k₀ : ℕ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hk₀ : 2 ≤ k₀) (hRm_eq : Real.exp J * Rm = ((2 : ℝ) ^ n)⁻¹) (hη : 0 < η)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E)
    (hsmall : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x (e3 j)‖ ^ 2) +
      ((2 : ℝ) ^ n) ^ 2 * (∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2) :
    let M := (2 : ℝ) ^ n
    let uh := P_gtS M (by positivity) u
    let uhi' := P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) u
    |∫ y : R3, ((P_leS M (by positivity) (z110_ uh - z110_ uhi') : R3 -> ℂ) y *
        starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) *
        (3 * E) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ k₀ * η) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
  classical
  intro M uh uhi'
  have hM : 0 < M := by positivity
  set umid := ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k u
  have hum_eq : uh - uhi' = umid := by
    have hsum := z103_ n (n + k₀) (by omega) u
    dsimp only [umid]; rw [hsum]
    refine SchwartzMap.ext λ x => ?_
    dsimp only [uh, uhi', P_gtS]; simp only [SchwartzMap.sub_apply]; ring
  have hgrad_uh : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ hM u).trans hgrad_u) (by norm_num)
  have hgrad_uhi' : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uhi' : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ (by positivity) u).trans hgrad_u) (by norm_num)
  have huh_L6 : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) :=
    (z80_ uh).trans (mul_le_mul_of_nonneg_left hgrad_uh (by norm_num))
  have huhi'_L6 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) :=
    (z80_ uhi').trans (mul_le_mul_of_nonneg_left hgrad_uhi' (by norm_num))
  have huhi'_L4 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      (1 + C_Kφ) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have heq := z61_ (n := n) hk₀ u
    have h1 := z144_ (M := (2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (p := 4) (by norm_num) uh
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    dsimp only [uhi']; rw [heq]; exact h1
  have humid_L6 : (∫ x : R3, ‖(umid : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 16 * Real.pi * (2 : ℝ) ^ k₀ * η := by
    have hgrad_m := z104_ n k₀ u
    have hM2_L2 : M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM u : R3 -> ℂ) x (e3 j)‖ ^ 2 :=
        Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _
      linarith
    have hgrad_sq : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (umid : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤
        (4 * Real.pi * (2 : ℝ) ^ k₀ * η) ^ 2 := by
      calc _ ≤ (4 * Real.pi * (2 : ℝ) ^ k₀) ^ 2 * (M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) := by
              rw [← mul_assoc]; exact hgrad_m
        _ ≤ (4 * Real.pi * (2 : ℝ) ^ k₀) ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left hM2_L2 (by positivity)
        _ = (4 * Real.pi * (2 : ℝ) ^ k₀ * η) ^ 2 := by ring
    have hgrad_r := Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      hgrad_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hgrad_r
    calc (∫ x : R3, ‖(umid : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)
        ≤ 4 * (4 * Real.pi * (2 : ℝ) ^ k₀ * η) := (z80_ umid).trans (mul_le_mul_of_nonneg_left hgrad_r (by norm_num))
      _ = 16 * Real.pi * (2 : ℝ) ^ k₀ * η := by ring
  set U4 : ℝ := (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
  have hU4_nn : 0 ≤ U4 := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  have hL1_diff : ∫ x : R3, ‖((z110_ uh - z110_ uhi' : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖ ≤
      80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2) * (3 * E) * ((2 : ℝ) ^ k₀ * η) * U4 ^ 2 := by
    have h6_65 : (6 : ℝ).HolderConjugate (6 / 5) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hterm : ∀ g : SchwartzMap R3 ℂ,
        (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) ≤ ((1 + C_Kφ) ^ 2 * U4 ^ 2) ∨ g = uh →
        (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) →
        ∫⁻ x : R3, ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ * ENNReal.ofReal (‖(g : R3 -> ℂ) x‖ ^ 4) ≤
          ENNReal.ofReal ((16 * Real.pi * (2 : ℝ) ^ k₀ * η) * (16 * (3 * E)) *
            (if g = uh then U4 ^ 2 else (1 + C_Kφ) ^ 2 * U4 ^ 2)) := λ g hg4 hg6 => by
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h6_65
        (ENNReal.continuous_ofReal.measurable.comp umid.continuous.norm.measurable).aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp (g.continuous.norm.pow 4).measurable).aemeasurable
      have hm6 : (∫⁻ x : R3, ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) ≤
          ENNReal.ofReal (16 * Real.pi * (2 : ℝ) ^ k₀ * η) := by
        have hi6 : Integrable (λ x : R3 => ‖(umid : R3 -> ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using z11_ umid (p := 6) (by norm_num)
        have heq : ∫⁻ x : R3, ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ ^ (6 : ℝ) =
            ENNReal.ofReal (∫ x : R3, ‖(umid : R3 -> ℂ) x‖ ^ 6) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi6 (Eventually.of_forall λ _ => by positivity)]
          refine lintegral_congr λ x => by
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]; exact ENNReal.ofReal_le_ofReal humid_L6
      have hg65 : (∫⁻ x : R3, ENNReal.ofReal (‖(g : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) ≤
          ENNReal.ofReal ((16 * (3 * E)) * (if g = uh then U4 ^ 2 else (1 + C_Kφ) ^ 2 * U4 ^ 2)) := by
        have hi245 := z11_ g (p := 24 / 5) (by norm_num)
        have heq : ∫⁻ x : R3, ENNReal.ofReal (‖(g : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ) =
            ENNReal.ofReal (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ (24 / 5 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi245 (Eventually.of_forall λ _ => by positivity)]
          refine lintegral_congr λ x => by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _), show ((4 : ℕ) : ℝ) * (6 / 5 : ℝ) = 24 / 5 by norm_num]
        rw [heq, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num,
          ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h245 := z78_ g
        have h6sq : (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 6) ^ (1 / 3 : ℝ) ≤ 16 * (3 * E) := by
          have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) hg6 2
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
            show (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num, mul_pow,
            ← Real.rpow_natCast ((3 * E) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
          linarith
        have h4sq : (∫ x : R3, ‖(g : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) ≤
            if g = uh then U4 ^ 2 else (1 + C_Kφ) ^ 2 * U4 ^ 2 := by
          split_ifs with hge
          · subst hge; dsimp only [U4]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
              show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
          · rcases hg4 with h4 | h4
            · exact h4
            · exact absurd h4 hge
        have heq245 : (λ x : R3 => ‖(g : R3 -> ℂ) x‖ ^ (24 / 5 : ℝ)) = λ x => (‖(g : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ) := by
          ext x; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; norm_num
        rw [heq245]
        calc (∫ x : R3, (‖(g : R3 -> ℂ) x‖ ^ 4) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
            ≤ (if g = uh then U4 ^ 2 else (1 + C_Kφ) ^ 2 * U4 ^ 2) * (16 * (3 * E)) :=
              h245.trans (mul_le_mul h4sq h6sq (by positivity) (by split_ifs <;> positivity))
          _ = (16 * (3 * E)) * (if g = uh then U4 ^ 2 else (1 + C_Kφ) ^ 2 * U4 ^ 2) := mul_comm _ _
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine hho.trans ((mul_le_mul' hm6 hg65).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have huhi'_4sq : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) ≤ (1 + C_Kφ) ^ 2 * U4 ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huhi'_L4 2
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, mul_pow] at h1
    have hI : ENNReal.ofReal (∫ x : R3, ‖((z110_ uh - z110_ uhi' : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖) ≤
        ENNReal.ofReal (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2) * (3 * E) * ((2 : ℝ) ^ k₀ * η) * U4 ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (z110_ uh - z110_ uhi').integrable.norm
        (Eventually.of_forall λ _ => norm_nonneg _)]
      calc ∫⁻ x : R3, ENNReal.ofReal ‖((z110_ uh - z110_ uhi' : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖
          ≤ ∫⁻ x : R3, (ENNReal.ofReal 5 * (ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ * ENNReal.ofReal (‖(uh : R3 -> ℂ) x‖ ^ 4)) +
              ENNReal.ofReal 5 * (ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ * ENNReal.ofReal (‖(uhi' : R3 -> ℂ) x‖ ^ 4))) := by
            refine lintegral_mono λ x => ?_
            have hpt := z72_ ((uh : R3 -> ℂ) x) ((uhi' : R3 -> ℂ) x)
            have hdiff_x : (uh : R3 -> ℂ) x - (uhi' : R3 -> ℂ) x = (umid : R3 -> ℂ) x := by
              rw [← hum_eq]; rfl
            rw [hdiff_x] at hpt
            rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [SchwartzMap.sub_apply, z54_, z54_]
            linarith
        _ = ENNReal.ofReal 5 * (∫⁻ x : R3, ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ * ENNReal.ofReal (‖(uh : R3 -> ℂ) x‖ ^ 4)) +
            ENNReal.ofReal 5 * (∫⁻ x : R3, ENNReal.ofReal ‖(umid : R3 -> ℂ) x‖ * ENNReal.ofReal (‖(uhi' : R3 -> ℂ) x‖ ^ 4)) := by
            rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact ((ENNReal.continuous_ofReal.measurable.comp umid.continuous.norm.measurable).mul
              (ENNReal.continuous_ofReal.measurable.comp (uh.continuous.norm.pow 4).measurable)).const_mul _
        _ ≤ ENNReal.ofReal 5 * ENNReal.ofReal ((16 * Real.pi * (2 : ℝ) ^ k₀ * η) * (16 * (3 * E)) * U4 ^ 2) +
            ENNReal.ofReal 5 * ENNReal.ofReal ((16 * Real.pi * (2 : ℝ) ^ k₀ * η) * (16 * (3 * E)) * ((1 + C_Kφ) ^ 2 * U4 ^ 2)) := by
            refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)
            · simpa using hterm uh (Or.inr rfl) huh_L6
            · have h2 := hterm uhi' (Or.inl huhi'_4sq) huhi'_L6
              refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
              split_ifs
              · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have h1 : (1 : ℝ) ≤ (1 + C_Kφ) ^ 2 := by have := C_Kφ_nonneg; nlinarith
                nlinarith [sq_nonneg U4]
              · exact le_rfl
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by have := C_Kφ_nonneg; positivity)).mp hI
  have h43_4 : (4 / 3 : ℝ).HolderConjugate 4 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  set P := P_leS M hM (z110_ uh - z110_ uhi')
  have hP_43 : (∫ y : R3, ‖(P : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      C_Kφ_q (4 / 3) * M ^ (3 / 4 : ℝ) * (∫ x : R3, ‖((z110_ uh - z110_ uhi' : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖) := by
    have h1 := z28_ hM (q := 4 / 3) (by norm_num) (z110_ uh - z110_ uhi')
    norm_num at h1; exact h1
  have hF_bd : ∀ y : R3, |xFactor J Rm ε uh y| ≤ (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4 := λ y => by
    have h1 := z93_ hJ hRm hε uh y
    rw [hRm_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_uh (by positivity)) hU4_nn)
  have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43_4
    (ENNReal.continuous_ofReal.measurable.comp P.continuous.norm.measurable).aemeasurable
    (ENNReal.continuous_ofReal.measurable.comp uh.continuous.norm.measurable).aemeasurable
  have hL : ENNReal.ofReal |∫ y : R3, ((P : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
        ((∫⁻ y : R3, ENNReal.ofReal ‖(P : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
         (∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
    simp only [Pi.mul_apply, Function.comp_apply] at hho
    refine (?_ : _ ≤ ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
        ∫⁻ y : R3, ENNReal.ofReal ‖(P : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖).trans (mul_le_mul' le_rfl hho)
    calc ENNReal.ofReal |_|
        ≤ ∫⁻ y : R3, ENNReal.ofReal |_| := z4_ _
      _ ≤ ∫⁻ y : R3, ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
            (ENNReal.ofReal ‖(P : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖) := by
          refine lintegral_mono λ y => ?_
          rw [abs_mul, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm _ |xFactor J Rm ε uh y|]
          refine mul_le_mul (hF_bd y) ?_ (abs_nonneg _) (by positivity)
          exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hP_e : (∫⁻ y : R3, ENNReal.ofReal ‖(P : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
      ENNReal.ofReal ((∫ y : R3, ‖(P : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) := by
    rw [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (z11_ P (by norm_num))
        (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ y => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
  have hU_e : (∫⁻ y : R3, ENNReal.ofReal ‖(uh : R3 -> ℂ) y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = ENNReal.ofReal U4 := by
    have hi4 : Integrable (λ y : R3 => ‖(uh : R3 -> ℂ) y‖ ^ 4) volume := by
      simpa [Real.rpow_ofNat] using z11_ uh (p := 4) (by norm_num)
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hi4 (Eventually.of_forall λ _ => by positivity)]
    congr 1; refine lintegral_congr λ y => by
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hP_e, hU_e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hL
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL
  have hM_can : (2 * M⁻¹) ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) = 2 ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hM.le), mul_assoc,
      ← Real.mul_rpow (inv_nonneg.mpr hM.le) hM.le, inv_mul_cancel₀ hM.ne', Real.one_rpow, mul_one]
  have hE32 : (3 * E) ^ (1 / 2 : ℝ) * (3 * E) = (3 * E) ^ (3 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (3 * E)]
    rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hU4_4 : U4 * (U4 ^ 2 * U4) = ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
    rw [show U4 * (U4 ^ 2 * U4) = U4 ^ 4 by ring]
    dsimp only [U4]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  calc |∫ y : R3, _|
      ≤ (2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4 *
          ((C_Kφ_q (4 / 3) * M ^ (3 / 4 : ℝ) *
            (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2) * (3 * E) * ((2 : ℝ) ^ k₀ * η) * U4 ^ 2)) * U4) := by
        refine hreal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hU4_nn) (by positivity))
        exact hP_43.trans (mul_le_mul_of_nonneg_left hL1_diff (mul_nonneg (C_Kφ_q_nonneg _) (by positivity)))
    _ = ((2 * M⁻¹) ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ)) * C_Kφ_q (4 / 3) *
          (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * ((3 * E) ^ (1 / 2 : ℝ) * (3 * E)) *
          ((2 : ℝ) ^ k₀ * η) * (U4 * (U4 ^ 2 * U4)) := by ring
    _ = _ := by rw [hM_can, hE32, hU4_4]
lemma z128_ {J Rm ε E η g_mid : ℝ} {n : ℤ} {k₀ : ℕ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hk₀ : 2 ≤ k₀) (hη : 0 < η) (hg_nn : 0 ≤ g_mid)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E)
    (hsmall : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x (e3 j)‖ ^ 2) +
      ((2 : ℝ) ^ n) ^ 2 * (∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2)
    (hg_bd : ∀ x : R3, ‖((∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k u : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖ ≤ g_mid) :
    let M := (2 : ℝ) ^ n
    let uh := P_gtS M (by positivity) u
    let umid := ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k u
    let uhi' := P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) u
    |∫ y : R3, ((P_leS M (by positivity) (z110_ uhi') : R3 -> ℂ) y *
        starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 *
        ((1 / 2) * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ) * g_mid ^ 2 +
         (1 / 2) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
  intro M uh umid uhi'
  have hM : 0 < M := by positivity
  have hgrad_uh : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ hM u).trans hgrad_u) (by norm_num)
  have hgrad_uhi' : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uhi' : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ (by positivity) u).trans hgrad_u) (by norm_num)
  have huhi'_L6 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) :=
    (z80_ uhi').trans (mul_le_mul_of_nonneg_left hgrad_uhi' (by norm_num))
  have huh_L2 : (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ η * M⁻¹ := by
    have h1 : M ^ 2 * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ η ^ 2 := by
      have h0 : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM u : R3 -> ℂ) x (e3 j)‖ ^ 2 :=
        Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _
      linarith
    have h2 : ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2 ≤ (η * M⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have h3 := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h3
  have huhi'_L4 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      (1 + C_Kφ) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have heq := z61_ (n := n) hk₀ u
    have h1 := z144_ (M := (2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (p := 4) (by norm_num) uh
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    dsimp only [uhi']; rw [heq]; exact h1
  set U4 : ℝ := (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
  have hU4_nn : 0 ≤ U4 := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  have hP_L1 : ∫ y : R3, ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ ≤
      C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2 := by
    have h1 := z28_ hM (q := 1) le_rfl (z110_ uhi')
    norm_num at h1
    have h5 : ∫ y : R3, ‖(z110_ uhi' : R3 -> ℂ) y‖ ≤
        (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2 := by
      have heq5 : (λ y : R3 => ‖(z110_ uhi' : R3 -> ℂ) y‖) = λ y => ‖(uhi' : R3 -> ℂ) y‖ ^ 5 := by
        ext y; rw [z54_, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      rw [heq5]
      have hL5 := z98_ uhi'
      have h4sq : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) ≤ (1 + C_Kφ) ^ 2 * U4 ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huhi'_L4 2
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, mul_pow] at hsq
      have h6cb : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 2 : ℝ) ≤ 64 * (3 * E) ^ (3 / 2 : ℝ) := by
        have hcb := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huhi'_L6 3
        rw [← Real.rpow_natCast ((∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) 3,
          ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 6 : ℝ) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, mul_pow,
          ← Real.rpow_natCast ((3 * E) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num] at hcb
        linarith
      calc ∫ y : R3, ‖(uhi' : R3 -> ℂ) y‖ ^ 5
          ≤ ((1 + C_Kφ) ^ 2 * U4 ^ 2) * (64 * (3 * E) ^ (3 / 2 : ℝ)) :=
            hL5.trans (mul_le_mul h4sq h6cb (by positivity) (by have := C_Kφ_nonneg; positivity))
        _ = (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2 := by ring
    exact (h1.trans (mul_le_mul_of_nonneg_left h5 (C_Kφ_q_nonneg 1))).trans_eq (by ring)
  have hF_bd : ∀ y : R3, |xFactor J Rm ε uh y| ≤ (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) := λ y =>
    (z92_ hJ hRm hε uh y).trans (mul_le_mul hgrad_uh huh_L2 (by positivity) (by positivity))
  have hI : |∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im *
        xFactor J Rm ε uh y| ≤
      (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) * g_mid * ∫ y : R3, ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ := by
    have hL : ENNReal.ofReal |∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im *
          xFactor J Rm ε uh y| ≤
        ENNReal.ofReal ((3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) * g_mid * ∫ y : R3, ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal (P_leS M hM (z110_ uhi')).integrable.norm (Eventually.of_forall λ _ => norm_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal |_|
        ≤ ∫⁻ y : R3, ENNReal.ofReal |_| := z4_ _
        _ ≤ _ := by
            refine lintegral_mono λ y => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul]
            have him : |((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im| ≤
                g_mid * ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ := by
              calc _ ≤ ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ * ‖(umid : R3 -> ℂ) y‖ :=
                    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
                _ ≤ ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ * g_mid :=
                    mul_le_mul_of_nonneg_left (hg_bd y) (norm_nonneg _)
                _ = g_mid * ‖(P_leS M hM (z110_ uhi') : R3 -> ℂ) y‖ := mul_comm _ _
            have hmul := mul_le_mul him (hF_bd y) (abs_nonneg _) (mul_nonneg hg_nn (norm_nonneg _))
            linarith
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL
  have hamgm : η * M⁻¹ * g_mid * U4 ^ 2 ≤
      (1 / 2) * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ) * g_mid ^ 2 +
      (1 / 2) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
    set A : ℝ := η ^ (3 / 4 : ℝ) * M⁻¹ * g_mid
    set B : ℝ := η ^ (1 / 4 : ℝ) * U4 ^ 2
    have hAB : A * B = η * M⁻¹ * g_mid * U4 ^ 2 := by
      dsimp only [A, B]
      rw [show η ^ (3 / 4 : ℝ) * M⁻¹ * g_mid * (η ^ (1 / 4 : ℝ) * U4 ^ 2) =
          (η ^ (3 / 4 : ℝ) * η ^ (1 / 4 : ℝ)) * (M⁻¹ * g_mid * U4 ^ 2) by ring,
        ← Real.rpow_add hη, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]; ring
    have hA2 : A ^ 2 = η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ) * g_mid ^ 2 := by
      dsimp only [A]; rw [mul_pow, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hη.le,
        show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 by norm_num, inv_pow, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
    have hB2 : B ^ 2 = η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
      dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hη.le,
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
      dsimp only [U4]
      rw [show (((∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)) ^ 2) ^ 2 =
          ((∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)) ^ 4 by ring,
        ← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    nlinarith [sq_nonneg (A - B)]
  have hE2 : (3 * E) ^ (1 / 2 : ℝ) * (3 * E) ^ (3 / 2 : ℝ) = (3 * E) ^ 2 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  calc |∫ y : R3, _|
      ≤ (3 * E) ^ (1 / 2 : ℝ) * (η * M⁻¹) * g_mid *
          (C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2) :=
        hI.trans (mul_le_mul_of_nonneg_left hP_L1 (by positivity))
    _ = C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * ((3 * E) ^ (1 / 2 : ℝ) * (3 * E) ^ (3 / 2 : ℝ)) *
          (η * M⁻¹ * g_mid * U4 ^ 2) := by ring
    _ = C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * (η * M⁻¹ * g_mid * U4 ^ 2) := by rw [hE2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hamgm (by have := C_Kφ_q_nonneg 1; have := C_Kφ_nonneg; positivity)
lemma z75_ {J Rm ε E : ℝ} {n k : ℤ} {k₀ : ℕ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hk₀ : 2 ≤ k₀) (hk : n + 2 ≤ k) (hRm_eq : Real.exp J * Rm = ((2 : ℝ) ^ n)⁻¹)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E) :
    let M := (2 : ℝ) ^ n
    let uh := P_gtS M (by positivity) u
    let uhi' := P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) u
    |∫ y : R3, ((P_leS M (by positivity) (z110_ uhi') : R3 -> ℂ) y *
        starRingEnd ℂ ((P_dyS k u : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
        (3 * E) ^ 2 * (2 : ℝ) ^ (n - k) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
  intro M uh uhi'
  have hM : 0 < M := by positivity
  have hgrad_uh : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ hM u).trans hgrad_u) (by norm_num)
  have hgrad_uhi' : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uhi' : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (3 * E) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _)
      ((z102_ (by positivity) u).trans hgrad_u) (by norm_num)
  have huhi'_L6 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ) ≤ 4 * (3 * E) ^ (1 / 2 : ℝ) :=
    (z80_ uhi').trans (mul_le_mul_of_nonneg_left hgrad_uhi' (by norm_num))
  have huhi'_L4 : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) ≤
      (1 + C_Kφ) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ) := by
    have heq := z61_ (n := n) hk₀ u
    have h1 := z144_ (M := (2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) (p := 4) (by norm_num) uh
    simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    dsimp only [uhi']; rw [heq]; exact h1
  set U4 : ℝ := (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
  have hU4_nn : 0 ≤ U4 := Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _
  have hQ_L1 : ∫ x : R3, ‖(z110_ uhi' : R3 -> ℂ) x‖ ≤
      (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2 := by
    have heq5 : (λ y : R3 => ‖(z110_ uhi' : R3 -> ℂ) y‖) = λ y => ‖(uhi' : R3 -> ℂ) y‖ ^ 5 := by
      ext y; rw [z54_, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [heq5]
    have h4sq : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 4) ^ (1 / 2 : ℝ) ≤ (1 + C_Kφ) ^ 2 * U4 ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huhi'_L4 2
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, mul_pow] at hsq
    have h6cb : (∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 2 : ℝ) ≤ 64 * (3 * E) ^ (3 / 2 : ℝ) := by
      have hcb := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _) huhi'_L6 3
      rw [← Real.rpow_natCast ((∫ x : R3, ‖(uhi' : R3 -> ℂ) x‖ ^ 6) ^ (1 / 6 : ℝ)) 3,
        ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
        show (1 / 6 : ℝ) * ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, mul_pow,
        ← Real.rpow_natCast ((3 * E) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num] at hcb
      linarith
    calc ∫ y : R3, ‖(uhi' : R3 -> ℂ) y‖ ^ 5
        ≤ ((1 + C_Kφ) ^ 2 * U4 ^ 2) * (64 * (3 * E) ^ (3 / 2 : ℝ)) :=
          (z98_ uhi').trans (mul_le_mul h4sq h6cb (by positivity) (by have := C_Kφ_nonneg; positivity))
      _ = _ := by ring
  set a := P_leS M hM (z110_ uhi')
  set F := xFactor J Rm ε uh
  have hPdy_eq : P_dyS k u = P_dyS k uh := (z60_ hk u).symm
  let w : Fin 3 -> SchwartzMap R3 ℂ := λ j => z147_ j k (P_dyS k uh)
  have hexp : ∀ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((P_dyS k u : R3 -> ℂ) y)).im * F y =
      ∑ j : Fin 3, ((F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im := λ y => by
    rw [hPdy_eq, z29_ k uh y, map_sum, Finset.mul_sum, Complex.im_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl λ j _ => ?_
    rw [z35_ j (w j) y]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hF_bd_unif : ∃ Cg : ℝ, ∀ y : R3, |F y| ≤ Cg :=
    ⟨_, λ y => z92_ hJ hRm hε uh y⟩
  have hpdF_bd_unif : ∀ j : Fin 3, ∃ Cdg : ℝ, ∀ y : R3, |pd j F y| ≤ Cdg := λ j =>
    ⟨_, λ y => z94_ hJ hRm hε uh j y⟩
  have hint_j : ∀ j : Fin 3, Integrable (λ y : R3 =>
      ((F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im) volume := λ j => by
    obtain ⟨Cg, hCg⟩ := hF_bd_unif
    have hprod_i : Integrable (λ y : R3 => ‖(a : R3 -> ℂ) y‖ * ‖(schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y‖) volume := by
      refine ((a.memLp 2 volume).norm.integrable_sq.add ((schwartzPdc j (z133_ (w j))).memLp 2 volume).norm.integrable_sq).mono'
        (a.continuous.norm.mul (schwartzPdc j (z133_ (w j))).continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(a : R3 -> ℂ) y‖ - ‖(schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y‖)])
    refine (hprod_i.const_mul (max Cg 0)).mono' ?_ (Eventually.of_forall λ y => ?_)
    · exact (Complex.continuous_im.comp ((Complex.continuous_ofReal.comp (z100_ hJ hRm hε uh).continuous).mul
        (a.continuous.mul (schwartzPdc j (z133_ (w j))).continuous))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc |((F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im|
          ≤ ‖(F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)‖ := Complex.abs_im_le_norm _
        _ = |F y| * (‖(a : R3 -> ℂ) y‖ * ‖(schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y‖) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ max Cg 0 * _ := mul_le_mul_of_nonneg_right ((hCg y).trans (le_max_left _ _)) (by positivity)
  simp_rw [hexp]
  rw [integral_finset_sum Finset.univ λ j _ => hint_j j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj_bd : ∀ j : Fin 3, |∫ y : R3, ((F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im| ≤
      (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
        (3 * E) ^ 2 * (2 : ℝ) ^ (n - k) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := λ j => by
    obtain ⟨Cg, hCg⟩ := hF_bd_unif
    obtain ⟨Cdg, hCdg⟩ := hpdF_bd_unif j
    have hint_c : Integrable (λ y : R3 => (F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)) volume := by
      have hprod_i : Integrable (λ y : R3 => ‖(a : R3 -> ℂ) y‖ * ‖(schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y‖) volume := by
        refine ((a.memLp 2 volume).norm.integrable_sq.add ((schwartzPdc j (z133_ (w j))).memLp 2 volume).norm.integrable_sq).mono'
          (a.continuous.norm.mul (schwartzPdc j (z133_ (w j))).continuous.norm).aestronglyMeasurable
          (Eventually.of_forall λ y => by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(a : R3 -> ℂ) y‖ - ‖(schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y‖)])
      refine (hprod_i.const_mul (max Cg 0)).mono'
        ((Complex.continuous_ofReal.comp (z100_ hJ hRm hε uh).continuous).mul
          (a.continuous.mul (schwartzPdc j (z133_ (w j))).continuous)).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hCg y).trans (le_max_left _ _)) (by positivity))
    have him_out : ∫ y : R3, ((F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im =
        (∫ y : R3, (F y : ℂ) * ((a : R3 -> ℂ) y * (schwartzPdc j (z133_ (w j)) : R3 -> ℂ) y)).im :=
      Complex.imCLM.integral_comp_comm hint_c
    rw [him_out]
    have hibp := z16_ j F (z100_ hJ hRm hε uh) Cg Cdg hCg hCdg a (z133_ (w j))
    rw [hibp, Complex.neg_im, abs_neg]
    have hnorm_le : |(∫ y : R3, (((pd j F y : ℂ) * (a : R3 -> ℂ) y + (F y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) *
          (z133_ (w j) : R3 -> ℂ) y)).im| ≤
        ‖∫ y : R3, (((pd j F y : ℂ) * (a : R3 -> ℂ) y + (F y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) *
          (z133_ (w j) : R3 -> ℂ) y)‖ := Complex.abs_im_le_norm _
    have hw_L4 : (∫ y : R3, ‖(w j : R3 -> ℂ) y‖ ^ 4) ^ (1 / 4 : ℝ) ≤ C_inv4 * ((2 : ℝ) ^ k)⁻¹ * U4 :=
      z99_ j k uh
    have hw_L4e : (∫⁻ y : R3, ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
        ENNReal.ofReal (C_inv4 * ((2 : ℝ) ^ k)⁻¹ * U4) := by
      have hi4 : Integrable (λ y : R3 => ‖(w j : R3 -> ℂ) y‖ ^ 4) volume := by
        simpa [Real.rpow_ofNat] using z11_ (w j) (p := 4) (by norm_num)
      have heq : ∫⁻ y : R3, ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (4 : ℝ) =
          ENNReal.ofReal (∫ y : R3, ‖(w j : R3 -> ℂ) y‖ ^ 4) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi4 (Eventually.of_forall λ _ => by positivity)]
        refine lintegral_congr λ y => by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hw_L4
    have hsplit_e : ENNReal.ofReal ‖∫ y : R3, (((pd j F y : ℂ) * (a : R3 -> ℂ) y +
          (F y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) * (z133_ (w j) : R3 -> ℂ) y)‖ ≤
        (∫⁻ y : R3, ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) +
        (∫⁻ y : R3, ENNReal.ofReal |F y| * ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) := by
      have hpd_m : Measurable (λ y : R3 => ENNReal.ofReal |pd j F y|) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((((z100_ hJ hRm hε uh).continuous_fderiv (by norm_num)).clm_apply continuous_const).abs.measurable)
      calc ENNReal.ofReal ‖∫ y : R3, _‖
          ≤ ∫⁻ y : R3, ENNReal.ofReal ‖(((pd j F y : ℂ) * (a : R3 -> ℂ) y +
              (F y : ℂ) * (schwartzPdc j a : R3 -> ℂ) y) * (z133_ (w j) : R3 -> ℂ) y)‖ :=
            z3_ _
        _ ≤ ∫⁻ y : R3, (ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ +
              ENNReal.ofReal |F y| * ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) := by
            refine lintegral_mono λ y => ?_
            rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hconj : ‖(z133_ (w j) : R3 -> ℂ) y‖ = ‖(w j : R3 -> ℂ) y‖ := Complex.norm_conj _
            rw [norm_mul, hconj]
            refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ = _ := lintegral_add_left
            ((hpd_m.mul (ENNReal.continuous_ofReal.measurable.comp a.continuous.norm.measurable)).mul
              (ENNReal.continuous_ofReal.measurable.comp (w j).continuous.norm.measurable)) _
    have hTerm1 : ∫⁻ y : R3, ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal (72 * C_Kφ_q 2 * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 *
          (2 : ℝ) ^ (n - k) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
      have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hpd_m : Measurable (λ y : R3 => ENNReal.ofReal |pd j F y|) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((((z100_ hJ hRm hε uh).continuous_fderiv (by norm_num)).clm_apply continuous_const).abs.measurable)
      have hho1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22
        (ENNReal.continuous_ofReal.measurable.comp a.continuous.norm.measurable).aemeasurable
        (hpd_m.mul (ENNReal.continuous_ofReal.measurable.comp (w j).continuous.norm.measurable)).aemeasurable
      have hho2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22
        (hpd_m.pow_const (2 : ℝ)).aemeasurable
        ((ENNReal.continuous_ofReal.measurable.comp (w j).continuous.norm.measurable).pow_const (2 : ℝ)).aemeasurable
      have hreord : ∫⁻ y : R3, ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ =
          ∫⁻ y : R3, ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ * (ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) :=
        lintegral_congr λ y => by ring
      rw [hreord]
      have ha_L2e : (∫⁻ y : R3, ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C_Kφ_q 2 * M ^ (3 / 2 : ℝ) * ((1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2)) := by
        have h1 := z28_ hM (q := 2) (by norm_num) (z110_ uhi')
        simp only [Real.rpow_two, show 3 * (1 - 1 / (2 : ℝ)) = 3 / 2 by norm_num] at h1
        have heq : ∫⁻ y : R3, ENNReal.ofReal ‖(a : R3 -> ℂ) y‖ ^ (2 : ℝ) = ENNReal.ofReal (∫ y : R3, ‖(a : R3 -> ℂ) y‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal (a.memLp 2 volume).norm.integrable_sq (Eventually.of_forall λ _ => sq_nonneg _)]
          refine lintegral_congr λ y => by rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
        rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => sq_nonneg _) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left hQ_L1 (mul_nonneg (C_Kφ_q_nonneg 2) (by positivity))))
      have hpd_w : (∫⁻ y : R3, (ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (72 * (M⁻¹) ^ (1 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
            ENNReal.ofReal (C_inv4 * ((2 : ℝ) ^ k)⁻¹ * U4) := by
        have hsq_eq : ∫⁻ y : R3, (ENNReal.ofReal |pd j F y| * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖) ^ (2 : ℝ) =
            ∫⁻ y : R3, ENNReal.ofReal |pd j F y| ^ (2 : ℝ) * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (2 : ℝ) :=
          lintegral_congr λ y => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        rw [hsq_eq]
        simp only [Pi.mul_apply, Function.comp_apply] at hho2
        refine (ENNReal.rpow_le_rpow hho2 (by norm_num)).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
        have hpd4 : (∫⁻ y : R3, (ENNReal.ofReal |pd j F y| ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) ≤
            ENNReal.ofReal (72 * (M⁻¹) ^ (1 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) := by
          have heq : ∫⁻ y : R3, (ENNReal.ofReal |pd j F y| ^ (2 : ℝ)) ^ (2 : ℝ) =
              ∫⁻ y : R3, ENNReal.ofReal (|pd j F y| ^ 4) := lintegral_congr λ y => by
            rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_natCast]
          rw [heq]
          have hL4 := z101_ hJ hRm hε uh j
          rw [hRm_eq] at hL4
          exact hL4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrad_uh (by positivity)) hU4_nn))
        have hw4 : (∫⁻ y : R3, (ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) ≤
            ENNReal.ofReal (C_inv4 * ((2 : ℝ) ^ k)⁻¹ * U4) := by
          have heq : ∫⁻ y : R3, (ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (2 : ℝ)) ^ (2 : ℝ) =
              ∫⁻ y : R3, ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ^ (4 : ℝ) := lintegral_congr λ y => by
            rw [← ENNReal.rpow_mul]; congr 1; norm_num
          rw [heq]; exact hw_L4e
        exact mul_le_mul' hpd4 hw4
      simp only [Pi.mul_apply, Function.comp_apply] at hho1
      refine hho1.trans ((mul_le_mul' ha_L2e hpd_w).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by have := C_Kφ_nonneg; have := z126_; positivity),
        ← ENNReal.ofReal_mul (by have := C_Kφ_q_nonneg 2; have := C_Kφ_nonneg; positivity)]
      congr 1
      have hM_can : M ^ (3 / 2 : ℝ) * (M⁻¹) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (n - k) := by
        rw [Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, ← Real.rpow_add hM,
          show (3 / 2 : ℝ) + -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, zpow_sub₀ (by norm_num), div_eq_mul_inv]
      have hE2 : (3 * E) ^ (3 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) = (3 * E) ^ 2 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hU4_4 : U4 ^ 2 * U4 * U4 = ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
        rw [show U4 ^ 2 * U4 * U4 = U4 ^ 4 by ring]; dsimp only [U4]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      calc _ = 72 * C_Kφ_q 2 * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
            ((3 * E) ^ (3 / 2 : ℝ) * (3 * E) ^ (1 / 2 : ℝ)) *
            (M ^ (3 / 2 : ℝ) * (M⁻¹) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ k)⁻¹) * (U4 ^ 2 * U4 * U4) := by ring
        _ = _ := by rw [hE2, hM_can, hU4_4]
    have hTerm2 : ∫⁻ y : R3, ENNReal.ofReal |F y| * ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ≤
        ENNReal.ofReal (2 ^ (3 / 4 : ℝ) * C_gφ43 * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 *
          (2 : ℝ) ^ (n - k) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
      have h43_4 : (4 / 3 : ℝ).HolderConjugate 4 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hF4 : ∀ y : R3, ENNReal.ofReal |F y| ≤ ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) := λ y => by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := z93_ hJ hRm hε uh y
        rw [hRm_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_uh (by positivity)) hU4_nn)
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h43_4
        (ENNReal.continuous_ofReal.measurable.comp (schwartzPdc j a).continuous.norm.measurable).aemeasurable
        (ENNReal.continuous_ofReal.measurable.comp (w j).continuous.norm.measurable).aemeasurable
      have hda_43e : (∫⁻ y : R3, ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤
          ENNReal.ofReal (C_gφ43 * M ^ (7 / 4 : ℝ) * ((1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ (3 / 2 : ℝ) * U4 ^ 2)) := by
        have h1 := z7_ hM j (z110_ uhi')
        rw [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]
        have heq : ∫⁻ y : R3, ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ) =
            ENNReal.ofReal (∫ y : R3, ‖(schwartzPdc j a : R3 -> ℂ) y‖ ^ (4 / 3 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal (z11_ (schwartzPdc j a) (by norm_num))
            (Eventually.of_forall λ _ => by positivity)]
          refine lintegral_congr λ y => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
        rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg λ _ => by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left hQ_L1 (mul_nonneg C_gφ43_nonneg (by positivity))))
      have hpull : ∫⁻ y : R3, ENNReal.ofReal |F y| * ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ ≤
          ENNReal.ofReal ((2 * M⁻¹) ^ (3 / 4 : ℝ) * (3 * E) ^ (1 / 2 : ℝ) * U4) *
            ∫⁻ y : R3, ENNReal.ofReal ‖(schwartzPdc j a : R3 -> ℂ) y‖ * ENNReal.ofReal ‖(w j : R3 -> ℂ) y‖ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono λ y => by rw [mul_assoc]; exact mul_le_mul' (hF4 y) le_rfl
      simp only [Pi.mul_apply, Function.comp_apply] at hho
      refine (hpull.trans (mul_le_mul' le_rfl (hho.trans (mul_le_mul' hda_43e hw_L4e)))).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by have := C_gφ43_nonneg; have := C_Kφ_nonneg; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hM_can : (2 * M⁻¹) ^ (3 / 4 : ℝ) * M ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹ =
          2 ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (n - k) := by
        rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hM.le), Real.inv_rpow hM.le, ← Real.rpow_neg hM.le,
          mul_assoc, mul_assoc, ← mul_assoc (M ^ (-(3 / 4 : ℝ))), ← Real.rpow_add hM,
          show -(3 / 4 : ℝ) + 7 / 4 = 1 by norm_num, Real.rpow_one, zpow_sub₀ (by norm_num), div_eq_mul_inv]
        dsimp only [M]; ring
      have hE2 : (3 * E) ^ (1 / 2 : ℝ) * (3 * E) ^ (3 / 2 : ℝ) = (3 * E) ^ 2 := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hU4_4 : U4 * U4 ^ 2 * U4 = ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := by
        rw [show U4 * U4 ^ 2 * U4 = U4 ^ 4 by ring]; dsimp only [U4]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (integral_nonneg λ _ => by positivity),
          show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      calc _ = ((2 * M⁻¹) ^ (3 / 4 : ℝ) * M ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹) * C_gφ43 *
            C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
            ((3 * E) ^ (1 / 2 : ℝ) * (3 * E) ^ (3 / 2 : ℝ)) * (U4 * U4 ^ 2 * U4) := by ring
        _ = _ := by rw [hM_can, hE2, hU4_4]; ring
    have htot := hsplit_e.trans (add_le_add hTerm1 hTerm2)
    rw [← ENNReal.ofReal_add (by have := C_Kφ_q_nonneg 2; have := C_Kφ_nonneg; have := z126_; positivity)
      (by have := C_gφ43_nonneg; have := C_Kφ_nonneg; have := z126_; positivity)] at htot
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by
      have := C_Kφ_q_nonneg 2; have := C_gφ43_nonneg; have := C_Kφ_nonneg; have := z126_; positivity)).mp htot
    refine hnorm_le.trans (hreal.trans_eq ?_); ring
  calc ∑ j : Fin 3, |∫ y : R3, _|
      ≤ ∑ _j : Fin 3, ((72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
          (3 * E) ^ 2 * (2 : ℝ) ^ (n - k) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) :=
        Finset.sum_le_sum λ j _ => hj_bd j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
lemma z129_ {J Rm ε E : ℝ} {n : ℤ} {k₀ : ℕ} (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε)
    (hE : 0 < E) (hk₀ : 2 ≤ k₀) (hRm_eq : Real.exp J * Rm = ((2 : ℝ) ^ n)⁻¹)
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E) :
    let M := (2 : ℝ) ^ n
    let uh := P_gtS M (by positivity) u
    let uhi' := P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) u
    |∫ y : R3, ((P_leS M (by positivity) (z110_ uhi') : R3 -> ℂ) y *
        starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
        (3 * E) ^ 2 * ((2 : ℝ) ^ k₀)⁻¹ * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) := by
  intro M uh uhi'
  have hM : 0 < M := by positivity
  set a := P_leS M hM (z110_ uhi')
  set F := xFactor J Rm ε uh
  set B : ℝ := 3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 *
    (3 * E) ^ 2 * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4)
  have hB_nn : 0 ≤ B := by
    have := C_Kφ_q_nonneg 2; have := C_gφ43_nonneg; have := C_Kφ_nonneg; have := z126_
    exact mul_nonneg (by positivity) (integral_nonneg λ _ => by positivity)
  have htrunc_bd : ∀ N : ℕ, n + (k₀ : ℤ) ≤ (N : ℤ) →
      |∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y| ≤
        B * ((2 : ℝ) ^ k₀)⁻¹ +
          ((∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) * ∫ y : R3, ‖(a : R3 -> ℂ) y‖) *
            ∫ ξ : R3, (1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)) * ‖fourier (u : R3 -> ℂ) ξ‖ := by
    intro N hN
    set uT := ∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (N : ℤ), P_dyS k u
    set uR := P_gtS ((2 : ℝ) ^ (N : ℤ)) (by positivity) u
    have hsplit : uhi' = uT + uR := by
      have hsum := z103_ (n + k₀) (N : ℤ) hN u
      dsimp only [uT]; rw [hsum]
      refine SchwartzMap.ext λ y => ?_
      dsimp only [uhi', uR, P_gtS]; simp only [SchwartzMap.add_apply, SchwartzMap.sub_apply]; ring
    have hint_g : ∀ g : SchwartzMap R3 ℂ, Integrable (λ y : R3 =>
        ((a : R3 -> ℂ) y * starRingEnd ℂ ((g : R3 -> ℂ) y)).im * F y) volume := λ g => by
      set Cg := (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)
      have hprod_i : Integrable (λ y : R3 => ‖(a : R3 -> ℂ) y‖ * ‖(g : R3 -> ℂ) y‖) volume :=
        ((a.memLp 2 volume).norm.integrable_sq.add (g.memLp 2 volume).norm.integrable_sq).mono'
          (a.continuous.norm.mul g.continuous.norm).aestronglyMeasurable
          (Eventually.of_forall λ y => by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(a : R3 -> ℂ) y‖ - ‖(g : R3 -> ℂ) y‖)])
      refine (hprod_i.const_mul Cg).mono'
        ((Complex.continuous_im.comp (a.continuous.mul (Complex.conjCLE.continuous.comp g.continuous))).mul
          (z100_ hJ hRm hε uh).continuous).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm _ |F y|]
          refine mul_le_mul (z92_ hJ hRm hε uh y) ?_ (abs_nonneg _) (by positivity)
          exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]))
    have hI_eq : ∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y =
        (∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (N : ℤ),
          ∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((P_dyS k u : R3 -> ℂ) y)).im * F y) +
        ∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uR : R3 -> ℂ) y)).im * F y := by
      have hpt : ∀ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y =
          ((a : R3 -> ℂ) y * starRingEnd ℂ ((uT : R3 -> ℂ) y)).im * F y +
          ((a : R3 -> ℂ) y * starRingEnd ℂ ((uR : R3 -> ℂ) y)).im * F y := λ y => by
        rw [hsplit, SchwartzMap.add_apply, map_add, mul_add, Complex.add_im, add_mul]
      simp_rw [hpt]
      rw [integral_add (hint_g uT) (hint_g uR)]
      congr 1
      have hsum_pt : ∀ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uT : R3 -> ℂ) y)).im * F y =
          ∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (N : ℤ),
            ((a : R3 -> ℂ) y * starRingEnd ℂ ((P_dyS k u : R3 -> ℂ) y)).im * F y := λ y => by
        dsimp only [uT]; rw [SchwartzMap.sum_apply, map_sum, Finset.mul_sum, Complex.im_sum, Finset.sum_mul]
      simp_rw [hsum_pt]
      exact integral_finset_sum _ λ k _ => hint_g (P_dyS k u)
    rw [hI_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    ·
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_bd : ∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (N : ℤ),
          |∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((P_dyS k u : R3 -> ℂ) y)).im * F y| ≤
          B * ∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (N : ℤ), (2 : ℝ) ^ (n - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum λ k hk => ?_
        rw [Finset.mem_Ioc] at hk
        have hk2 : n + 2 ≤ k := by omega
        have hsh := z75_ hJ hRm hε hE hk₀ hk2 hRm_eq u hgrad_u
        refine hsh.trans_eq ?_; dsimp only [B]; ring
      refine hsum_bd.trans (mul_le_mul_of_nonneg_left ?_ hB_nn)
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (N : ℤ) = n + (k₀ : ℤ) + (d : ℤ) := ⟨((N : ℤ) - (n + k₀)).toNat, by omega⟩
      rw [hd]
      have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Ioc (n + (k₀ : ℤ)) (n + (k₀ : ℤ) + (m : ℤ)), (2 : ℝ) ^ (n - k) =
          ((2 : ℝ) ^ k₀)⁻¹ * (1 - ((2 : ℝ) ^ m)⁻¹) := λ m => by
        induction m with
        | zero => simp
        | succ m ih =>
          have hIoc : Finset.Ioc (n + (k₀ : ℤ)) (n + (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ)) =
              insert (n + (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ)) (Finset.Ioc (n + (k₀ : ℤ)) (n + (k₀ : ℤ) + (m : ℤ))) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
          have hexp : (2 : ℝ) ^ (n - (n + (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ))) =
              ((2 : ℝ) ^ k₀)⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ := by
            rw [show n - (n + (k₀ : ℤ) + ((m + 1 : ℕ) : ℤ)) = -((k₀ : ℤ) + ((m + 1 : ℕ) : ℤ)) by omega,
              zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast, mul_inv]
          rw [hexp, pow_succ]; field_simp; ring
      rw [hgeom d]
      exact mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ by positivity])
    ·
      set Cg := (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)
      set R_N := ∫ ξ : R3, (1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)) * ‖fourier (u : R3 -> ℂ) ξ‖
      have hRN_nn : 0 ≤ R_N := integral_nonneg λ ξ => mul_nonneg (sub_nonneg.mpr (φBump_le_one _)) (norm_nonneg _)
      have hL : ENNReal.ofReal |∫ y : R3, ((a : R3 -> ℂ) y * starRingEnd ℂ ((uR : R3 -> ℂ) y)).im * F y| ≤
          ENNReal.ofReal (Cg * R_N * ∫ y : R3, ‖(a : R3 -> ℂ) y‖) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal a.integrable.norm (Eventually.of_forall λ _ => norm_nonneg _),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal |_|
        ≤ ∫⁻ y : R3, ENNReal.ofReal |_| := z4_ _
          _ ≤ _ := by
              refine lintegral_mono λ y => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul]
              have him : |((a : R3 -> ℂ) y * starRingEnd ℂ ((uR : R3 -> ℂ) y)).im| ≤
                  R_N * ‖(a : R3 -> ℂ) y‖ := by
                calc _ ≤ ‖(a : R3 -> ℂ) y‖ * ‖(uR : R3 -> ℂ) y‖ :=
                      (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
                  _ ≤ ‖(a : R3 -> ℂ) y‖ * R_N :=
                      mul_le_mul_of_nonneg_left (z9_ (by positivity) u y) (norm_nonneg _)
                  _ = R_N * ‖(a : R3 -> ℂ) y‖ := mul_comm _ _
              have hmul := mul_le_mul him (z92_ hJ hRm hε uh y) (abs_nonneg _) (mul_nonneg hRN_nn (norm_nonneg _))
              exact hmul.trans_eq (by dsimp only [Cg, R_N]; ring)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL
      exact hreal.trans_eq (by dsimp only [Cg, R_N]; ring)
  have htend : Tendsto (λ N : ℕ => B * ((2 : ℝ) ^ k₀)⁻¹ +
      ((∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ) * ∫ y : R3, ‖(a : R3 -> ℂ) y‖) *
        ∫ ξ : R3, (1 - φBump (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ)) * ‖fourier (u : R3 -> ℂ) ξ‖)
      atTop (𝓝 (B * ((2 : ℝ) ^ k₀)⁻¹)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add ((z42_ u).const_mul _)
  refine (ge_of_tendsto htend ?_).trans_eq (by dsimp only [B]; ring)
  filter_upwards [Filter.eventually_ge_atTop (n + (k₀ : ℤ)).toNat] with N hN
  exact htrunc_bd N (by omega)
lemma z8_ {J Rm ε E η U_inf g_mid : ℝ} {n : ℤ} {k₀ : ℕ}
    (hJ : 2 ≤ J) (hRm : 0 < Rm) (hε : 0 < ε) (hE : 0 < E) (hk₀ : 2 ≤ k₀)
    (hRm_eq : Real.exp J * Rm = ((2 : ℝ) ^ n)⁻¹) (hη : 0 < η) (hη1 : η ≤ 1)
    (hU : 0 ≤ U_inf) (hg_nn : 0 ≤ g_mid)
    (hk₀_lo : η ^ (-(1 / 3 : ℝ)) ≤ (2 : ℝ) ^ k₀) (hk₀_hi : (2 : ℝ) ^ k₀ ≤ 4 * η ^ (-(1 / 3 : ℝ)))
    (u : SchwartzMap R3 ℂ)
    (hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (u : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E)
    (hsmall : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x (e3 j)‖ ^ 2) +
      ((2 : ℝ) ^ n) ^ 2 * (∫ x : R3, ‖(P_gtS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2)
    (hUl_inf : ∀ x : R3, ‖(P_leS ((2 : ℝ) ^ n) (by positivity) u : R3 -> ℂ) x‖ ≤ U_inf)
    (hg_bd : ∀ x : R3, ‖((∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k u : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖ ≤ g_mid) :
    let M := (2 : ℝ) ^ n
    let uh := P_gtS M (by positivity) u
    let efS := P_gtS M (by positivity) (z110_ u) - z110_ uh
    |∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * xFactor J Rm ε uh y| ≤
      ((86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * (3 / 4) +
        4 * 2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * (3 * E) ^ (3 / 2 : ℝ) +
        C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * (1 / 2) +
        3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2) *
          η ^ (1 / 4 : ℝ)) * (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) +
      (((5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) +
        86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) +
        86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * (1 / 4)) *
          η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf ^ 4 +
      (C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * (1 / 2) * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid ^ 2 := by
  intro M uh efS
  have hM : 0 < M := by positivity
  set ul := P_leS M hM u
  set umid := ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k u
  set uhi' := P_gtS ((2 : ℝ) ^ (n + (k₀ : ℤ))) (by positivity) u
  set Fmix := z110_ u - z110_ uh - z110_ ul
  set F := xFactor J Rm ε uh
  have hef_decomp : efS = P_gtS M hM (z110_ ul) + P_gtS M hM Fmix -
      P_leS M hM (z110_ uh - z110_ uhi') - P_leS M hM (z110_ uhi') := by
    have hPgt_lin : ∀ f g : SchwartzMap R3 ℂ, P_gtS M hM (f + g) = P_gtS M hM f + P_gtS M hM g := P_gtS_add hM
    have hPle_sub : P_leS M hM (z110_ uh - z110_ uhi') + P_leS M hM (z110_ uhi') =
        P_leS M hM (z110_ uh) := by
      rw [← P_leS_add hM, sub_add_cancel]
    have hq_sum : z110_ u = (z110_ ul + Fmix) + z110_ uh := by
      dsimp only [Fmix]; abel
    have h1 : P_gtS M hM (z110_ u) = P_gtS M hM (z110_ ul) + P_gtS M hM Fmix +
        P_gtS M hM (z110_ uh) := by
      rw [hq_sum, hPgt_lin, hPgt_lin]
    refine SchwartzMap.ext λ y => ?_
    dsimp only [efS]; rw [h1]
    have h2 : (P_gtS M hM (z110_ uh) : R3 -> ℂ) y - (z110_ uh : R3 -> ℂ) y =
        -(P_leS M hM (z110_ uh) : R3 -> ℂ) y := by
      dsimp only [P_gtS]; rw [SchwartzMap.sub_apply]; ring
    have h3 := congr_arg (λ h : SchwartzMap R3 ℂ => h y) hPle_sub
    simp only [SchwartzMap.add_apply, SchwartzMap.sub_apply] at h3 ⊢
    linear_combination h2 + h3
  have huh_split : uh = umid + uhi' := by
    have hsum := z103_ n (n + k₀) (by omega) u
    dsimp only [umid]; rw [hsum]
    refine SchwartzMap.ext λ y => ?_
    dsimp only [uh, uhi', P_gtS]; simp only [SchwartzMap.add_apply, SchwartzMap.sub_apply]; abel
  have hint_pair : ∀ p q : SchwartzMap R3 ℂ, Integrable (λ y : R3 =>
      ((p : R3 -> ℂ) y * starRingEnd ℂ ((q : R3 -> ℂ) y)).im * F y) volume := λ p q => by
    set Cg := (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uh : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)
    have hprod_i : Integrable (λ y : R3 => ‖(p : R3 -> ℂ) y‖ * ‖(q : R3 -> ℂ) y‖) volume :=
      ((p.memLp 2 volume).norm.integrable_sq.add (q.memLp 2 volume).norm.integrable_sq).mono'
        (p.continuous.norm.mul q.continuous.norm).aestronglyMeasurable
        (Eventually.of_forall λ y => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(p : R3 -> ℂ) y‖ - ‖(q : R3 -> ℂ) y‖)])
    refine (hprod_i.const_mul Cg).mono'
      ((Complex.continuous_im.comp (p.continuous.mul (Complex.conjCLE.continuous.comp q.continuous))).mul
        (z100_ hJ hRm hε uh).continuous).aestronglyMeasurable
      (Eventually.of_forall λ y => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm _ |F y|]
        refine mul_le_mul (z92_ hJ hRm hε uh y) ?_ (abs_nonneg _) (by positivity)
        exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj]))
  have hI_split : ∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y =
      (∫ y : R3, ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) +
      (∫ y : R3, ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) -
      (∫ y : R3, ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) -
      (∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * F y) -
      (∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y) := by
    have hpt : ∀ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y =
        ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y +
        ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y -
        ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y -
        ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * F y -
        ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y := λ y => by
      conv_lhs => rw [hef_decomp]
      simp only [SchwartzMap.add_apply, SchwartzMap.sub_apply, sub_mul, add_mul, Complex.sub_im, Complex.add_im]
      have hl : ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im =
          ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im +
          ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im := by
        rw [huh_split, SchwartzMap.add_apply, map_add, mul_add, Complex.add_im]
      rw [hl]; ring
    simp_rw [hpt]
    have i1 := hint_pair (P_gtS M hM (z110_ ul)) uh
    have i2 := hint_pair (P_gtS M hM Fmix) uh
    have i3 := hint_pair (P_leS M hM (z110_ uh - z110_ uhi')) uh
    have i4 := hint_pair (P_leS M hM (z110_ uhi')) umid
    have i5 := hint_pair (P_leS M hM (z110_ uhi')) uhi'
    have j12 : Integrable (λ y : R3 =>
        ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y +
        ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) volume := i1.add i2
    have j123 : Integrable (λ y : R3 =>
        (((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y +
        ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) -
        ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) volume := j12.sub i3
    have j1234 : Integrable (λ y : R3 =>
        ((((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y +
        ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) -
        ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y) -
        ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * F y) volume := j123.sub i4
    rw [integral_sub j1234 i5, integral_sub j123 i4, integral_sub j12 i3, integral_add i1 i2]
  have htri : |∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y| ≤
      |∫ y : R3, ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y| +
      |∫ y : R3, ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y| +
      |∫ y : R3, ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y| +
      |∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * F y| +
      |∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y| := by
    rw [hI_split]
    set I1 := ∫ y : R3, ((P_gtS M hM (z110_ ul) : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y
    set I2 := ∫ y : R3, ((P_gtS M hM Fmix : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y
    set I3 := ∫ y : R3, ((P_leS M hM (z110_ uh - z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im * F y
    set I4 := ∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((umid : R3 -> ℂ) y)).im * F y
    set I5 := ∫ y : R3, ((P_leS M hM (z110_ uhi') : R3 -> ℂ) y * starRingEnd ℂ ((uhi' : R3 -> ℂ) y)).im * F y
    have h1 := abs_sub (I1 + I2 - I3 - I4) I5
    have h2 := abs_sub (I1 + I2 - I3) I4
    have h3 := abs_sub (I1 + I2) I3
    have h4 := abs_add_le I1 I2
    linarith
  have hp1 := z134_ hJ hRm hε hE hM hη hU u hgrad_u hsmall hUl_inf
  have hp2 := z135_ hJ hRm hε hE hM hRm_eq hη hU u hgrad_u hsmall hUl_inf
  have hp3a := z127_ hJ hRm hε hE hk₀ hRm_eq hη u hgrad_u hsmall
  have hp3b := z128_ hJ hRm hε hE hk₀ hη hg_nn u hgrad_u hsmall hg_bd
  have hp3c := z129_ hJ hRm hε hE hk₀ hRm_eq u hgrad_u
  have hη_3_m32 : η ^ 3 ≤ η ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast η 3]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
  have hη_12_14 : η ^ (1 / 2 : ℝ) ≤ η ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
  have hη_23_14 : (2 : ℝ) ^ k₀ * η ≤ 4 * η ^ (1 / 4 : ℝ) := by
    calc (2 : ℝ) ^ k₀ * η ≤ 4 * η ^ (-(1 / 3 : ℝ)) * η := mul_le_mul_of_nonneg_right hk₀_hi hη.le
      _ = 4 * η ^ (2 / 3 : ℝ) := by
          rw [mul_assoc]; congr 1
          conv_lhs => rhs; rw [← Real.rpow_one η]
          rw [← Real.rpow_add hη]; congr 1; norm_num
      _ ≤ 4 * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)) (by norm_num)
  have hη_k0_14 : ((2 : ℝ) ^ k₀)⁻¹ ≤ η ^ (1 / 4 : ℝ) := by
    calc ((2 : ℝ) ^ k₀)⁻¹ ≤ (η ^ (-(1 / 3 : ℝ)))⁻¹ := inv_anti₀ (by positivity) hk₀_lo
      _ = η ^ (1 / 3 : ℝ) := by rw [← Real.rpow_neg hη.le, neg_neg]
      _ ≤ η ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
  have hU4_nn : 0 ≤ ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 := integral_nonneg λ _ => by positivity
  have hM3_nn : 0 ≤ M ^ (-3 : ℤ) := by positivity
  have hC1 : 0 ≤ 5 / (2 * Real.pi) * (3 * E) ^ (1 / 2 : ℝ) := by positivity
  have hC2 : 0 ≤ 86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) := by have := C_Kφ_nonneg; positivity
  have hC3 : 0 ≤ 86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 := by have := C_Kφ_nonneg; positivity
  have hC4 : 0 ≤ 2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * (3 * E) ^ (3 / 2 : ℝ) := by
    have := C_Kφ_q_nonneg (4 / 3); have := C_Kφ_nonneg; positivity
  have hC5 : 0 ≤ C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 := by
    have := C_Kφ_q_nonneg 1; have := C_Kφ_nonneg; positivity
  have hC6 : 0 ≤ 3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 := by
    have := C_Kφ_q_nonneg 2; have := C_gφ43_nonneg; have := C_Kφ_nonneg; have := z126_; positivity
  have h1' : (5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * M ^ (-3 : ℤ) * U_inf ^ 4 ≤
      (5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * U_inf ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_3_m32 hC1) hM3_nn) (by positivity)
  have h2a' : 86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) * η ^ 3 * M ^ (-3 : ℤ) * U_inf ^ 4 ≤
      86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * U_inf ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_3_m32 hC2) hM3_nn) (by positivity)
  have h2b' : 86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * ((3 / 4) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ≤
      86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * ((3 / 4) * η ^ (1 / 4 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_12_14 (by norm_num)) hU4_nn) hC3
  have h3a' : 2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * (3 * E) ^ (3 / 2 : ℝ) *
        ((2 : ℝ) ^ k₀ * η) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 ≤
      2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * (3 * E) ^ (3 / 2 : ℝ) *
        (4 * η ^ (1 / 4 : ℝ)) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_23_14 hC4) hU4_nn
  have h3b' : C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * ((1 / 2) * η ^ (1 / 2 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) ≤
      C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * ((1 / 2) * η ^ (1 / 4 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_12_14 (by norm_num)) hU4_nn) hC5
  have h3c' : 3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 *
        ((2 : ℝ) ^ k₀)⁻¹ * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 ≤
      3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 *
        η ^ (1 / 4 : ℝ) * ∫ x : R3, ‖(uh : R3 -> ℂ) x‖ ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_k0_14 hC6) hU4_nn
  linarith
lemma z22_ {J Rm : ℝ} (hJ : 2 ≤ J) (hRm : 0 < Rm)
    (uh efS : SchwartzMap R3 ℂ) :
    Tendsto (λ m : ℕ => ∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        xFactor J Rm (1 / ((m : ℝ) + 1)) uh y)
      atTop
      (𝓝 (∫ x : R3, ∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im *
        ∑ k : Fin 3, (ga J Rm (x - y)).ofLp k *
          (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im)) := by
  let a : R3 -> ℝ := λ y => ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uh : R3 -> ℂ) y)).im
  let b : Fin 3 -> R3 -> ℝ := λ k x => (fderiv ℝ (uh : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uh : R3 -> ℂ) x)).im
  have ha_cont : Continuous a :=
    Complex.continuous_im.comp (efS.continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))
  have ha_int : Integrable a volume := by
    have h1 := (efS.memLp 2 volume).norm.integrable_sq
    have h2 := (uh.memLp 2 volume).norm.integrable_sq
    refine (h1.add h2).mono' ha_cont.aestronglyMeasurable (Eventually.of_forall λ y => ?_)
    rw [Real.norm_eq_abs]
    have h3 : |a y| ≤ ‖(efS : R3 -> ℂ) y‖ * ‖(uh : R3 -> ℂ) y‖ :=
      (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖(efS : R3 -> ℂ) y‖ - ‖(uh : R3 -> ℂ) y‖)]
  have hb_cont : ∀ k : Fin 3, Continuous (b k) := λ k =>
    Complex.continuous_im.comp ((schwartzPdc k uh).continuous.mul (Complex.conjCLE.continuous.comp uh.continuous))
  have hb_int : ∀ k : Fin 3, Integrable (b k) volume := λ k => z79_ uh k
  have hfub : ∀ m : ℕ,
      ∫ y : R3, a y * xFactor J Rm (1 / ((m : ℝ) + 1)) uh y =
        ∫ x : R3, ∫ y : R3, a y * ∑ k : Fin 3, (gaEps J Rm (1 / ((m : ℝ) + 1)) (x - y)).ofLp k * b k x := λ m => by
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hjoint_k : ∀ k : Fin 3, Integrable (λ p : R3 × R3 => a p.2 * ((gaEps J Rm ε (p.1 - p.2)).ofLp k * b k p.1))
        (volume.prod volume) := λ k => by
      have hprod_i : Integrable (λ p : R3 × R3 => |b k p.1| * |a p.2|) (volume.prod volume) :=
        (hb_int k).abs.mul_prod ha_int.abs
      refine hprod_i.mono' ?_ (Eventually.of_forall λ p => ?_)
      · exact ((ha_cont.comp continuous_snd).mul
          (((z58_ hJ hRm hε k).continuous.comp (continuous_fst.sub continuous_snd)).mul
            ((hb_cont k).comp continuous_fst))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hga1 : |(gaEps J Rm ε (p.1 - p.2)).ofLp k| ≤ 1 := z49_ hJ hRm hε k _
        calc |a p.2| * (|(gaEps J Rm ε (p.1 - p.2)).ofLp k| * |b k p.1|)
            ≤ |a p.2| * (1 * |b k p.1|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hga1 (abs_nonneg _)) (abs_nonneg _)
          _ = |b k p.1| * |a p.2| := by ring
    have hjoint : Integrable (λ p : R3 × R3 => a p.2 * ∑ k : Fin 3, (gaEps J Rm ε (p.1 - p.2)).ofLp k * b k p.1)
        (volume.prod volume) := by
      have heq : (λ p : R3 × R3 => a p.2 * ∑ k : Fin 3, (gaEps J Rm ε (p.1 - p.2)).ofLp k * b k p.1) =
          λ p => ∑ k : Fin 3, a p.2 * ((gaEps J Rm ε (p.1 - p.2)).ofLp k * b k p.1) := by
        ext p; rw [Finset.mul_sum]
      rw [heq]; exact integrable_finset_sum Finset.univ λ k _ => hjoint_k k
    have hswap := integral_integral_swap (f := λ x y : R3 => a y * ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k * b k x) hjoint
    rw [hswap]
    refine integral_congr_ae (Eventually.of_forall λ y => ?_)
    dsimp only [xFactor]
    rw [Finset.mul_sum]
    have hint_x : ∀ k : Fin 3, Integrable (λ x : R3 => (gaEps J Rm ε (x - y)).ofLp k * b k x) volume := λ k => by
      refine (hb_int k).abs.mono'
        (((z58_ hJ hRm hε k).continuous.comp (continuous_id.sub continuous_const)).mul (hb_cont k)).aestronglyMeasurable
        (Eventually.of_forall λ x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hga1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := z49_ hJ hRm hε k _
      exact mul_le_of_le_one_left (abs_nonneg _) hga1
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum Finset.univ λ k _ => (hint_x k).const_mul (a y)]
    refine integral_congr_ae (Eventually.of_forall λ x => ?_)
    dsimp only; rw [Finset.mul_sum]
  have hfub_seq : (λ m : ℕ => ∫ y : R3, a y * xFactor J Rm (1 / ((m : ℝ) + 1)) uh y) =
      λ m : ℕ => ∫ x : R3, ∫ y : R3, a y * ∑ k : Fin 3, (gaEps J Rm (1 / ((m : ℝ) + 1)) (x - y)).ofLp k * b k x :=
    funext hfub
  change Tendsto (λ m : ℕ => ∫ y : R3, a y * xFactor J Rm (1 / ((m : ℝ) + 1)) uh y) atTop
    (𝓝 (∫ x : R3, ∫ y : R3, a y * ∑ k : Fin 3, (ga J Rm (x - y)).ofLp k * b k x))
  rw [hfub_seq]
  refine tendsto_integral_of_dominated_convergence
    (λ x => (∫ y : R3, |a y|) * ∑ k : Fin 3, |b k x|) ?_
    ((integrable_finset_sum Finset.univ λ k _ => (hb_int k).abs).const_mul _) ?_ ?_
  · intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hjoint_m : StronglyMeasurable (λ p : R3 × R3 => a p.2 * ∑ k : Fin 3, (gaEps J Rm ε (p.1 - p.2)).ofLp k * b k p.1) :=
      ((ha_cont.comp continuous_snd).mul (continuous_finset_sum Finset.univ λ k _ =>
        ((z58_ hJ hRm hε k).continuous.comp (continuous_fst.sub continuous_snd)).mul
          ((hb_cont k).comp continuous_fst))).stronglyMeasurable
    exact hjoint_m.integral_prod_right.aestronglyMeasurable
  · intro m; refine Eventually.of_forall λ x => ?_
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    rw [Real.norm_eq_abs]
    calc |∫ y : R3, a y * ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k * b k x|
        ≤ ∫ y : R3, |a y * ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k * b k x| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (λ y : R3 => a y * ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k * b k x)
      _ ≤ ∫ y : R3, |a y| * ∑ k : Fin 3, |b k x| := by
          have hiL : Integrable (λ y : R3 => |a y * ∑ k : Fin 3, (gaEps J Rm ε (x - y)).ofLp k * b k x|) volume := by
            refine (ha_int.abs.mul_const (∑ k : Fin 3, |b k x|)).mono'
              ((ha_cont.mul (continuous_finset_sum Finset.univ λ k _ =>
                ((z58_ hJ hRm hε k).continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)).abs).aestronglyMeasurable
              (Eventually.of_forall λ y => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)) (abs_nonneg _)
            rw [abs_mul]
            have hga1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := z49_ hJ hRm hε k _
            exact mul_le_of_le_one_left (abs_nonneg _) hga1
          refine integral_mono hiL (ha_int.abs.mul_const _) λ y => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)) (abs_nonneg _)
          rw [abs_mul]
          have hga1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := z49_ hJ hRm hε k _
          exact mul_le_of_le_one_left (abs_nonneg _) hga1
      _ = (∫ y : R3, |a y|) * ∑ k : Fin 3, |b k x| := integral_mul_const _ _
  · refine Eventually.of_forall λ x => ?_
    refine tendsto_integral_of_dominated_convergence
      (λ y => |a y| * ∑ k : Fin 3, |b k x|) ?_ (ha_int.abs.mul_const _) ?_ ?_
    · intro m
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      exact (ha_cont.mul (continuous_finset_sum Finset.univ λ k _ =>
        ((z58_ hJ hRm hε k).continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)).aestronglyMeasurable
    · intro m; refine Eventually.of_forall λ y => ?_
      set ε : ℝ := 1 / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λ k _ => ?_)) (abs_nonneg _)
      rw [abs_mul]
      have hga1 : |(gaEps J Rm ε (x - y)).ofLp k| ≤ 1 := z49_ hJ hRm hε k _
      exact mul_le_of_le_one_left (abs_nonneg _) hga1
    ·
      have hae : ∀ᵐ y : R3 ∂volume, y ≠ x := by
        rw [ae_iff]; simp only [not_not]; exact measure_singleton x
      filter_upwards [hae] with y hyx
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
      refine tendsto_const_nhds.mul (tendsto_finset_sum Finset.univ λ k _ => ?_)
      simpa only [one_div] using (z69_ hJ hRm k hne).mul tendsto_const_nhds
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma z23_ {l a b M : ℝ} (ha : -l ≤ a) (hb : b ≤ l) (hM : 0 < M)
    (s : LocalSchwartzSolution l) (uS : ℝ -> SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 -> ℂ)) :
    ContinuousOn (λ t : ℝ => ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) (Icc a b) := by
  have hF4 : ∀ t ∈ Icc a b, MemLp (P_gtS M hM (uS t) : R3 -> ℂ) 4 volume := λ t _ => (P_gtS M hM (uS t)).memLp 4 volume
  refine z20_ hF4 λ t₀ ht₀ ε hε => ?_
  obtain ⟨v, hv⟩ := s.C0H1
  have hvc := v.continuous.continuousAt (x := t₀)
  rw [Metric.continuousAt_iff] at hvc
  set C_q : ℝ := (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
      ((32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) + 1
  have hCq : 0 < C_q := by have := C_Kφ_nonneg; positivity
  obtain ⟨δ, hδ, hclose⟩ := hvc (ε / C_q) (div_pos hε hCq)
  refine ⟨δ, hδ, λ t ht hdist => ?_⟩
  set d : SchwartzMap R3 ℂ := uS t - uS t₀
  have hsub : ∀ x : R3, (P_gtS M hM (uS t) : R3 -> ℂ) x - (P_gtS M hM (uS t₀) : R3 -> ℂ) x =
      (P_gtS M hM d : R3 -> ℂ) x := λ x => by
    have hPgt_sub : P_gtS M hM (uS t) - P_gtS M hM (uS t₀) = P_gtS M hM d := (P_gtS_sub hM (uS t) (uS t₀)).symm
    rw [← hPgt_sub]; rfl
  simp_rw [hsub]
  have hgrad_d : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (d : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * dist (v t) (v t₀) ^ 2 := by
    have h1 := Finset.sum_le_sum λ j (_ : j ∈ Finset.univ) =>
      z53_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        (huS_eq t ht) (huS_eq t₀ ht₀) j
    simpa [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hL2_d : ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 2 ≤
      (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) * dist (v t) (v t₀) ^ 2 := by
    have h1 := z97_ hM d
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg λ _ => sq_nonneg _) _) h1 2
    rw [← Real.rpow_natCast ((∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (integral_nonneg λ _ => sq_nonneg _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow,
      ← Real.rpow_natCast ((∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (d : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    refine hsq.trans ((mul_le_mul_of_nonneg_left hgrad_d (by positivity)).trans_eq ?_)
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    field_simp [Real.pi_pos.ne', hM.ne']; ring
  have hL6_d : ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 6 ≤
      (32 * (1 + C_Kφ ^ 6) * 110592) * dist (v t) (v t₀) ^ 6 := by
    have hsob := OMA.Energy3D.z95_ (P_gtS M hM d)
    have hgp := (z102_ hM d).trans hgrad_d
    have h1 : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_gtS M hM d : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ 3 ≤ (3 * dist (v t) (v t₀) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg λ _ _ => integral_nonneg λ _ => sq_nonneg _) hgp 3
    have h2 : ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 6 ≤ 4096 * (27 * dist (v t) (v t₀) ^ 6) :=
      hsob.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring))
    have h3 : (4096 : ℝ) * 27 ≤ 32 * (1 + C_Kφ ^ 6) * 110592 := by
      have hC : 0 ≤ C_Kφ ^ 6 := pow_nonneg C_Kφ_nonneg 6
      nlinarith
    calc ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 6
        ≤ (4096 * 27) * dist (v t) (v t₀) ^ 6 := by linarith
      _ ≤ (32 * (1 + C_Kφ ^ 6) * 110592) * dist (v t) (v t₀) ^ 6 :=
          mul_le_mul_of_nonneg_right h3 (pow_nonneg dist_nonneg 6)
  have hL4_d : ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 4 ≤
      ((M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 2 : ℝ) *
        (32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) * dist (v t) (v t₀) ^ 4 := by
    have hi2 := ((P_gtS M hM d).memLp 2 volume).norm.integrable_sq
    have hi6 : Integrable (λ x : R3 => ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 6) volume := by
      simpa [Real.rpow_ofNat] using z11_ (P_gtS M hM d) (p := 6) (by norm_num)
    have hint4 := z141_ (P_gtS M hM d).continuous.aestronglyMeasurable hi2 hi6
    have hr2 := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) hL2_d (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hr6 := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hL6_d (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (dist (v t) (v t₀)) 2, ← Real.rpow_mul dist_nonneg,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr2
    rw [Real.mul_rpow (by have := C_Kφ_nonneg; positivity) (pow_nonneg dist_nonneg 6),
      ← Real.rpow_natCast (dist (v t) (v t₀)) 6, ← Real.rpow_mul dist_nonneg,
      show ((6 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr6
    calc ∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 4
        ≤ ((M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 2 : ℝ) * dist (v t) (v t₀)) *
          ((32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ) * dist (v t) (v t₀) ^ 3) :=
          hint4.trans (mul_le_mul hr2 hr6 (by positivity) (by positivity))
      _ = _ := by ring
  have hr4 := Real.rpow_le_rpow (integral_nonneg λ _ => by positivity) hL4_d (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by have := C_Kφ_nonneg; positivity) (pow_nonneg dist_nonneg 4),
    Real.mul_rpow (by positivity) (by have := C_Kφ_nonneg; positivity),
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num,
    ← Real.rpow_natCast (dist (v t) (v t₀)) 4, ← Real.rpow_mul dist_nonneg,
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr4
  have hv_lt : dist (v t) (v t₀) < ε / C_q := hclose (by rwa [Real.dist_eq])
  calc (∫ x : R3, ‖(P_gtS M hM d : R3 -> ℂ) x‖ ^ 4) ^ (1 / 4 : ℝ)
      ≤ (M ^ (-2 : ℤ) * (1 / (4 * Real.pi ^ 2)) * 3) ^ (1 / 8 : ℝ) *
        ((32 * (1 + C_Kφ ^ 6) * 110592 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) * dist (v t) (v t₀) := hr4
    _ ≤ C_q * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by dsimp only [C_q]; linarith) dist_nonneg
    _ < C_q * (ε / C_q) := mul_lt_mul_of_pos_left hv_lt hCq
    _ = ε := by field_simp [hCq.ne']
lemma z36_ {l a b : ℝ} (ha : -l ≤ a) (hb : b ≤ l)
    (s : LocalSchwartzSolution l) (uS : ℝ -> SchwartzMap R3 ℂ)
    (huS_eq : ∀ t ∈ Icc a b, s.u t = (uS t : R3 -> ℂ)) (k : ℤ) (j : Fin 3) :
    ContinuousOn (λ t : ℝ => (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨v, hv⟩ := s.C0H1
  have hvc := v.continuous.continuousAt (x := t₀)
  rw [Metric.continuousAt_iff] at hvc
  set c_lip : ℝ := C_B26 * (2 : ℝ) ^ k + 1
  have hc_pos : 0 < c_lip := by have := z131_; positivity
  obtain ⟨δ, hδ, hclose⟩ := hvc (ε / c_lip) (div_pos hε hc_pos)
  refine ⟨δ, hδ, λ t ht hdist => ?_⟩
  rw [Real.dist_eq]
  have hdiff := z67_ k j (uS t) (uS t₀)
  have hj_le : ∫ x : R3, ‖fderiv ℝ ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ dist (v t) (v t₀) ^ 2 :=
    z53_ s hv ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      (huS_eq t ht) (huS_eq t₀ ht₀) j
  have hj_sqrt : (∫ x : R3, ‖fderiv ℝ ((uS t - uS t₀ : SchwartzMap R3 ℂ) : R3 -> ℂ) x (e3 j)‖ ^ 2) ^ (1 / 2 : ℝ) ≤ dist (v t) (v t₀) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg λ _ => sq_nonneg _) hj_le (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul dist_nonneg] at h1; norm_num at h1; exact h1
  have hv_lt : dist (v t) (v t₀) < ε / c_lip := hclose hdist
  calc |(∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) -
        (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t₀) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)|
      ≤ C_B26 * (2 : ℝ) ^ k * dist (v t) (v t₀) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hj_sqrt (mul_nonneg z131_ (by positivity)))
    _ ≤ c_lip * dist (v t) (v t₀) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < c_lip * (ε / c_lip) := mul_lt_mul_of_pos_left hv_lt hc_pos
    _ = ε := by field_simp [hc_pos.ne']
lemma z24_ (f : SchwartzMap R3 ℂ) :
    (⨆ x : R3, ‖(f : R3 -> ℂ) x‖ₑ) < ⊤ := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine lt_of_le_of_lt (iSup_le λ x => ?_) (ENNReal.ofReal_lt_top (r := max C 0))
  rw [← ofReal_norm_eq_enorm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : ‖(f : R3 -> ℂ) x‖ ≤ C := by
    have h1 := hC x
    change ‖f.toFun x‖ ≤ C
    simpa [norm_iteratedFDeriv_zero] using h1
  exact hb.trans (le_max_left _ _)
end OMA.KV_FLIM_H3
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff
set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro E C_L hE hCL
  set C_A : ℝ :=
    86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * (3 / 4) +
    4 * 2 ^ (3 / 4 : ℝ) * C_Kφ_q (4 / 3) * (80 * Real.pi * 16 * (1 + (1 + C_Kφ) ^ 2)) * (3 * E) ^ (3 / 2 : ℝ) +
    C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * (1 / 2) +
    3 * (72 * C_Kφ_q 2 + 2 ^ (3 / 4 : ℝ) * C_gφ43) * C_inv4 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2
  set C_B : ℝ :=
    (5 / (2 * Real.pi)) * (3 * E) ^ (1 / 2 : ℝ) +
    86 * (1 + C_Kφ) * (3 * E) ^ (1 / 2 : ℝ) +
    86 * (1 + C_Kφ) * 2 ^ (3 / 4 : ℝ) * 64 * (3 * E) ^ 2 * (1 / 4)
  set C_C : ℝ := C_Kφ_q 1 * (1 + C_Kφ) ^ 2 * 64 * (3 * E) ^ 2 * (1 / 2)
  have hCA_nn : 0 ≤ C_A := by
    have := C_Kφ_nonneg; have := C_Kφ_q_nonneg 1; have := C_Kφ_q_nonneg 2
    have := C_Kφ_q_nonneg (4 / 3); have := C_gφ43_nonneg; have := z126_; positivity
  have hCB_nn : 0 ≤ C_B := by have := C_Kφ_nonneg; positivity
  have hCC_nn : 0 ≤ C_C := by have := C_Kφ_q_nonneg 1; have := C_Kφ_nonneg; positivity
  refine ⟨4 * (C_A + C_B * C_4infty * C_L + C_C * 192 * C_inf6 ^ 2 * C_L) + 1,
    by have := z106_; have := z123_; positivity, ?_⟩
  intro l hl s a b K ha hab hb hK hEall n J η hJ8 hη hη1
  dsimp only
  intro hsmall_raw hLTS_raw
  set I := Icc a b
  set M : ℝ := (2 : ℝ) ^ n
  have hM : 0 < M := by positivity
  set Rm : ℝ := (Real.exp J * M)⁻¹
  have hRm : 0 < Rm := by positivity
  have hJ2 : 2 ≤ J := by linarith
  have hRm_eq : Real.exp J * Rm = M⁻¹ := by
    dsimp only [Rm]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos J).ne', one_mul]
  classical
  let uS : ℝ -> SchwartzMap R3 ℂ := λ t => if ht : t ∈ Icc (-l) l then (s.schwartz t ht).choose else 0
  have huS_eq : ∀ t ∈ I, s.u t = (uS t : R3 -> ℂ) := λ t ht => by
    have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [uS]; rw [dif_pos htl]; exact (s.schwartz t htl).choose_spec
  have hPgt_eq : ∀ t ∈ I, fourierInv (λ ξ : R3 =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_gtS M hM (uS t) : R3 -> ℂ) := λ t ht => by
    ext x; rw [huS_eq t ht]; exact (z70_ hM (uS t) x).symm
  have hPdy_eq : ∀ k : ℤ, ∀ t ∈ I, fourierInv (λ ξ : R3 =>
      ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
        Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) =
      (P_dyS k (uS t) : R3 -> ℂ) := λ k t ht => by
    ext x; rw [huS_eq t ht]; exact (z71_ k (uS t) x).symm
  have hSub_eq : ∀ t ∈ I, (λ y : R3 => s.u t y -
      fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) y) =
      (P_leS M hM (uS t) : R3 -> ℂ) := λ t ht => by
    ext y; rw [hPgt_eq t ht, huS_eq t ht]
    have h1 := z109_ hM (uS t) y; linear_combination -h1
  set m₀ : ℕ := Nat.ceil ((1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2)
  set k₀ : ℕ := max 2 m₀
  have hk₀_ge2 : 2 ≤ k₀ := le_max_left 2 m₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk₀_lo : η ^ (-(1 / 3 : ℝ)) ≤ (2 : ℝ) ^ k₀ := by
    have h1 : (1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 ≤ (k₀ : ℝ) := by
      have hm : (1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hkm : (m₀ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast le_max_right 2 m₀
      linarith
    have h2 : (1 / 3 : ℝ) * Real.log (η⁻¹) ≤ (k₀ : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2] at h1
    have h3 := Real.exp_le_exp.mpr h2
    have hL : Real.exp ((1 / 3 : ℝ) * Real.log (η⁻¹)) = η ^ (-(1 / 3 : ℝ)) := by
      rw [Real.rpow_def_of_pos hη, Real.log_inv]; congr 1; ring
    have hR : Real.exp ((k₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ k₀ := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rwa [hL, hR] at h3
  have hk₀_hi : (2 : ℝ) ^ k₀ ≤ 4 * η ^ (-(1 / 3 : ℝ)) := by
    have hη_ge1 : 1 ≤ η ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_zero η]
      exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
    by_cases hcase : m₀ ≤ 2
    · have hk2 : k₀ = 2 := max_eq_left hcase
      rw [hk2]; norm_num; linarith
    · push Not at hcase
      have hkm : k₀ = m₀ := max_eq_right hcase.le
      rw [hkm]
      have harg_nn : 0 ≤ (1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 := by
        have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h1)) hlog2.le
      have hlt : (m₀ : ℝ) < (1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 + 1 := Nat.ceil_lt_add_one harg_nn
      have hmul : (m₀ : ℝ) * Real.log 2 ≤ ((1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hlt.le hlog2.le
      have h3 := Real.exp_le_exp.mpr hmul
      have hL : Real.exp ((m₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ m₀ := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have hR : Real.exp (((1 / 3 : ℝ) * Real.log (η⁻¹) / Real.log 2 + 1) * Real.log 2) = 2 * η ^ (-(1 / 3 : ℝ)) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2.ne', Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hη, Real.log_inv, mul_comm]; congr 2; ring
      rw [hL, hR] at h3
      linarith [show 0 ≤ η ^ (-(1 / 3 : ℝ)) by positivity]
  let U_inf : ℝ -> ℝ := λ t => (⨆ x : R3, ‖(P_leS M hM (uS t) : R3 -> ℂ) x‖ₑ).toReal
  let g_mid_sq : ℝ -> ℝ := λ t =>
    3 * C_inf6 ^ 2 * M⁻¹ * ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
      (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)
  let g_mid : ℝ -> ℝ := λ t => (g_mid_sq t) ^ (1 / 2 : ℝ)
  have hg_sq_nn : ∀ t, 0 ≤ g_mid_sq t := λ t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg λ _ _ => Finset.sum_nonneg λ _ _ =>
      Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _)
  have hg_bd : ∀ t ∈ I, ∀ x : R3,
      ‖((∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k (uS t) : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖ ≤ g_mid t := by
    intro t _ x
    have hsum_le : ‖((∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), P_dyS k (uS t) : SchwartzMap R3 ℂ) : R3 -> ℂ) x‖ ≤
        ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
          (C_inf6 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ)) *
          (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ) := by
      rw [SchwartzMap.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum λ k _ => ?_)
      rw [← Finset.mul_sum]
      exact z6_ k (uS t) x
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ioc n (n + (k₀ : ℤ)) ×ˢ (Finset.univ : Finset (Fin 3)))
      (λ p : ℤ × Fin 3 => C_inf6 * ((2 : ℝ) ^ p.1) ^ (-1 / 2 : ℝ))
      (λ p : ℤ × Fin 3 => (∫ y : R3, ‖fderiv ℝ (P_dyS p.1 (uS t) : R3 -> ℂ) y (e3 p.2)‖ ^ 6) ^ (1 / 6 : ℝ))
    rw [Finset.sum_product] at hcs
    have hS1 : ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ _j : Fin 3, (C_inf6 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ)) ^ 2 ≤
        3 * C_inf6 ^ 2 * M⁻¹ := by
      have hterm : ∀ k : ℤ, (C_inf6 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ)) ^ 2 = C_inf6 ^ 2 * ((2 : ℝ) ^ k)⁻¹ := λ k => by
        rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← mul_assoc]
      have hgeom : ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ((2 : ℝ) ^ k)⁻¹ ≤ M⁻¹ := by
        have hrec : ∀ m : ℕ, ∑ k ∈ Finset.Ioc n (n + (m : ℤ)), ((2 : ℝ) ^ k)⁻¹ =
            M⁻¹ * (1 - ((2 : ℝ) ^ m)⁻¹) := λ m => by
          induction m with
          | zero => simp
          | succ m ih =>
            have hIoc : Finset.Ioc n (n + ((m + 1 : ℕ) : ℤ)) =
                insert (n + ((m + 1 : ℕ) : ℤ)) (Finset.Ioc n (n + (m : ℤ))) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih,
              zpow_add₀ (by norm_num), zpow_natCast, mul_inv, pow_succ]
            field_simp; ring
        rw [hrec k₀]
        exact mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ k₀)⁻¹ by positivity])
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    have hS2 : ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
        ((∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2 =
        ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
          (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) := by
      refine Finset.sum_congr rfl λ k _ => Finset.sum_congr rfl λ j _ => ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]
      congr 1; norm_num
    have htail : Real.sqrt (∑ p ∈ Finset.Ioc n (n + (k₀ : ℤ)) ×ˢ (Finset.univ : Finset (Fin 3)),
          (C_inf6 * ((2 : ℝ) ^ p.1) ^ (-1 / 2 : ℝ)) ^ 2) *
        Real.sqrt (∑ p ∈ Finset.Ioc n (n + (k₀ : ℤ)) ×ˢ (Finset.univ : Finset (Fin 3)),
          ((∫ y : R3, ‖fderiv ℝ (P_dyS p.1 (uS t) : R3 -> ℂ) y (e3 p.2)‖ ^ 6) ^ (1 / 6 : ℝ)) ^ 2) ≤ g_mid t := by
      rw [Finset.sum_product, Finset.sum_product, hS2,
        ← Real.sqrt_mul (Finset.sum_nonneg λ _ _ => Finset.sum_nonneg λ _ _ => sq_nonneg _),
        Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow (mul_nonneg (Finset.sum_nonneg λ _ _ => Finset.sum_nonneg λ _ _ => sq_nonneg _)
        (Finset.sum_nonneg λ _ _ => Finset.sum_nonneg λ _ _ => Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _))
        ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hS1 (Finset.sum_nonneg λ _ _ => Finset.sum_nonneg λ _ _ =>
        Real.rpow_nonneg (integral_nonneg λ _ => by positivity) _)
    exact hsum_le.trans (hcs.trans htail)
  let G : ℝ -> ℝ := λ t =>
    ∫ x : R3, ∫ y : R3,
      ((fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (λ z : R3 => ((‖s.u t z‖ ^ 4 : ℝ) : ℂ) * s.u t z) ξ) y -
        ((‖fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u t) ξ) y‖ ^ 4 : ℝ) : ℂ) *
          fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ) y) *
        star (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u t) ξ) y)).im *
      ∑ k : Fin 3, (ga J Rm (x - y)).ofLp k *
        (fderiv ℝ (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u t) ξ)) x (e3 k) *
          star (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ) x)).im
  have hG_pt : ∀ t ∈ I, |G t| ≤
      (C_A * η ^ (1 / 4 : ℝ)) * (∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) +
      (C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t +
      (C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf t ^ 4 := λ t ht => by
    have htl : t ∈ Icc (-l) l := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hgrad_u : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS t : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ 3 * E := by
      have hEt := hEall t htl
      have hint_j : ∀ j : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (uS t : R3 -> ℂ) x (e3 j)‖ ^ 2) volume := λ j => by
        simpa [z83_] using ((schwartzPdc j (uS t)).memLp 2 volume).norm.integrable_sq
      have hint_6 : Integrable (λ x : R3 => (1 / 6 : ℝ) * ‖(uS t : R3 -> ℂ) x‖ ^ 6) volume := by
        have h6 : Integrable (λ x : R3 => ‖(uS t : R3 -> ℂ) x‖ ^ 6) volume := by
          simpa [Real.rpow_ofNat] using z11_ (uS t) (p := 6) (by norm_num)
        exact h6.const_mul _
      have hint_k : Integrable (λ x : R3 => (1 / 2 : ℝ) * ∑ j : Fin 3, ‖fderiv ℝ (uS t : R3 -> ℂ) x (e3 j)‖ ^ 2) volume :=
        (integrable_finset_sum Finset.univ λ j _ => hint_j j).const_mul _
      have hE_eq : energy (s.u t) = (1 / 2) * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (uS t : R3 -> ℂ) x (e3 j)‖ ^ 2) +
          ∫ x : R3, (1 / 6 : ℝ) * ‖(uS t : R3 -> ℂ) x‖ ^ 6 := by
        unfold energy; rw [huS_eq t ht, integral_add hint_k hint_6, integral_const_mul,
          integral_finset_sum Finset.univ λ j _ => hint_j j]
      have h6_nn : 0 ≤ ∫ x : R3, (1 / 6 : ℝ) * ‖(uS t : R3 -> ℂ) x‖ ^ 6 := integral_nonneg λ _ => by positivity
      linarith
    have hsmall_t : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 2) +
        M ^ 2 * (∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 2) ≤ η ^ 2 := by
      have h1 := hsmall_raw t ht
      rw [hSub_eq t ht, hPgt_eq t ht] at h1
      have hint_j : ∀ j : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 2) volume := λ j => by
        simpa [z83_] using ((schwartzPdc j (P_leS M hM (uS t))).memLp 2 volume).norm.integrable_sq
      rwa [integral_finset_sum Finset.univ λ j _ => hint_j j] at h1
    have hUl_inf : ∀ x : R3, ‖(P_leS M hM (uS t) : R3 -> ℂ) x‖ ≤ U_inf t := λ x => by
      have hlt_top := z24_ (P_leS M hM (uS t))
      have h1 : ‖(P_leS M hM (uS t) : R3 -> ℂ) x‖ₑ ≤ ⨆ y : R3, ‖(P_leS M hM (uS t) : R3 -> ℂ) y‖ₑ :=
        le_iSup (λ y : R3 => ‖(P_leS M hM (uS t) : R3 -> ℂ) y‖ₑ) x
      have h2 := ENNReal.toReal_mono hlt_top.ne h1
      rwa [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    set uhS := P_gtS M hM (uS t)
    set efS := P_gtS M hM (z110_ (uS t)) - z110_ uhS
    have hGt_eq : G t = ∫ x : R3, ∫ y : R3, ((efS : R3 -> ℂ) y * starRingEnd ℂ ((uhS : R3 -> ℂ) y)).im *
        ∑ k : Fin 3, (ga J Rm (x - y)).ofLp k *
          (fderiv ℝ (uhS : R3 -> ℂ) x (e3 k) * starRingEnd ℂ ((uhS : R3 -> ℂ) x)).im := by
      dsimp only [G]
      refine integral_congr_ae (Eventually.of_forall λ x => integral_congr_ae (Eventually.of_forall λ y => ?_))
      have hq_eq : (λ z : R3 => ((‖s.u t z‖ ^ 4 : ℝ) : ℂ) * s.u t z) = (z110_ (uS t) : R3 -> ℂ) := by
        ext z; rw [huS_eq t ht, z54_]
      dsimp only
      rw [hPgt_eq t ht, hq_eq, ← z70_ hM (z110_ (uS t)) y]
      simp only [efS, uhS, SchwartzMap.sub_apply, z54_, Complex.star_def]
    rw [hGt_eq]
    have htend := (z22_ hJ2 hRm uhS efS).abs
    refine le_of_tendsto htend (Eventually.of_forall λ m => ?_)
    have hεm : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    have hbd := z8_ hJ2 hRm hεm hE hk₀_ge2 hRm_eq hη hη1
      ENNReal.toReal_nonneg (Real.rpow_nonneg (hg_sq_nn t) _) hk₀_lo hk₀_hi (uS t)
      hgrad_u hsmall_t hUl_inf (hg_bd t ht)
    have hg_sq_eq : (g_mid t) ^ 2 = g_mid_sq t := by
      dsimp only [g_mid]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hg_sq_nn t)]; norm_num
    rw [hg_sq_eq] at hbd
    dsimp only [C_A, C_B, C_C]
    linarith
  have hcont_uh4 : ContinuousOn (λ t : ℝ => ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) I :=
    z23_ ha hb hM s uS huS_eq
  have hint_uh4 : IntegrableOn (λ t : ℝ => ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) I volume :=
    hcont_uh4.integrableOn_Icc
  have hcont_g6 : ∀ k : ℤ, ∀ j : Fin 3,
      ContinuousOn (λ t : ℝ => (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 6 : ℝ)) I :=
    λ k j => z36_ ha hb s uS huS_eq k j
  have hcont_g3 : ∀ k : ℤ, ∀ j : Fin 3,
      ContinuousOn (λ t : ℝ => (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)) I := λ k j => by
    have hsq := (hcont_g6 k j).pow 2
    refine hsq.congr λ t _ => ?_
    dsimp only [Pi.pow_apply]; symm
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg λ _ => by positivity)]; norm_num
  have hcont_gmid : ContinuousOn g_mid_sq I :=
    continuousOn_const.mul (continuousOn_finset_sum _ λ k _ => continuousOn_finset_sum _ λ j _ => hcont_g3 k j)
  have hint_gmid : IntegrableOn g_mid_sq I volume := hcont_gmid.integrableOn_Icc
  have hGmid_int : ∫ t in I, g_mid_sq t ≤ 192 * C_inf6 ^ 2 * C_L * η⁻¹ * M ^ 2 * (M ^ (-3 : ℤ) + K) := by
    dsimp only [g_mid_sq]
    rw [integral_const_mul,
      integral_finset_sum _ λ k _ => integrable_finset_sum _ λ j _ => (hcont_g3 k j).integrableOn_Icc]
    have hsum_eq : ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)),
        ∫ t in I, ∑ j : Fin 3, (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) =
        ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
          ∫ t in I, (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) :=
      Finset.sum_congr rfl λ k _ => integral_finset_sum _ λ j _ => (hcont_g3 k j).integrableOn_Icc
    rw [hsum_eq]
    have hLTS_use : ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
        ∫ t in I, (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
        C_L * (1 + ((2 : ℝ) ^ (n + (k₀ : ℤ))) ^ 3 * K) := by
      have h1 := hLTS_raw (n + (k₀ : ℤ)) (Finset.Ioc n (n + (k₀ : ℤ))) (λ k hk => (Finset.mem_Ioc.mp hk).2)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl λ k _ => Finset.sum_congr rfl λ j _ => setIntegral_congr_fun measurableSet_Icc λ t ht => ?_
      rw [hPdy_eq k t ht]
    have hk0_cb : ((2 : ℝ) ^ k₀) ^ 3 ≤ 64 * η⁻¹ := by
      have h1 := pow_le_pow_left₀ (by positivity) hk₀_hi 3
      rw [mul_pow, ← Real.rpow_natCast (η ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul hη.le,
        show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h1
      linarith
    have hM_comb : M⁻¹ * (1 + ((2 : ℝ) ^ (n + (k₀ : ℤ))) ^ 3 * K) ≤ 64 * η⁻¹ * M ^ 2 * (M ^ (-3 : ℤ) + K) := by
      have hpow : ((2 : ℝ) ^ (n + (k₀ : ℤ))) ^ 3 = M ^ 3 * ((2 : ℝ) ^ k₀) ^ 3 := by
        rw [zpow_add₀ (by norm_num), zpow_natCast, mul_pow]
      have h1_le : (1 : ℝ) ≤ 64 * η⁻¹ := by
        have : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
        linarith
      have hM3_eq : M ^ 2 * M ^ (-3 : ℤ) = M⁻¹ := by
        rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; field_simp [hM.ne']
      have hM2_eq : M⁻¹ * M ^ 3 = M ^ 2 := by field_simp [hM.ne']
      rw [hpow, mul_add, mul_one, mul_add, mul_assoc (64 * η⁻¹) (M ^ 2), hM3_eq]
      refine add_le_add (by nlinarith [show (0 : ℝ) < M⁻¹ by positivity]) ?_
      calc M⁻¹ * (M ^ 3 * ((2 : ℝ) ^ k₀) ^ 3 * K) = (M⁻¹ * M ^ 3) * (((2 : ℝ) ^ k₀) ^ 3 * K) := by ring
        _ = M ^ 2 * (((2 : ℝ) ^ k₀) ^ 3 * K) := by rw [hM2_eq]
        _ ≤ M ^ 2 * ((64 * η⁻¹) * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk0_cb hK) (by positivity)
        _ = 64 * η⁻¹ * M ^ 2 * K := by ring
    calc 3 * C_inf6 ^ 2 * M⁻¹ * ∑ k ∈ Finset.Ioc n (n + (k₀ : ℤ)), ∑ j : Fin 3,
          ∫ t in I, (∫ y : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) y (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ)
        ≤ 3 * C_inf6 ^ 2 * M⁻¹ * (C_L * (1 + ((2 : ℝ) ^ (n + (k₀ : ℤ))) ^ 3 * K)) :=
          mul_le_mul_of_nonneg_left hLTS_use (by positivity)
      _ = 3 * C_inf6 ^ 2 * C_L * (M⁻¹ * (1 + ((2 : ℝ) ^ (n + (k₀ : ℤ))) ^ 3 * K)) := by ring
      _ ≤ 3 * C_inf6 ^ 2 * C_L * (64 * η⁻¹ * M ^ 2 * (M ^ (-3 : ℤ) + K)) :=
          mul_le_mul_of_nonneg_left hM_comb (by positivity)
      _ = 192 * C_inf6 ^ 2 * C_L * η⁻¹ * M ^ 2 * (M ^ (-3 : ℤ) + K) := by ring
  have hUinf_int : ∫⁻ t in I, ENNReal.ofReal (U_inf t ^ 4) ≤
      ENNReal.ofReal (C_4infty * η ^ 2 * (C_L * (1 + M ^ 3 * K))) := by
    have hgrad_le : ∀ t ∈ I, ∀ j : Fin 3,
        ∫ x : R3, ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤ η ^ 2 := λ t ht j => by
      have h1 := hsmall_raw t ht
      rw [hSub_eq t ht, hPgt_eq t ht] at h1
      have hint_j : ∀ j' : Fin 3, Integrable (λ x : R3 => ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j')‖ ^ 2) volume := λ j' => by
        simpa [z83_] using ((schwartzPdc j' (P_leS M hM (uS t))).memLp 2 volume).norm.integrable_sq
      rw [integral_finset_sum Finset.univ λ j' _ => hint_j j'] at h1
      have h2 : ∫ x : R3, ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 2 ≤
          ∑ j' : Fin 3, ∫ x : R3, ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j')‖ ^ 2 :=
        Finset.single_le_sum (f := λ j' : Fin 3 => ∫ x : R3, ‖fderiv ℝ (P_leS M hM (uS t) : R3 -> ℂ) x (e3 j')‖ ^ 2)
          (λ _ _ => integral_nonneg λ _ => sq_nonneg _) (Finset.mem_univ j)
      have h3 : 0 ≤ M ^ 2 * ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (integral_nonneg λ _ => sq_nonneg _)
      linarith
    have hLTS_le : ∀ m : ℤ, m ≤ n →
        ∑ k ∈ Finset.Ioc m n, ∑ j : Fin 3,
          ∫ t in I, (∫ x : R3, ‖fderiv ℝ (P_dyS k (uS t) : R3 -> ℂ) x (e3 j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C_L * (1 + M ^ 3 * K) := λ m _ => by
      have h1 := hLTS_raw n (Finset.Ioc m n) (λ k hk => (Finset.mem_Ioc.mp hk).2)
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl λ k _ => Finset.sum_congr rfl λ j _ => setIntegral_congr_fun measurableSet_Icc λ t ht => ?_
      rw [hPdy_eq k t ht]
    have hL4inf := z57_ hab.le n uS hη.le (by positivity) hgrad_le
      (λ k _ j => hcont_g6 k j) hLTS_le
    refine (lintegral_congr λ t => ?_).trans_le hL4inf
    dsimp only [U_inf]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (z24_ (P_leS M hM (uS t))).ne]
    exact (ENNReal.rpow_natCast _ 4).symm
  have hL_tot : ENNReal.ofReal |∫ t in I, G t| ≤
      ENNReal.ofReal ((C_A + C_B * C_4infty * C_L + C_C * 192 * C_inf6 ^ 2 * C_L) *
        η ^ (1 / 4 : ℝ) * ((∫ t in I, ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) + M ^ (-3 : ℤ) + K)) := by
    have ham1 : AEMeasurable (λ t : ℝ => ENNReal.ofReal ((C_A * η ^ (1 / 4 : ℝ)) *
        ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4)) (volume.restrict I) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hcont_uh4)).aemeasurable measurableSet_Icc
    have ham2 : AEMeasurable (λ t : ℝ => ENNReal.ofReal ((C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t))
        (volume.restrict I) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hcont_gmid)).aemeasurable measurableSet_Icc
    have hstep1 : ENNReal.ofReal |∫ t in I, G t| ≤
        (∫⁻ t in I, ENNReal.ofReal ((C_A * η ^ (1 / 4 : ℝ)) * ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4)) +
        (∫⁻ t in I, ENNReal.ofReal ((C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t)) +
        (∫⁻ t in I, ENNReal.ofReal ((C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf t ^ 4)) := by
      calc ENNReal.ofReal |∫ t in I, G t|
          ≤ ∫⁻ t in I, ENNReal.ofReal |G t| := z4_ _
        _ ≤ ∫⁻ t in I, ((ENNReal.ofReal ((C_A * η ^ (1 / 4 : ℝ)) * ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) +
              ENNReal.ofReal ((C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t)) +
              ENNReal.ofReal ((C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf t ^ 4)) := by
            refine setLIntegral_mono' measurableSet_Icc λ t ht => ?_
            have hI4_t : 0 ≤ ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4 :=
              integral_nonneg λ _ => by positivity
            have hgt_t : 0 ≤ g_mid_sq t := hg_sq_nn t
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (pow_nonneg ENNReal.toReal_nonneg 4))]
            exact ENNReal.ofReal_le_ofReal (hG_pt t ht)
        _ = _ := by
            have ham12 : AEMeasurable (λ t : ℝ =>
                ENNReal.ofReal ((C_A * η ^ (1 / 4 : ℝ)) * ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) +
                ENNReal.ofReal ((C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t)) (volume.restrict I) :=
              ham1.add ham2
            rw [lintegral_add_left' ham12, lintegral_add_left' ham1]
    have hT1 : ∫⁻ t in I, ENNReal.ofReal ((C_A * η ^ (1 / 4 : ℝ)) * ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) =
        ENNReal.ofReal (C_A * η ^ (1 / 4 : ℝ) * ∫ t in I, ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_uh4.const_mul _)
        (Eventually.of_forall λ _ => mul_nonneg (by positivity) (integral_nonneg λ _ => by positivity)),
        integral_const_mul]
    have hT2 : ∫⁻ t in I, ENNReal.ofReal ((C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ)) * g_mid_sq t) ≤
        ENNReal.ofReal (C_C * 192 * C_inf6 ^ 2 * C_L * η ^ (1 / 4 : ℝ) * (M ^ (-3 : ℤ) + K)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_gmid.const_mul _)
        (Eventually.of_forall λ t => mul_nonneg (by positivity) (hg_sq_nn t)), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hM_can : M ^ (-2 : ℤ) * M ^ 2 = 1 := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; field_simp [hM.ne']
      have hη_can : η ^ (3 / 2 : ℝ) * η⁻¹ ≤ η ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_neg_one η, ← Real.rpow_add hη, show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
      calc C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ) * ∫ t in I, g_mid_sq t
          ≤ C_C * η ^ (3 / 2 : ℝ) * M ^ (-2 : ℤ) * (192 * C_inf6 ^ 2 * C_L * η⁻¹ * M ^ 2 * (M ^ (-3 : ℤ) + K)) :=
            mul_le_mul_of_nonneg_left hGmid_int (by positivity)
        _ = C_C * 192 * C_inf6 ^ 2 * C_L * (η ^ (3 / 2 : ℝ) * η⁻¹) * (M ^ (-2 : ℤ) * M ^ 2) * (M ^ (-3 : ℤ) + K) := by ring
        _ = C_C * 192 * C_inf6 ^ 2 * C_L * (η ^ (3 / 2 : ℝ) * η⁻¹) * (M ^ (-3 : ℤ) + K) := by rw [hM_can, mul_one]
        _ ≤ C_C * 192 * C_inf6 ^ 2 * C_L * η ^ (1 / 4 : ℝ) * (M ^ (-3 : ℤ) + K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_can (by positivity)) (by positivity)
    have hT3 : ∫⁻ t in I, ENNReal.ofReal ((C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf t ^ 4) ≤
        ENNReal.ofReal (C_B * C_4infty * C_L * η ^ (1 / 4 : ℝ) * (M ^ (-3 : ℤ) + K)) := by
      have hrew : ∫⁻ t in I, ENNReal.ofReal ((C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * U_inf t ^ 4) =
          ENNReal.ofReal (C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ)) * ∫⁻ t in I, ENNReal.ofReal (U_inf t ^ 4) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr λ t => ENNReal.ofReal_mul (by positivity)
      rw [hrew]
      refine (mul_le_mul' le_rfl hUinf_int).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hη_can : η ^ (-3 / 2 : ℝ) * η ^ 2 ≤ η ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast η 2, ← Real.rpow_add hη, show (-3 / 2 : ℝ) + ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by norm_num)
      have hM_can : M ^ (-3 : ℤ) * (1 + M ^ 3 * K) = M ^ (-3 : ℤ) + K := by
        rw [mul_add, mul_one, ← mul_assoc, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
        field_simp [hM.ne']
      calc C_B * η ^ (-3 / 2 : ℝ) * M ^ (-3 : ℤ) * (C_4infty * η ^ 2 * (C_L * (1 + M ^ 3 * K)))
          = C_B * C_4infty * C_L * (η ^ (-3 / 2 : ℝ) * η ^ 2) * (M ^ (-3 : ℤ) * (1 + M ^ 3 * K)) := by ring
        _ = C_B * C_4infty * C_L * (η ^ (-3 / 2 : ℝ) * η ^ 2) * (M ^ (-3 : ℤ) + K) := by rw [hM_can]
        _ ≤ C_B * C_4infty * C_L * η ^ (1 / 4 : ℝ) * (M ^ (-3 : ℤ) + K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_can (by have := z106_; positivity)) (by positivity)
    refine hstep1.trans ?_
    rw [hT1]
    refine (add_le_add (add_le_add le_rfl hT2) hT3).trans ?_
    have hI4_nn : 0 ≤ ∫ t in I, ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4 :=
      setIntegral_nonneg measurableSet_Icc λ _ _ => integral_nonneg λ _ => by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by have := z106_; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hMK_nn : 0 ≤ M ^ (-3 : ℤ) + K := by positivity
    have h1_nn : 0 ≤ C_A * η ^ (1 / 4 : ℝ) := by positivity
    have h2_nn : 0 ≤ C_B * C_4infty * C_L * η ^ (1 / 4 : ℝ) := by have := z106_; positivity
    have h3_nn : 0 ≤ C_C * 192 * C_inf6 ^ 2 * C_L * η ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have := z106_; have := z123_
    have hI4_nn : 0 ≤ ∫ t in I, ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4 :=
      setIntegral_nonneg measurableSet_Icc λ _ _ => integral_nonneg λ _ => by positivity
    positivity)).mp hL_tot
  have hI4_eq : ∫ t in I, ∫ x : R3, ‖(P_gtS M hM (uS t) : R3 -> ℂ) x‖ ^ 4 =
      ∫ t in I, ∫ x : R3, ‖fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4 :=
    setIntegral_congr_fun measurableSet_Icc λ t ht => by rw [hPgt_eq t ht]
  rw [hI4_eq] at hreal
  have hI4_nn' : 0 ≤ ∫ t in I, ∫ x : R3, ‖fourierInv (λ ξ : R3 =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4 :=
    setIntegral_nonneg measurableSet_Icc λ _ _ => integral_nonneg λ _ => by positivity
  have hsum_nn : 0 ≤ (∫ t in I, ∫ x : R3, ‖fourierInv (λ ξ : R3 =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4) +
      M ^ (-3 : ℤ) + K := by positivity
  have hG_match : (∫ t in I, G t) =
      ∫ t in I, ∫ x : R3, ∫ y : R3,
        ((fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (λ z : R3 => ((‖s.u t z‖ ^ 4 : ℝ) : ℂ) * s.u t z) ξ) y -
          ((‖fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ) y‖ ^ 4 : ℝ) : ℂ) *
            fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
              fourier (s.u t) ξ) y) *
          star (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ) y)).im *
        ∑ k : Fin 3, (((if ‖x - y‖ ≤ Rm then 1 else (J - 1)⁻¹ * ∫ τ in Icc (Real.log (‖x - y‖ / Rm)) J,
            Real.smoothTransition τ * Real.smoothTransition (J - τ)) / ‖x - y‖) • (x - y)) k *
          (fderiv ℝ (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ)) x (EuclideanSpace.single k (1 : ℝ)) *
            star (fourierInv (λ ξ : R3 => ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
              fourier (s.u t) ξ) x)).im := rfl
  change 4 * |∫ t in I, G t| ≤ _
  nlinarith [show 0 ≤ η ^ (1 / 4 : ℝ) * ((∫ t in I, ∫ x : R3, ‖fourierInv (λ ξ : R3 =>
      ((1 - Real.smoothTransition ((4 - ‖M⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) * fourier (s.u t) ξ) x‖ ^ 4) +
      M ^ (-3 : ℤ) + K) by positivity]

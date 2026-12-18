import OMAStatements.S_mo_249969

open OMA.S_mo_249969
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace OMA.P_mo_249969

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

instance instIsProbabilityMeasure_matrixLaw (m n : ℕ) : IsProbabilityMeasure (matrixLaw m n) := by
  unfold matrixLaw
  infer_instance

/-! ### Measure-theoretic helpers -/

lemma lintegral_fin_prod_eq_pow {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin n → E, ∏ i, f (x i) ∂(Measure.pi fun _ => μ) =
      (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero =>
    simp [Measure.pi_univ]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have key : ∀ a : E × (Fin n → E),
        ∏ i, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm a i) =
          f a.1 * ∏ j : Fin n, f (a.2 j) := by
      intro a
      rw [Fin.prod_univ_succ]
      rfl
    have hmeas2 : AEMeasurable (fun x : Fin n → E => ∏ j, f (x j))
        (Measure.pi fun _ : Fin n => μ) :=
      (Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)).aemeasurable
    calc ∫⁻ a : E × (Fin n → E),
          ∏ i, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) 0).symm a i)
          ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫⁻ a : E × (Fin n → E), f a.1 * ∏ j : Fin n, f (a.2 j)
          ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := lintegral_congr key
      _ = (∫⁻ x, f x ∂μ) * ∫⁻ y : Fin n → E, ∏ j, f (y j) ∂(Measure.pi fun _ : Fin n => μ) :=
          lintegral_prod_mul hf.aemeasurable hmeas2
      _ = (∫⁻ x, f x ∂μ) ^ (n + 1) := by rw [ih, pow_succ']

lemma measurePreserving_uncurry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (Function.uncurry : (ι₁ → ι₂ → ℝ) → (ι₁ × ι₂ → ℝ))
      (Measure.pi fun _ : ι₁ => Measure.pi fun _ : ι₂ => μ)
      (Measure.pi fun _ : ι₁ × ι₂ => μ) := by
  have hmeas : Measurable (Function.uncurry : (ι₁ → ι₂ → ℝ) → (ι₁ × ι₂ → ℝ)) := by
    refine measurable_pi_lambda _ fun p => ?_
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (Function.uncurry : (ι₁ → ι₂ → ℝ) → (ι₁ × ι₂ → ℝ)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext f
    simp [Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

lemma measurePreserving_curry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (Function.curry : (ι₁ × ι₂ → ℝ) → (ι₁ → ι₂ → ℝ))
      (Measure.pi fun _ : ι₁ × ι₂ => μ)
      (Measure.pi fun _ : ι₁ => Measure.pi fun _ : ι₂ => μ) := by
  let e : (ι₁ → ι₂ → ℝ) ≃ᵐ (ι₁ × ι₂ → ℝ) :=
    { toEquiv := Equiv.curry ι₁ ι₂ ℝ |>.symm
      measurable_toFun := (measurePreserving_uncurry (ι₁ := ι₁) (ι₂ := ι₂) μ).measurable
      measurable_invFun := by
        refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
        exact measurable_pi_apply (i, j) }
  exact (measurePreserving_uncurry (ι₁ := ι₁) (ι₂ := ι₂) μ).symm e

lemma measurePreserving_col_curry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (fun (B : ι₁ × ι₂ → ℝ) (j : ι₂) (i : ι₁) => B (i, j))
      (Measure.pi fun _ : ι₁ × ι₂ => μ)
      (Measure.pi fun _ : ι₂ => Measure.pi fun _ : ι₁ => μ) := by
  let e : (ι₂ → ι₁ → ℝ) ≃ᵐ (ι₁ × ι₂ → ℝ) :=
    { toFun := fun g p => g p.2 p.1
      invFun := fun B j i => B (i, j)
      left_inv := fun g => rfl
      right_inv := fun B => rfl
      measurable_toFun := by
        refine measurable_pi_lambda _ fun p => ?_
        exact (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
      measurable_invFun := by
        refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i => ?_
        exact measurable_pi_apply (i, j) }
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι₂ => Measure.pi fun _ : ι₁ => μ)
      (Measure.pi fun _ : ι₁ × ι₂ => μ) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (e : (ι₂ → ι₁ → ℝ) → (ι₁ × ι₂ → ℝ)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => Set.univ.pi (fun i => s (i, j))) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi]
      constructor
      · intro h j _ i _
        exact h (i, j) (Set.mem_univ _)
      · intro h p _
        exact h p.2 (Set.mem_univ _) p.1 (Set.mem_univ _)
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  exact hmp.symm e

lemma stdGaussian_prod_ofLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] :
    (stdGaussian (WithLp 2 (E₁ × E₂))).map WithLp.ofLp =
      (stdGaussian E₁).prod (stdGaussian E₂) := by
  let b₁ := stdOrthonormalBasis ℝ E₁
  let b₂ := stdOrthonormalBasis ℝ E₂
  rw [stdGaussian_eq_map_pi_orthonormalBasis (b₁.prod b₂)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hsum := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂) => γ)
  have hEq : (WithLp.ofLp ∘ fun x => ∑ i, x i • (b₁.prod b₂) i) =
      (fun p : (Fin (Module.finrank ℝ E₁) → ℝ) × (Fin (Module.finrank ℝ E₂) → ℝ) =>
        (∑ i, p.1 i • b₁ i, ∑ j, p.2 j • b₂ j)) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) := by
    ext x
    · simp [Fintype.sum_sum_type, OrthonormalBasis.prod_apply, Prod.fst_sum,
        MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    · simp [Fintype.sum_sum_type, OrthonormalBasis.prod_apply, Prod.snd_sum,
        MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  rw [hEq, ← Measure.map_map (by fun_prop) (by fun_prop), hsum.map_eq]
  rw [show (fun p : (Fin (Module.finrank ℝ E₁) → ℝ) × (Fin (Module.finrank ℝ E₂) → ℝ) =>
        (∑ i, p.1 i • b₁ i, ∑ j, p.2 j • b₂ j)) =
      Prod.map (fun x => ∑ i, x i • b₁ i) (fun y => ∑ j, y j • b₂ j) from rfl]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

lemma stdGaussian_orthogonalDecomposition {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) :
    (stdGaussian E).map (fun x => (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x)) =
      (stdGaussian K).prod (stdGaussian Kᗮ) := by
  have h1 : (fun x : E => (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x)) =
      WithLp.ofLp ∘ (K.orthogonalDecomposition : E → WithLp 2 (K × Kᗮ)) := by
    ext x <;> simp
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map, stdGaussian_prod_ofLp]

lemma stdGaussian_inner_map {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : E) :
    (stdGaussian E).map (fun y => ⟪v, y⟫) = γ.map (‖v‖ * ·) := by
  have hL : (fun y : E => ⟪v, y⟫) = innerSL ℝ v := rfl
  rw [hL, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  have hnorm : ‖innerSL ℝ v‖ = ‖v‖ := by
    simp [innerSL_apply_norm]
  rw [hnorm, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp [sq_nonneg]

/-! ### 1D Gaussian calculations -/

lemma γ_Iic_zero : γ (Set.Iic 0) = (1 / 2 : ℝ≥0∞) := by
  have hsym : γ (Set.Iic 0) = γ (Set.Ici 0) := by
    have hmap : γ.map (fun x : ℝ => -x) = γ := by
      simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
    calc γ (Set.Iic 0) = (γ.map (fun x : ℝ => -x)) (Set.Iic 0) := by rw [hmap]
      _ = γ ((fun x : ℝ => -x) ⁻¹' Set.Iic 0) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = γ (Set.Ici 0) := by
          congr 1
          ext x
          simp
  have hzero : γ {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iic_union_Ici
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := by
    rw [Set.Iic_inter_Ici, Set.Icc_self]
  have hadd := measure_union_add_inter (μ := γ) (Set.Iic (0 : ℝ))
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [hunion, hinter, hzero, add_zero, measure_univ, ← hsym] at hadd
  have h2 : (2 : ℝ≥0∞) * γ (Set.Iic 0) = 1 := by
    rw [two_mul]
    exact hadd.symm
  have hne2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc γ (Set.Iic 0) = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * γ (Set.Iic 0)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne2 htop2, one_mul]
    _ = (1 / 2 : ℝ≥0∞) := by rw [h2, mul_one, one_div]

lemma γ_Ioi_zero : γ (Set.Ioi 0) = (1 / 2 : ℝ≥0∞) := by
  have hcompl : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, γ_Iic_zero]
  norm_num

lemma γ_Ioi_ge (R : ℝ) (hR : 0 ≤ R) :
    ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) ≤ γ (Set.Ioi R) := by
  have hsub : Set.Ioc R (R + 1) ⊆ Set.Ioi R := fun _ hx => hx.1
  refine le_trans ?_ (measure_mono hsub)
  rw [γ, gaussianReal_apply_eq_integral 0 one_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound : ∀ x ∈ Set.Ioc R (R + 1),
      (√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply exp_le_exp.mpr
    have hsq : x ^ 2 ≤ (R + 1) ^ 2 := by nlinarith [hx.1, hx.2]
    linarith
  calc (√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)
      = ∫ _x in Set.Ioc R (R + 1), ((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc]
        simp [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ R + 1 - R)]
    _ ≤ ∫ x in Set.Ioc R (R + 1), gaussianPDFReal 0 1 x := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hbound

lemma γ_Iic_pos (L : ℝ) (hL : 0 ≤ L) : 0 < γ.real (Set.Iic (-L)) := by
  have hmap : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have heq : γ (Set.Iic (-L)) = γ (Set.Ici L) := by
    calc γ (Set.Iic (-L)) = (γ.map (fun x : ℝ => -x)) (Set.Iic (-L)) := by rw [hmap]
      _ = γ ((fun x : ℝ => -x) ⁻¹' Set.Iic (-L)) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = γ (Set.Ici L) := by
          congr 1
          ext x
          simp
  have hge : ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-(L + 1) ^ 2 / 2)) ≤ γ (Set.Iic (-L)) := by
    rw [heq]
    exact (γ_Ioi_ge L hL).trans (measure_mono Set.Ioi_subset_Ici_self)
  have hpos : 0 < (√(2 * π))⁻¹ * exp (-(L + 1) ^ 2 / 2) := by positivity
  rw [Measure.real]
  have h1 : (√(2 * π))⁻¹ * exp (-(L + 1) ^ 2 / 2) ≤ (γ (Set.Iic (-L))).toReal := by
    rw [← ENNReal.toReal_ofReal hpos.le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hge
  linarith

lemma lintegral_exp_mul_sq_γ (a : ℝ) (ha : a < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (exp (a * x ^ 2)) ∂γ = ENNReal.ofReal (1 / √(1 - 2 * a)) := by
  rw [γ, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp_rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hfun : ∀ x : ℝ, gaussianPDFReal 0 1 x * exp (a * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [hfun]
  have hb : 0 < (1 - 2 * a) / 2 := by linarith
  have hint : Integrable (fun x : ℝ => (√(2 * π))⁻¹ * exp (-((1 - 2 * a) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
  congr 1
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < 1 - 2 * a := by linarith
  have hpi : 0 < π := Real.pi_pos
  have hcalc : (√(2 * π))⁻¹ * √(π / ((1 - 2 * a) / 2)) = 1 / √(1 - 2 * a) := by
    have h2pi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    rw [div_div_eq_mul_div, mul_comm π 2, Real.sqrt_div (by positivity),
      ← mul_div_assoc, inv_mul_cancel₀ h2pi.ne']
  exact hcalc

lemma lintegral_exp_prod_γ (t : ℝ) (ht : |t| < 1) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (exp (t * (p.1 * p.2))) ∂(γ.prod γ) =
      ENNReal.ofReal (1 / √(1 - t ^ 2)) := by
  rw [lintegral_prod _ (by fun_prop)]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, ENNReal.ofReal (exp (t * (x * y))) ∂γ = ENNReal.ofReal (exp (t ^ 2 / 2 * x ^ 2)) := by
    intro x
    have hint : Integrable (fun y : ℝ => exp (t * x * y)) γ :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * x)
    have hEq : (fun y : ℝ => ENNReal.ofReal (exp (t * (x * y)))) =
        fun y => ENNReal.ofReal (exp ((t * x) * y)) := by
      ext y; ring_nf
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (exp_pos _).le)]
    have hmgf := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * x)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    rw [hmgf]
    congr 1
    ring
  simp_rw [hinner]
  have ha : t ^ 2 / 2 < 1 / 2 := by
    have : t ^ 2 < 1 := by nlinarith [abs_lt.mp ht]
    linarith
  rw [lintegral_exp_mul_sq_γ (t ^ 2 / 2) ha]
  congr 2
  ring

lemma lintegral_exp_sum_prod_γ (n : ℕ) (t : ℝ) (ht : |t| < 1) :
    ∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ),
      ENNReal.ofReal (exp (t * ∑ i : Fin n, p.1 i * p.2 i))
      ∂((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ)) =
      ENNReal.ofReal ((1 / √(1 - t ^ 2)) ^ n) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin n => γ.prod γ)
      ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  have hfun : ∀ x : Fin n → ℝ × ℝ,
      ENNReal.ofReal (exp (t * ∑ i : Fin n, (e x).1 i * (e x).2 i)) =
        ∏ i : Fin n, ENNReal.ofReal (exp (t * ((x i).1 * (x i).2))) := by
    intro x
    rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
    rfl
  simp_rw [hfun]
  rw [lintegral_fin_prod_eq_pow
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (exp (t * (p.1 * p.2)))) (by fun_prop),
    lintegral_exp_prod_γ t ht,
    ENNReal.ofReal_pow (by positivity)]

lemma prob_sum_prod_ge (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (c : ℝ) :
    ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ))
      {p | c ≤ ∑ i : Fin n, p.1 i * p.2 i} ≤
      ENNReal.ofReal (exp (-t * c) * (1 / √(1 - t ^ 2)) ^ n) := by
  set μ := (Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ)
  have hsub : {p : (Fin n → ℝ) × (Fin n → ℝ) | c ≤ ∑ i, p.1 i * p.2 i} ⊆
      {p | ENNReal.ofReal (exp (t * c)) ≤ ENNReal.ofReal (exp (t * ∑ i, p.1 i * p.2 i))} := by
    intro p hp
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht0.le))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (exp (t * ∑ i, p.1 i * p.2 i)))
    (by fun_prop) (ENNReal.ofReal (exp (t * c)))
  have hne0 : ENNReal.ofReal (exp (t * c)) ≠ 0 := by simp [exp_pos]
  have hnetop : ENNReal.ofReal (exp (t * c)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {p | c ≤ ∑ i, p.1 i * p.2 i}
      ≤ μ {p | ENNReal.ofReal (exp (t * c)) ≤ ENNReal.ofReal (exp (t * ∑ i, p.1 i * p.2 i))} :=
        measure_mono hsub
    _ ≤ (ENNReal.ofReal (exp (t * c)))⁻¹ *
          ∫⁻ p, ENNReal.ofReal (exp (t * ∑ i, p.1 i * p.2 i)) ∂μ := by
        rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
        exact hmarkov
    _ = ENNReal.ofReal (exp (-t * c) * (1 / √(1 - t ^ 2)) ^ n) := by
        rw [lintegral_exp_sum_prod_γ n t (by rw [abs_of_pos ht0]; exact ht1)]
        rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg,
          ← ENNReal.ofReal_mul (exp_pos _).le]
        ring_nf

lemma prob_sum_prod_le (n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (c : ℝ) :
    ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ))
      {p | ∑ i : Fin n, p.1 i * p.2 i ≤ -c} ≤
      ENNReal.ofReal (exp (-t * c) * (1 / √(1 - t ^ 2)) ^ n) := by
  have hmap : (Measure.pi fun _ : Fin n => γ).map (fun x : Fin n → ℝ => fun i => -x i) =
      Measure.pi fun _ : Fin n => γ := by
    have hmp : MeasurePreserving (fun (x : Fin n → ℝ) i => -x i)
        (Measure.pi fun _ : Fin n => γ) (Measure.pi fun _ : Fin n => γ) := by
      refine measurePreserving_pi _ _ fun _ => ⟨by fun_prop, ?_⟩
      simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
    exact hmp.map_eq
  have hprod : ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ)).map
      (Prod.map (fun (x : Fin n → ℝ) i => -x i) id) =
      (Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ) := by
    rw [← Measure.map_prod_map _ _ (f := fun (x : Fin n → ℝ) i => -x i) (g := id)
      (by fun_prop) measurable_id, hmap, Measure.map_id]
  have hmeas_set : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | c ≤ ∑ i, p.1 i * p.2 i} :=
    measurableSet_le measurable_const (by fun_prop)
  have heq : ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ))
      {p | ∑ i : Fin n, p.1 i * p.2 i ≤ -c} =
      ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ))
      {p | c ≤ ∑ i : Fin n, p.1 i * p.2 i} := by
    conv_rhs => rw [← hprod]
    rw [Measure.map_apply (by fun_prop) hmeas_set]
    congr 1
    ext p
    simp [Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact prob_sum_prod_ge n t ht0 ht1 c

lemma prob_sum_sq_le (d : ℕ) :
    (Measure.pi fun _ : Fin d => γ) {x | ∑ i : Fin d, (x i) ^ 2 ≤ (d : ℝ) / 16} ≤
      ((1 / 2 : ℝ≥0∞) ^ d) := by
  set μ := Measure.pi fun _ : Fin d => γ
  have hmgf : ∫⁻ x, ENNReal.ofReal (exp (-4 * ∑ i : Fin d, (x i) ^ 2)) ∂μ =
      ENNReal.ofReal ((1 / 3 : ℝ) ^ d) := by
    have hfun : ∀ x : Fin d → ℝ,
        ENNReal.ofReal (exp (-4 * ∑ i : Fin d, (x i) ^ 2)) =
          ∏ i : Fin d, ENNReal.ofReal (exp (-4 * (x i) ^ 2)) := by
      intro x
      rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
    simp_rw [hfun]
    rw [lintegral_fin_prod_eq_pow (f := fun x : ℝ => ENNReal.ofReal (exp (-4 * x ^ 2)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.pow_const 2))))]
    rw [lintegral_exp_mul_sq_γ (-4) (by norm_num)]
    have h9 : √(1 - 2 * (-4 : ℝ)) = 3 := by
      rw [show (1 - 2 * (-4 : ℝ)) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9, ENNReal.ofReal_pow (by norm_num)]
  have hsub : {x : Fin d → ℝ | ∑ i, (x i) ^ 2 ≤ (d : ℝ) / 16} ⊆
      {x | ENNReal.ofReal (exp (-((d : ℝ) / 4))) ≤
        ENNReal.ofReal (exp (-4 * ∑ i, (x i) ^ 2))} := by
    intro x hx
    have hx' : ∑ i, (x i) ^ 2 ≤ (d : ℝ) / 16 := hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (f := fun x : Fin d → ℝ => ENNReal.ofReal (exp (-4 * ∑ i, (x i) ^ 2)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).pow_const 2)))).aemeasurable
    (ENNReal.ofReal (exp (-((d : ℝ) / 4))))
  have hne0 : ENNReal.ofReal (exp (-((d : ℝ) / 4))) ≠ 0 := by simp [exp_pos]
  have hnetop : ENNReal.ofReal (exp (-((d : ℝ) / 4))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {x | ∑ i, (x i) ^ 2 ≤ (d : ℝ) / 16}
      ≤ μ {x | ENNReal.ofReal (exp (-((d : ℝ) / 4))) ≤
          ENNReal.ofReal (exp (-4 * ∑ i, (x i) ^ 2))} := measure_mono hsub
    _ ≤ (ENNReal.ofReal (exp (-((d : ℝ) / 4))))⁻¹ *
          ∫⁻ x, ENNReal.ofReal (exp (-4 * ∑ i, (x i) ^ 2)) ∂μ := by
        rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
        exact hmarkov
    _ = ENNReal.ofReal (exp ((d : ℝ) / 4) * (1 / 3 : ℝ) ^ d) := by
        rw [hmgf, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg, neg_neg,
          ← ENNReal.ofReal_mul (exp_pos _).le]
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : exp ((d : ℝ) / 4) = (exp (1 / 4)) ^ d := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
        rw [hexp, ← mul_pow]
        gcongr
        have he : exp (1 / 4 : ℝ) ≤ 3 / 2 := by
          have h1 : exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          have h2 : (exp (1 / 4 : ℝ)) ^ 4 = exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          by_contra hc
          have hc' : (3 / 2 : ℝ) < exp (1 / 4 : ℝ) := lt_of_not_ge hc
          have h5 : (3 / 2 : ℝ) ^ 4 < (exp (1 / 4 : ℝ)) ^ 4 :=
            pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
          rw [h2] at h5
          norm_num at h5
          linarith
        linarith
    _ = (1 / 2 : ℝ≥0∞) ^ d := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num

lemma lintegral_tilted_γ (L : ℝ) (hL : 0 < L) :
    let pL := γ.real (Set.Iic (-L))
    let t := min (1 / L) (4 * pL / L)
    0 < t ∧ ∀ a : ℝ,
      ∫⁻ z, ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) ∂γ ≤
        ENNReal.ofReal (exp (-t * L / 4)) := by
  intro pL t
  have hpL : 0 < pL := γ_Iic_pos L hL.le
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  refine ⟨ht, fun a => ?_⟩
  have htL1 : t * L ≤ 1 := by
    calc t * L ≤ (1 / L) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
      _ = 1 := one_div_mul_cancel hL.ne'
  have htL4 : t * L / 4 ≤ pL := by
    have h1 : t * L ≤ 4 * pL := by
      calc t * L ≤ (4 * pL / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
        _ = 4 * pL := div_mul_cancel₀ _ hL.ne'
    linarith
  by_cases ha : a ≤ -L
  · have hle : ∀ z : ℝ,
        ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) ≤
          Set.indicator (Set.Iic 0) (fun _ => (1 : ℝ≥0∞)) z +
          Set.indicator (Set.Ioi 0) (fun _ => ENNReal.ofReal (exp (-t * L))) z := by
      intro z
      by_cases hz : z ≤ 0
      · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hz),
          Set.indicator_of_notMem (Set.notMem_Ioi.mpr hz), add_zero]
        split_ifs with haz
        · exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by nlinarith))
        · simp
      · push_neg at hz
        simp only [Set.indicator_of_notMem (Set.notMem_Iic.mpr hz),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hz), zero_add]
        split_ifs with haz
        · exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith))
        · simp
    calc ∫⁻ z, ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) ∂γ
        ≤ ∫⁻ z, (Set.indicator (Set.Iic 0) (fun _ => (1 : ℝ≥0∞)) z +
            Set.indicator (Set.Ioi 0) (fun _ => ENNReal.ofReal (exp (-t * L))) z) ∂γ :=
          lintegral_mono hle
      _ = γ (Set.Iic 0) + ENNReal.ofReal (exp (-t * L)) * γ (Set.Ioi 0) := by
          rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic),
            lintegral_indicator_const measurableSet_Iic, one_mul,
            lintegral_indicator_const measurableSet_Ioi]
      _ = ENNReal.ofReal (1 / 2 + 1 / 2 * exp (-t * L)) := by
          rw [γ_Iic_zero, γ_Ioi_zero, mul_comm (ENNReal.ofReal _)]
          rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      _ ≤ ENNReal.ofReal (exp (-t * L / 4)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          set u := t * L
          have hu0 : 0 ≤ u := by positivity
          have hu1 : u ≤ 1 := htL1
          have hexp_u : exp (-u) ≤ 1 - u / 2 := by
            have h1 : 1 + u / 2 + u ^ 2 / 2 ≤ exp u := by
              have h2 := Real.sum_le_exp_of_nonneg hu0 3
              simp [Finset.sum_range_succ, Nat.factorial] at h2
              linarith
            have h3 : (1 - u / 2) * (1 + u / 2 + u ^ 2 / 2) ≥ 1 := by
              nlinarith
            have h4 : 1 ≤ (1 - u / 2) * exp u := by
              calc (1 : ℝ) ≤ (1 - u / 2) * (1 + u / 2 + u ^ 2 / 2) := h3
                _ ≤ (1 - u / 2) * exp u := mul_le_mul_of_nonneg_left h1 (by linarith)
            rw [exp_neg]
            exact (inv_le_iff_one_le_mul₀ (exp_pos u)).mpr (by linarith)
          have h1 : 1 / 2 + 1 / 2 * exp (-u) ≤ 1 - u / 4 := by linarith
          have h2 : 1 - u / 4 ≤ exp (-u / 4) := by
            have := Real.add_one_le_exp (-u / 4)
            linarith
          have h3 : -t * L / 4 = -u / 4 := by ring
          have h4 : -t * L = -u := by ring
          rw [h3, h4]
          linarith
  · push_neg at ha
    have hle : ∀ z : ℝ,
        ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) ≤
          Set.indicator (Set.Ioi (-L)) (fun _ => (1 : ℝ≥0∞)) z := by
      intro z
      split_ifs with haz
      · have hz : z ∈ Set.Ioi (-L) := lt_trans ha haz
        rw [Set.indicator_of_mem hz]
        exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by nlinarith))
      · simp
    calc ∫⁻ z, ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) ∂γ
        ≤ ∫⁻ z, Set.indicator (Set.Ioi (-L)) (fun _ => (1 : ℝ≥0∞)) z ∂γ := lintegral_mono hle
      _ = γ (Set.Ioi (-L)) := by rw [lintegral_indicator_const measurableSet_Ioi, one_mul]
      _ = ENNReal.ofReal (1 - pL) := by
          have hcompl : Set.Ioi (-L) = (Set.Iic (-L))ᶜ := by ext x; simp
          rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
          have hpL_le : pL ≤ 1 := by
            have := measure_mono (μ := γ) (Set.subset_univ (Set.Iic (-L)))
            rw [measure_univ] at this
            simpa [pL, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top this
          rw [ENNReal.ofReal_sub 1 hpL.le, ENNReal.ofReal_one]
          dsimp [pL, Measure.real]
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (exp (-t * L / 4)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 - pL ≤ exp (-pL) := by
            have := Real.add_one_le_exp (-pL)
            linarith
          have h2 : exp (-pL) ≤ exp (-t * L / 4) := exp_le_exp.mpr (by linarith)
          linarith

/-! ### Part 2: Lower bound on orthantProbability -/

lemma orthantProbability_ge {m n k : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (hk : 0 < k)
    {R : ℝ} (hR0 : 0 < R) (hRn : R ^ 2 ≤ n)
    (hRmk : (m * k : ℝ) * exp (- R ^ 4 / (4 * n)) ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) ^ (m + k) ≤
      orthantProbability m n k := by
  let t0 : Fin n := ⟨0, by omega⟩
  let μA := matrixLaw m n
  let μB := matrixLaw n k
  let pA : Fin m × Fin n → Prop := fun p => p.2 = t0
  let pB : Fin n × Fin k → Prop := fun p => p.1 = t0
  let eA := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m × Fin n => ℝ) pA
  let eB := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n × Fin k => ℝ) pB
  have hmpA : MeasurePreserving eA μA
      ((Measure.pi fun _ : {p : Fin m × Fin n // pA p} => γ).prod
       (Measure.pi fun _ : {p : Fin m × Fin n // ¬ pA p} => γ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => γ) pA
  have hmpB : MeasurePreserving eB μB
      ((Measure.pi fun _ : {p : Fin n × Fin k // pB p} => γ).prod
       (Measure.pi fun _ : {p : Fin n × Fin k // ¬ pB p} => γ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => γ) pB
  set μA1 := Measure.pi fun _ : {p : Fin m × Fin n // pA p} => γ
  set μA2 := Measure.pi fun _ : {p : Fin m × Fin n // ¬ pA p} => γ
  set μB1 := Measure.pi fun _ : {p : Fin n × Fin k // pB p} => γ
  set μB2 := Measure.pi fun _ : {p : Fin n × Fin k // ¬ pB p} => γ
  let eSwap : ((({p : Fin m × Fin n // pA p} → ℝ) × ({p : Fin m × Fin n // ¬ pA p} → ℝ)) ×
               (({p : Fin n × Fin k // pB p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ))) ≃ᵐ
              ((({p : Fin m × Fin n // pA p} → ℝ) × ({p : Fin n × Fin k // pB p} → ℝ)) ×
               (({p : Fin m × Fin n // ¬ pA p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ))) :=
    { toEquiv := Equiv.prodProdProdComm _ _ _ _
      measurable_toFun := by
        show Measurable (fun p : (_ × _) × (_ × _) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        fun_prop
      measurable_invFun := by
        show Measurable (fun p : (_ × _) × (_ × _) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
        fun_prop }
  let e := (eA.prodCongr eB).trans eSwap
  set ν1 := μA1.prod μB1
  set ν2 := μA2.prod μB2
  have hmp : MeasurePreserving e (μA.prod μB) (ν1.prod ν2) := by
    have h1 := hmpA.prod hmpB
    have h2 : MeasurePreserving eSwap ((μA1.prod μA2).prod (μB1.prod μB2)) (ν1.prod ν2) := by
      have s1 := MeasureTheory.measurePreserving_prodAssoc μA1 μA2 (μB1.prod μB2)
      have s2 := (MeasurePreserving.id μA1).prod
        ((MeasureTheory.measurePreserving_prodAssoc μA2 μB1 μB2).symm (MeasurableEquiv.prodAssoc))
      have s3 := (MeasurePreserving.id μA1).prod
        ((Measure.measurePreserving_swap (μ := μA2) (ν := μB1)).prod (MeasurePreserving.id μB2))
      have s4 := (MeasurePreserving.id μA1).prod
        (MeasureTheory.measurePreserving_prodAssoc μB1 μA2 μB2)
      have s5 := (MeasureTheory.measurePreserving_prodAssoc μA1 μB1 (μA2.prod μB2)).symm
        (MeasurableEquiv.prodAssoc)
      have hcomp := s5.comp (s4.comp (s3.comp (s2.comp s1)))
      first
        | exact hcomp
        | (convert hcomp using 1
           funext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
           rfl)
    exact h2.comp h1
  let S1 : Set (({p : Fin m × Fin n // pA p} → ℝ) × ({p : Fin n × Fin k // pB p} → ℝ)) :=
    (Set.univ.pi fun _ => Set.Ioi R) ×ˢ (Set.univ.pi fun _ => Set.Ioi R)
  let S2 : Set (({p : Fin m × Fin n // ¬ pA p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ)) :=
    {q | ∀ (i : Fin m) (j : Fin k),
      -(R ^ 2) < ∑ t : {t : Fin n // t ≠ t0}, q.1 ⟨(i, t.1), t.2⟩ * q.2 ⟨(t.1, j), t.2⟩}
  have hsub : e ⁻¹' (S1 ×ˢ S2) ⊆
      {Z : ((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ) |
        ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} := by
    intro Z hZ i j
    rcases hZ with ⟨⟨h1A, h1B⟩, h2⟩
    have hAi : R < Z.1 (i, t0) := h1A ⟨(i, t0), rfl⟩ (Set.mem_univ _)
    have hBj : R < Z.2 (t0, j) := h1B ⟨(t0, j), rfl⟩ (Set.mem_univ _)
    have hprod : R ^ 2 < Z.1 (i, t0) * Z.2 (t0, j) := by nlinarith
    have hrest : -(R ^ 2) < ∑ t ∈ Finset.univ.erase t0, Z.1 (i, t) * Z.2 (t, j) := by
      have h2ij : -(R ^ 2) < ∑ t : {t : Fin n // t ≠ t0},
            Z.1 (i, t.1) * Z.2 (t.1, j) := h2 i j
      have hsumEq : ∑ t : {t : Fin n // t ≠ t0},
            Z.1 (i, t.1) * Z.2 (t.1, j) =
          ∑ t ∈ Finset.univ.erase t0, Z.1 (i, t) * Z.2 (t, j) :=
        (Finset.sum_subtype (Finset.univ.erase t0) (p := fun t : Fin n => t ≠ t0)
          (fun t => by simp) (fun t => Z.1 (i, t) * Z.2 (t, j))).symm
      rw [hsumEq] at h2ij
      exact h2ij
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    linarith
  have hS1_meas : MeasurableSet S1 :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
  have hS2_meas : MeasurableSet S2 := by
    have hS2_eq : S2 = ⋂ (i : Fin m) (j : Fin k),
        {q : ({p : Fin m × Fin n // ¬ pA p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ) |
          -(R ^ 2) < ∑ t : {t : Fin n // t ≠ t0}, q.1 ⟨(i, t.1), t.2⟩ * q.2 ⟨(t.1, j), t.2⟩} := by
      ext q; simp [S2]
    rw [hS2_eq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const (by fun_prop)
  have hmeas_ge : ν1 S1 * ν2 S2 ≤ (μA.prod μB)
      {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} := by
    calc ν1 S1 * ν2 S2
        = (ν1.prod ν2) (S1 ×ˢ S2) := (Measure.prod_prod S1 S2).symm
      _ = (μA.prod μB) (e ⁻¹' (S1 ×ˢ S2)) := (hmp.measure_preimage (hS1_meas.prod hS2_meas).nullMeasurableSet).symm
      _ ≤ (μA.prod μB) {Z | ∀ i j, 0 < ∑ t, Z.1 (i, t) * Z.2 (t, j)} := measure_mono hsub
  -- Lower bound on ν1 S1
  have hcardA : Fintype.card {p : Fin m × Fin n // pA p} = m := by
    have heq : {p : Fin m × Fin n // pA p} ≃ Fin m :=
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, t0), rfl⟩
        left_inv := fun ⟨⟨i, t⟩, ht⟩ => by dsimp [pA] at ht; subst ht; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hcardB : Fintype.card {p : Fin n × Fin k // pB p} = k := by
    have heq : {p : Fin n × Fin k // pB p} ≃ Fin k :=
      { toFun := fun p => p.1.2
        invFun := fun j => ⟨(t0, j), rfl⟩
        left_inv := fun ⟨⟨t, j⟩, ht⟩ => by dsimp [pB] at ht; subst ht; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hν1 : ENNReal.ofReal (((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) ^ (m + k)) ≤ ν1 S1 := by
    rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Finset.card_univ, hcardA, hcardB, ← pow_add]
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' (γ_Ioi_ge R hR0.le) (m + k)
  -- Lower bound on ν2 S2 via union bound
  have hν2_compl : ν2 S2ᶜ ≤ (1 / 2 : ℝ≥0∞) := by
    have hcov : S2ᶜ ⊆ ⋃ (p : Fin m × Fin k),
        {q : ({p : Fin m × Fin n // ¬ pA p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ) |
          ∑ t : {t : Fin n // t ≠ t0}, q.1 ⟨(p.1, t.1), t.2⟩ * q.2 ⟨(t.1, p.2), t.2⟩ ≤ -(R ^ 2)} := by
      intro q hq
      simp only [S2, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_lt] at hq
      rcases hq with ⟨i, j, hij⟩
      exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
    have hcard_ne : Fintype.card {t : Fin n // t ≠ t0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let eFin : {t : Fin n // t ≠ t0} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard_ne
    have hpair : ∀ (i : Fin m) (j : Fin k),
        ν2 {q | ∑ t : {t : Fin n // t ≠ t0},
            q.1 ⟨(i, t.1), t.2⟩ * q.2 ⟨(t.1, j), t.2⟩ ≤ -(R ^ 2)} ≤
          ENNReal.ofReal (exp (- R ^ 4 / (4 * n))) := by
      intro i j
      let projA : ({p : Fin m × Fin n // ¬ pA p} → ℝ) → (Fin (n - 1) → ℝ) :=
        fun x r => x ⟨(i, (eFin.symm r).1), (eFin.symm r).2⟩
      let projB : ({p : Fin n × Fin k // ¬ pB p} → ℝ) → (Fin (n - 1) → ℝ) :=
        fun y r => y ⟨((eFin.symm r).1, j), (eFin.symm r).2⟩
      have hmpProjA : MeasurePreserving projA
          (Measure.pi fun _ : {p : Fin m × Fin n // ¬ pA p} => γ)
          (Measure.pi fun _ : Fin (n - 1) => γ) := by
        have hinj : Function.Injective (fun r : Fin (n - 1) =>
            (⟨(i, (eFin.symm r).1), (eFin.symm r).2⟩ : {p : Fin m × Fin n // ¬ pA p})) := by
          intro r1 r2 h
          have h1 : (eFin.symm r1).1 = (eFin.symm r2).1 := congrArg (fun z => z.1.2) h
          exact eFin.symm.injective (Subtype.ext h1)
        have hmeas : Measurable projA := by fun_prop
        refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
        rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
        let S : {p : Fin m × Fin n // ¬ pA p} → Set ℝ := fun p =>
          if h : p.1.1 = i then s (eFin ⟨p.1.2, p.2⟩) else Set.univ
        have hpre : projA ⁻¹' Set.univ.pi s = Set.univ.pi S := by
          ext x
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S]
          constructor
          · intro hx ⟨⟨i', t⟩, ht⟩
            split_ifs with hi
            · subst hi
              have := hx (eFin ⟨t, ht⟩)
              simpa [projA] using this
            · trivial
          · intro hx r
            have := hx ⟨(i, (eFin.symm r).1), (eFin.symm r).2⟩
            simpa [projA] using this
        rw [hpre, Measure.pi_pi]
        let f : Fin (n - 1) → {p : Fin m × Fin n // ¬ pA p} :=
          fun r => ⟨(i, (eFin.symm r).1), (eFin.symm r).2⟩
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.prod_image (fun r1 _ r2 _ h => hinj h)]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp [f, S]
        · intro p _ hp
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hp
          by_cases hi : p.1.1 = i
          · exfalso
            apply hp (eFin ⟨p.1.2, p.2⟩)
            apply Subtype.ext
            exact Prod.ext hi.symm (by simp [f])
          · simp [S, hi]
      have hmpProjB : MeasurePreserving projB
          (Measure.pi fun _ : {p : Fin n × Fin k // ¬ pB p} => γ)
          (Measure.pi fun _ : Fin (n - 1) => γ) := by
        have hinj : Function.Injective (fun r : Fin (n - 1) =>
            (⟨((eFin.symm r).1, j), (eFin.symm r).2⟩ : {p : Fin n × Fin k // ¬ pB p})) := by
          intro r1 r2 h
          have h1 : (eFin.symm r1).1 = (eFin.symm r2).1 := congrArg (fun z => z.1.1) h
          exact eFin.symm.injective (Subtype.ext h1)
        have hmeas : Measurable projB := by fun_prop
        refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
        rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
        let S : {p : Fin n × Fin k // ¬ pB p} → Set ℝ := fun p =>
          if h : p.1.2 = j then s (eFin ⟨p.1.1, p.2⟩) else Set.univ
        have hpre : projB ⁻¹' Set.univ.pi s = Set.univ.pi S := by
          ext y
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S]
          constructor
          · intro hy ⟨⟨t, j'⟩, ht⟩
            split_ifs with hj
            · subst hj
              have := hy (eFin ⟨t, ht⟩)
              simpa [projB] using this
            · trivial
          · intro hy r
            have := hy ⟨((eFin.symm r).1, j), (eFin.symm r).2⟩
            simpa [projB] using this
        rw [hpre, Measure.pi_pi]
        let f : Fin (n - 1) → {p : Fin n × Fin k // ¬ pB p} :=
          fun r => ⟨((eFin.symm r).1, j), (eFin.symm r).2⟩
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.prod_image (fun r1 _ r2 _ h => hinj h)]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp [f, S]
        · intro p _ hp
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hp
          by_cases hj : p.1.2 = j
          · exfalso
            apply hp (eFin ⟨p.1.1, p.2⟩)
            apply Subtype.ext
            exact Prod.ext (by simp [f]) hj.symm
          · simp [S, hj]
      have hmpPair := hmpProjA.prod hmpProjB
      have hsetEq : {q : ({p : Fin m × Fin n // ¬ pA p} → ℝ) × ({p : Fin n × Fin k // ¬ pB p} → ℝ) |
            ∑ t : {t : Fin n // t ≠ t0}, q.1 ⟨(i, t.1), t.2⟩ * q.2 ⟨(t.1, j), t.2⟩ ≤ -(R ^ 2)} =
          (Prod.map projA projB) ⁻¹'
            {p : (Fin (n - 1) → ℝ) × (Fin (n - 1) → ℝ) | ∑ r, p.1 r * p.2 r ≤ -(R ^ 2)} := by
        ext ⟨q1, q2⟩
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Prod.map_apply, projA, projB]
        rw [← eFin.symm.sum_comp (fun t : {t : Fin n // t ≠ t0} =>
          q1 ⟨(i, t.1), t.2⟩ * q2 ⟨(t.1, j), t.2⟩)]
      rw [hsetEq, hmpPair.measure_preimage (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
      set lam := R ^ 2 / (2 * (n : ℝ))
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlam0 : 0 < lam := by positivity
      have hlam_half : lam ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hlam1 : lam < 1 := by linarith
      refine (prob_sum_prod_le (n - 1) lam hlam0 hlam1 (R ^ 2)).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : 1 / √(1 - lam ^ 2) ≤ exp (lam ^ 2) := by
        have hpos : 0 < 1 - lam ^ 2 := by nlinarith
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
        rw [← Real.sqrt_sq (exp_pos (lam ^ 2)).le, ← Real.sqrt_mul (by positivity),
          show (exp (lam ^ 2)) ^ 2 = exp (2 * lam ^ 2) by rw [← Real.exp_nat_mul]; ring_nf]
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hexp : 1 + 2 * lam ^ 2 ≤ exp (2 * lam ^ 2) := by
          have := Real.add_one_le_exp (2 * lam ^ 2)
          linarith
        have h1 : 1 ≤ (1 - lam ^ 2) * (1 + 2 * lam ^ 2) := by
          have hlam2 : lam ^ 2 ≤ 1 / 4 := by nlinarith
          nlinarith [sq_nonneg lam]
        calc (1 : ℝ) ^ 2 = 1 := by norm_num
          _ ≤ (1 - lam ^ 2) * (1 + 2 * lam ^ 2) := h1
          _ ≤ (1 - lam ^ 2) * exp (2 * lam ^ 2) := mul_le_mul_of_nonneg_left hexp hpos.le
          _ = exp (2 * lam ^ 2) * (1 - lam ^ 2) := mul_comm _ _
      calc exp (-lam * R ^ 2) * (1 / √(1 - lam ^ 2)) ^ (n - 1)
          ≤ exp (-lam * R ^ 2) * (exp (lam ^ 2)) ^ (n - 1) := by
            gcongr
        _ = exp (-lam * R ^ 2 + ((n - 1 : ℕ) : ℝ) * lam ^ 2) := by
            rw [← Real.exp_nat_mul, ← exp_add]
        _ ≤ exp (-lam * R ^ 2 + (n : ℝ) * lam ^ 2) := by
            apply exp_le_exp.mpr
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            nlinarith [sq_nonneg lam]
        _ = exp (- R ^ 4 / (4 * n)) := by
            congr 1
            dsimp [lam]
            field_simp
            ring
    calc ν2 S2ᶜ
        ≤ ν2 (⋃ p : Fin m × Fin k,
            {q | ∑ t : {t : Fin n // t ≠ t0}, q.1 ⟨(p.1, t.1), t.2⟩ * q.2 ⟨(t.1, p.2), t.2⟩ ≤ -(R ^ 2)}) :=
          measure_mono hcov
      _ ≤ ∑ p : Fin m × Fin k, ν2 {q | ∑ t : {t : Fin n // t ≠ t0},
            q.1 ⟨(p.1, t.1), t.2⟩ * q.2 ⟨(t.1, p.2), t.2⟩ ≤ -(R ^ 2)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Fin m × Fin k, ENNReal.ofReal (exp (- R ^ 4 / (4 * n))) :=
          Finset.sum_le_sum fun p _ => hpair p.1 p.2
      _ = ENNReal.ofReal ((m * k : ℝ) * exp (- R ^ 4 / (4 * n))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ (1 / 2 : ℝ≥0∞) := by
          rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
          exact ENNReal.ofReal_le_ofReal hRmk
  have hν2 : (1 / 2 : ℝ≥0∞) ≤ ν2 S2 := by
    have h1 : ν2 S2 + ν2 S2ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hS2_meas.compl, Set.union_compl_self, measure_univ]
    have h2 : ν2 S2ᶜ ≤ 1 / 2 := hν2_compl
    have hne : ν2 S2ᶜ ≠ ⊤ := measure_ne_top _ _
    have h3 : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    by_contra hlt
    push_neg at hlt
    have : ν2 S2 + ν2 S2ᶜ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_of_lt_of_le hne hlt h2
    rw [h1, ← h3] at this
    exact lt_irrefl _ this
  -- Combine ν1 S1 and ν2 S2
  have hcomb : ENNReal.ofReal ((1 / 2 : ℝ) * ((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) ^ (m + k)) ≤
      (μA.prod μB) {Z | ∀ i j, 0 < ∑ t, Z.1 (i, t) * Z.2 (t, j)} := by
    rw [ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      mul_comm]
    exact (mul_le_mul' hν1 hν2).trans hmeas_ge
  rw [orthantProbability, Measure.real]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((√(2 * π))⁻¹ * exp (-(R + 1) ^ 2 / 2)) ^ (m + k) := by positivity
  rw [← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hcomb

lemma le_three_halves_of_mem_exponents {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : (dimensionFilter α β).NeBot) {r : ℝ} (hr : r ∈ exponents α β) :
    r ≤ 3 / 2 := by
  by_contra hgt
  push_neg at hgt
  rcases hr with ⟨_, L, hL_lt, hL_tend⟩
  -- Show that the ratio tends to 0 in ℝ, hence to (0 : EReal) in EReal
  have h_tend_zero : Tendsto
      (fun d : ℕ × ℕ × ℕ => Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) / (d.2.1 : ℝ) ^ r)
      (dimensionFilter α β) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ?_ (a := fun d : ℕ × ℕ × ℕ =>
      (1 + (1 / α + 1 / β) * (Real.log (√(2 * π)) +
        ((8 * (d.2.1 : ℝ) * Real.log (2 * (d.2.1 : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 / 2)) /
        (Real.log 2 * (d.2.1 : ℝ) ^ (r - 1)))
    · -- Eventually |logb 2 P / n^r| ≤ bound
      have hev_dim : ∀ᶠ d : ℕ × ℕ × ℕ in dimensionFilter α β,
          0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
          α * (d.1 : ℝ) = (d.2.1 : ℝ) ∧ β * (d.2.2 : ℝ) = (d.2.1 : ℝ) :=
        Filter.mem_inf_of_right (Filter.mem_principal_self _)
      -- Choose N large enough that 8 * n * log (2 * n^2 / (α * β)) ≤ n^2 and 2 * m * k ≥ 2
      have hlog_small : Tendsto (fun n : ℕ =>
          8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
        have h1 : ∀ᶠ n : ℕ in atTop,
            8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ 2 =
            8 * Real.log (2 / (α * β)) / (n : ℝ) + 16 * (Real.log (n : ℝ) / (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < n := by positivity
          have harg : 2 * (n : ℝ) ^ 2 / (α * β) = (2 / (α * β)) * (n : ℝ) ^ 2 := by ring
          rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
          field_simp
          ring
        rw [Filter.tendsto_congr' h1]
        have ht1 : Tendsto (fun n : ℕ => 8 * Real.log (2 / (α * β)) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have ht2 : Tendsto (fun n : ℕ => 16 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
          have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            tendsto_natCast_atTop_atTop
          simpa using this.const_mul 16
        simpa using ht1.add ht2
      have hev_n1 : ∀ᶠ n : ℕ in atTop,
          8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β)) ≤ (n : ℝ) ^ 2 := by
        filter_upwards [hlog_small.eventually (gt_mem_nhds zero_lt_one),
          Filter.eventually_ge_atTop 2] with n hn h2
        have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        exact (div_lt_one hn0).mp hn |>.le
      have hev_n2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 2 ≤ 2 * (n : ℝ) ^ 2 / (α * β) := by
        have hsq : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 / (α * β)) atTop atTop := by
          have : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
          exact (this.const_mul_atTop (by positivity)).atTop_div_const (by positivity)
        filter_upwards [Filter.eventually_ge_atTop 2, hsq.eventually (Filter.eventually_ge_atTop 2)]
          with n h2 h2'
        exact ⟨h2, h2'⟩
      have hev_comap : ∀ᶠ d : ℕ × ℕ × ℕ in dimensionFilter α β,
          2 ≤ d.2.1 ∧ 2 ≤ 2 * (d.2.1 : ℝ) ^ 2 / (α * β) ∧
          8 * (d.2.1 : ℝ) * Real.log (2 * (d.2.1 : ℝ) ^ 2 / (α * β)) ≤ (d.2.1 : ℝ) ^ 2 := by
        refine Filter.mem_inf_of_left ?_
        exact Filter.mem_comap.mpr ⟨_, hev_n2.and hev_n1, fun d ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      filter_upwards [hev_dim, hev_comap] with d ⟨hm, hn, hk, hαm, hβk⟩ ⟨hn2, h2mk, hRle⟩
      rcases d with ⟨m, n, k⟩
      dsimp only at hm hn hk hαm hβk hn2 h2mk hRle ⊢
      have hm_eq : (m : ℝ) = (n : ℝ) / α := by rw [eq_div_iff hα.ne']; linarith
      have hk_eq : (k : ℝ) = (n : ℝ) / β := by rw [eq_div_iff hβ.ne']; linarith
      have hmk_eq : (m : ℝ) * (k : ℝ) = (n : ℝ) ^ 2 / (α * β) := by
        rw [hm_eq, hk_eq]; ring
      have h2mk' : 2 ≤ 2 * ((m : ℝ) * (k : ℝ)) := by rw [hmk_eq, ← mul_div_assoc]; exact h2mk
      have hlog_pos : 0 < Real.log (2 * ((m : ℝ) * (k : ℝ))) :=
        Real.log_pos (by linarith)
      set A := 8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))
      have hA_pos : 0 < A := by
        have : 2 * (n : ℝ) ^ 2 / (α * β) = 2 * ((m : ℝ) * (k : ℝ)) := by rw [hmk_eq]; ring
        rw [show A = 8 * (n : ℝ) * Real.log (2 * ((m : ℝ) * (k : ℝ))) by rw [← this]]
        positivity
      set R := A ^ ((1 : ℝ) / 4)
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hA_pos _
      have hR4 : R ^ 4 = A := by
        rw [← Real.rpow_natCast R 4, ← Real.rpow_mul hA_pos.le]
        norm_num
      have hR2_le : R ^ 2 ≤ (n : ℝ) := by
        have hsq : (R ^ 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
          calc (R ^ 2) ^ 2 = R ^ 4 := by ring
            _ = A := hR4
            _ ≤ (n : ℝ) ^ 2 := hRle
        nlinarith [sq_nonneg R]
      have hRmk : (m * k : ℝ) * exp (- R ^ 4 / (4 * n)) ≤ 1 / 2 := by
        have h1 : - R ^ 4 / (4 * (n : ℝ)) = - (2 * Real.log (2 * ((m : ℝ) * (k : ℝ)))) := by
          rw [hR4]
          have : 2 * (n : ℝ) ^ 2 / (α * β) = 2 * ((m : ℝ) * (k : ℝ)) := by rw [hmk_eq]; ring
          rw [show A = 8 * (n : ℝ) * Real.log (2 * ((m : ℝ) * (k : ℝ))) by rw [← this]]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        rw [h1, show -(2 * Real.log (2 * ((m : ℝ) * (k : ℝ)))) =
            Real.log ((2 * ((m : ℝ) * (k : ℝ))) ^ (-2 : ℝ)) by
          rw [Real.log_rpow (by positivity)]; ring]
        rw [Real.exp_log (by positivity)]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
        have hmk_pos : 0 < (m : ℝ) * (k : ℝ) := by positivity
        rw [mul_inv_le_iff₀ (by positivity)]
        nlinarith
      have hP_ge := orthantProbability_ge hm hn2 hk hR_pos hR2_le hRmk
      have hP_le : orthantProbability m n k ≤ 1 := by
        rw [orthantProbability, Measure.real]
        have h1 : ((matrixLaw m n).prod (matrixLaw n k))
            {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} ≤ 1 := by
          calc _ ≤ ((matrixLaw m n).prod (matrixLaw n k)) Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      have hP_pos : 0 < orthantProbability m n k :=
        lt_of_lt_of_le (by positivity) hP_ge
      have hlog_le0 : Real.logb 2 (orthantProbability m n k) ≤ 0 :=
        Real.logb_nonpos (by norm_num) hP_pos.le hP_le
      have hlog_ge : -(Real.log 2 + ((m : ℝ) + (k : ℝ)) *
            (Real.log (√(2 * π)) + (R + 1) ^ 2 / 2)) / Real.log 2 ≤
          Real.logb 2 (orthantProbability m n k) := by
        rw [Real.logb]
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        have h := Real.log_le_log (by positivity) hP_ge
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) (exp_pos _).ne', Real.log_inv, Real.log_exp,
          one_div, Real.log_inv] at h
        push_cast at h
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog_le0 (by positivity))]
      have hneg : -(Real.logb 2 (orthantProbability m n k) / (n : ℝ) ^ r) =
          (-Real.logb 2 (orthantProbability m n k)) / (n : ℝ) ^ r := by ring
      rw [hneg]
      have hnum : -Real.logb 2 (orthantProbability m n k) ≤
          (Real.log 2 + ((n : ℝ) / α + (n : ℝ) / β) *
            (Real.log (√(2 * π)) + (R + 1) ^ 2 / 2)) / Real.log 2 := by
        rw [← hm_eq, ← hk_eq]
        rw [neg_div] at hlog_ge
        linarith
      have hlog2_le1 : Real.log 2 ≤ (n : ℝ) := by
        have h1 : Real.log 2 ≤ 2 - 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hpow : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
        rw [← Real.rpow_one_add' (by positivity) (by linarith)]
        congr 1; ring
      rw [hpow]
      calc (-Real.logb 2 (orthantProbability m n k)) / ((n : ℝ) * (n : ℝ) ^ (r - 1))
          ≤ ((Real.log 2 + ((n : ℝ) / α + (n : ℝ) / β) *
              (Real.log (√(2 * π)) + (R + 1) ^ 2 / 2)) / Real.log 2) /
              ((n : ℝ) * (n : ℝ) ^ (r - 1)) := by
            gcongr
        _ ≤ (((n : ℝ) + ((n : ℝ) / α + (n : ℝ) / β) *
              (Real.log (√(2 * π)) + (R + 1) ^ 2 / 2)) / Real.log 2) /
              ((n : ℝ) * (n : ℝ) ^ (r - 1)) := by
            gcongr
        _ = (1 + (1 / α + 1 / β) * (Real.log (√(2 * π)) + (R + 1) ^ 2 / 2)) /
              (Real.log 2 * (n : ℝ) ^ (r - 1)) := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
    · -- Bound tends to 0 along dimensionFilter α β
      refine Filter.Tendsto.mono_left ?_ inf_le_left
      refine Filter.Tendsto.comp (g := fun n : ℕ =>
        (1 + (1 / α + 1 / β) * (Real.log (√(2 * π)) +
          ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 / 2)) /
          (Real.log 2 * (n : ℝ) ^ (r - 1))) ?_ tendsto_comap
      -- Show the sequence in n : ℕ tends to 0
      set δ : ℝ := (r - 3 / 2) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      -- First: ((8 * n * log (2 * n^2 / (α * β)))^(1/4) + 1)^2 / n^(r - 1) → 0
      have hev_log_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 * (n : ℝ) ^ 2 / (α * β) := by
        have hsq : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 / (α * β)) atTop atTop := by
          have : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
          exact (this.const_mul_atTop (by positivity)).atTop_div_const (by positivity)
        exact hsq.eventually (Filter.eventually_ge_atTop 1)
      have hterm : Tendsto (fun n : ℕ =>
          ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 /
            (n : ℝ) ^ (r - 1)) atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun n : ℕ =>
            (8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 2) /
              (n : ℝ) ^ (r - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ =>
              Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ (2 * δ)) atTop (𝓝 0) := by
            have heq : ∀ᶠ n : ℕ in atTop,
                Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ (2 * δ) =
                Real.log (2 / (α * β)) / (n : ℝ) ^ (2 * δ) +
                2 * (Real.log (n : ℝ) / (n : ℝ) ^ (2 * δ)) := by
              filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              have harg : 2 * (n : ℝ) ^ 2 / (α * β) = (2 / (α * β)) * (n : ℝ) ^ 2 := by ring
              rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
              ring
            rw [Filter.tendsto_congr' heq]
            have ha : Tendsto (fun n : ℕ => Real.log (2 / (α * β)) / (n : ℝ) ^ (2 * δ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
            have hb : Tendsto (fun n : ℕ => 2 * (Real.log (n : ℝ) / (n : ℝ) ^ (2 * δ))) atTop (𝓝 0) := by
              have h0 : Tendsto (fun n : ℕ => (2 / δ) / (n : ℝ) ^ δ) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
              refine squeeze_zero' ?_ ?_ h0
              · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
                have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
                positivity
              · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
                have hn0 : (0 : ℝ) < n := by positivity
                have hlog_le : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
                  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 δ)
                  rw [Real.log_rpow hn0] at h1
                  linarith
                have hlog_le' : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
                  rw [le_div_iff₀ hδ]; linarith
                have h2d : (n : ℝ) ^ (2 * δ) = (n : ℝ) ^ δ * (n : ℝ) ^ δ := by
                  rw [← Real.rpow_add hn0]; congr 1; ring
                rw [h2d]
                calc 2 * (Real.log (n : ℝ) / ((n : ℝ) ^ δ * (n : ℝ) ^ δ))
                    ≤ 2 * (((n : ℝ) ^ δ / δ) / ((n : ℝ) ^ δ * (n : ℝ) ^ δ)) := by gcongr
                  _ = (2 / δ) / (n : ℝ) ^ δ := by
                      have hne : (n : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hn0 δ).ne'
                      field_simp
            simpa using ha.add hb
          have h2 : Tendsto (fun n : ℕ =>
              (8 * (Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ (2 * δ))) ^ ((1 : ℝ) / 2) /
                (n : ℝ) ^ δ) atTop (𝓝 0) := by
            have hnum : Tendsto (fun n : ℕ =>
                (8 * (Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ (2 * δ))) ^ ((1 : ℝ) / 2))
                atTop (𝓝 0) := by
              have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
                (h1.const_mul 8)
              simpa [Function.comp_def] using this
            have hden : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
              (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
            exact hnum.div_atTop hden
          refine Filter.Tendsto.congr' ?_ h2
          filter_upwards [Filter.eventually_ge_atTop 1, hev_log_ge] with n hn hge1
          have hn0 : (0 : ℝ) < n := by positivity
          have hlog0 : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 / (α * β)) := Real.log_nonneg hge1
          have hnumEq : 8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β)) =
              (8 * (Real.log (2 * (n : ℝ) ^ 2 / (α * β)) / (n : ℝ) ^ (2 * δ))) *
                (n : ℝ) ^ (1 + 2 * δ) := by
            rw [Real.rpow_add hn0, Real.rpow_one]
            have hne : (n : ℝ) ^ (2 * δ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
            field_simp
          conv_rhs =>
            rw [hnumEq, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hn0.le, mul_div_assoc]
          have hexp : (n : ℝ) ^ ((1 + 2 * δ) * ((1 : ℝ) / 2)) / (n : ℝ) ^ (r - 1) =
              1 / (n : ℝ) ^ δ := by
            rw [← Real.rpow_sub hn0]
            conv_rhs => rw [one_div, ← Real.rpow_neg hn0.le]
            congr 1
            dsimp [δ]
            ring
          rw [hexp, mul_one_div]
        refine squeeze_zero' ?_ ?_ (by
          have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
          simpa using (hsqrt.const_mul 2).add h0)
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          positivity
        · filter_upwards [Filter.eventually_ge_atTop 1, hev_log_ge] with n hn hge1
          have hlog0 : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 / (α * β)) := Real.log_nonneg hge1
          have hbase0 : 0 ≤ 8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β)) := by positivity
          have hsq : ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 ≤
              2 * ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4)) ^ 2 + 2 := by
            nlinarith [sq_nonneg ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) - 1)]
          have hpow2 : ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4)) ^ 2 =
              (8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0]
            norm_num
          rw [hpow2] at hsq
          have hden : 0 < (n : ℝ) ^ (r - 1) := by positivity
          calc ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 /
                (n : ℝ) ^ (r - 1)
              ≤ (2 * (8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 2) + 2) /
                (n : ℝ) ^ (r - 1) := by gcongr
            _ = 2 * ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 2) /
                (n : ℝ) ^ (r - 1)) + 2 / (n : ℝ) ^ (r - 1) := by ring
            _ = 2 * ((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ (2 : ℝ)⁻¹ /
                (n : ℝ) ^ (r - 1)) + 2 / (n : ℝ) ^ (r - 1) := by rw [one_div]
      -- Combine all terms
      have hconst : Tendsto (fun n : ℕ =>
          (1 + (1 / α + 1 / β) * Real.log (√(2 * π))) / (Real.log 2 * (n : ℝ) ^ (r - 1)))
          atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (Real.log_pos (by norm_num))
      have hterm' : Tendsto (fun n : ℕ =>
          ((1 / α + 1 / β) / (2 * Real.log 2)) *
            (((8 * (n : ℝ) * Real.log (2 * (n : ℝ) ^ 2 / (α * β))) ^ ((1 : ℝ) / 4) + 1) ^ 2 /
              (n : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
        simpa using hterm.const_mul ((1 / α + 1 / β) / (2 * Real.log 2))
      have hsum := hconst.add hterm'
      rw [add_zero] at hsum
      refine Filter.Tendsto.congr' ?_ hsum
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      ring
  have h_tend_ereal : Tendsto
      (fun d : ℕ × ℕ × ℕ =>
        ((Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) / (d.2.1 : ℝ) ^ r : ℝ) : EReal))
      (dimensionFilter α β) (𝓝 (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h_tend_zero
  have hLeq : L = 0 := tendsto_nhds_unique hL_tend h_tend_ereal
  rw [hLeq] at hL_lt
  exact lt_irrefl _ hL_lt

/-! ### Part 3: Upper bound on orthantProbability -/

noncomputable def prevSpan {n l : ℕ} (rows : Fin l → EuclideanSpace ℝ (Fin n)) (i : Fin l) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin i.val => rows ⟨j.val, lt_trans j.isLt i.isLt⟩)

noncomputable def orthoNorm {n l : ℕ} (rows : Fin l → EuclideanSpace ℝ (Fin n)) (i : Fin l) : ℝ :=
  ‖(prevSpan rows i)ᗮ.orthogonalProjectionOnto (rows i)‖

lemma prevSpan_castSucc {n l : ℕ} (rows : Fin (l + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin l) :
    prevSpan rows i.castSucc = prevSpan (rows ∘ Fin.castSucc) i := by
  rfl

lemma orthoNorm_castSucc {n l : ℕ} (rows : Fin (l + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin l) :
    orthoNorm rows i.castSucc = orthoNorm (rows ∘ Fin.castSucc) i := by
  rfl

lemma prevSpan_last {n l : ℕ} (rows : Fin (l + 1) → EuclideanSpace ℝ (Fin n)) :
    prevSpan rows (Fin.last l) = Submodule.span ℝ (Set.range (rows ∘ Fin.castSucc)) := by
  rfl

lemma prob_orthoNorm_le' {n : ℕ} (hn : 8 ≤ n) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : Module.finrank ℝ V ≤ n / 2) :
    stdGaussian (EuclideanSpace ℝ (Fin n))
      {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} ≤
      (1 / 2 : ℝ≥0∞) ^ (n / 2) := by
  have hfin : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = n := by
    have h1 := Submodule.finrank_add_finrank_orthogonal V
    simpa [finrank_euclideanSpace_fin] using h1
  set d := Module.finrank ℝ Vᗮ
  have hd : n / 2 ≤ d := by omega
  have hmp_proj : MeasurePreserving Vᗮ.orthogonalProjectionOnto
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussian Vᗮ) := by
    have h1 := stdGaussian_orthogonalDecomposition V
    have h2 : (stdGaussian (EuclideanSpace ℝ (Fin n))).map Vᗮ.orthogonalProjectionOnto =
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
          (fun x => (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x))).map Prod.snd := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    refine ⟨by fun_prop, ?_⟩
    rw [h2, h1, Measure.map_snd_prod, measure_univ, one_smul]
  let b := stdOrthonormalBasis ℝ Vᗮ
  have hstd : stdGaussian Vᗮ =
      (Measure.pi fun _ : Fin d => γ).map (fun c => ∑ j : Fin d, c j • b j) :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hmeas_set : MeasurableSet {y : Vᗮ | ‖y‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} :=
    measurableSet_le (by fun_prop) measurable_const
  have hstep1 : stdGaussian (EuclideanSpace ℝ (Fin n))
      {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} =
      (stdGaussian Vᗮ) {y : Vᗮ | ‖y‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} := by
    exact hmp_proj.measure_preimage hmeas_set.nullMeasurableSet
  rw [hstep1, hstd, Measure.map_apply (by fun_prop) hmeas_set]
  have hsub : (fun c : Fin d → ℝ => ∑ j : Fin d, c j • b j) ⁻¹'
        {y : Vᗮ | ‖y‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} ⊆
      {c : Fin d → ℝ | ∑ j : Fin d, (c j) ^ 2 ≤ (d : ℝ) / 16} := by
    intro c hc
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hc ⊢
    have hnorm_sq : ‖∑ j : Fin d, c j • b j‖ ^ 2 = ∑ j : Fin d, (c j) ^ 2 := by
      have h1 := b.repr.norm_map (∑ j : Fin d, c j • b j)
      rw [← h1, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b.repr_apply_apply, inner_sum]
      simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    have hsq : ‖∑ j : Fin d, c j • b j‖ ^ 2 ≤ (n : ℝ) / 36 := by
      calc ‖∑ j : Fin d, c j • b j‖ ^ 2
          ≤ ((1 / 6 : ℝ) * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = (1 / 36 : ℝ) * (√(n : ℝ)) ^ 2 := by ring
        _ = (n : ℝ) / 36 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [← hnorm_sq]
    have hd_real : (n : ℝ) / 36 ≤ (d : ℝ) / 16 := by
      have hdiv : 4 * (n / 2) ≥ 2 * n - 2 := by omega
      have h4 : 4 * n ≤ 9 * (n / 2) := by omega
      have hcast : (4 : ℝ) * (n : ℝ) ≤ (9 : ℝ) * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h4
      have hd_cast : ((n / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    linarith
  exact (measure_mono hsub).trans ((prob_sum_sq_le d).trans
    (pow_le_pow_right_of_le_one'
      (show (1 / 2 : ℝ≥0∞) ≤ 1 by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)) hd))

set_option maxHeartbeats 800000 in
lemma measurable_orthoNorm_pair (n l : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin l → EuclideanSpace ℝ (Fin n)) =>
      ‖(Submodule.span ℝ (Set.range p.2))ᗮ.orthogonalProjectionOnto p.1‖) := by
  have heq : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin l → EuclideanSpace ℝ (Fin n)),
      ‖(Submodule.span ℝ (Set.range p.2))ᗮ.orthogonalProjectionOnto p.1‖ =
      ⨅ c : Fin l → ℚ, ‖p.1 - ∑ j : Fin l, (c j : ℝ) • p.2 j‖ := by
    intro ⟨x, y⟩
    set V := Submodule.span ℝ (Set.range y)
    have hdist : ‖Vᗮ.orthogonalProjectionOnto x‖ = Metric.infDist x V := by
      have h1 : ‖x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n))‖ =
          Metric.infDist x V := by
        have hmem : (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) ∈ V :=
          (V.orthogonalProjectionOnto x).2
        have hmin : ∀ v ∈ V, ‖x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n))‖ ≤ ‖x - v‖ := by
          intro v hv
          have hsub : x - v = (x - V.orthogonalProjectionOnto x) + (V.orthogonalProjectionOnto x - v) := by abel
          rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real]
          have horth : ⟪x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)),
              (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) - v⟫ = 0 := by
            have hx_orth : x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) ∈ Vᗮ := by
              have hdecomp := V.orthogonalDecomposition.symm_apply_apply x
              have hsum : (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) +
                  (Vᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) = x := by
                simpa using hdecomp
              have hdiff : x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) =
                  (Vᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) :=
                (eq_sub_of_add_eq' hsum).symm
              rw [hdiff]
              exact (Vᗮ.orthogonalProjectionOnto x).2
            rw [real_inner_comm]
            exact hx_orth _ (V.sub_mem hmem hv)
          rw [horth]
          nlinarith [sq_nonneg ‖(V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) - v‖]
        refine le_antisymm ?_ ?_
        · exact (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv => by
            simpa [dist_eq_norm] using hmin v hv
        · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
      have hdecomp := V.orthogonalDecomposition.symm_apply_apply x
      have hsum : (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) +
          (Vᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) = x := by
        simpa using hdecomp
      have hdiff : x - (V.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) =
          (Vᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) :=
        (eq_sub_of_add_eq' hsum).symm
      rw [← h1, hdiff]
      rfl
    refine hdist.trans ?_
    have hbdd : BddBelow (Set.range fun c : Fin l → ℚ => ‖x - ∑ j : Fin l, (c j : ℝ) • y j‖) :=
      ⟨0, fun _ ⟨_, hc⟩ => hc ▸ norm_nonneg _⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun c => ?_
      have hmem : ∑ j : Fin l, (c j : ℝ) • y j ∈ V :=
        Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩)
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmem
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨v, hv, hdist_v⟩ := (Metric.infDist_lt_iff ⟨0, V.zero_mem⟩).mp
        (show Metric.infDist x V < Metric.infDist x V + ε / 2 by linarith)
      rw [SetLike.mem_coe] at hv
      dsimp [V] at hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨a, rfl⟩
      have hex : ∀ j : Fin l, ∃ q : ℚ, |a j - (q : ℝ)| * ‖y j‖ < ε / (2 * (l + 1)) := by
        intro j
        by_cases hy : ‖y j‖ = 0
        · exact ⟨0, by rw [hy, mul_zero]; positivity⟩
        · have hypos : 0 < ‖y j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a j - ε / (2 * (l + 1) * ‖y j‖) < a j + ε / (2 * (l + 1) * ‖y j‖) by
            have : 0 < ε / (2 * (l + 1) * ‖y j‖) := by positivity
            linarith)
          refine ⟨q, ?_⟩
          have habs : |a j - (q : ℝ)| < ε / (2 * (l + 1) * ‖y j‖) := by
            rw [abs_lt]; constructor <;> linarith
          calc |a j - (q : ℝ)| * ‖y j‖
              < (ε / (2 * (l + 1) * ‖y j‖)) * ‖y j‖ := mul_lt_mul_of_pos_right habs hypos
            _ = ε / (2 * (l + 1)) := by field_simp
      choose c hc using hex
      have hle : ⨅ q : Fin l → ℚ, ‖x - ∑ j : Fin l, (q j : ℝ) • y j‖ ≤
          ‖x - ∑ j : Fin l, (c j : ℝ) • y j‖ := ciInf_le hbdd c
      have htri : ‖x - ∑ j : Fin l, (c j : ℝ) • y j‖ ≤
          ‖x - ∑ j : Fin l, a j • y j‖ + ‖∑ j : Fin l, (a j - (c j : ℝ)) • y j‖ := by
        have h1 : x - ∑ j : Fin l, (c j : ℝ) • y j =
            (x - ∑ j : Fin l, a j • y j) + ∑ j : Fin l, (a j - (c j : ℝ)) • y j := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]
          abel
        rw [h1]
        exact norm_add_le _ _
      have hsum_err : ‖∑ j : Fin l, (a j - (c j : ℝ)) • y j‖ ≤ ε / 2 := by
        calc ‖∑ j : Fin l, (a j - (c j : ℝ)) • y j‖
            ≤ ∑ j : Fin l, ‖(a j - (c j : ℝ)) • y j‖ := norm_sum_le _ _
          _ = ∑ j : Fin l, |a j - (c j : ℝ)| * ‖y j‖ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ _j : Fin l, (ε / (2 * (l + 1))) := Finset.sum_le_sum fun j _ => (hc j).le
          _ = (l : ℝ) * (ε / (2 * (l + 1))) := by simp
          _ ≤ ε / 2 := by
              have hl1 : (0 : ℝ) < l + 1 := by positivity
              rw [show (l : ℝ) * (ε / (2 * ((l : ℝ) + 1))) = ((l : ℝ) / ((l : ℝ) + 1)) * (ε / 2) by field_simp]
              have hfrac : (l : ℝ) / ((l : ℝ) + 1) ≤ 1 := by
                rw [div_le_one hl1]; linarith
              nlinarith
      rw [dist_eq_norm] at hdist_v
      linarith
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin l → EuclideanSpace ℝ (Fin n)) =>
      ⨅ c : Fin l → ℚ, ‖p.1 - ∑ j : Fin l, (c j : ℝ) • p.2 j‖) :=
    Measurable.iInf fun c => by fun_prop
  exact (funext heq).symm ▸ hmeas

lemma measurable_orthoNorm {n l : ℕ} (i : Fin l) :
    Measurable (fun rows : Fin l → EuclideanSpace ℝ (Fin n) => orthoNorm rows i) := by
  have h : (fun rows : Fin l → EuclideanSpace ℝ (Fin n) => orthoNorm rows i) =
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin i.val → EuclideanSpace ℝ (Fin n)) =>
        ‖(Submodule.span ℝ (Set.range p.2))ᗮ.orthogonalProjectionOnto p.1‖) ∘
      (fun rows => (rows i, fun j : Fin i.val => rows ⟨j.val, lt_trans j.isLt i.isLt⟩)) := rfl
  rw [h]
  exact (measurable_orthoNorm_pair n i.val).comp (by fun_prop)

lemma lintegral_bad_rows_le {n l : ℕ} (hn : 8 ≤ n) (hl : l ≤ n / 2) :
    ∫⁻ rows : Fin l → EuclideanSpace ℝ (Fin n),
      ∏ i : Fin l,
        (if orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ)
         then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)
      ∂(Measure.pi fun _ : Fin l => stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (2 : ℝ≥0∞) ^ l := by
  induction l with
  | zero =>
    simp [Measure.pi_empty_univ]
  | succ l ih =>
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (l + 1) => stdGaussian (EuclideanSpace ℝ (Fin n))) (Fin.last l)).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hfun : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin l → EuclideanSpace ℝ (Fin n)),
        (∏ i : Fin (l + 1),
          (if orthoNorm (MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (l + 1) => EuclideanSpace ℝ (Fin n)) (Fin.last l) |>.symm p) i ≤
              (1 / 6 : ℝ) * √(n : ℝ)
           then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)) =
        (∏ i : Fin l,
          (if orthoNorm p.2 i ≤ (1 / 6 : ℝ) * √(n : ℝ)
           then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)) *
        (if ‖(Submodule.span ℝ (Set.range p.2))ᗮ.orthogonalProjectionOnto p.1‖ ≤
            (1 / 6 : ℝ) * √(n : ℝ)
         then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1) := by
      intro p
      rw [Fin.prod_univ_castSucc]
      set rows := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (l + 1) => EuclideanSpace ℝ (Fin n)) (Fin.last l)).symm p
      have hcast : rows ∘ Fin.castSucc = p.2 := by
        ext i
        simp [rows, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
      have hlast : rows (Fin.last l) = p.1 := by
        simp [rows, MeasurableEquiv.piFinSuccAbove_symm_apply]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [orthoNorm_castSucc, hcast]
      · have hlast_eq : orthoNorm rows (Fin.last l) =
            ‖(Submodule.span ℝ (Set.range p.2))ᗮ.orthogonalProjectionOnto p.1‖ := by
          change ‖(Submodule.span ℝ (Set.range (rows ∘ Fin.castSucc)))ᗮ.orthogonalProjectionOnto (rows (Fin.last l))‖ = _
          rw [hlast]
          revert hcast
          generalize rows ∘ Fin.castSucc = q
          rintro rfl
          rfl
        rw [hlast_eq]
    simp_rw [hfun]
    rw [lintegral_prod_symm']
    · have hinner : ∀ y : Fin l → EuclideanSpace ℝ (Fin n),
          ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (∏ i : Fin l, (if orthoNorm y i ≤ (1 / 6 : ℝ) * √(n : ℝ)
              then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)) *
            (if ‖(Submodule.span ℝ (Set.range y))ᗮ.orthogonalProjectionOnto x‖ ≤
                (1 / 6 : ℝ) * √(n : ℝ)
             then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
          (∏ i : Fin l, (if orthoNorm y i ≤ (1 / 6 : ℝ) * √(n : ℝ)
            then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)) * 2 := by
        intro y
        rw [lintegral_const_mul'']
        · gcongr
          set V := Submodule.span ℝ (Set.range y)
          have hfinV : Module.finrank ℝ V ≤ n / 2 := by
            have h1 : Module.finrank ℝ V ≤ Fintype.card (Fin l) :=
              (finrank_span_le_card (Set.range y)).trans (by
                rw [Set.toFinset_card]
                exact Fintype.card_range_le y)
            rw [Fintype.card_fin] at h1
            omega
          have hmeas_bad : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
              ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} :=
            measurableSet_le (by fun_prop) measurable_const
          have hrewrite : ∀ x : EuclideanSpace ℝ (Fin n),
              (if ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)
               then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1) =
              1 + Set.indicator {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)}
                (fun _ => (2 : ℝ≥0∞) ^ (n / 4)) x := by
            intro x
            by_cases hx : ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)
            · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} from hx)]
            · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} from hx), add_zero]
          simp_rw [hrewrite]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const hmeas_bad]
          have hprob := prob_orthoNorm_le' hn V hfinV
          have hprod_le : (2 : ℝ≥0∞) ^ (n / 4) *
              stdGaussian (EuclideanSpace ℝ (Fin n))
                {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)} ≤ 1 := by
            calc (2 : ℝ≥0∞) ^ (n / 4) *
                  stdGaussian (EuclideanSpace ℝ (Fin n))
                    {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)}
                ≤ (2 : ℝ≥0∞) ^ (n / 4) * (1 / 2 : ℝ≥0∞) ^ (n / 2) := by gcongr
              _ ≤ (2 : ℝ≥0∞) ^ (n / 4) * (1 / 2 : ℝ≥0∞) ^ (n / 4) :=
                  mul_le_mul' le_rfl (pow_le_pow_right_of_le_one'
                    (show (1 / 2 : ℝ≥0∞) ≤ 1 by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num))
                    (by omega))
              _ = ((2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) ^ (n / 4) := (mul_pow _ _ _).symm
              _ = 1 := by
                  rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
          calc (1 : ℝ≥0∞) + (2 : ℝ≥0∞) ^ (n / 4) *
                stdGaussian (EuclideanSpace ℝ (Fin n))
                  {x | ‖Vᗮ.orthogonalProjectionOnto x‖ ≤ (1 / 6 : ℝ) * √(n : ℝ)}
              ≤ 1 + 1 := add_le_add le_rfl hprod_le
            _ = 2 := by norm_num
        · exact (measurable_const.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const).aemeasurable
      calc ∫⁻ y, ∫⁻ x, _ ∂_ ∂_
          ≤ ∫⁻ y, (∏ i : Fin l, (if orthoNorm y i ≤ (1 / 6 : ℝ) * √(n : ℝ)
              then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)) * 2
            ∂(Measure.pi fun _ : Fin l => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
            lintegral_mono hinner
        _ = (∫⁻ y, ∏ i : Fin l, (if orthoNorm y i ≤ (1 / 6 : ℝ) * √(n : ℝ)
              then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)
            ∂(Measure.pi fun _ : Fin l => stdGaussian (EuclideanSpace ℝ (Fin n)))) * 2 := by
            rw [lintegral_mul_const' _ _ (by norm_num)]
        _ ≤ (2 : ℝ≥0∞) ^ l * 2 := by gcongr; exact ih (by omega)
        _ = (2 : ℝ≥0∞) ^ (l + 1) := by rw [pow_succ]
    · refine Measurable.mul ?_ ?_
      · refine Finset.measurable_prod Finset.univ fun i _ => ?_
        exact Measurable.ite
          (measurableSet_le ((measurable_orthoNorm i).comp measurable_snd) measurable_const)
          measurable_const measurable_const
      · exact Measurable.ite
          (measurableSet_le (measurable_orthoNorm_pair n l) measurable_const)
          measurable_const measurable_const

lemma lintegral_tilted_col_le {n l : ℕ} (hn : 0 < n) (L : ℝ) (hL : 0 < L)
    (rows : Fin l → EuclideanSpace ℝ (Fin n)) :
    let pL := γ.real (Set.Iic (-L))
    let t := min (1 / L) (4 * pL / L)
    let G : Finset (Fin l) := Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i)
    ∫⁻ b : EuclideanSpace ℝ (Fin n),
      ∏ i : Fin l,
        ENNReal.ofReal (if 0 < ⟪rows i, b⟫ then
          (if i ∈ G then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows i, b⟫) else 1)
        else 0)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (ENNReal.ofReal (exp (-t * L / 4))) ^ G.card := by
  intro pL t
  have htilted := lintegral_tilted_γ L hL
  have ht : 0 < t := htilted.1
  induction l with
  | zero =>
    simp [measure_univ]
  | succ l ih =>
    intro G
    set rows' : Fin l → EuclideanSpace ℝ (Fin n) := rows ∘ Fin.castSucc
    set G' : Finset (Fin l) := Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows' i)
    have hcard_split : G.card = G'.card + if Fin.last l ∈ G then 1 else 0 := by
      have h1 : G = (G'.map Fin.castSuccEmb) ∪ (if Fin.last l ∈ G then {Fin.last l} else ∅) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply,
            Fin.castSucc_ne_last, and_false, exists_false, false_or]
          split_ifs with hlast
          · simp [hlast]
          · simp [hlast]
        · intro j
          simp only [Finset.mem_union, Finset.mem_map, Fin.castSuccEmb_apply,
            Fin.castSucc_inj, exists_eq_right]
          have hne : j.castSucc ≠ Fin.last l := Fin.castSucc_ne_last j
          have hmem_iff : j.castSucc ∈ G ↔ j ∈ G' := by
            simp [G, G', orthoNorm_castSucc, rows']
          split_ifs <;> simp [hne, hmem_iff]
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint]
      · simp only [Finset.card_map]
        split_ifs <;> simp
      · split_ifs
        · simp [Finset.disjoint_singleton_right]
        · simp
    -- Split the product into Fin l and Fin.last l
    have hprod_split : ∀ b : EuclideanSpace ℝ (Fin n),
        (∏ i : Fin (l + 1),
          ENNReal.ofReal (if 0 < ⟪rows i, b⟫ then
            (if i ∈ G then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows i, b⟫) else 1)
          else 0)) =
        (∏ i : Fin l,
          ENNReal.ofReal (if 0 < ⟪rows' i, b⟫ then
            (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, b⟫) else 1)
          else 0)) *
        ENNReal.ofReal (if 0 < ⟪rows (Fin.last l), b⟫ then
          (if Fin.last l ∈ G then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows (Fin.last l), b⟫) else 1)
        else 0) := by
      intro b
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hmem_iff : i.castSucc ∈ G ↔ i ∈ G' := by
        simp [G, G', orthoNorm_castSucc, rows']
      simp only [hmem_iff, rows', Function.comp_apply]
    simp_rw [hprod_split]
    by_cases hlast : Fin.last l ∈ G
    · rw [hcard_split, if_pos hlast, pow_succ]
      set V := Submodule.span ℝ (Set.range rows')
      set v := Vᗮ.orthogonalProjectionOnto (rows (Fin.last l))
      have hv_gt : (1 / 6 : ℝ) * √(n : ℝ) < ‖v‖ := by
        simpa [G, orthoNorm, prevSpan_last, rows', V, v] using hlast
      have hv_pos : 0 < ‖v‖ := lt_trans (by positivity) hv_gt
      -- Express integrand in terms of (V.orthogonalProjectionOnto b, Vᗮ.orthogonalProjectionOnto b)
      let F : V → ℝ≥0∞ := fun x =>
        ∏ i : Fin l,
          ENNReal.ofReal (if 0 < ⟪rows' i, (x : EuclideanSpace ℝ (Fin n))⟫ then
            (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, (x : EuclideanSpace ℝ (Fin n))⟫) else 1)
          else 0)
      let H : V × Vᗮ → ℝ≥0∞ := fun p =>
        F p.1 * ENNReal.ofReal (if 0 < ⟪(V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫ + ⟪v, p.2⟫ then
          exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) *
            (⟪(V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)), (p.1 : EuclideanSpace ℝ (Fin n))⟫ + ⟪v, p.2⟫))
        else 0)
      have hdecomp_eq : ∀ b : EuclideanSpace ℝ (Fin n),
          (∏ i : Fin l,
            ENNReal.ofReal (if 0 < ⟪rows' i, b⟫ then
              (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, b⟫) else 1)
            else 0)) *
          ENNReal.ofReal (if 0 < ⟪rows (Fin.last l), b⟫ then
            (if Fin.last l ∈ G then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows (Fin.last l), b⟫) else 1)
          else 0) =
          H (V.orthogonalProjectionOnto b, Vᗮ.orthogonalProjectionOnto b) := by
        intro b
        have hb_sum : (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n)) +
            (Vᗮ.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n)) = b := by
          simpa using V.orthogonalDecomposition.symm_apply_apply b
        have hrow_sum : (V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)) +
            (v : EuclideanSpace ℝ (Fin n)) = rows (Fin.last l) := by
          simpa [v] using V.orthogonalDecomposition.symm_apply_apply (rows (Fin.last l))
        have hF_eq : ∀ i : Fin l, ⟪rows' i, b⟫ = ⟪rows' i, (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ := by
          intro i
          conv_lhs => rw [← hb_sum]
          rw [inner_add_right]
          have horth : ⟪rows' i, (Vᗮ.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
            (Vᗮ.orthogonalProjectionOnto b).2 (rows' i) (Submodule.subset_span ⟨i, rfl⟩)
          rw [horth, add_zero]
        have hlast_eq : ⟪rows (Fin.last l), b⟫ =
            ⟪(V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)), (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ +
            ⟪v, Vᗮ.orthogonalProjectionOnto b⟫ := by
          conv_lhs => rw [← hrow_sum, ← hb_sum]
          rw [inner_add_left, inner_add_right, inner_add_right]
          have h1 : ⟪(V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)),
              (Vᗮ.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
            (Vᗮ.orthogonalProjectionOnto b).2 _ (V.orthogonalProjectionOnto (rows (Fin.last l))).2
          have h2 : ⟪(v : EuclideanSpace ℝ (Fin n)),
              (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
            rw [real_inner_comm]
            exact v.2 _ (V.orthogonalProjectionOnto b).2
          rw [h1, h2, add_zero, zero_add]
          rfl
        simp only [H, F, hlast, if_true, hF_eq, hlast_eq]
      simp_rw [hdecomp_eq]
      have hH_meas : Measurable H := by
        refine Measurable.mul ?_ ?_
        · refine Finset.measurable_prod Finset.univ fun i _ => ?_
          exact ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_lt measurable_const (by fun_prop))
            (by split_ifs <;> fun_prop) measurable_const)
        · exact ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_lt measurable_const (by fun_prop))
            (by fun_prop) measurable_const)
      rw [← lintegral_map hH_meas (by fun_prop), stdGaussian_orthogonalDecomposition V,
        lintegral_prod _ hH_meas.aemeasurable]
      have hinner : ∀ x : V,
          ∫⁻ y : Vᗮ, H (x, y) ∂(stdGaussian Vᗮ) ≤ F x * ENNReal.ofReal (exp (-t * L / 4)) := by
        intro x
        dsimp only [H]
        set μ := ⟪(V.orthogonalProjectionOnto (rows (Fin.last l)) : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫
        have hmeas_y : Measurable (fun y : Vᗮ =>
            ENNReal.ofReal (if 0 < μ + ⟪v, y⟫ then
              exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * (μ + ⟪v, y⟫))
            else 0)) :=
          ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const)
        rw [lintegral_const_mul _ hmeas_y]
        gcongr
        let g : ℝ → ℝ≥0∞ := fun u =>
          ENNReal.ofReal (if 0 < μ + u then
            exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * (μ + u))
          else 0)
        have hg_meas : Measurable g :=
          ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const)
        change ∫⁻ y : Vᗮ, g (⟪v, y⟫) ∂(stdGaussian Vᗮ) ≤ ENNReal.ofReal (exp (-t * L / 4))
        rw [← lintegral_map hg_meas (by fun_prop), stdGaussian_inner_map v,
          lintegral_map hg_meas (by fun_prop)]
        set a := -μ / ‖v‖
        have hle_z : ∀ z : ℝ, g (‖v‖ * z) ≤
            ENNReal.ofReal (if a < z then exp (-t * (z - a)) else 0) := by
          intro z
          dsimp only [g]
          have hiff : 0 < μ + ‖v‖ * z ↔ a < z := by
            dsimp [a]
            rw [div_lt_iff₀ (show 0 < ‖(v : EuclideanSpace ℝ (Fin n))‖ from hv_pos)]
            constructor <;> intro h <;> linarith
          by_cases hz : a < z
          · rw [if_pos (hiff.mpr hz), if_pos hz]
            refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
            have hdiff : μ + ‖v‖ * z = ‖v‖ * (z - a) := by
              dsimp [a]
              rw [mul_sub, mul_div_cancel₀ _ (show ‖(v : EuclideanSpace ℝ (Fin n))‖ ≠ 0 from hv_pos.ne')]
              ring
            rw [hdiff]
            have hza : 0 < z - a := by linarith
            have hrat : 1 ≤ ‖v‖ / ((1 / 6 : ℝ) * √(n : ℝ)) := by
              rw [one_le_div (by positivity)]
              exact hv_gt.le
            have hmul : -(t / ((1 / 6 : ℝ) * √(n : ℝ))) * (‖v‖ * (z - a)) =
                -t * (‖v‖ / ((1 / 6 : ℝ) * √(n : ℝ))) * (z - a) := by ring
            rw [hmul]
            have h1 : t * (z - a) ≤ t * (‖v‖ / ((1 / 6 : ℝ) * √(n : ℝ))) * (z - a) := by
              have := mul_le_mul_of_nonneg_left hrat (mul_pos ht hza).le
              linarith
            linarith
          · rw [if_neg (mt hiff.mp hz), if_neg hz]
        exact (lintegral_mono hle_z).trans (htilted.2 a)
      calc ∫⁻ x : V, ∫⁻ y : Vᗮ, H (x, y) ∂(stdGaussian Vᗮ) ∂(stdGaussian V)
          ≤ ∫⁻ x : V, F x * ENNReal.ofReal (exp (-t * L / 4)) ∂(stdGaussian V) :=
            lintegral_mono hinner
        _ = (∫⁻ x : V, F x ∂(stdGaussian V)) * ENNReal.ofReal (exp (-t * L / 4)) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        _ ≤ (ENNReal.ofReal (exp (-t * L / 4))) ^ G'.card * ENNReal.ofReal (exp (-t * L / 4)) := by
            gcongr
            have hF_meas : Measurable F := by
              refine Finset.measurable_prod Finset.univ fun i _ => ?_
              exact ENNReal.measurable_ofReal.comp (Measurable.ite
                (measurableSet_lt measurable_const (by fun_prop))
                (by split_ifs <;> fun_prop) measurable_const)
            have hmapV : (stdGaussian (EuclideanSpace ℝ (Fin n))).map V.orthogonalProjectionOnto =
                stdGaussian V := by
              have h1 := stdGaussian_orthogonalDecomposition V
              have h2 : (stdGaussian (EuclideanSpace ℝ (Fin n))).map V.orthogonalProjectionOnto =
                  ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
                    (fun x => (V.orthogonalProjectionOnto x, Vᗮ.orthogonalProjectionOnto x))).map Prod.fst := by
                rw [Measure.map_map (by fun_prop) (by fun_prop)]
                rfl
              rw [h2, h1, Measure.map_fst_prod, measure_univ, one_smul]
            rw [← hmapV, lintegral_map hF_meas (by fun_prop)]
            have hF_comp : ∀ b : EuclideanSpace ℝ (Fin n),
                F (V.orthogonalProjectionOnto b) =
                ∏ i : Fin l,
                  ENNReal.ofReal (if 0 < ⟪rows' i, b⟫ then
                    (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, b⟫) else 1)
                  else 0) := by
              intro b
              refine Finset.prod_congr rfl fun i _ => ?_
              have hb_sum : (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n)) +
                  (Vᗮ.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n)) = b := by
                simpa using V.orthogonalDecomposition.symm_apply_apply b
              have hF_eq : ⟪rows' i, b⟫ = ⟪rows' i, (V.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ := by
                conv_lhs => rw [← hb_sum]
                rw [inner_add_right]
                have horth : ⟪rows' i, (Vᗮ.orthogonalProjectionOnto b : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
                  (Vᗮ.orthogonalProjectionOnto b).2 (rows' i) (Submodule.subset_span ⟨i, rfl⟩)
                rw [horth, add_zero]
              rw [hF_eq]
            simp_rw [hF_comp]
            exact ih rows'
    · rw [hcard_split, if_neg hlast, add_zero]
      have hle : ∀ b : EuclideanSpace ℝ (Fin n),
          (∏ i : Fin l,
            ENNReal.ofReal (if 0 < ⟪rows' i, b⟫ then
              (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, b⟫) else 1)
            else 0)) *
          ENNReal.ofReal (if 0 < ⟪rows (Fin.last l), b⟫ then
            (if Fin.last l ∈ G then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows (Fin.last l), b⟫) else 1)
          else 0) ≤
          ∏ i : Fin l,
            ENNReal.ofReal (if 0 < ⟪rows' i, b⟫ then
              (if i ∈ G' then exp (-(t / ((1 / 6 : ℝ) * √(n : ℝ))) * ⟪rows' i, b⟫) else 1)
            else 0) := by
        intro b
        rw [if_neg hlast]
        have hfac : ENNReal.ofReal (if 0 < ⟪rows (Fin.last l), b⟫ then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> simp
        exact mul_le_of_le_one_right' hfac
      exact (lintegral_mono hle).trans (ih rows')

lemma measurePreserving_rowSum_norm {m n : ℕ} (hm : 0 < m) :
    MeasurePreserving (fun (A : (Fin m × Fin n) → ℝ) (t : Fin n) =>
      (√(m : ℝ))⁻¹ * ∑ i : Fin m, A (i, t))
      (matrixLaw m n) (Measure.pi fun _ : Fin n => γ) := by
  have h1 := measurePreserving_col_curry (ι₁ := Fin m) (ι₂ := Fin n) γ
  let f : (Fin m → ℝ) → ℝ := fun v => (√(m : ℝ))⁻¹ * ∑ i : Fin m, v i
  have hf : MeasurePreserving f (Measure.pi fun _ : Fin m => γ) γ := by
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => (√(m : ℝ))⁻¹)
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), one_pow, EuclideanSpace.norm_sq_eq]
      simp only [u, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    have hf_eq : f = (fun y : EuclideanSpace ℝ (Fin m) => ⟪u, y⟫) ∘ WithLp.toLp 2 := by
      ext v
      simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u, f,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨by fun_prop, ?_⟩
    rw [hf_eq, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      stdGaussian_inner_map u, hu_norm]
    simp [Measure.map_id']
  have h2 := measurePreserving_pi (fun _ : Fin n => Measure.pi fun _ : Fin m => γ)
    (fun _ : Fin n => γ) (fun _ => hf)
  unfold matrixLaw
  exact h2.comp h1

lemma measurePreserving_colSum_norm {n k : ℕ} (hk : 0 < k) :
    MeasurePreserving (fun (B : (Fin n × Fin k) → ℝ) (t : Fin n) =>
      (√(k : ℝ))⁻¹ * ∑ j : Fin k, B (t, j))
      (matrixLaw n k) (Measure.pi fun _ : Fin n => γ) := by
  have h1 := measurePreserving_curry (ι₁ := Fin n) (ι₂ := Fin k) γ
  let f : (Fin k → ℝ) → ℝ := fun v => (√(k : ℝ))⁻¹ * ∑ j : Fin k, v j
  have hf : MeasurePreserving f (Measure.pi fun _ : Fin k => γ) γ := by
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k => (√(k : ℝ))⁻¹)
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), one_pow, EuclideanSpace.norm_sq_eq]
      simp only [u, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    have hf_eq : f = (fun y : EuclideanSpace ℝ (Fin k) => ⟪u, y⟫) ∘ WithLp.toLp 2 := by
      ext v
      simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u, f,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨by fun_prop, ?_⟩
    rw [hf_eq, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      stdGaussian_inner_map u, hu_norm]
    simp [Measure.map_id']
  have h2 := measurePreserving_pi (fun _ : Fin n => Measure.pi fun _ : Fin k => γ)
    (fun _ : Fin n => γ) (fun _ => hf)
  unfold matrixLaw
  exact h2.comp h1

lemma orthantProbability_le {m n k : ℕ} (hm : 0 < m) (hn : 8 ≤ n) (hk : 0 < k)
    (M : ℝ) (hM : 0 < M) :
    let r := min m (n / 2)
    let L := 48 * M
    let pL := γ.real (Set.Iic (-L))
    let t := min (1 / L) (4 * pL / L)
    orthantProbability m n k ≤
      ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) +
      exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ)) +
      exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
        (2 / √3) ^ n := by
  intro r L pL t
  have hr_le_m : r ≤ m := Nat.min_le_left _ _
  have hr_le_n2 : r ≤ n / 2 := Nat.min_le_right _ _
  have hL : 0 < L := by positivity
  have htilted := lintegral_tilted_γ L hL
  have ht : 0 < t := htilted.1
  let rowMap : ((Fin m × Fin n) → ℝ) → (Fin r → EuclideanSpace ℝ (Fin n)) :=
    fun A i => WithLp.toLp 2 (fun t => A (Fin.castLE hr_le_m i, t))
  have hmp_rowMap : MeasurePreserving rowMap (matrixLaw m n)
      (Measure.pi fun _ : Fin r => stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have h1 := measurePreserving_curry (ι₁ := Fin m) (ι₂ := Fin n) γ
    have h2 : MeasurePreserving (fun (f : Fin m → Fin n → ℝ) (i : Fin r) => f (Fin.castLE hr_le_m i))
        (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => γ)
        (Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin n => γ) := by
      have hmeas : Measurable (fun (f : Fin m → Fin n → ℝ) (i : Fin r) => f (Fin.castLE hr_le_m i)) := by
        fun_prop
      refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
      rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
      let S : Fin m → Set (Fin n → ℝ) := fun i =>
        if h : i.val < r then s ⟨i.val, h⟩ else Set.univ
      have hpre : (fun (f : Fin m → Fin n → ℝ) (i : Fin r) => f (Fin.castLE hr_le_m i)) ⁻¹'
          Set.univ.pi s = Set.univ.pi S := by
        ext f
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S]
        constructor
        · intro hf i
          split_ifs with hi
          · exact hf ⟨i.val, hi⟩
          · trivial
        · intro hf i
          have := hf (Fin.castLE hr_le_m i)
          simpa [i.isLt] using this
      rw [hpre, Measure.pi_pi]
      let f_emb : Fin r → Fin m := Fin.castLE hr_le_m
      have hinj : Function.Injective f_emb := Fin.castLE_injective hr_le_m
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f_emb))]
      · rw [Finset.prod_image (fun i _ j _ h => hinj h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [f_emb, S, i.isLt]
      · intro i _ hi
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hi
        have hnot : ¬ i.val < r := by
          intro hlt
          exact hi ⟨i.val, hlt⟩ (Fin.ext rfl)
        simp [S, hnot]
    have h3 : MeasurePreserving (fun (g : Fin r → Fin n → ℝ) (i : Fin r) => WithLp.toLp 2 (g i))
        (Measure.pi fun _ : Fin r => Measure.pi fun _ : Fin n => γ)
        (Measure.pi fun _ : Fin r => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    exact (h3.comp h2).comp h1
  let G : ((Fin m × Fin n) → ℝ) → Finset (Fin r) :=
    fun A => Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm (rowMap A) i)
  let E_pos : Set (((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ)) :=
    {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)}
  let E1 : Set (((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ)) :=
    {Z | (G Z.1).card < r / 2}
  let E2 : Set (((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ)) :=
    {Z | r / 2 ≤ (G Z.1).card ∧ Z ∈ E_pos ∧
      ∑ i ∈ G Z.1, ∑ j : Fin k, ∑ t : Fin n, Z.1 (Fin.castLE hr_le_m i, t) * Z.2 (t, j) ≤
        M * ((G Z.1).card : ℝ) * (k : ℝ) * √(n : ℝ)}
  let E3 : Set (((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ)) :=
    {Z | M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) * √(n : ℝ) ≤
      ∑ i : Fin m, ∑ j : Fin k, ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)}
  have hcov : E_pos ⊆ E1 ∪ E2 ∪ E3 := by
    intro Z hZ
    by_cases hG : (G Z.1).card < r / 2
    · exact Or.inl (Or.inl hG)
    · push_neg at hG
      by_cases hsum : ∑ i ∈ G Z.1, ∑ j : Fin k, ∑ t : Fin n,
          Z.1 (Fin.castLE hr_le_m i, t) * Z.2 (t, j) ≤
          M * ((G Z.1).card : ℝ) * (k : ℝ) * √(n : ℝ)
      · exact Or.inl (Or.inr ⟨hG, hZ, hsum⟩)
      · push_neg at hsum
        right
        have hG_cast : ((r / 2 : ℕ) : ℝ) ≤ ((G Z.1).card : ℝ) := by exact_mod_cast hG
        have h1 : M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) * √(n : ℝ) ≤
            M * ((G Z.1).card : ℝ) * (k : ℝ) * √(n : ℝ) := by gcongr
        have h2 : ∑ i ∈ G Z.1, ∑ j : Fin k, ∑ t : Fin n,
              Z.1 (Fin.castLE hr_le_m i, t) * Z.2 (t, j) ≤
            ∑ i : Fin m, ∑ j : Fin k, ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j) := by
          have hinj : Function.Injective (Fin.castLE hr_le_m) := Fin.castLE_injective hr_le_m
          rw [← Finset.sum_image (f := fun i : Fin m => ∑ j : Fin k, ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j))
            (g := Fin.castLE hr_le_m) (fun a _ b _ h => hinj h)]
          refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
          exact Finset.sum_nonneg fun j _ => (hZ i j).le
        simp only [E3, Set.mem_setOf_eq]
        linarith
  set μ := (matrixLaw m n).prod (matrixLaw n k)
  -- Bound 1: μ E1 ≤ 2^r / 2^((n/4)*(r - r/2))
  have hE1 : μ E1 ≤ ENNReal.ofReal ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) := by
    have hE1_prod : E1 = {A : (Fin m × Fin n) → ℝ | (G A).card < r / 2} ×ˢ Set.univ := by
      ext Z; simp [E1]
    rw [hE1_prod, Measure.prod_prod, measure_univ, mul_one]
    let S_bad : Set (Fin r → EuclideanSpace ℝ (Fin n)) :=
      {rows | (Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i)).card < r / 2}
    have hpre : {A : (Fin m × Fin n) → ℝ | (G A).card < r / 2} = rowMap ⁻¹' S_bad := rfl
    have hS_bad_meas : MeasurableSet S_bad := by
      have hsub : S_bad = ⋃ s : {s : Finset (Fin r) // s.card < r / 2},
          (⋂ i ∈ s.1, {rows | (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i}) ∩
          (⋂ i ∈ s.1ᶜ, {rows | orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ)}) := by
        ext rows
        simp only [S_bad, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_compl, Subtype.exists]
        constructor
        · intro h
          refine ⟨Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i), h, ?_, ?_⟩
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
        · rintro ⟨s, hs, h1, h2⟩
          have heq : Finset.univ.filter (fun i => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i) = s := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi
              by_contra hns
              exact not_lt.mpr (h2 i hns) hi
            · exact h1 i
          rw [heq]; exact hs
      rw [hsub]
      refine MeasurableSet.iUnion fun s => MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
        exact measurableSet_lt measurable_const (measurable_orthoNorm i)
      · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
        exact measurableSet_le (measurable_orthoNorm i) measurable_const
    rw [hpre, hmp_rowMap.measure_preimage hS_bad_meas.nullMeasurableSet]
    set νr := Measure.pi fun _ : Fin r => stdGaussian (EuclideanSpace ℝ (Fin n))
    let F : (Fin r → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun rows =>
      ∏ i : Fin r, (if orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ)
        then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1)
    have hF_meas : Measurable F := by
      refine Finset.measurable_prod Finset.univ fun i _ => ?_
      exact Measurable.ite (measurableSet_le (measurable_orthoNorm i) measurable_const)
        measurable_const measurable_const
    have hsub_markov : S_bad ⊆ {rows | ((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2) ≤ F rows} := by
      intro rows hrows
      set bad := Finset.univ.filter (fun i : Fin r => orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ))
      set good := Finset.univ.filter (fun i : Fin r => (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm rows i)
      have hcompl : bad.card + good.card = r := by
        have hdisj : Disjoint bad good := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2; linarith
        have hunion : bad ∪ good = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, bad, good]
          exact le_or_gt _ _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hgood_lt : good.card < r / 2 := hrows
      have hbad_ge : r - r / 2 ≤ bad.card := by omega
      have hprod_ge : ((2 : ℝ≥0∞) ^ (n / 4)) ^ bad.card ≤ F rows := by
        calc ((2 : ℝ≥0∞) ^ (n / 4)) ^ bad.card
            = ∏ _i ∈ bad, (2 : ℝ≥0∞) ^ (n / 4) := by rw [Finset.prod_const]
          _ ≤ ∏ i ∈ bad, (if orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ)
                then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1) := by
              refine Finset.prod_le_prod' fun i hi => ?_
              rw [if_pos (Finset.mem_filter.mp hi).2]
              exact le_add_self
          _ ≤ ∏ i : Fin r, (if orthoNorm rows i ≤ (1 / 6 : ℝ) * √(n : ℝ)
                then 1 + (2 : ℝ≥0∞) ^ (n / 4) else 1) := by
              refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) fun i _ _ => ?_
              split_ifs
              · exact le_self_add
              · exact le_rfl
      have hpow_mono : ((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2) ≤ ((2 : ℝ≥0∞) ^ (n / 4)) ^ bad.card := by
        refine pow_le_pow_right' ?_ hbad_ge
        exact one_le_pow₀ (by norm_num)
      exact hpow_mono.trans hprod_ge
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := νr) hF_meas.aemeasurable
      (((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2))
    have hne0 : ((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2) ≠ 0 := by positivity
    have hnetop : ((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2) ≠ ⊤ := by
      refine ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
    calc νr S_bad
        ≤ νr {rows | ((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2) ≤ F rows} := measure_mono hsub_markov
      _ ≤ (((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2))⁻¹ * ∫⁻ rows, F rows ∂νr := by
          rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
          exact hmarkov
      _ ≤ (((2 : ℝ≥0∞) ^ (n / 4)) ^ (r - r / 2))⁻¹ * (2 : ℝ≥0∞) ^ r := by
          gcongr
          exact lintegral_bad_rows_le hn hr_le_n2
      _ = ENNReal.ofReal ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) := by
          rw [← pow_mul, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity)]
          simp [ENNReal.ofReal_pow]
  -- Bound 2: μ E2 ≤ exp (-6 * t * M * (r/2) * k)
  have hE2 : μ E2 ≤ ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) := by
    have hE2_meas : MeasurableSet E2 := by
      have hG_meas : ∀ s : Finset (Fin r), MeasurableSet {A : (Fin m × Fin n) → ℝ | G A = s} := by
        intro s
        have heq : {A : (Fin m × Fin n) → ℝ | G A = s} =
            (⋂ i ∈ s, {A | (1 / 6 : ℝ) * √(n : ℝ) < orthoNorm (rowMap A) i}) ∩
            (⋂ i ∈ sᶜ, {A | orthoNorm (rowMap A) i ≤ (1 / 6 : ℝ) * √(n : ℝ)}) := by
          ext A
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
          constructor
          · intro h
            subst h
            constructor
            · intro i hi; exact (Finset.mem_filter.mp hi).2
            · intro i hi; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
          · rintro ⟨h1, h2⟩
            ext i
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi; by_contra hns; exact not_lt.mpr (h2 i hns) hi
            · exact h1 i
        rw [heq]
        refine MeasurableSet.inter ?_ ?_
        · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
          exact measurableSet_lt measurable_const ((measurable_orthoNorm i).comp hmp_rowMap.measurable)
        · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
          exact measurableSet_le ((measurable_orthoNorm i).comp hmp_rowMap.measurable) measurable_const
      have hE2_union : E2 = ⋃ s : {s : Finset (Fin r) // r / 2 ≤ s.card},
          ({Z | G Z.1 = s.1} ∩ E_pos ∩
            {Z | ∑ i ∈ s.1, ∑ j : Fin k, ∑ t : Fin n, Z.1 (Fin.castLE hr_le_m i, t) * Z.2 (t, j) ≤
              M * (s.1.card : ℝ) * (k : ℝ) * √(n : ℝ)}) := by
        ext Z
        simp only [E2, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨G Z.1, h1, ⟨rfl, h2⟩, h3⟩
        · rintro ⟨s, hs, ⟨rfl, h2⟩, h3⟩
          exact ⟨hs, h2, h3⟩
      rw [hE2_union]
      refine MeasurableSet.iUnion fun s => MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
      · exact (hG_meas s.1).preimage measurable_fst
      · have hEpos_eq : E_pos = ⋂ (i : Fin m) (j : Fin k),
            {Z | 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} := by
          ext Z; simp [E_pos]
        rw [hEpos_eq]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          measurableSet_lt measurable_const (by fun_prop)
      · exact measurableSet_le (by fun_prop) measurable_const
    rw [Measure.prod_apply hE2_meas]
    have hslice : ∀ A : (Fin m × Fin n) → ℝ,
        (matrixLaw n k) (Prod.mk A ⁻¹' E2) ≤
          ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) := by
      intro A
      by_cases hG : r / 2 ≤ (G A).card
      · -- Map matrixLaw n k to (Fin k → EuclideanSpace ℝ (Fin n))
        let colMap : ((Fin n × Fin k) → ℝ) → (Fin k → EuclideanSpace ℝ (Fin n)) :=
          fun B j => WithLp.toLp 2 (fun t => B (t, j))
        have hmp_colMap : MeasurePreserving colMap (matrixLaw n k)
            (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))) := by
          have h1 := measurePreserving_col_curry (ι₁ := Fin n) (ι₂ := Fin k) γ
          have h2 : MeasurePreserving (fun (g : Fin k → Fin n → ℝ) (j : Fin k) => WithLp.toLp 2 (g j))
              (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => γ)
              (Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
            measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
          exact h2.comp h1
        set c := t / ((1 / 6 : ℝ) * √(n : ℝ))
        have hc_pos : 0 < c := by positivity
        let f_col : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun b =>
          ∏ i : Fin r,
            ENNReal.ofReal (if 0 < ⟪rowMap A i, b⟫ then
              (if i ∈ G A then exp (-c * ⟪rowMap A i, b⟫) else 1)
            else 0)
        have hf_col_meas : Measurable f_col := by
          refine Finset.measurable_prod Finset.univ fun i _ => ?_
          exact ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_lt measurable_const (by fun_prop))
            (by split_ifs <;> fun_prop) measurable_const)
        let F_B : ((Fin n × Fin k) → ℝ) → ℝ≥0∞ := fun B => ∏ j : Fin k, f_col (colMap B j)
        have hF_B_meas : Measurable F_B :=
          Finset.measurable_prod Finset.univ fun j _ =>
            hf_col_meas.comp ((measurable_pi_apply j).comp hmp_colMap.measurable)
        have hsub_B : Prod.mk A ⁻¹' E2 ⊆
            {B | ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))) ≤ F_B B} := by
          intro B hB
          rcases hB with ⟨_, hpos, hsum⟩
          have hF_eq : F_B B = ENNReal.ofReal (exp (-c *
              ∑ i ∈ G A, ∑ j : Fin k, ∑ t : Fin n, A (Fin.castLE hr_le_m i, t) * B (t, j))) := by
            have hcol_eq : ∀ j : Fin k, f_col (colMap B j) =
                ENNReal.ofReal (exp (-c * ∑ i ∈ G A, ∑ t : Fin n, A (Fin.castLE hr_le_m i, t) * B (t, j))) := by
              intro j
              have hinner_eq : ∀ i : Fin r, ⟪rowMap A i, colMap B j⟫ =
                  ∑ t : Fin n, A (Fin.castLE hr_le_m i, t) * B (t, j) := by
                intro i
                simp [rowMap, colMap, PiLp.inner_apply, mul_comm]
              have hprod : ∀ i : Fin r,
                  ENNReal.ofReal (if 0 < ⟪rowMap A i, colMap B j⟫ then
                    (if i ∈ G A then exp (-c * ⟪rowMap A i, colMap B j⟫) else 1) else 0) =
                  ENNReal.ofReal (if i ∈ G A then exp (-c * ∑ t : Fin n, A (Fin.castLE hr_le_m i, t) * B (t, j)) else 1) := by
                intro i
                rw [hinner_eq i, if_pos (hpos (Fin.castLE hr_le_m i) j)]
              simp_rw [f_col, hprod]
              rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> positivity)]
              congr 1
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← exp_sum, ← Finset.mul_sum,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp_rw [F_B, hcol_eq]
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
            congr 1
            rw [← exp_sum, ← Finset.mul_sum, Finset.sum_comm]
          simp only [Set.mem_setOf_eq]
          rw [hF_eq]
          exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith))
        have hlint_B : ∫⁻ B, F_B B ∂(matrixLaw n k) ≤
            (ENNReal.ofReal (exp (-t * L / 4))) ^ ((G A).card * k) := by
          have h1 : ∫⁻ B, F_B B ∂(matrixLaw n k) =
              ∫⁻ cols : Fin k → EuclideanSpace ℝ (Fin n), ∏ j : Fin k, f_col (cols j)
                ∂(Measure.pi fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin n))) :=
            hmp_colMap.lintegral_comp (Finset.measurable_prod Finset.univ fun j _ =>
              hf_col_meas.comp (measurable_pi_apply j))
          rw [h1, lintegral_fin_prod_eq_pow hf_col_meas, pow_mul]
          exact pow_le_pow_left' (lintegral_tilted_col_le (by omega) L hL (rowMap A)) k
        have hmarkov := mul_meas_ge_le_lintegral₀ (μ := matrixLaw n k) hF_B_meas.aemeasurable
          (ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))))
        have hne0 : ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))) ≠ 0 := by
          simp [exp_pos]
        have hnetop : ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))) ≠ ⊤ :=
          ENNReal.ofReal_ne_top
        calc (matrixLaw n k) (Prod.mk A ⁻¹' E2)
            ≤ (matrixLaw n k) {B | ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))) ≤ F_B B} :=
              measure_mono hsub_B
          _ ≤ (ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))))⁻¹ *
                ∫⁻ B, F_B B ∂(matrixLaw n k) := by
              rw [← ENNReal.mul_le_mul_iff_right hne0 hnetop, ← mul_assoc (ENNReal.ofReal _),
                ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
              exact hmarkov
          _ ≤ (ENNReal.ofReal (exp (-c * (M * ((G A).card : ℝ) * (k : ℝ) * √(n : ℝ)))))⁻¹ *
                (ENNReal.ofReal (exp (-t * L / 4))) ^ ((G A).card * k) := by gcongr
          _ = ENNReal.ofReal (exp (-6 * t * M * ((G A).card : ℝ) * (k : ℝ))) := by
              rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_inv_of_pos (exp_pos _),
                ← ENNReal.ofReal_mul (by positivity), ← exp_neg, ← Real.exp_nat_mul, ← exp_add]
              congr 2
              have hsqrt_ne : √(n : ℝ) ≠ 0 := by positivity
              push_cast
              dsimp [c, L]
              field_simp
              ring
          _ ≤ ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) := by
              refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
              have hG_cast : ((r / 2 : ℕ) : ℝ) ≤ ((G A).card : ℝ) := by exact_mod_cast hG
              have hmul : 6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) ≤
                  6 * t * M * ((G A).card : ℝ) * (k : ℝ) := by gcongr
              linarith
      · have hempty : Prod.mk A ⁻¹' E2 = ∅ := by
          ext B; simp [E2, hG]
        rw [hempty, measure_empty]
        exact zero_le
    calc ∫⁻ A, (matrixLaw n k) (Prod.mk A ⁻¹' E2) ∂(matrixLaw m n)
        ≤ ∫⁻ _A, ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) ∂(matrixLaw m n) :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) := by
          rw [lintegral_const, measure_univ, mul_one]
  -- Bound 3: μ E3 ≤ exp (-1/2 * M * (r/2) * √(k/m) * √n) * (2 / √3)^n
  have hE3 : μ E3 ≤ ENNReal.ofReal
      (exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
        (2 / √3) ^ n) := by
    let mapX : ((Fin m × Fin n) → ℝ) → (Fin n → ℝ) :=
      fun A t => (√(m : ℝ))⁻¹ * ∑ i : Fin m, A (i, t)
    let mapY : ((Fin n × Fin k) → ℝ) → (Fin n → ℝ) :=
      fun B t => (√(k : ℝ))⁻¹ * ∑ j : Fin k, B (t, j)
    have hmpXY : MeasurePreserving (Prod.map mapX mapY) μ
        ((Measure.pi fun _ : Fin n => γ).prod (Measure.pi fun _ : Fin n => γ)) :=
      (measurePreserving_rowSum_norm hm).prod (measurePreserving_colSum_norm hk)
    set thresh := M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)
    have hE3_eq : E3 = (Prod.map mapX mapY) ⁻¹'
        {p : (Fin n → ℝ) × (Fin n → ℝ) | thresh ≤ ∑ t : Fin n, p.1 t * p.2 t} := by
      ext ⟨A, B⟩
      simp only [E3, Set.mem_setOf_eq, Set.mem_preimage, Prod.map_apply, mapX, mapY]
      have hsum_eq : ∑ t : Fin n, ((√(m : ℝ))⁻¹ * ∑ i : Fin m, A (i, t)) *
            ((√(k : ℝ))⁻¹ * ∑ j : Fin k, B (t, j)) =
          (√(m : ℝ) * √(k : ℝ))⁻¹ *
            ∑ i : Fin m, ∑ j : Fin k, ∑ t : Fin n, A (i, t) * B (t, j) := by
        have h1 : ∑ i : Fin m, ∑ j : Fin k, ∑ t : Fin n, A (i, t) * B (t, j) =
            ∑ t : Fin n, (∑ i : Fin m, A (i, t)) * (∑ j : Fin k, B (t, j)) := by
          calc ∑ i : Fin m, ∑ j : Fin k, ∑ t : Fin n, A (i, t) * B (t, j)
              = ∑ i : Fin m, ∑ t : Fin n, ∑ j : Fin k, A (i, t) * B (t, j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin k, A (i, t) * B (t, j) := Finset.sum_comm
            _ = ∑ t : Fin n, (∑ i : Fin m, A (i, t)) * (∑ j : Fin k, B (t, j)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum_eq]
      have hsqrt_pos : 0 < √(m : ℝ) * √(k : ℝ) := by positivity
      have hthresh_eq : thresh * (√(m : ℝ) * √(k : ℝ)) =
          M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) * √(n : ℝ) := by
        dsimp [thresh]
        rw [Real.sqrt_div (by positivity)]
        have hm0 : √(m : ℝ) ≠ 0 := by positivity
        have hk0 : (√(k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
        field_simp
        nlinarith
      have hiff : thresh ≤ (√(m : ℝ) * √(k : ℝ))⁻¹ * ∑ i, ∑ j, ∑ t, A (i, t) * B (t, j) ↔
          M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) * √(n : ℝ) ≤ ∑ i, ∑ j, ∑ t, A (i, t) * B (t, j) := by
        rw [mul_comm (√(m : ℝ) * √(k : ℝ))⁻¹, le_mul_inv_iff₀ hsqrt_pos, hthresh_eq]
      exact hiff.symm
    rw [hE3_eq, hmpXY.measure_preimage (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet]
    refine (prob_sum_prod_ge n (1 / 2) (by norm_num) (by norm_num) thresh).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt3 : 1 / √(1 - (1 / 2 : ℝ) ^ 2) = 2 / √3 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [hsqrt3]
    dsimp [thresh]
    ring_nf
    exact le_rfl
  -- Combine E1, E2, E3
  have htotal : μ E_pos ≤
      ENNReal.ofReal (
        ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) +
        exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ)) +
        exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
          (2 / √3) ^ n) := by
    calc μ E_pos
        ≤ μ (E1 ∪ E2 ∪ E3) := measure_mono hcov
      _ ≤ μ (E1 ∪ E2) + μ E3 := measure_union_le _ _
      _ ≤ μ E1 + μ E2 + μ E3 := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) +
          ENNReal.ofReal (exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ))) +
          ENNReal.ofReal (exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
            (2 / √3) ^ n) := add_le_add (add_le_add hE1 hE2) hE3
      _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [orthantProbability, Measure.real]
  have hnonneg : 0 ≤ ((2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2))) +
      exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ)) +
      exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
        (2 / √3) ^ n := by positivity
  rw [← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal

lemma three_halves_mem_exponents {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (3 / 2 : ℝ) ∈ exponents α β := by
  refine ⟨by norm_num, ⊥, EReal.bot_lt_zero, ?_⟩
  refine EReal.tendsto_coe_atBot.comp ?_
  rw [Filter.tendsto_atBot]
  intro K
  -- Choose M large enough depending on K, α, β
  set cr : ℝ := min (1 / α) (1 / 3)
  have hcr : 0 < cr := lt_min (by positivity) (by norm_num)
  set c3 : ℝ := (1 / 4) * (cr / 3) * √(α / β)
  have hc3 : 0 < c3 := by positivity
  set M : ℝ := max 1 ((|K| * Real.log 2 + 1) / c3)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L : ℝ := 48 * M
  have hL : 0 < L := by positivity
  set pL := γ.real (Set.Iic (-L))
  set t := min (1 / L) (4 * pL / L)
  have ht : 0 < t := (lintegral_tilted_γ L hL).1
  have hev_dim : ∀ᶠ d : ℕ × ℕ × ℕ in dimensionFilter α β,
      0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
      α * (d.1 : ℝ) = (d.2.1 : ℝ) ∧ β * (d.2.2 : ℝ) = (d.2.1 : ℝ) :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  -- Collect all large-n conditions on d.2.1
  have h1_ev : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ 6 ≤ n ∧ 3 ≤ cr * (n : ℝ) ∧
      Real.log 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) ∧
      (n : ℝ) * Real.log (2 / √3) ≤ c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
      c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 * t * M * cr / β) * (n : ℝ) ^ 2 ∧
      c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) * Real.log 2 ≤
        (cr * Real.log 2 / 16) * (n : ℝ) ^ 2 := by
    have hlog3 : ∀ᶠ n : ℕ in atTop, Real.log 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (Real.log 3))
    have h3cr : ∀ᶠ n : ℕ in atTop, 3 ≤ cr * (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hcr).eventually (Filter.eventually_ge_atTop 3)
    have hlog23 : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * Real.log (2 / √3) ≤ c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : ∀ᶠ n : ℕ in atTop, Real.log (2 / √3) / (c3 * M) ≤ √(n : ℝ) :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_ge_atTop _)
      filter_upwards [Filter.eventually_ge_atTop 1, hsq] with n hn h
      have hn0 : (0 : ℝ) < n := by positivity
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0.le (by norm_num)]
        congr 1; norm_num
      rw [hpow, div_le_iff₀ (by positivity)] at *
      nlinarith
    have hquad1 : ∀ᶠ n : ℕ in atTop,
        c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 * t * M * cr / β) * (n : ℝ) ^ 2 := by
      have hsq : ∀ᶠ n : ℕ in atTop, c3 * M / (2 * t * M * cr / β) ≤ √(n : ℝ) :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_ge_atTop _)
      filter_upwards [Filter.eventually_ge_atTop 1, hsq] with n hn h
      have hn0 : (0 : ℝ) < n := by positivity
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0.le (by norm_num)]
        congr 1; norm_num
      have hsq_n : (n : ℝ) ^ 2 = (n : ℝ) * √(n : ℝ) * √(n : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hn0.le]; ring
      rw [hpow, hsq_n]
      rw [div_le_iff₀ (by positivity)] at h
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (n : ℝ) * √(n : ℝ))
      linarith
    have hquad2 : ∀ᶠ n : ℕ in atTop,
        c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) * Real.log 2 ≤
          (cr * Real.log 2 / 16) * (n : ℝ) ^ 2 := by
      have hsq : ∀ᶠ n : ℕ in atTop,
          (c3 * M + Real.log 2) / (cr * Real.log 2 / 16) ≤ √(n : ℝ) :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (Filter.eventually_ge_atTop _)
      filter_upwards [Filter.eventually_ge_atTop 1, hsq] with n hn h
      have hn0 : (0 : ℝ) < n := by positivity
      have h1 : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn0.le]
        exact_mod_cast hn
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0.le (by norm_num)]
        congr 1; norm_num
      have hsq_n : (n : ℝ) ^ 2 = (n : ℝ) * √(n : ℝ) * √(n : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hn0.le]; ring
      have hcrlog : 0 < cr * Real.log 2 / 16 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        positivity
      rw [div_le_iff₀ hcrlog] at h
      rw [hpow, hsq_n]
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (n : ℝ) * √(n : ℝ))
      have hlog_le : (n : ℝ) * Real.log 2 ≤ Real.log 2 * ((n : ℝ) * √(n : ℝ)) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have := mul_le_mul_of_nonneg_left h1 (mul_pos hn0 hlog2_pos).le
        linarith
      linarith
    filter_upwards [Filter.eventually_ge_atTop 16, h3cr, hlog3, hlog23, hquad1, hquad2]
      with n h16 h3cr' hlog3' hlog23' hquad1' hquad2'
    exact ⟨h16, by omega, h3cr', hlog3', hlog23', hquad1', hquad2'⟩
  have hev_comap : ∀ᶠ d : ℕ × ℕ × ℕ in dimensionFilter α β,
      16 ≤ d.2.1 ∧ 6 ≤ d.2.1 ∧ 3 ≤ cr * (d.2.1 : ℝ) ∧
      Real.log 3 ≤ (d.2.1 : ℝ) ^ ((3 : ℝ) / 2) ∧
      (d.2.1 : ℝ) * Real.log (2 / √3) ≤ c3 * M * (d.2.1 : ℝ) ^ ((3 : ℝ) / 2) ∧
      c3 * M * (d.2.1 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 * t * M * cr / β) * (d.2.1 : ℝ) ^ 2 ∧
      c3 * M * (d.2.1 : ℝ) ^ ((3 : ℝ) / 2) + (d.2.1 : ℝ) * Real.log 2 ≤
        (cr * Real.log 2 / 16) * (d.2.1 : ℝ) ^ 2 := by
    refine Filter.mem_inf_of_left ?_
    exact Filter.mem_comap.mpr ⟨_, h1_ev, fun _ h => h⟩
  filter_upwards [hev_dim, hev_comap]
    with d ⟨hm, hn, hk, hαm, hβk⟩ ⟨h16, h6, h3cr, hlog3, hlog23, hquad1, hquad2⟩
  rcases d with ⟨m, n, k⟩
  dsimp only at hm hn hk hαm hβk h16 h6 h3cr hlog3 hlog23 hquad1 hquad2 ⊢
  set r := min m (n / 2)
  have hm_eq : (m : ℝ) = (n : ℝ) / α := by rw [eq_div_iff hα.ne']; linarith
  have hk_eq : (k : ℝ) = (n : ℝ) / β := by rw [eq_div_iff hβ.ne']; linarith
  have hkm_eq : (k : ℝ) / (m : ℝ) = α / β := by
    rw [hm_eq, hk_eq]; field_simp
  have hr_ge : cr * (n : ℝ) ≤ (r : ℝ) := by
    rw [Nat.cast_min]
    refine le_min ?_ ?_
    · rw [hm_eq, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_left (min_le_left (1 / α) (1 / 3)) (by positivity)
    · have hdiv3 : n ≤ 3 * (n / 2) := by omega
      have hcast : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv3
      have h1 : cr * (n : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      linarith
  have hr2_ge : (cr / 3) * (n : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by
    have h3r : 3 ≤ (r : ℝ) := le_trans h3cr hr_ge
    have hr3 : 3 ≤ r := by exact_mod_cast h3r
    have hdiv : r ≤ 3 * (r / 2) := by omega
    have hcast : (r : ℝ) ≤ 3 * ((r / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  have hr_sub_ge : (cr / 2) * (n : ℝ) ≤ ((r - r / 2 : ℕ) : ℝ) := by
    have h1 : r ≤ 2 * (r - r / 2) := by omega
    have hcast : (r : ℝ) ≤ 2 * ((r - r / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hP_le := orthantProbability_le (n := n) hm (by omega) hk M hM
  -- Bound each of the 3 terms by exp (-c3 * M * n^(3/2))
  have hterm1 : (2 : ℝ) ^ r / (2 : ℝ) ^ ((n / 4) * (r - r / 2)) ≤
      exp (-c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
      have : r ≤ n := (Nat.min_le_right m (n / 2)).trans (Nat.div_le_self n 2)
      exact_mod_cast this
    have hn4_ge : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
      have h1 : n ≤ 8 * (n / 4) := by omega
      have hcast : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hprod_ge : (cr / 16) * (n : ℝ) ^ 2 ≤ (((n / 4) * (r - r / 2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc (cr / 16) * (n : ℝ) ^ 2
          = ((n : ℝ) / 8) * ((cr / 2) * (n : ℝ)) := by ring
        _ ≤ ((n / 4 : ℕ) : ℝ) * ((r - r / 2 : ℕ) : ℝ) := by gcongr
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have hlhs : (2 : ℝ) ^ r = exp ((r : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hrhs : (2 : ℝ) ^ ((n / 4) * (r - r / 2)) =
        exp ((((n / 4) * (r - r / 2) : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hlhs, hrhs, ← exp_add]
    apply exp_le_exp.mpr
    have h1 : (r : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hr_le_n hlog2.le
    have h2 : (cr * Real.log 2 / 16) * (n : ℝ) ^ 2 ≤
        (((n / 4) * (r - r / 2) : ℕ) : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hprod_ge hlog2.le
      linarith
    linarith
  have hterm2 : exp (-6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ)) ≤
      exp (-c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    apply exp_le_exp.mpr
    have h1 : (2 * t * M * cr / β) * (n : ℝ) ^ 2 ≤ 6 * t * M * ((r / 2 : ℕ) : ℝ) * (k : ℝ) := by
      rw [hk_eq]
      calc (2 * t * M * cr / β) * (n : ℝ) ^ 2
          = 6 * t * M * ((cr / 3) * (n : ℝ)) * ((n : ℝ) / β) := by ring
        _ ≤ 6 * t * M * ((r / 2 : ℕ) : ℝ) * ((n : ℝ) / β) := by gcongr
    linarith
  have hterm3 : exp (-(1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ)) *
      (2 / √3) ^ n ≤ exp (-c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h23_pos : 0 < 2 / √3 := by positivity
    have hpow23 : (2 / √3) ^ n = exp ((n : ℝ) * Real.log (2 / √3)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h23_pos, mul_comm]
    rw [hpow23, ← exp_add]
    apply exp_le_exp.mpr
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * √(n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
      congr 1; norm_num
    have hmain : 2 * c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        (1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √((k : ℝ) / (m : ℝ)) * √(n : ℝ) := by
      rw [hkm_eq, hpow]
      calc 2 * c3 * M * ((n : ℝ) * √(n : ℝ))
          = (1 / 2 : ℝ) * M * ((cr / 3) * (n : ℝ)) * √(α / β) * √(n : ℝ) := by
            dsimp [c3]; ring
        _ ≤ (1 / 2 : ℝ) * M * ((r / 2 : ℕ) : ℝ) * √(α / β) * √(n : ℝ) := by gcongr
    linarith
  have hP_upper : orthantProbability m n k ≤ 3 * exp (-c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    linarith
  -- Need 0 < orthantProbability m n k (actually if it were 0, logb 2 0 = 0! So we MUST show P > 0!)
  have hP_pos : 0 < orthantProbability m n k := by
    -- Elementary: all entries of A and B positive has prob (1/2)^(mn + nk) > 0
    have hsub : (Set.univ.pi fun _ : Fin m × Fin n => Set.Ioi (0 : ℝ)) ×ˢ
        (Set.univ.pi fun _ : Fin n × Fin k => Set.Ioi (0 : ℝ)) ⊆
        {Z : ((Fin m × Fin n) → ℝ) × ((Fin n × Fin k) → ℝ) |
          ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} := by
      rintro ⟨A, B⟩ ⟨hA, hB⟩ i j
      refine Finset.sum_pos (fun t _ => mul_pos (hA (i, t) (Set.mem_univ _)) (hB (t, j) (Set.mem_univ _))) ?_
      exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hpos_meas : (1 / 2 : ℝ≥0∞) ^ (m * n + n * k) ≤
        ((matrixLaw m n).prod (matrixLaw n k))
          {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} := by
      refine le_trans ?_ (measure_mono hsub)
      rw [matrixLaw, matrixLaw, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
        Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        γ_Ioi_zero, ← pow_add]
    rw [orthantProbability, Measure.real]
    have hne : (1 / 2 : ℝ≥0∞) ^ (m * n + n * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hgt0 : (0 : ℝ≥0∞) < ((matrixLaw m n).prod (matrixLaw n k))
        {Z | ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i, t) * Z.2 (t, j)} :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hpos_meas
    exact ENNReal.toReal_pos hgt0.ne' (measure_ne_top _ _)
  have hlog : Real.log (orthantProbability m n k) ≤
      Real.log 3 - c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h := Real.log_le_log hP_pos hP_upper
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  rw [Real.logb, div_div, div_le_iff₀ (mul_pos hlog2_pos hpow_pos)]
  have hM_ge : (|K| * Real.log 2 + 1) / c3 ≤ M := le_max_right _ _
  have hc3M : |K| * Real.log 2 + 1 ≤ c3 * M := by
    rw [div_le_iff₀ hc3] at hM_ge
    linarith
  have hK_neg : -|K| ≤ K := neg_abs_le K
  have h1 : (|K| * Real.log 2 + 1) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      c3 * M * (n : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hc3M hpow_pos.le
  have h2 : -|K| * (Real.log 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      K * (Real.log 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_right hK_neg (mul_pos hlog2_pos hpow_pos).le
  linarith

end OMA.P_mo_249969

theorem OMA.solution : type_of% @OMA.S_mo_249969.main := by
  intro α β hα hβ hne
  refine ⟨3 / 2, OMA.P_mo_249969.three_halves_mem_exponents hα hβ, ?_⟩
  intro r hr
  exact OMA.P_mo_249969.le_three_halves_of_mem_exponents hα hβ hne hr


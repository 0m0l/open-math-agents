import OMAStatements.S_mo_371050

namespace OMA.P_mo_371050

open OMA.S_mo_371050 MeasureTheory Set
open scoped ENNReal Topology

private lemma int_f (f : LInf) : Integrable f m :=
  (Lp.memLp f).integrable (by simp)

private lemma prefix_eq (f : ℝ → ℝ) (t : I) :
    (∫ x in Iic (t : ℝ), f x ∂m) = ∫ x in 0..(t : ℝ), f x := by
  rw [intervalIntegral.integral_of_le t.2.1, ← integral_Icc_eq_integral_Ioc]
  unfold m
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_Icc]
  constructor
  · rintro ⟨h, h', -⟩
    exact ⟨h', h⟩
  · rintro ⟨h, h'⟩
    exact ⟨h', h, h'.trans t.2.2⟩

private noncomputable def prim (f : LInf) : C(I, ℝ) where
  toFun t := ∫ x in Iic (t : ℝ), f x ∂m
  continuous_toFun := by
    simp_rw [prefix_eq]
    have h : IntegrableOn f (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact int_f f
    have hc : ContinuousOn (fun t : ℝ => ∫ x in 0..t, f x) I := by
      simpa [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval h
    exact continuousOn_iff_continuous_domRestrict.mp hc

private noncomputable def J : LInf →ₗ[ℝ] C(I, ℝ) where
  toFun := prim
  map_add' f g := by
    ext t
    change (∫ x in Iic (t : ℝ), (f + g) x ∂m) = _ + _
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
    exact integral_add (int_f f).integrableOn (int_f g).integrableOn
  map_smul' c f := by
    ext t
    change (∫ x in Iic (t : ℝ), (c • f) x ∂m) = c * _
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
    exact integral_const_mul c _

private lemma tail_formula (f : LInf) (μ : Measure I) [IsFiniteMeasure μ] :
    Integrable (fun x => f x * tail μ x) m ∧
    (∫ x, f x * tail μ x ∂m) = ∫ t, J f t ∂μ := by
  let K (x : ℝ) (t : I) : ℝ := if x ≤ (t : ℝ) then f x else 0
  have hK : Integrable (Function.uncurry K) (m.prod μ) := by
    exact ((int_f f).comp_fst μ).indicator
      (measurableSet_le measurable_fst (measurable_subtype_coe.comp measurable_snd))
  have hleft (x : ℝ) : (∫ t, K x t ∂μ) = f x * tail μ x := by
    change (∫ t, ({t : I | x ≤ (t : ℝ)}).indicator (fun _ => f x) t ∂μ) = _
    rw [integral_indicator (measurableSet_le measurable_const measurable_subtype_coe),
      setIntegral_const]
    simp [tail, smul_eq_mul, mul_comm]
  have hright (t : I) : (∫ x, K x t ∂m) = J f t := by
    change (∫ x, (Iic (t : ℝ)).indicator (fun x => f x) x ∂m) = _
    exact integral_indicator measurableSet_Iic
  constructor
  · simpa only [Function.uncurry_apply_pair, hleft] using hK.integral_prod_left
  · simpa only [hleft, hright] using integral_integral_swap hK

private lemma dual (f : LInf) : ‖J f‖ = dualNorm f := by
  let S := {v : ℝ | ∃ μ ν : Measure I, μ univ + ν univ ≤ 1 ∧
    v = |∫ x, f x * (tail μ x - tail ν x) ∂m|}
  change ‖J f‖ = sSup S
  have bound : ∀ v ∈ S, v ≤ ‖J f‖ := by
    rintro _ ⟨μ, ν, hmass, rfl⟩
    have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (le_trans (le_self_add ..) hmass) (by simp)⟩
    have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (le_trans (le_add_self ..) hmass) (by simp)⟩
    have hb (ρ : Measure I) [IsFiniteMeasure ρ] :
        |∫ t, J f t ∂ρ| ≤ ‖J f‖ * ρ.real univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (J f).norm_coe_le_norm)
    simp_rw [mul_sub]
    rw [integral_sub (tail_formula f μ).1 (tail_formula f ν).1,
      (tail_formula f μ).2, (tail_formula f ν).2]
    have hm : μ.real univ + ν.real univ ≤ 1 := by
      simpa [Measure.real, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
        using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hmass
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ ‖J f‖ * μ.real univ + ‖J f‖ * ν.real univ := add_le_add (hb μ) (hb ν)
      _ ≤ _ := by rw [← mul_add]; simpa using mul_le_mul_of_nonneg_left hm (norm_nonneg (J f))
  have point (t : I) : |J f t| ∈ S := by
    refine ⟨Measure.dirac t, 0, by simp, ?_⟩
    simp only [tail, Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
    change _ = |∫ x, f x * tail (Measure.dirac t) x ∂m|
    rw [(tail_formula f _).2, integral_dirac]
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (le_trans (abs_nonneg _) (le_csSup ⟨_, bound⟩ (point 0)))).mpr
    exact fun t => le_csSup ⟨_, bound⟩ (point t)
  · exact csSup_le ⟨_, point 0⟩ bound

private lemma zeroAt (f : LInf) : J f (0 : I) = 0 := by
  change (∫ x in Iic ((0 : I) : ℝ), f x ∂m) = _
  rw [prefix_eq]
  simp

private lemma dense : closure (range J) = {F | F (0 : I) = 0} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_eq (continuous_eval_const _) continuous_const)
    rintro _ ⟨f, rfl⟩
    exact zeroAt f
  · intro F hF
    change F (0 : I) = 0 at hF
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 F (ε / 2) (half_pos hε)
    have hp' (t : I) : |p.eval (t : ℝ) - F t| < ε / 2 :=
      (ContinuousMap.norm_lt_iff _ (half_pos hε)).mp hp t
    have hmem : MemLp (fun x : ℝ => p.derivative.eval x) ∞ m := by
      apply MemLp.of_bound p.derivative.continuous.aestronglyMeasurable
        ‖p.derivative.toContinuousMapOn (Icc (0 : ℝ) 1)‖
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (p.derivative.toContinuousMapOn _).norm_coe_le_norm ⟨x, hx⟩
    let f : LInf := hmem.toLp _
    have hf (t : I) : J f t = p.eval (t : ℝ) - p.eval 0 := by
      change (∫ x in Iic (t : ℝ), f x ∂m) = _
      rw [integral_congr_ae (ae_restrict_of_ae hmem.coeFn_toLp), prefix_eq]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
        (p.derivative.continuous.intervalIntegrable _ _)
    refine ⟨J f, ⟨f, rfl⟩, ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro t
    change |F t - J f t| < ε
    have hzero := hp' 0
    rw [hF] at hzero
    rw [hf]
    have ht := hp' t
    change |p.eval 0 - 0| < ε / 2 at hzero
    rw [abs_lt] at ht hzero ⊢
    constructor <;> linarith [ht.1, ht.2, hzero.1, hzero.2]

end OMA.P_mo_371050

open OMA.P_mo_371050 in
theorem OMA.solution : type_of% @OMA.S_mo_371050.main := by
  exact ⟨J, fun f t => prefix_eq f t, dual, dense⟩

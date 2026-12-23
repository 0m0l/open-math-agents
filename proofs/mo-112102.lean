import OMAStatements.S_mo_112102

open OMA.S_mo_112102 MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace TimeIntegralLaw

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

private theorem time_measurable (ν : Measure T) [IsFiniteMeasure ν]
    {X : Ω × T → ℝ} (hx : Measurable X) : Measurable (timeIntegral ν X) :=
  (hx.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem moments (μ : Measure Ω) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (B : ℝ) (hX : Measurable X)
    (hb : ∀ a, ‖X a‖ ≤ B) (n : ℕ) :
    (∫ ω, (timeIntegral ν X ω)^n ∂μ) = coefficient μ ν X n := by
  let νn : Measure (Fin n → T) := Measure.pi (fun _ : Fin n => ν)
  let g (a : Ω × (Fin n → T)) : ℝ := ∏ i, X (a.1, a.2 i)
  have hg : Measurable g := by
    refine Finset.measurable_prod Finset.univ ?_
    intro i _
    exact hX.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hgn (a : Ω × (Fin n → T)) : ‖g a‖ ≤ B^n := by
    calc
      ‖g a‖ ≤ ∏ i : Fin n, ‖X (a.1, a.2 i)‖ := by
        unfold g
        rw [norm_prod]
      _ ≤ ∏ _i : Fin n, B :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (a.1, a.2 i))
      _ = _ := by simp
  have hgi : Integrable g (μ.prod νn) :=
    Integrable.of_bound hg.aestronglyMeasurable (B^n) (ae_of_all _ hgn)
  have htime (ω : Ω) : (∫ t, g (ω, t) ∂νn) = (timeIntegral ν X ω)^n := by
    unfold g νn timeIntegral
    simpa only [Fintype.card_fin] using
      (integral_fintype_prod_eq_pow (ι := Fin n) (μ := ν) (fun t => X (ω, t)))
  have hspace (t : Fin n → T) :
      (∫ ω, g (ω, t) ∂μ) = ∫ y : Fin n → ℝ, ∏ i, y i ∂(snapshots μ X t) := by
    have hmv : Measurable (fun ω i => X (ω, t i)) :=
      measurable_pi_lambda _ fun i => hX.comp (measurable_id.prodMk measurable_const)
    have hmp : Measurable (fun y : Fin n → ℝ => ∏ i, y i) :=
      Finset.measurable_prod Finset.univ (fun i _ => measurable_pi_apply i)
    unfold snapshots
    rw [integral_map hmv.aemeasurable hmp.aestronglyMeasurable]
  calc
    _ = ∫ ω, ∫ t, g (ω, t) ∂νn ∂μ := by simp_rw [htime]
    _ = ∫ t, ∫ ω, g (ω, t) ∂μ ∂νn := integral_integral_swap hgi
    _ = _ := by simp_rw [hspace]; rfl

private theorem mgf_series {μ : Measure Ω} [IsFiniteMeasure μ]
    {J : Ω → ℝ} (hJ : Measurable J) {B : ℝ}
    (hb : ∀ ω, ‖J ω‖ ≤ B) (z : ℂ) :
    HasSum
      (fun n : ℕ => (z^n / (n.factorial : ℂ)) * Complex.ofReal (∫ ω, J ω ^ n ∂μ))
      (complexMGF J μ z) := by
  let F (n : ℕ) (ω : Ω) : ℂ := (z * (J ω : ℂ))^n / (n.factorial : ℂ)
  let c (n : ℕ) : ℝ := (‖z‖ * B)^n / (n.factorial : ℝ)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hJ' : Measurable (fun ω => (J ω : ℂ)) := Complex.continuous_ofReal.measurable.comp hJ
    exact (((measurable_const.mul hJ').pow_const n).div_const _).aestronglyMeasurable
  have hbound (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ c n := by
    unfold F c
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ n
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hb ω) (norm_nonneg _)
  have hs : Summable c := (NormedSpace.expSeries_div_hasSum_exp (‖z‖*B)).summable
  have hp (ω : Ω) : HasSum (fun n => F n ω) (Complex.exp (z*(J ω : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hi : HasSum (fun n => ∫ ω, F n ω ∂μ) (complexMGF J μ z) :=
    hasSum_integral_of_dominated_convergence (fun n _ => c n) hF
      (fun n => ae_of_all μ (hbound n)) (ae_of_all μ (fun _ => hs))
      (integrable_const (∑' n, c n)) (ae_of_all μ hp)
  have hcoef (n : ℕ) :
      (∫ ω, F n ω ∂μ) =
        (z ^ n / (n.factorial : ℂ)) * Complex.ofReal (∫ ω, J ω ^ n ∂μ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all μ fun ω => ?_
    unfold F
    push_cast
    ring
  simpa only [hcoef] using hi

private theorem formula (μ : Measure Ω) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (B : ℝ) (hX : Measurable X)
    (hb : ∀ a, ‖X a‖ ≤ B) :
    (∀ n : ℕ, (∫ ω, (timeIntegral ν X ω)^n ∂μ) = coefficient μ ν X n) ∧
    (∀ z : ℂ, HasSum (fun n : ℕ => (z^n / (n.factorial : ℂ)) * (coefficient μ ν X n : ℂ))
      (complexMGF (timeIntegral ν X) μ z)) := by
  have hm := moments μ ν X B hX hb
  refine ⟨hm, fun z => ?_⟩
  have hi (ω : Ω) : ‖timeIntegral ν X ω‖ ≤ B * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all ν (fun t => hb (ω, t)))
  simpa only [hm] using mgf_series (μ := μ) (time_measurable ν hX) hi z

private theorem law_determined {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω) (μ' : Measure Ω') (ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (Y : Ω' × T → ℝ) (B : ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hbX : ∀ a, ‖X a‖ ≤ B) (hbY : ∀ a, ‖Y a‖ ≤ B)
    (h : ∀ (n : ℕ) (t : Fin n → T), snapshots μ X t = snapshots μ' Y t) :
    μ.map (timeIntegral ν X) = μ'.map (timeIntegral ν Y) := by
  have hc (n : ℕ) : coefficient μ ν X n = coefficient μ' ν Y n := by
    unfold coefficient
    simp_rw [h n]
  apply Measure.ext_of_complexMGF_eq (time_measurable ν hX).aemeasurable
    (time_measurable ν hY).aemeasurable
  funext z
  have hsX := (formula μ ν X B hX hbX).2 z
  have hsY := (formula μ' ν Y B hY hbY).2 z
  rw [← hsX.tsum_eq, ← hsY.tsum_eq]
  simp_rw [hc]

private theorem truncate_continuous (m : ℕ) : Continuous (truncate m) :=
  (continuous_id.max continuous_const).min continuous_const

private theorem truncate_bounds (m : ℕ) (x : ℝ) :
    ‖truncate m x‖ ≤ ‖x‖ ∧ ‖truncate m x‖ ≤ (m : ℝ) := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hA : -(m : ℝ) ≤ (m : ℝ) := by linarith
  by_cases h : x ≤ -(m : ℝ)
  · rw [truncate, max_eq_right h, min_eq_left hA, abs_neg, abs_of_nonneg hm]
    exact ⟨(show (m : ℝ) ≤ -x by linarith).trans (neg_le_abs _), le_rfl⟩
  · rw [truncate, max_eq_left (le_of_not_ge h)]
    by_cases hh : x ≤ (m : ℝ)
    · rw [min_eq_left hh]
      exact ⟨le_rfl, abs_le.mpr ⟨le_of_not_ge h, hh⟩⟩
    · rw [min_eq_right (le_of_not_ge hh), abs_of_nonneg hm]
      exact ⟨(le_of_not_ge hh).trans (le_abs_self _), le_rfl⟩

private theorem truncate_limit (x : ℝ) :
    Tendsto (fun m => truncate m x) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hcast : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h := abs_le.mp (hN.trans hcast)
  rw [truncate, max_eq_left h.1, min_eq_left h.2]

private theorem time_truncate_limit (ν : Measure T) [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (hX : Measurable X) (ω : Ω) (hpath : Integrable (fun t => X (ω,t)) ν) :
    Tendsto (fun m => timeIntegral ν (fun x => truncate m (X x)) ω) atTop
      (𝓝 (timeIntegral ν X ω)) := by
  apply tendsto_integral_of_dominated_convergence (fun t => ‖X (ω,t)‖)
  · intro m
    exact ((truncate_continuous m).measurable.comp
      (hX.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact hpath.norm
  · exact fun m => ae_of_all ν fun t => (truncate_bounds m (X (ω,t))).1
  · exact ae_of_all ν fun t => truncate_limit (X (ω,t))

private theorem imaginary_limit (μ : Measure Ω) (ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (hX : Measurable X)
    (hi : ∀ᵐ ω ∂μ, Integrable (fun t => X (ω,t)) ν) (u : ℝ) :
    Tendsto
      (fun m : ℕ => complexMGF (timeIntegral ν (fun x => truncate m (X x))) μ (u * Complex.I))
      atTop (𝓝 (complexMGF (timeIntegral ν X) μ (u * Complex.I))) := by
  let z : ℂ := u * Complex.I
  let f (x : ℝ) : ℂ := Complex.exp (z * (x : ℂ))
  have hf : Continuous f := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  have hn (x : ℝ) : ‖f x‖ ≤ 1 := by
    unfold f z
    rw [show (u : ℂ) * Complex.I * (x : ℂ) = ((u*x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun m => (hf.measurable.comp (time_measurable ν
      ((truncate_continuous m).measurable.comp hX))).aestronglyMeasurable)
    (integrable_const 1) (fun _ => ae_of_all μ fun _ => hn _)
    (hi.mono fun ω hω => (hf.continuousAt.tendsto).comp (time_truncate_limit ν X hX ω hω))

private theorem snapshots_truncated (μ : Measure Ω) (X : Ω × T → ℝ)
    (hX : Measurable X) {n : ℕ} (t : Fin n → T) (m : ℕ) :
    snapshots μ (fun p => truncate m (X p)) t =
      (snapshots μ X t).map (fun (x : Fin n → ℝ) i => truncate m (x i)) := by
  have hmv : Measurable (fun ω i => X (ω,t i)) :=
    measurable_pi_lambda _ fun i => hX.comp (measurable_id.prodMk measurable_const)
  have hc : Measurable (fun (x : Fin n → ℝ) i => truncate m (x i)) :=
    measurable_pi_lambda _ fun i => (truncate_continuous m).measurable.comp (measurable_pi_apply i)
  unfold snapshots
  rw [Measure.map_map hc hmv]
  rfl

private theorem integrable_law_determined {Ω' : Type*} [MeasurableSpace Ω']
    (μ : Measure Ω) (μ' : Measure Ω') (ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
    (X : Ω × T → ℝ) (Y : Ω' × T → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hiX : ∀ᵐ ω ∂μ, Integrable (fun t => X (ω,t)) ν)
    (hiY : ∀ᵐ ω ∂μ', Integrable (fun t => Y (ω,t)) ν)
    (h : ∀ (n : ℕ) (t : Fin n → T), snapshots μ X t = snapshots μ' Y t) :
    μ.map (timeIntegral ν X) = μ'.map (timeIntegral ν Y) := by
  have ht (m : ℕ) :
      μ.map (timeIntegral ν (fun x => truncate m (X x))) =
        μ'.map (timeIntegral ν (fun x => truncate m (Y x))) := by
    apply law_determined μ μ' ν _ _ (m : ℝ)
      ((truncate_continuous m).measurable.comp hX) ((truncate_continuous m).measurable.comp hY)
      (fun a => (truncate_bounds m (X a)).2) (fun a => (truncate_bounds m (Y a)).2)
    intro n t
    change snapshots μ (fun a => truncate m (X a)) t =
      snapshots μ' (fun a => truncate m (Y a)) t
    rw [snapshots_truncated μ X hX, snapshots_truncated μ' Y hY, h n t]
  apply Measure.ext_of_charFun
  funext u
  rw [← complexMGF_mul_I (time_measurable ν hX).aemeasurable,
    ← complexMGF_mul_I (time_measurable ν hY).aemeasurable]
  apply tendsto_nhds_unique (imaginary_limit μ ν X hX hiX u)
  refine (imaginary_limit μ' ν Y hY hiY u).congr' ?_
  exact Filter.Eventually.of_forall fun m => by
    have hXm : Measurable (timeIntegral ν (fun a => truncate m (X a))) :=
      time_measurable ν ((truncate_continuous m).measurable.comp hX)
    have hYm : Measurable (timeIntegral ν (fun a => truncate m (Y a))) :=
      time_measurable ν ((truncate_continuous m).measurable.comp hY)
    change complexMGF (timeIntegral ν (fun a => truncate m (Y a))) μ' (u * Complex.I) =
      complexMGF (timeIntegral ν (fun a => truncate m (X a))) μ (u * Complex.I)
    rw [complexMGF_mul_I hYm.aemeasurable, complexMGF_mul_I hXm.aemeasurable, ht m]

end TimeIntegralLaw

theorem OMA.solution : type_of% @OMA.S_mo_112102.main :=
  ⟨TimeIntegralLaw.formula, TimeIntegralLaw.imaginary_limit,
    TimeIntegralLaw.integrable_law_determined⟩
